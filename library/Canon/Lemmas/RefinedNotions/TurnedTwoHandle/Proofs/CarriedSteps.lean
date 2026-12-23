/-
Steps of two based manifolds that agree off a tube, read in one theory of bends.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.PairSteps
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.BendData
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.VertexSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryModel

/-!
# Steps after surgery, read in one theory of bends

Two based manifolds that agree off a solid torus have common sides. The boundary of such a side has
two pairs of handlebodies, which differ in the second one. Maps between the objects of such pairs
that are natural for diffeomorphisms and bends are natural for the steps between the sides, since a
bend or an isotopy off the solid torus is one of both manifolds.

## Main definitions

* `RefinedNotions.BendHoms`: natural maps between the objects of related pairs.
* `RefinedNotions.IsCarriedSide`: a side of both manifolds.
* `RefinedNotions.IsCarriedSide.AreJoined`: the maps of two sides agree along steps.

## Main results

* `RefinedNotions.areJoined_of_isIsotopicToId`: isotopies;
* `RefinedNotions.areJoined_of_isBendIn`: bends.
-/

noncomputable section

open CategoryTheory Set Function Metric Canon FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff Topology

universe u v w

namespace RefinedNotions

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Circles

variable {F F' : BasedSurface}

/-- The image of a circle that bounds a disc bounds the image of the disc. -/
theorem boundsIn_image {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {i : C(F, M)}
    {i' : C(F', M')} {γ : SimpleClosedCurve (𝓡 2) F} {γ' : SimpleClosedCurve (𝓡 2) F'} {A : Set M}
    {A' : Set M'} {g : Diffeo F F'} {p : M → M'} (h : BoundsIn i γ A) (hp : ContinuousOn p A)
    (hA : MapsTo p A A') (hi : ∀ x, i' (g x) = p (i x)) (hγ : g '' γ.range = γ'.range) :
    BoundsIn i' γ' A' := by
  obtain ⟨D, hD, hDA, hDγ⟩ := h
  exact BoundsIn.of_range_eq (γ := γ.mapDiffeomorph g.toDiffeomorph)
    ⟨p ∘ D, hp.comp hD hDA, hA.comp hDA, fun t => (congrArg p (hDγ t)).trans (hi _).symm⟩
    (hγ.symm.trans (γ.range_mapDiffeomorph g.toDiffeomorph).symm)

end Circles

variable {C : Type u} [Category.{v} C]

/-- Maps between the objects of related pairs that are natural for diffeomorphisms and bends. -/
structure BendHoms (T : BendTheory C) (Rel : ∀ ⦃F : BasedSurface⦄, T.Pair F → T.Pair F → Prop) where
  move {F F' : BasedSurface} (g : Diffeo F F') {P Q : T.Pair F} (h : Rel P Q) :
    Rel (T.move g P) (T.move g Q)
  bend {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : Rel P Q) :
    Rel (T.bend K e P) (T.bend K e Q)
  /-- The map of two related pairs. -/
  hom {F : BasedSurface} {P Q : T.Pair F} (h : Rel P Q) : T.obj P ⟶ T.obj Q
  hom_map {F F' : BasedSurface} (g : Diffeo F F') {P Q : T.Pair F} {P' Q' : T.Pair F'} (h : Rel P Q)
    (h' : Rel P' Q') (hP : T.move g P = P') (hQ : T.move g Q = Q') :
    hom h ≫ (T.map g hQ).hom = (T.map g hP).hom ≫ hom h'
  bendIso_hom {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : Rel P Q) :
    (T.bendIso K e P).hom ≫ hom (bend K e h) = hom h ≫ (T.bendIso K e Q).hom

/-- The maps are natural for bends along diffeomorphisms. -/
theorem BendHoms.hom_bend {T : BendTheory C}
    {Rel : ∀ ⦃F : BasedSurface⦄, T.Pair F → T.Pair F → Prop} (N : BendHoms T Rel)
    {F G : BasedSurface} {K : Cut G} {e : K.Dual} {h : Diffeo F K.base} {P Q : T.Pair F}
    {P' Q' : T.Pair G} (hr : Rel P Q) (hr' : Rel P' Q') (hP : T.bend K e (T.move h P) = P')
    (hQ : T.bend K e (T.move h Q) = Q') :
    N.hom hr ≫ (T.map h rfl ≪≫ T.bendIso K e (T.move h Q) ≪≫ eqToIso (congrArg T.obj hQ)).hom =
      (T.map h rfl ≪≫ T.bendIso K e (T.move h P) ≪≫ eqToIso (congrArg T.obj hP)).hom ≫
        N.hom hr' := by
  subst hP hQ
  have h1 := N.hom_map h hr (N.move h hr) rfl rfl
  have h2 := N.bendIso_hom K e (N.move h hr)
  rw [eqToIso_refl, eqToIso_refl, Iso.trans_refl, Iso.trans_refl, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, h2, reassoc_of% h1]

/-- Natural maps over the models that commute with their bends. -/
def BendHoms.ofModel {T : PairTheory} {M : ModelTheory T C}
    {Rel : ∀ ⦃F : BasedSurface⦄, T.Pair F → T.Pair F → Prop} (φ : M.NaturalHoms Rel)
    (hR : ∀ {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base}, Rel P Q →
      Rel (T.bend K e P) (T.bend K e Q))
    (hφ : ∀ {g : ℕ} {P Q : T.Pair (M.surface g)} (h : Rel P Q), (M.bendIso P).hom ≫
      φ.hom (hR (M.cut g) (M.dual g) (φ.move (M.base g) h)) = φ.hom h ≫ (M.bendIso Q).hom) :
    BendHoms M.toBendTheory Rel where
  move := φ.move
  bend := hR
  hom := φ.all
  hom_map g _ _ _ _ := φ.all_map g
  bendIso_hom := φ.bendIsoAll_all hφ

variable {Y₀ Y : BasedThreeManifold} {T : BendTheory C} (R₀ : StepReading.{u, v, w} Y₀ T)
  (R : StepReading.{u, v, w} Y T) (p : Y₀.carrier ≃ Y.carrier)
  (Rel : ∀ ⦃F : BasedSurface⦄, T.Pair F → T.Pair F → Prop)

/-- The map `p` carries the side `i₀` of one based manifold to the side `i` of another one, and so
`g` does with their boundaries. The pairs of handlebodies are related. -/
structure IsCarriedSide {i₀ : R₀.Index} {i : R.Index} (g : Diffeo (R₀.surface i₀) (R.surface i)) :
    Prop where
  carrier_eq : (R₀.side i₀).carrier = p ⁻¹' (R.side i).carrier
  incl_apply (x : R₀.surface i₀) : R.incl i (g x) = p (R₀.incl i₀ x)
  rel : Rel (T.move g (R₀.pair i₀)) (R.pair i)

variable {R₀ R p Rel} {i₀ j₀ : R₀.Index} {i j : R.Index}
  {gU : Diffeo (R₀.surface i₀) (R.surface i)} {gV : Diffeo (R₀.surface j₀) (R.surface j)}

/-- The map of a carried side: the boundaries are identified, and then the second handlebodies
change. -/
def IsCarriedSide.hom (h : IsCarriedSide R₀ R p Rel gU) (N : BendHoms T Rel) :
    T.obj (R₀.pair i₀) ⟶ T.obj (R.pair i) :=
  (T.map gU rfl).hom ≫ N.hom h.rel

/-- **The data of a bend are carried back** by a map that is an identification near its ball. -/
theorem IsBendDatum.comap {M₀ M : Type*} [TopologicalSpace M₀] [TopologicalSpace M] {p : M₀ ≃ M}
    {ψ₀ : OpenPartialHomeomorph M₀ E3} {ψ : OpenPartialHomeomorph M E3} {V₀ : Set M₀} {V : Set M}
    {F₀ G₀ F G : BasedSurface} {a₀ : C(F₀, M₀)} {b₀ : C(G₀, M₀)} {a : C(F, M)} {b : C(G, M)}
    {K : Cut G} {e : K.Dual} {h : Diffeo F K.base} (D : IsBendDatum ψ V a b e h)
    (hV : V₀ = p ⁻¹' V) {f : Diffeo F₀ F} (hf : ∀ x, a (f x) = p (a₀ x)) {g : Diffeo G₀ G}
    (hg : ∀ x, b (g x) = p (b₀ x)) (hψ₀ : closedBall 0 128 ⊆ ψ₀.target)
    (hψ : closedBall 0 128 ⊆ ψ.target) (hs : ψ₀.source = p ⁻¹' ψ.source)
    (ha : ∀ y, ψ₀ y = ψ (p y)) (hc : ContinuousOn p.symm ψ.source) {K₀ : Cut G₀} {e₀ : K₀.Dual}
    {k : Diffeo K.base K₀.base} (hk : K.Induces K₀ g.symm k)
    (he : g.symm '' e.curve.range = e₀.curve.range) :
    IsBendDatum ψ₀ V₀ a₀ b₀ e₀ (f.trans (h.trans k)) := by
  have hball : ∀ y, y ∈ ψ₀.symm '' closedBall 0 128 ↔ p y ∈ ψ.symm '' closedBall 0 128 := by
    intro y
    rw [ψ₀.symm_image_eq_source_inter_preimage hψ₀, ψ.symm_image_eq_source_inter_preimage hψ, hs]
    exact and_congr_right fun _ => by rw [mem_preimage, mem_preimage, ha]
  have hball' : ∀ y ∈ ψ.symm '' closedBall 0 128, p.symm y ∈ ψ₀.symm '' closedBall 0 128 :=
    fun y hy => (hball _).2 (by rwa [p.apply_symm_apply])
  have hsrc : ψ.symm '' closedBall 0 128 ⊆ ψ.source := by
    rw [ψ.symm_image_eq_source_inter_preimage hψ]
    exact inter_subset_left
  have hi : ∀ x, b₀ (g.symm x) = p.symm (b x) := fun x => by
    rw [p.eq_symm_apply, ← hg]
    exact congrArg b (g.toDiffeomorph.apply_symm_apply x)
  refine ⟨boundsIn_image D.curve (hc.mono (inter_subset_right.trans hsrc)) (fun y hy =>
    ⟨?_, hball' y hy.2⟩) hi hk.image_curve, boundsIn_image D.dual
    (hc.mono (inter_subset_right.trans hsrc)) (fun y hy => ⟨fun h => hy.1 ?_, hball' y hy.2⟩) hi
      he, fun x y hxy hx => ?_⟩
  · refine closure_mono ?_ (mem_closure_image
      (hc.continuousAt (ψ.open_source.mem_nhds (hsrc hy.2))) hy.1)
    rw [hV]
    rintro _ ⟨z, hz, rfl⟩
    rwa [mem_preimage, p.apply_symm_apply]
  · rwa [hV, mem_preimage, p.apply_symm_apply] at h
  · have h1 : a (f x) = b (g y) := by rw [hf, hg, hxy]
    have h2 : a (f x) ∉ ψ.symm '' closedBall 0 128 := by rwa [hf, ← hball]
    have h3 : g y ∉ K.curve.range := fun ⟨t, ht⟩ => by
      obtain ⟨Δ, -, hD, hDe⟩ := D.curve
      rw [h1, ← ht, ← hDe] at h2
      exact h2 (hD (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)).2
    show k (h (f x)) = _
    rw [D.apply_eq _ _ h1 h2, hk.apply_toFun _ h3]
    exact congrArg K₀.cap.toFun (g.toDiffeomorph.symm_apply_apply y)

/-- The maps of two carried sides agree along composites of steps of the two manifolds. -/
def IsCarriedSide.AreJoined (hU : IsCarriedSide R₀ R p Rel gU) (hV : IsCarriedSide R₀ R p Rel gV)
    (N : BendHoms T Rel) : Prop :=
  ∃ (b : T.obj (R₀.pair i₀) ≅ T.obj (R₀.pair j₀)) (c : T.obj (R.pair i) ≅ T.obj (R.pair j)),
    R₀.IsStep b ∧ R.IsStep c ∧ b.hom ≫ hV.hom N = hU.hom N ≫ c.hom

variable {N : BendHoms T Rel}

/-- **Isotopies.** -/
theorem areJoined_of_isIsotopicToId (hU : IsCarriedSide R₀ R p Rel gU)
    (hV : IsCarriedSide R₀ R p Rel gV) {d₀ : BasedDiffeomorphism Y₀ Y₀}
    {d : BasedDiffeomorphism Y Y} (hd₀ : d₀.IsIsotopicToId) (hd : d.IsIsotopicToId)
    (h₀ : d₀.toDiffeomorph '' (R₀.side i₀).carrier = (R₀.side j₀).carrier)
    (h : d.toDiffeomorph '' (R.side i).carrier = (R.side j).carrier)
    (hp : ∀ y, p (d₀ y) = d (p y)) : hU.AreJoined hV N := by
  obtain ⟨g₀, hm₀, hg₀, hb⟩ := R₀.exists_carry hd₀ h₀
  obtain ⟨g, hm, hg, hc⟩ := R.exists_carry hd h
  have hgg : g₀.trans gV = gU.trans g := Diffeo.ext fun x => R.injective_incl j <| by
    show R.incl j (gV (g₀ x)) = R.incl j (g (gU x))
    rw [hV.incl_apply, hg₀, hp, hg, hU.incl_apply]
  have h1 : T.move (g₀.trans gV) (R₀.pair i₀) = T.move gV (R₀.pair j₀) := by
    rw [T.move_trans, hm₀]
  have hP : T.move g (T.move gU (R₀.pair i₀)) = T.move gV (R₀.pair j₀) := by
    rw [← T.move_trans, ← hgg, h1]
  have h2 : T.map g₀ hm₀ ≪≫ T.map gV rfl = T.map gU rfl ≪≫ T.map g hP := by
    rw [T.map_trans g₀ gV hm₀ rfl h1, T.map_trans gU g rfl hP (hgg ▸ h1)]
    simp only [hgg]
  refine ⟨_, _, hb, hc, ?_⟩
  rw [IsCarriedSide.hom, IsCarriedSide.hom, Category.assoc, N.hom_map g hU.rel hV.rel hP hm,
    ← Category.assoc, ← Category.assoc, ← Iso.trans_hom, h2, Iso.trans_hom]

/-- The maps of carried sides are natural for bends with the same circles. -/
theorem IsCarriedSide.hom_bend (hU : IsCarriedSide R₀ R p Rel gU)
    (hV : IsCarriedSide R₀ R p Rel gV) {K : Cut (R.surface j)} {e : K.Dual}
    {h : Diffeo (R.surface i) K.base} {K₀ : Cut (R₀.surface j₀)} {e₀ : K₀.Dual}
    {h₀ : Diffeo (R₀.surface i₀) K₀.base} {k : Diffeo K.base K₀.base} (hk : K.Induces K₀ gV.symm k)
    (he : gV.symm '' e.curve.range = e₀.curve.range) (hh : ∀ x, k (h (gU x)) = h₀ x)
    (hP₀ : T.bend K₀ e₀ (T.move h₀ (R₀.pair i₀)) = R₀.pair j₀)
    (hP : T.bend K e (T.move h (R.pair i)) = R.pair j) :
    (T.map h₀ rfl ≪≫ T.bendIso K₀ e₀ (T.move h₀ (R₀.pair i₀)) ≪≫
      eqToIso (congrArg T.obj hP₀)).hom ≫ hV.hom N =
        hU.hom N ≫ (T.map h rfl ≪≫ T.bendIso K e (T.move h (R.pair i)) ≪≫
          eqToIso (congrArg T.obj hP)).hom := by
  obtain rfl : gU.trans (h.trans k) = h₀ := Diffeo.ext hh
  have hQ : T.bend K e (T.move h (T.move gU (R₀.pair i₀))) = T.move gV (R₀.pair j₀) := by
    refine (T.move_symm_eq (g := gV.symm) ((T.move_bend hk he _).trans ?_)).symm
    rw [← T.move_trans, ← T.move_trans]
    exact hP₀
  obtain ⟨hR, h3⟩ := SignedNaturality.map_bend_map_symm T hk he (f := gU) (g := gV) rfl rfl hQ
  rw [IsCarriedSide.hom, IsCarriedSide.hom, Category.assoc, N.hom_bend hU.rel hV.rel hQ hP, ← h3]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- **Bends**, if all circles that describe a bend give its step in one of the two manifolds. -/
theorem areJoined_of_isBendIn (hs : R₀.IsStrong ∨ R.IsStrong) (hU : IsCarriedSide R₀ R p Rel gU)
    (hV : IsCarriedSide R₀ R p Rel gV) {ψ₀ : OpenPartialHomeomorph Y₀.carrier E3}
    {ψ : OpenPartialHomeomorph Y.carrier E3}
    (hψ₀ : IsBendIn ψ₀ (R₀.side i₀).carrier (R₀.side j₀).carrier)
    (hψ : IsBendIn ψ (R.side i).carrier (R.side j).carrier) (hw₀ : Y₀.basepoint ∉ ψ₀.source)
    (hw : Y.basepoint ∉ ψ.source) (hp : ψ₀.source = p ⁻¹' ψ.source) (ha : ∀ y, ψ₀ y = ψ (p y))
    (hc₀ : ContinuousOn p ψ₀.source) (hc : ContinuousOn p.symm ψ.source) : hU.AreJoined hV N := by
  obtain hs | hs := hs
  · obtain ⟨K, e, h, hP, D, hcs⟩ := R.exists_bend hψ hw
    obtain ⟨K₀, k, hk⟩ := SignedNaturality.exists_induces_cut K gV.symm
    obtain ⟨e₀, he⟩ := hk.exists_dual e
    obtain ⟨hP₀, hb⟩ := hs hψ₀ hw₀ (D.comap hV.carrier_eq hU.incl_apply hV.incl_apply
      hψ₀.closedBall_subset hψ.closedBall_subset hp ha hc hk he)
    exact ⟨_, _, hb, hcs, hU.hom_bend hV hk he (fun _ => rfl) hP₀ hP⟩
  · obtain ⟨K₀, e₀, h₀, hP₀, D, hb⟩ := R₀.exists_bend hψ₀ hw₀
    obtain ⟨K, k, hk⟩ := SignedNaturality.exists_induces_cut K₀ gV
    obtain ⟨e, he⟩ := hk.exists_dual e₀
    have hg : ∀ {a₀ : R₀.Index} {a : R.Index} {g : Diffeo (R₀.surface a₀) (R.surface a)},
        IsCarriedSide R₀ R p Rel g → ∀ x, R₀.incl a₀ (g.symm x) = p.symm (R.incl a x) :=
      fun {_ _ g} h x => by
        rw [p.eq_symm_apply, ← h.incl_apply]
        exact congrArg _ (g.toDiffeomorph.apply_symm_apply x)
    obtain ⟨hP, hcs⟩ := hs hψ hw (D.comap (p := p.symm) (f := gU.symm) (g := gV.symm)
      (by rw [hV.carrier_eq, ← preimage_comp, p.self_comp_symm, preimage_id]) (hg hU) (hg hV)
      hψ.closedBall_subset hψ₀.closedBall_subset
      (by rw [hp, ← preimage_comp, p.self_comp_symm, preimage_id])
      (fun y => by rw [ha, p.apply_symm_apply]) hc₀ hk he)
    refine ⟨_, _, hb, hcs, hU.hom_bend hV hk.symm ?_ (fun x => ?_) hP₀ hP⟩
    · rw [← he, image_image]
      exact (image_congr fun x _ => gV.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
    · refine (k.toDiffeomorph.symm_apply_apply _).trans (congrArg h₀ ?_)
      exact gU.toDiffeomorph.symm_apply_apply x

namespace IsCarriedSide.AreJoined

variable {hU : IsCarriedSide R₀ R p Rel gU} {hV : IsCarriedSide R₀ R p Rel gV}

variable (hU N) in
theorem refl : hU.AreJoined hU N :=
  ⟨Iso.refl _, Iso.refl _, R₀.isStep_refl i₀, R.isStep_refl i, by simp⟩

theorem symm (h : hU.AreJoined hV N) : hV.AreJoined hU N := by
  obtain ⟨b, c, hb, hc, e⟩ := h
  refine ⟨b.symm, c.symm, R₀.isStep_symm hb, R.isStep_symm hc, ?_⟩
  rw [Iso.symm_hom, Iso.inv_comp_eq, reassoc_of% e, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

theorem trans {k₀ : R₀.Index} {k : R.Index} {gW : Diffeo (R₀.surface k₀) (R.surface k)}
    {hW : IsCarriedSide R₀ R p Rel gW} (h : hU.AreJoined hV N) (h' : hV.AreJoined hW N) :
    hU.AreJoined hW N := by
  obtain ⟨b, c, hb, hc, e⟩ := h
  obtain ⟨b', c', hb', hc', e'⟩ := h'
  refine ⟨b ≪≫ b', c ≪≫ c', R₀.isStep_trans hb hb', R.isStep_trans hc hc', ?_⟩
  rw [Iso.trans_hom, Category.assoc, e', reassoc_of% e, Iso.trans_hom]

end IsCarriedSide.AreJoined

end RefinedNotions

end
