import Canon.Lemmas.QuantumTrace.Components.RestrictChain

/-!
# Changing an ideal triangulation on an open and closed part of the surface

Let `U` be an open and closed part of a surface with an ideal triangulation `T`.  Any ideal
triangulation `T₁` of `U`, with as many faces and edges as the restriction of `T`, can be put in
place of the faces of `T` that lie in `U`: the result is an ideal triangulation of the surface
with the faces of `T₁` in `U` and the faces of `T` outside `U`.  A homeomorphism of `U` that is
isotopic to the identity extends by the identity to a homeomorphism of the surface that is
isotopic to the identity.

## Main definitions

* `IsClopen.homeomorphSumCompl`: a space as the disjoint union of an open and closed set and its
  complement.
* `Surface.IdealTriangulation.SameFace T T' f`: the face `f` has the same sides and the same
  characteristic map in `T` and in `T'`.

## Main statements

* `Surface.IdealTriangulation.exists_isRestriction_sameFace`: an ideal triangulation of `U` and
  the faces of `T` outside `U` form an ideal triangulation of the surface.
* `Surface.IdealTriangulation.IsRestriction.edgeSet_eq_of_sameFace`: two ideal triangulations
  with the same faces outside `U` have the same edges outside `U`.
* `Homeomorph.IsotopicB.exists_extend_clopen`: a homeomorphism of `U` isotopic to the identity
  extends by the identity to a homeomorphism of the space isotopic to the identity.
-/

open Set Topology

/-- A space is the disjoint union of an open and closed set and its complement. -/
noncomputable def IsClopen.homeomorphSumCompl {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) : U ⊕ ↥Uᶜ ≃ₜ X :=
  haveI : DecidablePred (· ∈ U) := Classical.decPred _
  (Equiv.Set.sumCompl U).toHomeomorphOfContinuousOpen
    (continuous_sum_dom.2 ⟨continuous_subtype_val, continuous_subtype_val⟩)
    (isOpenMap_sum.2 ⟨hU.isOpen.isOpenMap_subtype_val, hU.compl.isOpen.isOpenMap_subtype_val⟩)

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E F₀ E₀ : Type*}

/-- The face `f` has the same sides and the same characteristic map in the ideal triangulations
`T` and `T'` of the same surface. -/
def SameFace (T T' : IdealTriangulation S F E) (f : F) : Prop :=
  T.side f = T'.side f ∧ T.faceMap f = T'.faceMap f

namespace SameFace

variable {T T' T'' : IdealTriangulation S F E} {f : F}

/-- Every face is the same in an ideal triangulation and in itself. -/
protected theorem refl (T : IdealTriangulation S F E) (f : F) : SameFace T T f :=
  ⟨rfl, rfl⟩

/-- Having the same face is symmetric. -/
protected theorem symm (h : SameFace T T' f) : SameFace T' T f :=
  ⟨h.1.symm, h.2.symm⟩

/-- Having the same face is transitive. -/
protected theorem trans (h : SameFace T T' f) (h' : SameFace T' T'' f) : SameFace T T'' f :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- A face that is the same in two ideal triangulations is the same subset of the surface. -/
theorem faceSet_eq (h : SameFace T T' f) : T.faceSet f = T'.faceSet f := by
  unfold faceSet
  rw [h.2]

/-- The sides of a face that is the same in two ideal triangulations lie on the same arcs. -/
theorem edgeSet_side_eq (h : SameFace T T' f) (k : Fin 3) :
    T.edgeSet (T.side f k) = T'.edgeSet (T.side f k) := by
  rw [T.edgeSet_side, congrFun h.1 k, T'.edgeSet_side, h.2]

end SameFace

/-- **Changing an ideal triangulation on an open and closed set.**  Let `T` be an ideal
triangulation of a surface and `T₁` an ideal triangulation of an open and closed set `U`, with
its faces and edges indexed along injections onto the faces and the edges of `T` that lie in
`U`.  Then the faces of `T₁` and the faces of `T` outside `U` form an ideal triangulation of the
surface. -/
theorem exists_isRestriction_sameFace (T : IdealTriangulation S F E) {U : Set S}
    (hU : IsClopen U) {a : F₀ → F} {b : E₀ → E} (ha : Function.Injective a)
    (hb : Function.Injective b) (hra : range a = {f | T.faceSet f ⊆ U})
    (hrb : range b = {e | T.edgeSet e ⊆ U}) (T₁ : IdealTriangulation U F₀ E₀) :
    ∃ T' : IdealTriangulation S F E, IsRestriction T' U T₁ a b ∧
      ∀ f ∉ range a, SameFace T T' f := by
  have hfa : ∀ f₀, T.faceSet (a f₀) ⊆ U := fun f₀ => by
    have : a f₀ ∈ range a := mem_range_self f₀
    rwa [hra] at this
  have heb : ∀ e₀, T.edgeSet (b e₀) ⊆ U := fun e₀ => by
    have : b e₀ ∈ range b := mem_range_self e₀
    rwa [hrb] at this
  have hdisj : ∀ A : Set S, A.Nonempty → A ⊆ U → ¬A ⊆ Uᶜ := fun A hA h1 h2 => by
    obtain ⟨x, hx⟩ := hA
    exact h2 hx (h1 hx)
  let g : F₀ ⊕ {f : F // T.faceSet f ⊆ Uᶜ} → F := Sum.elim a Subtype.val
  have hg : Function.Bijective g := by
    refine ⟨ha.sumElim Subtype.val_injective fun f₀ f' hff' => ?_, fun f => ?_⟩
    · exact hdisj _ (T.faceSet_nonempty _) (hfa f₀) (hff' ▸ f'.2)
    · rcases T.faceSet_subset_or_subset_compl hU f with hf | hf
      · have : f ∈ range a := by rw [hra]; exact hf
        obtain ⟨f₀, rfl⟩ := this
        exact ⟨Sum.inl f₀, rfl⟩
      · exact ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  let g' : E₀ ⊕ {e : E // T.edgeSet e ⊆ Uᶜ} → E := Sum.elim b Subtype.val
  have hg' : Function.Bijective g' := by
    refine ⟨hb.sumElim Subtype.val_injective fun e₀ e' hee' => ?_, fun e => ?_⟩
    · exact hdisj _ (T.edgeSet_nonempty _) (heb e₀) (hee' ▸ e'.2)
    · rcases T.edgeSet_subset_or_subset_compl hU e with he | he
      · have : e ∈ range b := by rw [hrb]; exact he
        obtain ⟨e₀, rfl⟩ := this
        exact ⟨Sum.inl e₀, rfl⟩
      · exact ⟨Sum.inr ⟨e, he⟩, rfl⟩
  let φ : F ≃ F₀ ⊕ {f : F // T.faceSet f ⊆ Uᶜ} := (Equiv.ofBijective g hg).symm
  let ψ : E ≃ E₀ ⊕ {e : E // T.edgeSet e ⊆ Uᶜ} := (Equiv.ofBijective g' hg').symm
  have hφa : ∀ f₀, φ (a f₀) = Sum.inl f₀ := fun f₀ =>
    (Equiv.ofBijective g hg).symm_apply_apply (Sum.inl f₀)
  have hφ : ∀ f (hf : T.faceSet f ⊆ Uᶜ), φ f = Sum.inr ⟨f, hf⟩ := fun f hf =>
    (Equiv.ofBijective g hg).symm_apply_apply (Sum.inr ⟨f, hf⟩)
  let T' : IdealTriangulation S F E :=
    ((T₁.sum (T.restrictClopen hU.compl)).congr hU.homeomorphSumCompl).reindexBoth φ ψ
  refine ⟨T', ⟨ha, hb, fun f k => ?_, fun f x => ?_⟩, fun f hf => ?_⟩
  · change ψ.symm ((T₁.sum (T.restrictClopen hU.compl)).side (φ (a f)) k) = b (T₁.side f k)
    rw [hφa]
    rfl
  · change (T₁.faceMap f x : S) =
      hU.homeomorphSumCompl ((T₁.sum (T.restrictClopen hU.compl)).faceMap (φ (a f)) x)
    rw [hφa]
    rfl
  · have hf' : T.faceSet f ⊆ Uᶜ := by
      rcases T.faceSet_subset_or_subset_compl hU f with h | h
      · exact absurd (by rw [hra]; exact h) hf
      · exact h
    constructor
    · funext k
      change T.side f k = ψ.symm ((T₁.sum (T.restrictClopen hU.compl)).side (φ f) k)
      rw [hφ f hf']
      rfl
    · funext x
      change T.faceMap f x =
        hU.homeomorphSumCompl ((T₁.sum (T.restrictClopen hU.compl)).faceMap (φ f) x)
      rw [hφ f hf']
      rfl

/-- Two ideal triangulations with restrictions to an open and closed set along the same maps,
and with the same faces outside that set, have the same edges outside that set. -/
theorem IsRestriction.edgeSet_eq_of_sameFace {T T' : IdealTriangulation S F E} {U : Set S}
    {T₀ T₁ : IdealTriangulation U F₀ E₀} {a : F₀ → F} {b : E₀ → E}
    (h : IsRestriction T U T₀ a b) (h' : IsRestriction T' U T₁ a b)
    (hout : ∀ f ∉ range a, SameFace T T' f) {e : E} (he : e ∉ range b) :
    T'.edgeSet e = T.edgeSet e := by
  ext s
  constructor
  · rintro ⟨f, k, x, hfk, hx, rfl⟩
    have hf : f ∉ range a := by
      rintro ⟨f₀, rfl⟩
      exact he ⟨_, (h'.side_eq f₀ k).symm.trans hfk⟩
    exact ⟨f, k, x, (congrFun (hout f hf).1 k).trans hfk, hx, congrFun (hout f hf).2 x⟩
  · rintro ⟨f, k, x, hfk, hx, rfl⟩
    have hf : f ∉ range a := by
      rintro ⟨f₀, rfl⟩
      exact he ⟨_, (h.side_eq f₀ k).symm.trans hfk⟩
    exact ⟨f, k, x, (congrFun (hout f hf).1 k).symm.trans hfk, hx,
      (congrFun (hout f hf).2 x).symm⟩

end IdealTriangulation

end Surface

namespace Homeomorph

/-- A homeomorphism of an open and closed set that is isotopic to the identity extends by the
identity to a homeomorphism of the space that is isotopic to the identity. -/
theorem IsotopicB.exists_extend_clopen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) {h₀ : U ≃ₜ U} (hh : (Homeomorph.refl U).IsotopicB h₀) :
    ∃ h : X ≃ₜ X, (Homeomorph.refl X).IsotopicB h ∧ (∀ x : U, h x = h₀ x) ∧
      ∀ x ∉ U, h x = x := by
  obtain ⟨H, h0, h1, hH⟩ := isotopic_iff.1 hh
  let c := hU.homeomorphSumCompl
  let G : unitInterval × (U ⊕ ↥Uᶜ) → U ⊕ ↥Uᶜ := fun p =>
    Sum.map (fun q : unitInterval × U => H q) Prod.snd (prodSumDistrib p)
  have hG : Continuous G :=
    (Continuous.sumMap H.continuous continuous_snd).comp prodSumDistrib.continuous
  have hGl : ∀ (t : unitInterval) (x : U), G (t, Sum.inl x) = Sum.inl (H (t, x)) := fun _ _ => rfl
  have hGr : ∀ (t : unitInterval) (x : ↥Uᶜ), G (t, Sum.inr x) = Sum.inr x := fun _ _ => rfl
  have hstage : ∀ t : unitInterval, (fun y => G (t, y)) =
      Homeomorph.sumCongr ((hH t).homeomorph _) (Homeomorph.refl ↥Uᶜ) := fun t => by
    funext y
    rcases y with y | y
    · exact hGl t y
    · exact hGr t y
  refine ⟨c.symm.trans ((Homeomorph.sumCongr h₀ (Homeomorph.refl ↥Uᶜ)).trans c),
    isotopic_iff.2 ⟨⟨fun p => c (G (p.1, c.symm p.2)), c.continuous.comp
      (hG.comp (continuous_fst.prodMk (c.symm.continuous.comp continuous_snd)))⟩,
      fun x => ?_, fun x => ?_, fun t => ?_⟩, fun x => ?_, fun x hx => ?_⟩
  · change c (G (0, c.symm x)) = x
    rcases hcx : c.symm x with y | y
    · rw [hGl, h0]
      exact (congrArg c hcx).symm.trans (c.apply_symm_apply x)
    · rw [hGr]
      exact (congrArg c hcx).symm.trans (c.apply_symm_apply x)
  · change c (G (1, c.symm x)) = c (Homeomorph.sumCongr h₀ (Homeomorph.refl ↥Uᶜ) (c.symm x))
    rcases c.symm x with y | y
    · rw [hGl, h1]
      rfl
    · rw [hGr]
      rfl
  · change IsHomeomorph (c ∘ (fun y => G (t, y)) ∘ c.symm)
    rw [hstage]
    exact c.isHomeomorph.comp ((Homeomorph.isHomeomorph _).comp c.symm.isHomeomorph)
  · have hx : c.symm x = Sum.inl x := c.symm_apply_eq.2 rfl
    change c (Homeomorph.sumCongr h₀ (Homeomorph.refl ↥Uᶜ) (c.symm x)) = h₀ x
    rw [hx]
    rfl
  · have hx' : c.symm x = Sum.inr ⟨x, hx⟩ := c.symm_apply_eq.2 rfl
    change c (Homeomorph.sumCongr h₀ (Homeomorph.refl ↥Uᶜ) (c.symm x)) = x
    rw [hx']
    rfl

end Homeomorph
