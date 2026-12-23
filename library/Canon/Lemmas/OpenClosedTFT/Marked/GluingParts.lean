/-
The components and the free boundary of a gluing of open-closed cobordisms.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Datum
import Canon.Lemmas.OpenClosedTFT.Marked.GluingBoundary
import Canon.Lemmas.OpenClosedTFT.Marked.Pieces
import Canon.Lemmas.OpenClosedTFT.Data.Contraction
import Canon.Lemmas.OpenClosedTFT.Data.DisjointUnion
import Canon.Lemmas.OpenClosedTFT.Boundary.Gluing
import Canon.Lemmas.OpenClosedTFT.Euler.Gluing

/-!
# The components and the free boundary of a gluing

The components of two surfaces with a common end merge in their gluing along the pieces of the
end, and the free boundaries are glued at the end points of its intervals.

## Main results

* `OpenClosedBordism.isClosed_freeBoundary`.
* `OpenClosedTFT.exists_components`: the components of a gluing.
* `OpenClosedTFT.isGlued_gluedFree`: its free boundary.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

/-- A set of components of a space with finitely many components is clopen. -/
theorem ConnectedComponents.isClopen_preimage_mk {X : Type*} [TopologicalSpace X]
    [Finite (ConnectedComponents X)] (S : Set (ConnectedComponents X)) :
    IsClopen (ConnectedComponents.mk ⁻¹' S) := by
  have hcl : ∀ T : Set (ConnectedComponents X), IsClosed (ConnectedComponents.mk ⁻¹' T) := by
    intro T
    rw [← biUnion_preimage_singleton]
    refine T.toFinite.isClosed_biUnion fun c _ => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  exact ⟨hcl S, isClosed_compl_iff.1 (by simpa using hcl Sᶜ)⟩

/-- The number of points over a finite set is the sum over its points of the sizes of the
fibres. -/
theorem Nat.card_subtype_mem_eq_finsum {α κ : Type*} [Finite α] [Finite κ] (f : α → κ)
    (S : Set κ) : Nat.card {a // f a ∈ S} = ∑ᶠ x ∈ S, Nat.card {a // f a = x} := by
  cases nonempty_fintype κ
  classical
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr
    ⟨fun a => ⟨⟨f a.1, a.2⟩, ⟨a.1, rfl⟩⟩, fun s => ⟨s.2.1, by rw [s.2.2]; exact s.1.2⟩,
      fun _ => rfl, fun ⟨⟨x, hx⟩, a, ha⟩ => by obtain rfl : f a = x := ha; rfl⟩

/-- The Euler characteristic of a union of components of a compact manifold, with corners
allowed. -/
theorem AlgebraicTopology.eulerCharacteristic_preimage_mk_image {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] {κ : Type*} [Finite κ]
    (e : κ ≃ ConnectedComponents M) (S : Set κ) :
    eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' (e '' S)) =
      ∑ᶠ x ∈ S, eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {e x}) := by
  have : Finite (ConnectedComponents M) := Finite.of_equiv κ e
  cases nonempty_fintype κ
  classical
  set Y := ↥(ConnectedComponents.mk ⁻¹' (e '' S))
  let U : S → Set Y := fun x => {w | ConnectedComponents.mk w.1 = e x}
  have hU : ∀ x : S, ↥(U x) ≃ₜ ↥(ConnectedComponents.mk ⁻¹' {e x.1}) := fun x =>
    { toFun := fun w => ⟨w.1.1, w.2⟩
      invFun := fun w => ⟨⟨w.1, x.1, x.2, w.2.symm⟩, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨-, hχ⟩ := exists_isHomologyFinite_sum_of_partition U
    (fun x => (ConnectedComponents.isClopen_preimage_mk {e x.1}).2.preimage continuous_subtype_val)
    (fun x y hxy => disjoint_left.2 fun w hx hy =>
      hxy (Subtype.ext (e.injective (hx.symm.trans hy))))
    (eq_univ_of_forall fun w => by
      obtain ⟨x, hx, hxw⟩ := w.2
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hxw.symm⟩)
    (fun x => by
      obtain ⟨n, hn⟩ :=
        exists_isHomologyFinite_of_isClopen I (ConnectedComponents.isClopen_preimage_mk {e x.1})
      exact ⟨n, hn.of_homeomorph (hU x).symm⟩)
  rw [hχ, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun x _ => eulerCharacteristic_eq_of_homeomorph (hU x)

namespace OpenClosedBordism

variable {X Y Z : CompactOrientedCurve}

/-- The free boundary of a cobordism is closed. -/
theorem isClosed_freeBoundary (W : OpenClosedBordism X Y) : IsClosed W.freeBoundary := by
  have key : ∀ {N : CompactOrientedCurve} {c : EuclideanHalfSpace 1 × N.carrier → W.carrier},
      IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ c → ∀ w,
      (w ∈ Manifold.quarterPlane.boundary W.carrier ∧ w ∈ c '' (univ ×ˢ (𝓡∂ 1).interior N.carrier))
        → ∃ x ∈ (𝓡∂ 1).interior N.carrier, c (Manifold.halfLineMk 0, x) = w := by
    rintro N c hc w ⟨hw, ⟨t, x⟩, hx, rfl⟩
    have hx' : (𝓡∂ 1).IsInteriorPoint x := hx.2
    have ht : (t, x) ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (EuclideanHalfSpace 1 × N.carrier) :=
      ((hc (t, x)).isBoundaryPoint_iff (by simp)).2 hw
    rw [ModelWithCorners.boundary_prod] at ht
    rcases ht with ht | ht
    · exact absurd ht.2 (((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx')
    · have h0 : t = Manifold.halfLineMk 0 := by
        have h1 := (Manifold.mem_boundary_euclideanHalfSpace_iff t).1 ht.1
        ext i
        fin_cases i
        simpa [Manifold.halfLineMk] using h1
      exact ⟨x, hx', by rw [h0]⟩
  have e : W.freeBoundary = Manifold.quarterPlane.boundary W.carrier \
      (W.inCollar '' (univ ×ˢ (𝓡∂ 1).interior X.carrier) ∪
        W.outCollar '' (univ ×ˢ (𝓡∂ 1).interior Y.carrier)) := by
    refine Set.ext fun w => and_congr_right fun hw => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · obtain ⟨x, hx, hxw⟩ := h
        exact Or.inl ⟨(Manifold.halfLineMk 0, x), ⟨mem_univ _, hx⟩, (W.inCollar_zero x).trans hxw⟩
      · obtain ⟨y, hy, hyw⟩ := h
        exact Or.inr ⟨(Manifold.halfLineMk 0, y), ⟨mem_univ _, hy⟩, (W.outCollar_zero y).trans hyw⟩
    · rcases h with h | h
      · obtain ⟨x, hx, e⟩ := key W.isLocalDiffeomorph_inCollar w ⟨hw, h⟩
        exact Or.inl ⟨x, hx, (W.inCollar_zero x).symm.trans e⟩
      · obtain ⟨y, hy, e⟩ := key W.isLocalDiffeomorph_outCollar w ⟨hw, h⟩
        exact Or.inr ⟨y, hy, (W.outCollar_zero y).symm.trans e⟩
  rw [e, Set.sdiff_eq]
  refine (Manifold.quarterPlane.isClosed_boundary (n := ∞) (by simp)).inter
    (IsOpen.isClosed_compl (IsOpen.union ?_ ?_))
  · exact W.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenMap _
      (isOpen_univ.prod ((𝓡∂ 1).isOpen_interior (n := ∞) (by simp)))
  · exact W.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenMap _
      (isOpen_univ.prod ((𝓡∂ 1).isOpen_interior (n := ∞) (by simp)))

end OpenClosedBordism

open OpenClosedTFT in
/-- The free boundary of the marked surface of a cobordism is compact. -/
theorem OpenClosedTFT.MarkedSurface.compactSpace_free_ofBordism {X Y : CompactOrientedCurve}
    {γ α γ' α' : Type} (W : OpenClosedBordism X Y) (P : CurvePieces X.orientation γ α)
    (Q : CurvePieces (-Y.orientation) γ' α') :
    CompactSpace (MarkedSurface.ofBordism W P Q).free :=
  isCompact_iff_compactSpace.1
    ((MarkedSurface.free_ofBordism W P Q ▸ W.isClosed_freeBoundary).isCompact)

namespace OpenClosedTFT

variable {X Y Z : CompactOrientedCurve} {γX αX γY αY γZ αZ : Type}
  {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z} {V : OpenClosedBordism X Z}
  {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
  {P : CurvePieces X.orientation γX αX} {Q : CurvePieces Y.orientation γY αY}
  {R : CurvePieces (-Z.orientation) γZ αZ}
  {d₁ : SurfaceDatum.{0, 0, 0} (γX ⊕ γY) (αX ⊕ αY)}
  {d₂ : SurfaceDatum.{0, 0, 0} (γY ⊕ γZ) (αY ⊕ αZ)}

open SurfaceDatum (middleSwap)

/-- **The components of a gluing.**  The components of the two surfaces map onto those of the
gluing, and two of them have one image exactly when a chain of glued pieces joins them. -/
theorem exists_components (h : OpenClosedBordism.IsGluing W₁ W₂ V j₁ j₂)
    (e₁ : d₁.Comp ≃ ConnectedComponents W₁.carrier)
    (hc₁ : ∀ c z, ConnectedComponents.mk
      ((MarkedSurface.ofBordism W₁ P Q.reverse).circleEnd c z) = e₁ (d₁.circ c))
    (ha₁ : ∀ a s, ConnectedComponents.mk
      ((MarkedSurface.ofBordism W₁ P Q.reverse).intervalEnd a s) = e₁ (d₁.intv a))
    (e₂ : d₂.Comp ≃ ConnectedComponents W₂.carrier)
    (hc₂ : ∀ c z, ConnectedComponents.mk
      ((MarkedSurface.ofBordism W₂ Q R).circleEnd c z) = e₂ (d₂.circ c))
    (ha₂ : ∀ a s, ConnectedComponents.mk
      ((MarkedSurface.ofBordism W₂ Q R).intervalEnd a s) = e₂ (d₂.intv a)) :
    ∃ Ψ : d₁.Comp ⊕ d₂.Comp → ConnectedComponents V.carrier, Surjective Ψ ∧
      (∀ x y, Ψ x = Ψ y ↔ Relation.EqvGen ((d₁.disjointUnion d₂).glueRel
        (middleSwap γX γY γZ) (middleSwap αX αY αZ)) x y) ∧
      (∀ w, Ψ (Sum.inl (e₁.symm (ConnectedComponents.mk w))) = ConnectedComponents.mk (j₁ w)) ∧
      ∀ w, Ψ (Sum.inr (e₂.symm (ConnectedComponents.mk w))) = ConnectedComponents.mk (j₂ w) := by
  set r := (d₁.disjointUnion d₂).glueRel (middleSwap γX γY γZ) (middleSwap αX αY αZ)
  let Ψ : d₁.Comp ⊕ d₂.Comp → ConnectedComponents V.carrier :=
    Sum.elim (fun x => h.continuous_pair.1.connectedComponentsMap (e₁ x))
      fun x => h.continuous_pair.2.connectedComponentsMap (e₂ x)
  have hl : ∀ w, Ψ (Sum.inl (e₁.symm (ConnectedComponents.mk w))) =
      ConnectedComponents.mk (j₁ w) := fun w => by
    show h.continuous_pair.1.connectedComponentsMap (e₁ (e₁.symm _)) = _
    rw [e₁.apply_symm_apply]
    rfl
  have hr : ∀ w, Ψ (Sum.inr (e₂.symm (ConnectedComponents.mk w))) =
      ConnectedComponents.mk (j₂ w) := fun w => by
    show h.continuous_pair.2.connectedComponentsMap (e₂ (e₂.symm _)) = _
    rw [e₂.apply_symm_apply]
    rfl
  -- both sides of the seam at a point of a piece
  have hcs : ∀ c z, e₁.symm (ConnectedComponents.mk (W₁.outEnd (Q.circle c z))) =
        d₁.circ (Sum.inr c) ∧
      e₂.symm (ConnectedComponents.mk (W₂.inEnd (Q.circle c z))) = d₂.circ (Sum.inl c) :=
    fun c z => ⟨by
      rw [Equiv.symm_apply_eq, ← hc₁ (Sum.inr c) (circleFlip z)]
      rw [MarkedSurface.circleEnd_ofBordism_inr]
      exact congrArg (fun t => ConnectedComponents.mk (W₁.outEnd (Q.circle c t)))
        (circleFlip_circleFlip z).symm,
      by rw [Equiv.symm_apply_eq, ← hc₂ (Sum.inl c) z, MarkedSurface.circleEnd_ofBordism_inl]; rfl⟩
  have has : ∀ a s, e₁.symm (ConnectedComponents.mk (W₁.outEnd (Q.interval a s))) =
        d₁.intv (Sum.inr a) ∧
      e₂.symm (ConnectedComponents.mk (W₂.inEnd (Q.interval a s))) = d₂.intv (Sum.inl a) :=
    fun a s => ⟨by
      rw [Equiv.symm_apply_eq, ← ha₁ (Sum.inr a) (BordismB.intervalFlip s)]
      rw [MarkedSurface.intervalEnd_ofBordism_inr]
      exact congrArg (fun t => ConnectedComponents.mk (W₁.outEnd (Q.interval a t)))
        (Subtype.ext (by simp [BordismB.coe_intervalFlip])),
      by rw [Equiv.symm_apply_eq, ← ha₂ (Sum.inl a) s, MarkedSurface.intervalEnd_ofBordism_inl]; rfl⟩
  have hseam : ∀ y, Relation.EqvGen r (Sum.inl (e₁.symm (ConnectedComponents.mk (W₁.outEnd y))))
      (Sum.inr (e₂.symm (ConnectedComponents.mk (W₂.inEnd y)))) := fun y => by
    rcases Q.cover y with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · rw [(hcs c z).1, (hcs c z).2]
      exact .rel _ _ (Or.inl ⟨Sum.inl (Sum.inr c), rfl, rfl⟩)
    · rw [(has a s).1, (has a s).2]
      exact .rel _ _ (Or.inr ⟨Sum.inl (Sum.inr a), rfl, rfl⟩)
  have hjc : ∀ y, Ψ (Sum.inl (e₁.symm (ConnectedComponents.mk (W₁.outEnd y)))) =
      Ψ (Sum.inr (e₂.symm (ConnectedComponents.mk (W₂.inEnd y)))) := fun y => by
    rw [hl, hr, h.apply_outEnd]
  have hsurj : Surjective (Sum.elim j₁ j₂) := fun v => by
    rcases h.range_union.symm ▸ mem_univ v with ⟨w, hw⟩ | ⟨w, hw⟩
    exacts [⟨Sum.inl w, hw⟩, ⟨Sum.inr w, hw⟩]
  refine ⟨Ψ, fun v => ?_, fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩, hl, hr⟩
  · obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe v
    obtain ⟨w | w, rfl⟩ := hsurj v
    exacts [⟨_, hl w⟩, ⟨_, hr w⟩]
  · have : Finite (ConnectedComponents W₁.carrier) := Finite.of_equiv _ e₁
    have : Finite (ConnectedComponents W₂.carrier) := Finite.of_equiv _ e₂
    have : Finite (ConnectedComponents (W₁.carrier ⊕ W₂.carrier)) :=
      Finite.of_equiv _ (ConnectedComponents.equivSum W₁.carrier W₂.carrier).symm
    let ι : ConnectedComponents (W₁.carrier ⊕ W₂.carrier) → d₁.Comp ⊕ d₂.Comp := fun c =>
      (ConnectedComponents.equivSum W₁.carrier W₂.carrier c).map e₁.symm e₂.symm
    have hιl : ∀ w, ι (ConnectedComponents.mk (Sum.inl w)) =
        Sum.inl (e₁.symm (ConnectedComponents.mk w)) := fun w => by simp [ι]
    have hιr : ∀ w, ι (ConnectedComponents.mk (Sum.inr w)) =
        Sum.inr (e₂.symm (ConnectedComponents.mk w)) := fun w => by simp [ι]
    have hΨι : ∀ u, Ψ (ι (ConnectedComponents.mk u)) = ConnectedComponents.mk (Sum.elim j₁ j₂ u) := by
      rintro (w | w)
      · rw [hιl, hl]; rfl
      · rw [hιr, hr]; rfl
    have hιsurj : ∀ x, ∃ u, ι (ConnectedComponents.mk u) = x := by
      rintro (x | x)
      · obtain ⟨w, hw⟩ := ConnectedComponents.surjective_coe (e₁ x)
        exact ⟨Sum.inl w, by rw [hιl, hw, e₁.symm_apply_apply]⟩
      · obtain ⟨w, hw⟩ := ConnectedComponents.surjective_coe (e₂ x)
        exact ⟨Sum.inr w, by rw [hιr, hw, e₂.symm_apply_apply]⟩
    obtain ⟨u, rfl⟩ := hιsurj x
    obtain ⟨v, rfl⟩ := hιsurj y
    rw [hΨι, hΨι] at hxy
    have := ConnectedComponents.eqvGen_of_mk_eq (h.continuous_pair.1.sumElim h.continuous_pair.2) hsurj
      (r := fun c c' => Relation.EqvGen r (ι c) (ι c')) (fun u v huv => .rel _ _ ?_) hxy
    · exact (Equivalence.eqvGen_iff (r := fun c c' => Relation.EqvGen r (ι c) (ι c'))
        ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩).1 this
    · rcases u with a | b <;> rcases v with a' | b'
      · rw [h.injective_pair.1 huv]; exact .refl _
      · obtain ⟨y, rfl, rfl⟩ := (h.apply_eq_apply_iff _ _).1 huv
        rw [hιl, hιr]; exact hseam y
      · obtain ⟨y, rfl, rfl⟩ := (h.apply_eq_apply_iff _ _).1 huv.symm
        rw [hιl, hιr]; exact .symm _ _ (hseam y)
      · rw [h.injective_pair.2 huv]; exact .refl _
  · induction hxy with
    | rel x y hxy =>
      rcases hxy with ⟨((c | c) | (c | c)), rfl, rfl⟩ | ⟨((a | a) | (a | a)), rfl, rfl⟩
      · rfl
      · have := hjc (Q.circle c (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1))
        rw [(hcs c _).1, (hcs c _).2] at this
        exact this
      · have := hjc (Q.circle c (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1))
        rw [(hcs c _).1, (hcs c _).2] at this
        exact this.symm
      · rfl
      · rfl
      · have := hjc (Q.interval a 0)
        rw [(has a 0).1, (has a 0).2] at this
        exact this
      · have := hjc (Q.interval a 0)
        rw [(has a 0).1, (has a 0).2] at this
        exact this.symm
      · rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The inclusion of the free boundaries of two surfaces into that of their gluing. -/
def gluedFree (h : OpenClosedBordism.IsGluing W₁ W₂ V j₁ j₂) (P : CurvePieces X.orientation γX αX)
    (Q : CurvePieces Y.orientation γY αY) (R : CurvePieces (-Z.orientation) γZ αZ) :
    (MarkedSurface.ofBordism W₁ P Q.reverse).free ⊕ (MarkedSurface.ofBordism W₂ Q R).free →
      (MarkedSurface.ofBordism V P R).free :=
  Sum.elim
    (fun w => ⟨j₁ w.1, (MarkedSurface.free_ofBordism V P R).symm ▸
      (h.mem_freeBoundary_left_iff w.1).2
        (MarkedSurface.free_ofBordism W₁ P Q.reverse ▸ w.2)⟩)
    (fun w => ⟨j₂ w.1, (MarkedSurface.free_ofBordism V P R).symm ▸
      (h.mem_freeBoundary_right_iff w.1).2 (MarkedSurface.free_ofBordism W₂ Q R ▸ w.2)⟩)

/-- The image of a point of the free boundary of the first surface. -/
theorem coe_gluedFree (h : OpenClosedBordism.IsGluing W₁ W₂ V j₁ j₂) (u) :
    (gluedFree h P Q R u).1 = Sum.elim (fun w => j₁ w.1) (fun w => j₂ w.1) u := by
  cases u <;> rfl

variable {A₁ : BoundaryArcs (MarkedSurface.ofBordism W₁ P Q.reverse).free (αX ⊕ αY)}
  {A₂ : BoundaryArcs (MarkedSurface.ofBordism W₂ Q R).free (αY ⊕ αZ)}

/-- **The free boundary of a gluing is glued from those of the two surfaces**: the first point of
each copy of an interval of the common end is the last point of the other copy. -/
theorem isGlued_gluedFree (h : OpenClosedBordism.IsGluing W₁ W₂ V j₁ j₂)
    (hs₁ : ∀ a, (A₁.start a).1 =
      (MarkedSurface.ofBordism W₁ P Q.reverse).intervalEnd a 0)
    (hf₁ : ∀ a, (A₁.finish a).1 =
      (MarkedSurface.ofBordism W₁ P Q.reverse).intervalEnd a 1)
    (hs₂ : ∀ a, (A₂.start a).1 = (MarkedSurface.ofBordism W₂ Q R).intervalEnd a 0)
    (hf₂ : ∀ a, (A₂.finish a).1 = (MarkedSurface.ofBordism W₂ Q R).intervalEnd a 1) :
    (A₁.sum A₂).IsGlued (middleSwap αX αY αZ)
      (range (Sum.map Sum.inl Sum.inr : αX ⊕ αZ → _)) (gluedFree h P Q R) := by
  have flip0 : BordismB.intervalFlip 0 = 1 := Subtype.ext (by simp [BordismB.coe_intervalFlip])
  have flip1 : BordismB.intervalFlip 1 = 0 := Subtype.ext (by simp [BordismB.coe_intervalFlip])
  -- the four kinds of end points on the seam
  have s₁ : ∀ a, (A₁.start (Sum.inr a)).1 = W₁.outEnd (Q.interval a 1) := fun a =>
    ((hs₁ _).trans (MarkedSurface.intervalEnd_ofBordism_inr W₁ P Q.reverse a 0)).trans
      (congrArg (fun t => W₁.outEnd (Q.interval a t)) flip0)
  have f₁ : ∀ a, (A₁.finish (Sum.inr a)).1 = W₁.outEnd (Q.interval a 0) := fun a =>
    ((hf₁ _).trans (MarkedSurface.intervalEnd_ofBordism_inr W₁ P Q.reverse a 1)).trans
      (congrArg (fun t => W₁.outEnd (Q.interval a t)) flip1)
  have s₂ : ∀ a, (A₂.start (Sum.inl a)).1 = W₂.inEnd (Q.interval a 0) := fun a =>
    (hs₂ _).trans (MarkedSurface.intervalEnd_ofBordism_inl W₂ Q R a 0)
  have f₂ : ∀ a, (A₂.finish (Sum.inl a)).1 = W₂.inEnd (Q.interval a 1) := fun a =>
    (hf₂ _).trans (MarkedSurface.intervalEnd_ofBordism_inl W₂ Q R a 1)
  have hsplit : ∀ (a : (MarkedSurface.ofBordism W₁ P Q.reverse).free)
      (b : (MarkedSurface.ofBordism W₂ Q R).free), j₁ a.1 = j₂ b.1 →
      ∃ c, (Sum.inl a = (A₁.sum A₂).start (Sum.inl (Sum.inr c)) ∧
          Sum.inr b = (A₁.sum A₂).finish (Sum.inr (Sum.inl c))) ∨
        (Sum.inr b = (A₁.sum A₂).start (Sum.inr (Sum.inl c)) ∧
          Sum.inl a = (A₁.sum A₂).finish (Sum.inl (Sum.inr c))) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨y, rfl, rfl⟩ := (h.apply_eq_apply_iff _ _).1 hab
    have hy : y ∈ (𝓡∂ 1).boundary Y.carrier := (h.mem_freeBoundary_seam_iff y).1
      ((h.mem_freeBoundary_left_iff _).2 (MarkedSurface.free_ofBordism W₁ P Q.reverse ▸ ha))
    obtain ⟨c, s, hs, rfl⟩ := MarkedSurface.exists_interval_eq_of_mem_boundary Q hy
    rcases hs with hs | hs
    · obtain rfl : s = 0 := Subtype.ext hs
      exact ⟨c, Or.inr ⟨congrArg Sum.inr (Subtype.ext (s₂ c).symm),
        congrArg Sum.inl (Subtype.ext (f₁ c).symm)⟩⟩
    · obtain rfl : s = 1 := Subtype.ext hs
      exact ⟨c, Or.inl ⟨congrArg Sum.inl (Subtype.ext (s₁ c).symm),
        congrArg Sum.inr (Subtype.ext (f₂ c).symm)⟩⟩
  have hl : ∀ c : αY, Sum.inl (Sum.inr c) ∉ range (Sum.map Sum.inl Sum.inr : αX ⊕ αZ → _) :=
    fun c hc => absurd ((SurfaceDatum.middleSwap_eq_self_iff _).2 hc) Sum.inr_ne_inl
  have hr : ∀ c : αY, Sum.inr (Sum.inl c) ∉ range (Sum.map Sum.inl Sum.inr : αX ⊕ αZ → _) :=
    fun c hc => absurd ((SurfaceDatum.middleSwap_eq_self_iff _).2 hc) Sum.inl_ne_inr
  refine ⟨?_, fun ⟨v, hv⟩ => ?_, fun o ho => (SurfaceDatum.middleSwap_eq_self_iff o).2 ho,
    fun s hs => Subtype.ext ?_, fun u v huv => ?_⟩
  · exact ((h.continuous_pair.1.comp continuous_subtype_val).subtype_mk _).sumElim
      ((h.continuous_pair.2.comp continuous_subtype_val).subtype_mk _)
  · have hv' : v ∈ V.freeBoundary := MarkedSurface.free_ofBordism V P R ▸ hv
    rcases h.range_union.symm ▸ mem_univ v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨Sum.inl ⟨w, (MarkedSurface.free_ofBordism W₁ P Q.reverse).symm ▸
        (h.mem_freeBoundary_left_iff w).1 hv'⟩, rfl⟩
    · exact ⟨Sum.inr ⟨w, (MarkedSurface.free_ofBordism W₂ Q R).symm ▸
        (h.mem_freeBoundary_right_iff w).1 hv'⟩, rfl⟩
  · rw [coe_gluedFree, coe_gluedFree]
    rcases s with (a | c) | (c | a)
    · exact absurd ⟨Sum.inl a, rfl⟩ hs
    · show j₁ (A₁.start (Sum.inr c)).1 = j₂ (A₂.finish (Sum.inl c)).1
      rw [s₁, f₂, h.apply_outEnd]
    · show j₂ (A₂.start (Sum.inl c)).1 = j₁ (A₁.finish (Sum.inr c)).1
      rw [s₂, f₁, h.apply_outEnd]
    · exact absurd ⟨Sum.inr a, rfl⟩ hs
  · have huv' := congrArg Subtype.val huv
    rw [coe_gluedFree, coe_gluedFree] at huv'
    rcases u with a | b <;> rcases v with a' | b'
    · exact Or.inl (congrArg Sum.inl (Subtype.ext (h.injective_pair.1 huv')))
    · obtain ⟨c, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := hsplit a b' huv'
      · exact Or.inr ⟨_, hl c, Or.inl ⟨hu, hv⟩⟩
      · exact Or.inr ⟨_, hr c, Or.inr ⟨hu, hv⟩⟩
    · obtain ⟨c, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := hsplit a' b huv'.symm
      · exact Or.inr ⟨_, hl c, Or.inr ⟨hu, hv⟩⟩
      · exact Or.inr ⟨_, hr c, Or.inl ⟨hu, hv⟩⟩
    · exact Or.inl (congrArg Sum.inr (Subtype.ext (h.injective_pair.2 huv')))

end OpenClosedTFT
