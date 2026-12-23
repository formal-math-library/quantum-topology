import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.HandleRim
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Circles
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RimArcs

/-!
# The Euler characteristic of a cobordism below a time

Where the slices form a continuous family the Euler characteristic of the part of a cobordism
below a time does not change; a birth or a death adds one to it and a saddle takes one away.

## Main results

* `LinkCobordism.Sweep.hasEulerChar_below`.
* `LinkCobordism.IsHandlePiece.exists_foot`: the disc of a handle piece is attached along its foot.
* `LinkCobordism.IsHandlePiece.hasEulerChar_below_birth`, `…_death`, `…_saddle`.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

/-- The vertical cylinder over an open set is open. -/
theorem isOpen_cylinderOver {U : Set (ℝ × ℝ)} (hU : IsOpen U) : IsOpen (cylinderOver U) :=
  hU.preimage (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 0, x 1))

/-- The vertical cylinder over a closed set is closed. -/
theorem isClosed_cylinderOver {U : Set (ℝ × ℝ)} (hU : IsClosed U) : IsClosed (cylinderOver U) :=
  hU.preimage (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 0, x 1))

/-- A cylinder over an open disc lies in the one over the closed disc. -/
theorem cylinderOver_openRoundDisc_subset (c : ℝ × ℝ) (r : ℝ) :
    cylinderOver (openRoundDisc c r) ⊆ cylinderOver (roundDisc c r) :=
  fun _ hx ↦ le_of_lt (show _ < r ^ 2 from hx)

/-- A closed set to which a closed part slides, fixing what they share, has the same Euler
characteristic as their union. -/
theorem HasEulerChar.of_slide {X : Type} [TopologicalSpace X] {A P : Set X} (hA : IsClosed A)
    (hP : IsClosed P) (G : C(I × P, P)) (h0 : ∀ x, G (0, x) = x)
    (h1 : ∀ x, (G (1, x) : X) ∈ A) (hfix : ∀ s (x : P), (x : X) ∈ A → G (s, x) = x) {χ : ℤ}
    (ha : HasEulerChar A χ) : HasEulerChar ↥(A ∪ P) χ := by
  let e := subsetHomeomorph (subset_union_right (s := A) (t := P))
  obtain ⟨f⟩ := exists_homotopyEquiv_of_part (X := ↥(A ∪ P)) (A := Subtype.val ⁻¹' A)
    (P := Subtype.val ⁻¹' P) (hA.preimage continuous_subtype_val)
    (hP.preimage continuous_subtype_val)
    (by rw [← preimage_union]; exact Subtype.coe_preimage_self _)
    ⟨fun q ↦ e (G (q.1, e.symm q.2)), by fun_prop⟩
    (fun x ↦ by simp [h0]) (fun x ↦ h1 (e.symm x))
    (fun s x hx ↦ by
      show e (G (s, e.symm x)) = x
      rw [hfix s (e.symm x) hx, e.apply_symm_apply])
  exact (ha.of_homeomorph (subsetHomeomorph subset_union_left)).of_homotopyEquiv f

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The part of a cobordism up to a time. -/
def below (c : ℝ) : Set SpaceTime := {q ∈ T.carrier | q.2 ≤ c}

theorem isClosed_below (c : ℝ) : IsClosed (T.below c) :=
  T.isCompact.isClosed.inter (isClosed_le continuous_snd continuous_const)

/-- The part up to the first time is the first end. -/
theorem hasEulerChar_below_zero : HasEulerChar (T.below 0) 0 := by
  have hs : ∀ x, (x, (0 : ℝ)) ∈ T.carrier ↔ x ∈ L₀.image := fun x ↦ Set.ext_iff.1 T.slice_zero.1 x
  let e : L₀.image ≃ₜ T.below 0 :=
    { toFun := fun x ↦ ⟨(x.1, 0), (hs _).2 x.2, le_rfl⟩
      invFun := fun q ↦ ⟨q.1.1, (hs _).1 (by
        have : q.1.2 = 0 := le_antisymm q.2.2 (T.mem_slab _ q.2.1).1
        have h := q.2.1
        rwa [show q.1 = (q.1.1, (0 : ℝ)) from Prod.ext rfl this] at h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Subtype.ext
        (Prod.ext rfl (le_antisymm q.2.2 (T.mem_slab _ q.2.1).1).symm) }
  exact L₀.hasEulerChar_image.of_homeomorph e

variable {T}

/-- Across a continuous family of slices the Euler characteristic below does not change. -/
theorem Sweep.hasEulerChar_below {a b : ℝ} {L L' : Link} (γ : T.Sweep a b L L') {χ : ℤ}
    (h : HasEulerChar (T.below a) χ) : HasEulerChar (T.below b) χ := by
  let M : Icc a b × (Fin L.numComponents × AddCircle (1 : ℝ)) → SpaceTime := fun p ↦
    ((γ.link p.1).circleMap (γ.component p.1 p.2.1, p.2.2), p.1)
  have hM : Continuous M := by
    refine Continuous.prodMk ?_ (continuous_subtype_val.comp continuous_fst)
    suffices ∀ i, Continuous fun p : Icc a b × AddCircle (1 : ℝ) ↦
        (γ.link p.1).circleMap (γ.component p.1 i, p.2) from
      ((continuous_prod_of_discrete_left (f := fun q : Fin L.numComponents ×
        (Icc a b × AddCircle (1 : ℝ)) ↦ (γ.link q.2.1).circleMap (γ.component q.2.1 q.1, q.2.2))).2
          this).comp (f := fun p : Icc a b × (Fin L.numComponents × AddCircle (1 : ℝ)) ↦
            (p.2.1, p.1, p.2.2)) (by fun_prop)
    intro i
    refine ((IsOpenQuotientMap.id (X := Icc a b)).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))
      ).isQuotientMap.continuous_iff.2 ?_
    exact (γ.continuousOn i).comp_continuous (f := fun p : Icc a b × ℝ ↦ ((p.1 : ℝ), p.2))
      (by fun_prop) fun p ↦ ⟨p.1.2, mem_univ _⟩
  have hinj : Injective M := fun p q hpq ↦ by
    obtain ⟨τ, i, θ⟩ := p
    obtain ⟨τ', j, θ'⟩ := q
    obtain rfl : τ = τ' := Subtype.ext (congrArg Prod.snd hpq)
    have := (γ.link τ).injective_circleMap (congrArg Prod.fst hpq)
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  have hemb := hM.isClosedEmbedding hinj
  have hunion : T.below a ∪ range M = T.below b := by
    refine Set.ext fun q ↦ ⟨?_, fun hq ↦ ?_⟩
    · rintro (hq | ⟨⟨τ, i, θ⟩, rfl⟩)
      · exact ⟨hq.1, hq.2.trans γ.le⟩
      · refine ⟨?_, τ.2.2⟩
        have hx : (M (τ, i, θ)).1 ∈ (γ.link τ).image :=
          (γ.link τ).range_circleMap ▸ mem_range_self _
        exact (Set.ext_iff.1 (γ.isSliceAt τ τ.2).1 _).2 hx
    · rcases le_or_gt q.2 a with hle | hlt
      · exact Or.inl ⟨hq.1, hle⟩
      · have hτ : q.2 ∈ Icc a b := ⟨hlt.le, hq.2⟩
        have hx : q.1 ∈ range (γ.link q.2).circleMap :=
          (γ.link q.2).range_circleMap.symm ▸ (Set.ext_iff.1 (γ.isSliceAt _ hτ).1 q.1).1 hq.1
        obtain ⟨⟨i, θ⟩, hx⟩ := hx
        exact Or.inr ⟨(⟨q.2, hτ⟩, (γ.component q.2).symm i, θ), by simp [M, hx]⟩
  let e := hemb.isEmbedding.toHomeomorph
  let slide : C(I × (Icc a b × (Fin L.numComponents × AddCircle (1 : ℝ))),
      Icc a b × (Fin L.numComponents × AddCircle (1 : ℝ))) :=
    ⟨fun q ↦ (⟨(1 - (q.1 : ℝ)) * q.2.1 + q.1 * a, (convex_Icc a b) q.2.1.2 (left_mem_Icc.2 γ.le)
      (by linarith [q.1.2.2]) q.1.2.1 (by ring)⟩, q.2.2), by fun_prop⟩
  rw [← hunion]
  refine h.of_slide (T.isClosed_below a) hemb.isClosed_range
    ⟨fun q ↦ e (slide (q.1, e.symm q.2)), by fun_prop⟩ (fun x ↦ ?_) (fun x ↦ ?_) fun s x hx ↦ ?_
  · obtain ⟨y, rfl⟩ := e.surjective x
    show e (slide (0, e.symm (e y))) = e y
    rw [e.symm_apply_apply]
    exact congrArg e (Prod.ext (Subtype.ext (by simp [slide])) rfl)
  · obtain ⟨y, rfl⟩ := e.surjective x
    show M (slide (1, e.symm (e y))) ∈ T.below a
    rw [e.symm_apply_apply]
    exact ⟨(hunion.subset (Or.inr (mem_range_self _))).1, by simp [M, slide]⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    show e (slide (s, e.symm (e y))) = e y
    rw [e.symm_apply_apply]
    have hy : (y.1 : ℝ) = a := le_antisymm hx.2 y.1.2.1
    refine congrArg e (Prod.ext (Subtype.ext ?_) rfl)
    show (1 - (s : ℝ)) * y.1 + s * a = y.1
    rw [hy]
    ring

/-! ### Handle pieces -/

/-- The points in which the disc of a handle piece meets the surface before it and the sides
resting outside: over the closed disc those of the first slice and, at every time, the ends of
the arcs outside. -/
def handleFoot (a b : ℝ) (L La : Link) (centre : ℝ × ℝ) (radius : ℝ) : Set SpaceTime :=
  (La.image ∩ cylinderOver (roundDisc centre radius)) ×ˢ {a} ∪
    (closure (L.image \ cylinderOver (roundDisc centre radius)) ∩
      cylinderOver (roundDisc centre radius)) ×ˢ Icc a b

variable {a b : ℝ} {L La : Link} {centre : ℝ × ℝ} {radius : ℝ}

/-- The disc of a handle piece is attached to the part before it along its foot, which is on the
rim. -/
theorem IsHandlePiece.exists_foot (hh : T.IsHandlePiece a b L centre radius)
    (hslice : T.IsSliceAt a La) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {χ : ℤ}
    (hχ : HasEulerChar (T.below a) χ) :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → SpaceTime, IsClosedEmbedding f ∧
      handleFoot a b L La centre radius ⊆ range f ∧
      ∀ (N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (H : C(I × N, N)) (c : ℤ),
        IsOpen N → f ⁻¹' handleFoot a b L La centre radius ⊆ N → (∀ z, H (0, z) = z) →
        (∀ z, (H (1, z) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈
          f ⁻¹' handleFoot a b L La centre radius) →
        (∀ s (z : N), (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈
          f ⁻¹' handleFoot a b L La centre radius → H (s, z) = z) →
        HasEulerChar ↥(f ⁻¹' handleFoot a b L La centre radius) c →
        HasEulerChar (T.below b) (χ + 1 - c) := by
  obtain ⟨hr, hrest, -, ⟨e⟩, -⟩ := hh
  set cyl := cylinderOver (roundDisc centre radius) with hcyl
  set F := closure (L.image \ cyl) with hF
  set K : Set SpaceTime := {q ∈ T.carrier | q.1 ∈ cyl ∧ q.2 ∈ Icc a b} with hK
  have hKc : IsClosed cyl := isClosed_cylinderOver (isCompact_roundDisc _ _).isClosed
  have hFo : F ⊆ L.image \ cylinderOver (openRoundDisc centre radius) :=
    closure_minimal (sdiff_subset_sdiff_right (cylinderOver_openRoundDisc_subset _ _))
      (L.isCompact_image.isClosed.sdiff (isOpen_cylinderOver (isOpen_openRoundDisc _ _)))
  have hFT : ∀ x ∈ F, ∀ τ ∈ Icc a b, (x, τ) ∈ T.carrier := fun x hx τ hτ ↦
    ((hrest τ hτ).symm ▸ hFo hx : x ∈ T.slice τ \ _).1
  -- the sides slide down
  set A := T.below a ∪ F ×ˢ Icc a b with hA
  have hAχ : HasEulerChar A χ := by
    refine hχ.of_slide (T.isClosed_below a) (isClosed_closure.prod isClosed_Icc)
      ⟨fun q ↦ ⟨(q.2.1.1, (1 - (q.1 : ℝ)) * q.2.1.2 + q.1 * a), q.2.2.1,
        (convex_Icc a b) q.2.2.2 (left_mem_Icc.2 hab.le) (by linarith [q.1.2.2]) q.1.2.1
          (by ring)⟩, by fun_prop⟩ (fun x ↦ Subtype.ext (by simp))
      (fun x ↦ ⟨by simpa using hFT _ x.2.1 a (left_mem_Icc.2 hab.le), by simp⟩)
      fun s x hx ↦ Subtype.ext (Prod.ext rfl ?_)
    have hy : x.1.2 = a := le_antisymm hx.2 x.2.2.1
    show (1 - (s : ℝ)) * x.1.2 + s * a = x.1.2
    rw [hy]
    ring
  have hAsub : A ⊆ T.below b := fun q hq ↦ by
    rcases hq with hq | ⟨h1, h2⟩
    · exact ⟨hq.1, hq.2.trans hab.le⟩
    · exact ⟨hFT _ h1 _ h2, h2.2⟩
  have hKsub : K ⊆ T.below b := fun q hq ↦ ⟨hq.1, hq.2.2.2⟩
  have hcover : T.below b ⊆ A ∪ K := fun q hq ↦ by
    rcases le_or_gt q.2 a with hle | hlt
    · exact Or.inl (Or.inl ⟨hq.1, hle⟩)
    have hτ : q.2 ∈ Icc a b := ⟨hlt.le, hq.2⟩
    by_cases hc : q.1 ∈ cyl
    · exact Or.inr ⟨hq.1, hc, hτ⟩
    · have : q.1 ∈ T.slice q.2 \ cylinderOver (openRoundDisc centre radius) :=
        ⟨hq.1, fun h ↦ hc (cylinderOver_openRoundDisc_subset _ _ h)⟩
      rw [hrest _ hτ] at this
      exact Or.inl (Or.inr ⟨subset_closure ⟨this.1, hc⟩, hτ⟩)
  -- the disc
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → SpaceTime := fun y ↦ (e.symm y).1
  have hgemb : IsClosedEmbedding g :=
    (continuous_subtype_val.comp e.symm.continuous).isClosedEmbedding
      (Subtype.val_injective.comp e.symm.injective)
  have hgr : range g = K := Set.ext fun q ↦
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e.symm y).2, fun hq ↦ ⟨e ⟨q, hq⟩, by simp [g]⟩⟩
  have hAK : ∀ q, q ∈ A ∧ q ∈ K ↔ q ∈ handleFoot a b L La centre radius := fun q ↦ by
    have hsl : ∀ x, (x, a) ∈ T.carrier ↔ x ∈ La.image := fun x ↦ Set.ext_iff.1 hslice.1 x
    constructor
    · rintro ⟨hq | ⟨h1, h2⟩, hqT, hqc, hqt⟩
      · have : q.2 = a := le_antisymm hq.2 hqt.1
        exact Or.inl ⟨⟨(hsl _).1 (this ▸ hqT), hqc⟩, this⟩
      · exact Or.inr ⟨⟨h1, hqc⟩, h2⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · have hq : q ∈ T.carrier := by
          have := (hsl q.1).2 h1
          rwa [← (h3 : q.2 = a)] at this
        exact ⟨Or.inl ⟨hq, h3.le⟩, hq, h2, h3.ge, h3.trans_le hab.le⟩
      · exact ⟨Or.inr ⟨h1, h3⟩, hFT _ h1 _ h3, h2, h3⟩
  have hrim : ∀ y, g y ∈ A → ‖(y : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun y hy ↦ by
    refine T.norm_eq_one_of_mem_closure hgemb.continuous hgemb.injective
      (fun y ↦ (hgr.subset (mem_range_self y)).1) ?_
    rw [hgr]
    have hyK : g y ∈ K := hgr.subset (mem_range_self y)
    rcases hy with hy | ⟨h1, h2⟩
    · have hya : (g y).2 = a := le_antisymm hy.2 hyK.2.2.1
      rcases ha.eq_or_lt with ha0 | ha0
      · exact Or.inl (hya.trans ha0.symm)
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((Set.ext_iff.1 hslice.1 (g y).1).1
        (show ((g y).1, a) ∈ T.carrier from hya ▸ hyK.1))
      obtain ⟨w, hw, hpos⟩ := hslice.2 i s
      have hp : (La.curve i s, a) = g y := Prod.ext hs hya.symm
      rw [hp] at hpos
      refine Or.inr (closure_mono ?_ (T.mem_closure_earlier hyK.1
        (by rw [hya]; exact ⟨ha0, hab.trans_le hb⟩)
        (T.mem_tangentSpan_of_isPositiveFrame hpos).1 hw.ne'))
      exact fun q hq ↦ ⟨hq.1, fun hqK ↦ absurd hqK.2.2.1 (not_le.2 (hya ▸ hq.2))⟩
    · refine Or.inr ?_
      have : g y ∈ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x, (g y).2)) '' F := ⟨_, h1, rfl⟩
      refine closure_mono ?_ (image_closure_subset_closure_image (by fun_prop) this)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hFT x (subset_closure hx) _ h2, fun hxK ↦ hx.2 hxK.2.1⟩
  let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    inclusion Metric.sphere_subset_closedBall
  refine ⟨g ∘ ι, (hgemb.continuous.comp (continuous_inclusion _)).isClosedEmbedding
      (hgemb.injective.comp (inclusion_injective _)), fun q hq ↦ ?_, ?_⟩
  · obtain ⟨hqA, hqK⟩ := (hAK q).2 hq
    obtain ⟨y, rfl⟩ := hgr.symm.subset hqK
    exact ⟨⟨y, mem_sphere_zero_iff_norm.2 (hrim y hqA)⟩, rfl⟩
  intro N H c hN hJN h0 h1 hfix hc
  let g' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → T.below b := fun y ↦
    ⟨g y, hKsub (hgr.subset (mem_range_self y))⟩
  refine HasEulerChar.of_disc (A := Subtype.val ⁻¹' A) (f := g')
    (((T.isClosed_below a).union (isClosed_closure.prod isClosed_Icc)).preimage
      continuous_subtype_val)
    ((hgemb.continuous.subtype_mk _).isClosedEmbedding fun y z h ↦
      hgemb.injective (congrArg Subtype.val h :)) ?_ hN (fun y ↦ ⟨fun hy ↦ ?_, ?_⟩) hJN H h0 h1 hfix
    (hAχ.of_homeomorph (subsetHomeomorph hAsub)) hc
  · refine eq_univ_of_forall fun q ↦ ?_
    rcases hcover q.2 with h | h
    · exact Or.inl h
    · obtain ⟨y, hy⟩ := hgr.symm.subset h
      exact Or.inr ⟨y, Subtype.ext hy⟩
  · exact ⟨⟨y, mem_sphere_zero_iff_norm.2 (hrim y hy)⟩,
      (hAK _).1 ⟨hy, hgr.subset (mem_range_self y)⟩, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    obtain rfl : ι z = y := Subtype.ext hzy
    exact ((hAK _).2 hz).1

/-- A piece whose link misses the closed disc and whose first slice is that link, as in a birth,
adds one. -/
theorem IsHandlePiece.hasEulerChar_below_birth (hh : T.IsHandlePiece a b L centre radius)
    (hslice : T.IsSliceAt a L) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hmiss : ∀ i s, L.shadow i s ∉ roundDisc centre radius) {χ : ℤ}
    (hχ : HasEulerChar (T.below a) χ) : HasEulerChar (T.below b) (χ + 1) := by
  obtain ⟨f, -, -, h⟩ := hh.exists_foot hslice ha hab hb hχ
  have hout : ∀ x ∈ L.image, x ∉ cylinderOver (roundDisc centre radius) := fun x hx ↦ by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    exact hmiss i s
  have hfoot : f ⁻¹' handleFoot a b L L centre radius = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    rcases hz with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩
    · exact hout _ h1 h2
    · exact hout _ (closure_minimal sdiff_subset L.isCompact_image.isClosed h1) h2
  have : IsEmpty ↥(f ⁻¹' handleFoot a b L L centre radius) := isEmpty_coe_sort.2 hfoot
  simpa using h ∅ ⟨fun q ↦ isEmptyElim q.2, continuous_of_const fun q ↦ isEmptyElim q.2⟩ 0 isOpen_empty
    hfoot.subset (fun z ↦ isEmptyElim z) (fun z ↦ isEmptyElim z) (fun _ z ↦ isEmptyElim z)
    hasEulerChar_of_isEmpty

/-- A piece whose first slice has a whole circle over the closed disc, as in a death, adds one. -/
theorem IsHandlePiece.hasEulerChar_below_death (hh : T.IsHandlePiece a b L centre radius)
    (hslice : T.IsSliceAt a La) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (i₀ : Fin La.numComponents)
    (hin : ∀ s, La.shadow i₀ s ∈ roundDisc centre radius) {χ : ℤ}
    (hχ : HasEulerChar (T.below a) χ) : HasEulerChar (T.below b) (χ + 1) := by
  obtain ⟨f, hf, hfoot, h⟩ := hh.exists_foot hslice ha hab hb hχ
  have hJ : f ⁻¹' handleFoot a b L La centre radius = univ := by
    let g : AddCircle (1 : ℝ) → SpaceTime := fun θ ↦ (La.circleMap (i₀, θ), a)
    have hg : ∀ θ, g θ ∈ handleFoot a b L La centre radius := fun θ ↦ by
      refine Or.inl ⟨⟨La.range_circleMap ▸ mem_range_self _, ?_⟩, rfl⟩
      induction θ using QuotientAddGroup.induction_on with | H s => ?_
      exact hin s
    let e := hf.isEmbedding.toHomeomorph
    let k : C(AddCircle (1 : ℝ), Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun θ ↦ e.symm ⟨g θ, hfoot (hg θ)⟩, e.symm.continuous.comp
        (((La.continuous_circleMap.comp (by fun_prop)).prodMk continuous_const).subtype_mk _)⟩
    have hk : ∀ θ, f (k θ) = g θ := fun θ ↦
      congrArg Subtype.val (e.apply_symm_apply ⟨g θ, hfoot (hg θ)⟩)
    have hinj : Injective k := fun θ θ' hθ ↦ by
      have := (congrArg f hθ)
      rw [hk, hk] at this
      exact (Prod.ext_iff.1 (La.injective_circleMap (congrArg Prod.fst this))).2
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨θ, rfl⟩ := surjective_of_injective_circle_to_sphere hinj z
    show f (k θ) ∈ handleFoot a b L La centre radius
    rw [hk]
    exact hg θ
  simpa using h univ ⟨fun q ↦ q.2, continuous_snd⟩ 0 isOpen_univ (subset_univ _) (fun z ↦ rfl)
    (fun z ↦ hJ.symm.subset (mem_univ _)) (fun _ _ _ ↦ rfl)
    ((hasEulerChar_circle.of_homeomorph ((AddCircle.homeomorphCircle one_ne_zero).symm.trans
      rimHomeomorph)).of_homeomorph ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hJ.symm)))

/-- A piece over whose disc the first slice, its link, has two arcs, as in a saddle, takes one
away. -/
theorem IsHandlePiece.hasEulerChar_below_saddle (hh : T.IsHandlePiece a b L centre radius)
    (hslice : T.IsSliceAt a L) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L.image ∩ cylinderOver (roundDisc centre radius))
    (hy : y ∈ L.image ∩ cylinderOver (roundDisc centre radius))
    (hne : connectedComponentIn (L.image ∩ cylinderOver (roundDisc centre radius)) x ≠
      connectedComponentIn (L.image ∩ cylinderOver (roundDisc centre radius)) y)
    (hall : L.image ∩ cylinderOver (roundDisc centre radius) ⊆
      connectedComponentIn (L.image ∩ cylinderOver (roundDisc centre radius)) x ∪
        connectedComponentIn (L.image ∩ cylinderOver (roundDisc centre radius)) y) {χ : ℤ}
    (hχ : HasEulerChar (T.below a) χ) : HasEulerChar (T.below b) (χ - 1) := by
  obtain ⟨f, hf, hfoot, h⟩ := hh.exists_foot hslice ha hab hb hχ
  set X := L.image ∩ cylinderOver (roundDisc centre radius) with hX
  have hXc : IsClosed X :=
    L.isCompact_image.isClosed.inter (isClosed_cylinderOver (isCompact_roundDisc _ _).isClosed)
  set Φ := handleFoot a b L L centre radius with hΦ
  have hfst : ∀ q ∈ Φ, q.1 ∈ X := fun q hq ↦ by
    rcases hq with ⟨h1, -⟩ | ⟨⟨h1, h2⟩, -⟩
    · exact h1
    · exact ⟨closure_minimal sdiff_subset L.isCompact_image.isClosed h1, h2⟩
  have hlow : ∀ z ∈ X, (z, a) ∈ Φ := fun z hz ↦ Or.inl ⟨hz, rfl⟩
  -- the part of the foot over one of the two arcs
  have hpart : ∀ z ∈ X, IsCompact (f ⁻¹' {q ∈ Φ | q.1 ∈ connectedComponentIn X z}) ∧
      IsConnected (f ⁻¹' {q ∈ Φ | q.1 ∈ connectedComponentIn X z}) := fun z hz ↦ by
    set C := connectedComponentIn X z
    have hCX : C ⊆ X := connectedComponentIn_subset _ _
    have hCc : IsClosed C := closure_subset_iff_isClosed.1 <|
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hz)) (closure_minimal hCX hXc)
    have hQ : {q ∈ Φ | q.1 ∈ C} = C ×ˢ {a} ∪
        ((closure (L.image \ cylinderOver (roundDisc centre radius)) ∩ C) ×ˢ Icc a b) := by
      refine Set.ext fun q ↦ ⟨?_, ?_⟩
      · rintro ⟨(⟨-, h2⟩ | ⟨⟨h1, -⟩, h2⟩), hqC⟩
        exacts [Or.inl ⟨hqC, h2⟩, Or.inr ⟨⟨h1, hqC⟩, h2⟩]
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, hqC⟩, h2⟩)
        exacts [⟨Or.inl ⟨hCX h1, h2⟩, h1⟩, ⟨Or.inr ⟨⟨h1, (hCX hqC).2⟩, h2⟩, hqC⟩]
    refine ⟨?_, ?_, ?_⟩
    · refine IsClosed.isCompact (IsClosed.preimage hf.continuous ?_)
      rw [hQ]
      exact (hCc.prod isClosed_singleton).union
        ((isClosed_closure.inter hCc).prod isClosed_Icc)
    · obtain ⟨w, hw⟩ := hfoot (hlow z hz)
      refine ⟨w, ?_⟩
      show f w ∈ {q ∈ Φ | q.1 ∈ C}
      rw [hw]
      exact ⟨hlow z hz, mem_connectedComponentIn hz⟩
    rw [← hf.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (fun q hq ↦ hfoot hq.1), hQ]
    have hbase : IsPreconnected (C ×ˢ ({a} : Set ℝ)) :=
      isPreconnected_connectedComponentIn.prod isPreconnected_singleton
    refine isPreconnected_of_forall (z, a) fun q hq ↦ ?_
    rcases hq with hq | ⟨hqF, hqt⟩
    · exact ⟨_, subset_union_left, ⟨mem_connectedComponentIn hz, rfl⟩, hq, hbase⟩
    · refine ⟨C ×ˢ {a} ∪ ({q.1} : Set _) ×ˢ Icc a b, union_subset_union_right _
        (prod_mono (singleton_subset_iff.2 hqF) subset_rfl),
        Or.inl ⟨mem_connectedComponentIn hz, rfl⟩, Or.inr ⟨rfl, hqt⟩, ?_⟩
      exact hbase.union (q.1, a) ⟨hqF.2, rfl⟩ ⟨rfl, left_mem_Icc.2 hab.le⟩
        (isPreconnected_singleton.prod isPreconnected_Icc)
  obtain ⟨hJx, hJx'⟩ := hpart x hx
  obtain ⟨hJy, hJy'⟩ := hpart y hy
  have hd : Disjoint (f ⁻¹' {q ∈ Φ | q.1 ∈ connectedComponentIn X x})
      (f ⁻¹' {q ∈ Φ | q.1 ∈ connectedComponentIn X y}) := Set.disjoint_left.2 fun z hzx hzy ↦
    hne ((connectedComponentIn_eq hzx.2).trans (connectedComponentIn_eq hzy.2).symm)
  have hJ : f ⁻¹' {q ∈ Φ | q.1 ∈ connectedComponentIn X x} ∪
      f ⁻¹' {q ∈ Φ | q.1 ∈ connectedComponentIn X y} = f ⁻¹' Φ := by
    refine Set.ext fun z ↦ ⟨fun hz ↦ hz.elim And.left And.left, fun hz ↦ ?_⟩
    exact (hall (hfst _ hz)).imp (fun h ↦ ⟨hz, h⟩) fun h ↦ ⟨hz, h⟩
  obtain ⟨N, H, hN, hJN, h0, h1, hfix, hc⟩ := exists_rim_retract_two hJx hJy hJx' hJy' hd
  rw [hJ] at hJN hc
  simp only [hJ] at h1 hfix
  convert h N H 2 hN hJN h0 h1 hfix hc using 1
  ring

end LinkCobordism

end Canon

end
