/-
Curves cobounding an annulus and primitive diagrams: general facts and first examples.
-/
import Canon.Surface.Primitive
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Surface.PuncturedPlane

/-!
# Annuli between curves and primitive diagrams

General facts about `Surface.CoboundAnnulus` and `Surface.IsPrimitiveDiagram`, with examples in
the open annulus `Circle × ℝ`, whose level circles `Circle × {a}` are essential and pairwise
parallel, and in the disjoint union `Circle × Bool` of two circles.

* `Surface.CoboundAnnulus.symm`, `Surface.CoboundAnnulus.disjoint`,
  `Surface.not_coboundAnnulus_self`: cobounding an annulus is symmetric and irreflexive, and the
  two curves are disjoint simple closed curves.
* `Surface.IsSimpleClosedCurve.isPrimitiveDiagram`: a single curve bounding no disc is a
  primitive diagram.
* `Surface.isPrimitiveDiagram_iff_exists_family`: in a Hausdorff space a primitive diagram is a
  finite family of disjoint simple closed curves, none bounding a disc, no two cobounding an
  annulus.
* `Surface.coboundAnnulus_concentric_iff`, `Surface.isPrimitiveDiagram_iUnion_sphere`: round
  circles in a region `U` of the plane; two concentric circles cobound an annulus in `U` exactly
  when the closed region between them lies in `U`, and disjoint round circles form a primitive
  diagram when every round disc and every region between nested circles leaves `U`.
* `Surface.isPrimitiveDiagram_pants`: the three peripheral curves of the pair of pants
  `ℂ ∖ {0, 5}` form a primitive diagram.
-/

namespace Surface


open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Curves cobounding an annulus -/

/-- Cobounding an annulus is a symmetric relation: turn the annulus upside down. -/
theorem CoboundAnnulus.symm {S S' : Set X} (h : CoboundAnnulus S S') : CoboundAnnulus S' S := by
  obtain ⟨f, hf, h0, h1⟩ := h
  let flip : Circle × unitInterval ≃ₜ Circle × unitInterval :=
    (Homeomorph.refl Circle).prodCongr
      ⟨⟨unitInterval.symm, unitInterval.symm, unitInterval.symm_symm, unitInterval.symm_symm⟩,
        unitInterval.continuous_symm, unitInterval.continuous_symm⟩
  have hflip : ∀ p, flip p = (p.1, unitInterval.symm p.2) := fun p => rfl
  refine ⟨f ∘ flip, hf.comp flip.isEmbedding, ?_, ?_⟩
  · rw [image_comp, ← h1]
    congr 1
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨w, s⟩, hs, hp⟩
      rw [hflip] at hp
      simp only [mem_ofPred_eq] at hs
      simp only [Prod.mk.injEq] at hp
      subst hs
      simpa using hp.2.symm
    · intro ht
      simp only [mem_ofPred_eq] at ht
      subst ht
      exact ⟨(z, 0), rfl, by rw [hflip]; simp⟩
  · rw [image_comp, ← h0]
    congr 1
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨w, s⟩, hs, hp⟩
      rw [hflip] at hp
      simp only [mem_ofPred_eq] at hs
      simp only [Prod.mk.injEq] at hp
      subst hs
      simpa using hp.2.symm
    · intro ht
      simp only [mem_ofPred_eq] at ht
      subst ht
      exact ⟨(z, 1), rfl, by rw [hflip]; simp⟩

/-- Cobounding an annulus does not depend on the order of the two curves. -/
theorem coboundAnnulus_comm {S S' : Set X} : CoboundAnnulus S S' ↔ CoboundAnnulus S' S :=
  ⟨CoboundAnnulus.symm, CoboundAnnulus.symm⟩

/-- The first of two curves that cobound an annulus is a simple closed curve. -/
theorem CoboundAnnulus.isSimpleClosedCurve_left {S S' : Set X} (h : CoboundAnnulus S S') :
    IsSimpleClosedCurve S := by
  obtain ⟨f, hf, rfl, -⟩ := h
  exact Annulus.isSimpleClosedCurve_image_level hf 0

/-- The second of two curves that cobound an annulus is a simple closed curve. -/
theorem CoboundAnnulus.isSimpleClosedCurve_right {S S' : Set X} (h : CoboundAnnulus S S') :
    IsSimpleClosedCurve S' :=
  CoboundAnnulus.isSimpleClosedCurve_left (CoboundAnnulus.symm h)

/-- Two curves that cobound an annulus are disjoint. -/
theorem CoboundAnnulus.disjoint {S S' : Set X} (h : CoboundAnnulus S S') : Disjoint S S' := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  exact Annulus.disjoint_image_levels hf.injective zero_ne_one

/-- No curve cobounds an annulus with itself. -/
theorem not_coboundAnnulus_self (S : Set X) : ¬ CoboundAnnulus S S := by
  intro h
  have hd := CoboundAnnulus.disjoint h
  obtain ⟨x, hx, -⟩ :=
    Annulus.exists_ne_of_isSimpleClosedCurve (CoboundAnnulus.isSimpleClosedCurve_left h)
  exact Set.disjoint_left.mp hd hx hx

/-- Two curves that cobound an annulus are freely homotopic; in particular one is contractible
exactly when the other is. -/
theorem CoboundAnnulus.isContractibleCurve_iff {S S' : Set X} (h : CoboundAnnulus S S') :
    IsContractibleCurve S ↔ IsContractibleCurve S' := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  exact Annulus.isContractibleCurve_ends_iff hf

/-- The image under an embedding of two curves cobounding an annulus cobounds an annulus. -/
theorem CoboundAnnulus.image {S S' : Set X} (h : CoboundAnnulus S S') {e : X → Y}
    (he : IsEmbedding e) : CoboundAnnulus (e '' S) (e '' S') := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  exact ⟨e ∘ f, he.comp hf, by rw [image_comp], by rw [image_comp]⟩

/-- A homeomorphism preserves and reflects the relation of cobounding an annulus. -/
theorem coboundAnnulus_image_homeomorph (e : X ≃ₜ Y) (S S' : Set X) :
    CoboundAnnulus (e '' S) (e '' S') ↔ CoboundAnnulus S S' := by
  constructor
  · intro h
    have := CoboundAnnulus.image h e.symm.isEmbedding
    rwa [← image_comp, ← image_comp, e.symm_comp_self, image_id, image_id] at this
  · intro h
    exact CoboundAnnulus.image h e.isEmbedding

/-- Any two distinct level circles of the open annulus `Circle × ℝ` cobound an annulus. -/
theorem coboundAnnulus_annulus_levels {a b : ℝ} (hab : a ≠ b) :
    CoboundAnnulus {q : Circle × ℝ | q.2 = a} {q : Circle × ℝ | q.2 = b} :=
  ⟨_, Annulus.isEmbedding_straight hab, Annulus.image_straight_zero a b,
    Annulus.image_straight_one a b⟩

/-- In the disjoint union `Circle × Bool` of two circles, the two circles do not cobound an
annulus: an annulus is connected. -/
theorem not_coboundAnnulus_two_circles :
    ¬ CoboundAnnulus {q : Circle × Bool | q.2 = false} {q : Circle × Bool | q.2 = true} := by
  rintro ⟨f, hf, h0, h1⟩
  have hconst : ∀ p q : Circle × unitInterval, (f p).2 = (f q).2 := by
    intro p q
    have hc : Continuous fun p => (f p).2 := continuous_snd.comp hf.continuous
    exact (isPreconnected_univ (α := Circle × unitInterval)).constant hc.continuousOn
      (mem_univ p) (mem_univ q)
  have hp : f ((1 : Circle), (0 : unitInterval)) ∈ {q : Circle × Bool | q.2 = false} :=
    h0 ▸ mem_image_of_mem f rfl
  have hq : f ((1 : Circle), (1 : unitInterval)) ∈ {q : Circle × Bool | q.2 = true} :=
    h1 ▸ mem_image_of_mem f rfl
  have := hconst ((1 : Circle), (0 : unitInterval)) ((1 : Circle), (1 : unitInterval))
  simp only [mem_ofPred_eq] at hp hq
  rw [hp, hq] at this
  exact Bool.false_ne_true this

/-- A contractible curve and an essential curve never cobound an annulus. -/
theorem IsContractibleCurve.not_coboundAnnulus {S S' : Set X}
    (hS : IsContractibleCurve S) (hS' : ¬ IsContractibleCurve S') : ¬ CoboundAnnulus S S' :=
  fun h => hS' ((CoboundAnnulus.isContractibleCurve_iff h).mp hS)

/-! ### Primitive diagrams -/

/-- The empty diagram is primitive. -/
theorem isPrimitiveDiagram_empty : IsPrimitiveDiagram (∅ : Set X) := by
  refine ⟨⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩, ?_⟩
  intro S S' hS _ hS1 _ _
  obtain ⟨x, hx, -⟩ := Annulus.exists_ne_of_isSimpleClosedCurve hS1
  exact hS hx

/-- A primitive diagram is a multicurve. -/
theorem IsPrimitiveDiagram.isMulticurve {C : Set X} (h : IsPrimitiveDiagram C) :
    IsMulticurve C :=
  h.1

/-- A single simple closed curve that does not bound a disc is a primitive diagram. -/
theorem IsSimpleClosedCurve.isPrimitiveDiagram {S : Set X} (hS : IsSimpleClosedCurve S)
    (hn : ¬ BoundsDisk S) : IsPrimitiveDiagram S := by
  refine ⟨IsSimpleClosedCurve.isMulticurve hS hn, ?_⟩
  intro T T' hT hT' hT1 hT1' h
  rw [Annulus.eq_of_subset hS hT1 hT, Annulus.eq_of_subset hS hT1' hT'] at h
  exact not_coboundAnnulus_self S h

/-- No level circle of the open annulus `Circle × ℝ` bounds a disc. -/
theorem not_boundsDisk_annulus_level (a : ℝ) : ¬ BoundsDisk {q : Circle × ℝ | q.2 = a} := fun h =>
  Annulus.not_isContractibleCurve_level a (BoundsDisk.isContractibleCurve h)

/-- Every level circle of the open annulus `Circle × ℝ` is a primitive diagram. -/
theorem isPrimitiveDiagram_annulus_level (a : ℝ) : IsPrimitiveDiagram {q : Circle × ℝ | q.2 = a} :=
  IsSimpleClosedCurve.isPrimitiveDiagram (Annulus.isSimpleClosedCurve_level a) (not_boundsDisk_annulus_level a)

/-- Two distinct level circles of the open annulus form a multicurve. -/
theorem isMulticurve_annulus_two_levels {a b : ℝ} (hab : a ≠ b) :
    IsMulticurve ({q : Circle × ℝ | q.2 = a} ∪ {q : Circle × ℝ | q.2 = b}) :=
  IsMulticurve.union
    (IsSimpleClosedCurve.isMulticurve (Annulus.isSimpleClosedCurve_level a)
      (not_boundsDisk_annulus_level a))
    (IsSimpleClosedCurve.isMulticurve (Annulus.isSimpleClosedCurve_level b)
      (not_boundsDisk_annulus_level b))
    (Annulus.disjoint_levels hab)

/-- Two distinct level circles of the open annulus are parallel, so the multicurve that they form
is not a primitive diagram. -/
theorem not_isPrimitiveDiagram_annulus_two_levels {a b : ℝ} (hab : a ≠ b) :
    ¬ IsPrimitiveDiagram ({q : Circle × ℝ | q.2 = a} ∪ {q : Circle × ℝ | q.2 = b}) := by
  intro h
  exact h.2 _ _ subset_union_left subset_union_right (Annulus.isSimpleClosedCurve_level a)
    (Annulus.isSimpleClosedCurve_level b) (coboundAnnulus_annulus_levels hab)

/-- A single point is not a primitive diagram. -/
theorem not_isPrimitiveDiagram_singleton (x : X) : ¬ IsPrimitiveDiagram ({x} : Set X) := by
  rintro ⟨⟨n, c, hc, -, hx⟩, -⟩
  have hmem : x ∈ ⋃ i, c i := hx ▸ mem_singleton x
  obtain ⟨i, -⟩ := mem_iUnion.mp hmem
  obtain ⟨y, hy, z, hz, hyz⟩ := Annulus.exists_ne_of_isSimpleClosedCurve (hc i).1
  have hy' : y ∈ ({x} : Set X) := hx ▸ mem_iUnion.mpr ⟨i, hy⟩
  have hz' : z ∈ ({x} : Set X) := hx ▸ mem_iUnion.mpr ⟨i, hz⟩
  exact hyz ((mem_singleton_iff.mp hy').trans (mem_singleton_iff.mp hz').symm)

/-- A simple closed curve that bounds a disc is not a primitive diagram. -/
theorem BoundsDisk.not_isPrimitiveDiagram {S : Set X} (hS : BoundsDisk S) :
    ¬ IsPrimitiveDiagram S := by
  rintro ⟨⟨n, c, hc, hd, hx⟩, -⟩
  have hS1 : IsSimpleClosedCurve S := BoundsDisk.isSimpleClosedCurve hS
  obtain ⟨x, hxS, -⟩ := Annulus.exists_ne_of_isSimpleClosedCurve hS1
  have hmem : x ∈ ⋃ i, c i := hx ▸ hxS
  obtain ⟨i, -⟩ := mem_iUnion.mp hmem
  have hci : c i ⊆ S := hx ▸ subset_iUnion c i
  have := Annulus.eq_of_subset hS1 (hc i).1 hci
  exact (hc i).2 (this ▸ hS)

/-- The source's wording: in a Hausdorff space, a primitive diagram is a finite system of pairwise
disjoint simple closed curves, none of them bounding a disc and no two of them cobounding an
annulus. -/
theorem isPrimitiveDiagram_iff_exists_family [T2Space X] (C : Set X) :
    IsPrimitiveDiagram C ↔ ∃ (n : ℕ) (c : Fin n → Set X),
      (∀ i, IsSimpleClosedCurve (c i) ∧ ¬ BoundsDisk (c i)) ∧
      Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i ∧
      ∀ i j, ¬ CoboundAnnulus (c i) (c j) := by
  constructor
  · rintro ⟨⟨n, c, hc, hd, hC⟩, h⟩
    refine ⟨n, c, hc, hd, hC, fun i j => ?_⟩
    exact h _ _ (hC ▸ subset_iUnion c i) (hC ▸ subset_iUnion c j) (hc i).1 (hc j).1
  · rintro ⟨n, c, hc, hd, hC, h⟩
    refine ⟨⟨n, c, hc, hd, hC⟩, ?_⟩
    intro S S' hS hS' hS1 hS1' hcob
    have hclosed : ∀ i, IsClosed (c i) := by
      intro i
      obtain ⟨γ, hγ, hr⟩ := (hc i).1
      rw [← hr]
      exact (isCompact_range hγ.continuous).isClosed
    obtain ⟨i, hi⟩ := Annulus.subset_of_subset_iUnion hclosed hd hS1 (hC ▸ hS)
    obtain ⟨j, hj⟩ := Annulus.subset_of_subset_iUnion hclosed hd hS1' (hC ▸ hS')
    rw [Annulus.eq_of_subset (hc i).1 hS1 hi, Annulus.eq_of_subset (hc j).1 hS1' hj] at hcob
    exact h i j hcob

/-- In the disjoint union `Circle × Bool` of two circles, the two circles together form a
primitive diagram with two curves. -/
theorem isPrimitiveDiagram_two_circles :
    IsPrimitiveDiagram (univ : Set (Circle × Bool)) := by
  have hsc : ∀ b : Bool, IsSimpleClosedCurve {q : Circle × Bool | q.2 = b} := by
    intro b
    refine ⟨fun z => (z, b), isEmbedding_prodMkLeft b, ?_⟩
    ext ⟨z, x⟩
    simp [eq_comm]
  have hne : ∀ b : Bool, ¬ BoundsDisk {q : Circle × Bool | q.2 = b} := by
    intro b hb
    obtain ⟨γ, hγ, hr, hn⟩ := BoundsDisk.isContractibleCurve hb
    let γ₀ : C(Circle, Circle × Bool) := ⟨fun z => (z, b), by fun_prop⟩
    have h0 : IsEmbedding γ₀ := isEmbedding_prodMkLeft b
    have r0 : range γ₀ = {q : Circle × Bool | q.2 = b} := by
      ext ⟨z, x⟩
      simp [γ₀, eq_comm]
    have hn0 : γ₀.Nullhomotopic := Circle.nullhomotopic_of_range_eq hγ h0 (hr.trans r0.symm) hn
    exact Circle.not_nullhomotopic_of_comp_eq_id γ₀ ⟨Prod.fst, continuous_fst⟩ (fun z => rfl) hn0
  rw [isPrimitiveDiagram_iff_exists_family]
  refine ⟨2, ![{q : Circle × Bool | q.2 = false}, {q : Circle × Bool | q.2 = true}], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hsc false, hne false⟩
    · exact ⟨hsc true, hne true⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun q h1 h2 => Bool.false_ne_true (h1.symm.trans h2)
    · exact Set.disjoint_left.mpr fun q h1 h2 => Bool.false_ne_true (h2.symm.trans h1)
    · exact (hij rfl).elim
  · ext ⟨z, b⟩
    cases b <;> simp [Fin.exists_fin_two]
  · intro i j
    fin_cases i <;> fin_cases j
    · exact not_coboundAnnulus_self _
    · exact not_coboundAnnulus_two_circles
    · exact fun h => not_coboundAnnulus_two_circles (CoboundAnnulus.symm h)
    · exact not_coboundAnnulus_self _

/-! ### Round circles in a region of the plane -/

/-- Two round circles of a subset `U` of the plane that cobound an annulus in `U` are nested,
and the closed region between them lies in `U`. -/
theorem nested_of_coboundAnnulus_sphere {U : Set ℂ} {c c' : ℂ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hS : Metric.sphere c r ⊆ U) (hS' : Metric.sphere c' r' ⊆ U)
    (h : CoboundAnnulus {x : ↥U | (x : ℂ) ∈ Metric.sphere c r}
      {x : ↥U | (x : ℂ) ∈ Metric.sphere c' r'}) :
    (Metric.closedBall c r ⊆ Metric.ball c' r' ∧
        Metric.closedBall c' r' \ Metric.ball c r ⊆ U) ∨
      (Metric.closedBall c' r' ⊆ Metric.ball c r ∧
        Metric.closedBall c r \ Metric.ball c' r' ⊆ U) := by
  obtain ⟨f, hf, h0, h1⟩ := h
  exact PuncturedPlane.nested_of_annulus hr hr' hS hS' hf.continuous hf.injective h0 h1

/-- Two concentric round circles of a subset `U` of the plane cobound an annulus in `U` exactly
when the closed region between them lies in `U`. -/
theorem coboundAnnulus_concentric_iff {U : Set ℂ} {c : ℂ} {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    (hS : Metric.sphere c r ⊆ U) (hS' : Metric.sphere c r' ⊆ U) :
    CoboundAnnulus {x : ↥U | (x : ℂ) ∈ Metric.sphere c r}
        {x : ↥U | (x : ℂ) ∈ Metric.sphere c r'} ↔
      Metric.closedBall c r' \ Metric.ball c r ⊆ U := by
  constructor
  · intro h
    rcases nested_of_coboundAnnulus_sphere hr (hr.trans hrr') hS hS' h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exfalso
      have hc : c ∈ Metric.closedBall c r' := Metric.mem_closedBall_self (hr.trans hrr').le
      have hmem : c + (r' : ℂ) ∈ Metric.closedBall c r' := by
        simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (hr.trans hrr')]
      have := Metric.mem_ball.1 (h1 hmem)
      simp [dist_eq_norm, abs_of_pos (hr.trans hrr')] at this
      exact lt_asymm hrr' this
  · intro h
    exact PuncturedPlane.exists_annulus_of_concentric hr hrr' h

/-- Two round circles of a subset of the plane whose closed discs are disjoint never cobound an
annulus. -/
theorem not_coboundAnnulus_of_disjoint_closedBall {U : Set ℂ} {c c' : ℂ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hS : Metric.sphere c r ⊆ U) (hS' : Metric.sphere c' r' ⊆ U)
    (hd : Disjoint (Metric.closedBall c r) (Metric.closedBall c' r')) :
    ¬ CoboundAnnulus {x : ↥U | (x : ℂ) ∈ Metric.sphere c r}
      {x : ↥U | (x : ℂ) ∈ Metric.sphere c' r'} := by
  intro h
  rcases nested_of_coboundAnnulus_sphere hr hr' hS hS' h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Set.disjoint_left.1 hd (Metric.mem_closedBall_self hr.le)
      (Metric.ball_subset_closedBall (h1 (Metric.mem_closedBall_self hr.le)))
  · exact Set.disjoint_right.1 hd (Metric.mem_closedBall_self hr'.le)
      (Metric.ball_subset_closedBall (h1 (Metric.mem_closedBall_self hr'.le)))

/-- A round circle of a subset `U` of the plane whose round closed disc does not lie in `U` is a
primitive diagram: it bounds no disc in `U`. -/
theorem isPrimitiveDiagram_sphere {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : Metric.sphere c r ⊆ U) (hU : ¬ Metric.closedBall c r ⊆ U) :
    IsPrimitiveDiagram {x : ↥U | (x : ℂ) ∈ Metric.sphere c r} :=
  IsSimpleClosedCurve.isPrimitiveDiagram (PuncturedPlane.exists_isEmbedding_circle hr hS)
    fun h => hU ((PuncturedPlane.exists_isEmbedding_closedBall_iff hr hS).1 h)

/-- Finitely many pairwise disjoint round circles in a subset `U` of the plane form a primitive
diagram as soon as every one of the round discs, and every closed region between two nested
circles, contains a point outside `U`. -/
theorem isPrimitiveDiagram_iUnion_sphere {U : Set ℂ} {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hS : ∀ i, Metric.sphere (c i) (r i) ⊆ U)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.sphere (c i) (r i)) (Metric.sphere (c j) (r j)))
    (hdisc : ∀ i, ¬ Metric.closedBall (c i) (r i) ⊆ U)
    (hann : ∀ i j, i ≠ j → Metric.closedBall (c i) (r i) ⊆ Metric.ball (c j) (r j) →
      ¬ Metric.closedBall (c j) (r j) \ Metric.ball (c i) (r i) ⊆ U) :
    IsPrimitiveDiagram (⋃ i, {x : ↥U | (x : ℂ) ∈ Metric.sphere (c i) (r i)}) := by
  refine (isPrimitiveDiagram_iff_exists_family _).2
    ⟨n, fun i => {x : ↥U | (x : ℂ) ∈ Metric.sphere (c i) (r i)}, fun i => ⟨?_, ?_⟩, ?_, rfl, ?_⟩
  · exact PuncturedPlane.exists_isEmbedding_circle (hr i) (hS i)
  · exact fun h => hdisc i ((PuncturedPlane.exists_isEmbedding_closedBall_iff (hr i) (hS i)).1 h)
  · intro i j hij
    show Disjoint {x : ↥U | (x : ℂ) ∈ Metric.sphere (c i) (r i)}
      {x : ↥U | (x : ℂ) ∈ Metric.sphere (c j) (r j)}
    rw [Set.disjoint_left]
    intro x hx hx'
    exact Set.disjoint_left.1 (hd i j hij) hx hx'
  · intro i j h
    by_cases hij : i = j
    · subst hij
      exact not_coboundAnnulus_self _ h
    rcases nested_of_coboundAnnulus_sphere (hr i) (hr j) (hS i) (hS j) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hann i j hij h1 h2
    · exact hann j i (Ne.symm hij) h1 h2

/-! ### The pair of pants

The plane without the two points `0` and `5` is a pair of pants: a sphere with three punctures.
Its three peripheral curves are the circles of radius `1` around `0` and around `5`, and the
circle of radius `10` around `0`, which encloses both punctures. -/

/-- In the plane without the points `0` and `5`, the circles of radius `1` and `2` around `0`
cobound an annulus. -/
theorem coboundAnnulus_pants_parallel :
    CoboundAnnulus {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1}
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 2} := by
  refine PuncturedPlane.exists_annulus_of_concentric one_pos one_lt_two ?_
  rintro x ⟨hx1, hx2⟩
  rw [mem_closedBall_iff_norm] at hx1
  rw [mem_ball_iff_norm] at hx2
  rintro (rfl | rfl)
  · norm_num at hx2
  · norm_num at hx1

/-- In the plane without the points `0` and `5`, the circles of radius `1` around the two
removed points do not cobound an annulus, although they are disjoint and neither bounds a
disc. -/
theorem not_coboundAnnulus_pants_cuffs :
    ¬ CoboundAnnulus {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1}
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 5 1} := by
  refine not_coboundAnnulus_of_disjoint_closedBall one_pos one_pos ?_ ?_ ?_
  · intro x hx
    rw [mem_sphere_iff_norm] at hx
    rintro (rfl | rfl) <;> norm_num at hx
  · intro x hx
    rw [mem_sphere_iff_norm] at hx
    rintro (rfl | rfl) <;> norm_num at hx
  · rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_closedBall_iff_norm] at hx hx'
    have h := norm_sub_le x (x - 5)
    rw [sub_sub_cancel] at h
    norm_num at h hx
    linarith

/-- In the plane without the points `0` and `5`, the circles of radius `1` and `10` around `0`
do not cobound an annulus: the removed point `5` lies between them. -/
theorem not_coboundAnnulus_pants_cuff_waist :
    ¬ CoboundAnnulus {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1}
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 10} := by
  have hS : Metric.sphere (0 : ℂ) 1 ⊆ ({0, 5}ᶜ : Set ℂ) := by
    intro x hx
    rw [mem_sphere_iff_norm] at hx
    rintro (rfl | rfl) <;> norm_num at hx
  have hS' : Metric.sphere (0 : ℂ) 10 ⊆ ({0, 5}ᶜ : Set ℂ) := by
    intro x hx
    rw [mem_sphere_iff_norm] at hx
    rintro (rfl | rfl) <;> norm_num at hx
  rw [coboundAnnulus_concentric_iff one_pos (by norm_num) hS hS']
  intro h
  have h5 : (5 : ℂ) ∈ Metric.closedBall (0 : ℂ) 10 \ Metric.ball 0 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_iff_norm]
      norm_num
    · rw [mem_ball_iff_norm]
      norm_num
  exact h h5 (by simp)

/-- The three peripheral circles of the pair of pants `ℂ ∖ {0, 5}`, with centres `0`, `5`, `0`
and radii `1`, `1`, `10`: they lie in the pair of pants and are pairwise disjoint, each of the
three round discs contains a removed point, and so does the closed region between any two of
them that are nested. -/
theorem pants_circles :
    (∀ i, 0 < (![1, 1, 10] : Fin 3 → ℝ) i) ∧
      (∀ i, Metric.sphere ((![0, 5, 0] : Fin 3 → ℂ) i) ((![1, 1, 10] : Fin 3 → ℝ) i) ⊆
        ({0, 5}ᶜ : Set ℂ)) ∧
      (∀ i j, i ≠ j →
        Disjoint (Metric.sphere ((![0, 5, 0] : Fin 3 → ℂ) i) ((![1, 1, 10] : Fin 3 → ℝ) i))
          (Metric.sphere ((![0, 5, 0] : Fin 3 → ℂ) j) ((![1, 1, 10] : Fin 3 → ℝ) j))) ∧
      (∀ i, ¬ Metric.closedBall ((![0, 5, 0] : Fin 3 → ℂ) i) ((![1, 1, 10] : Fin 3 → ℝ) i) ⊆
        ({0, 5}ᶜ : Set ℂ)) ∧
      ∀ i j, i ≠ j →
        Metric.closedBall ((![0, 5, 0] : Fin 3 → ℂ) i) ((![1, 1, 10] : Fin 3 → ℝ) i) ⊆
          Metric.ball ((![0, 5, 0] : Fin 3 → ℂ) j) ((![1, 1, 10] : Fin 3 → ℝ) j) →
        ¬ Metric.closedBall ((![0, 5, 0] : Fin 3 → ℂ) j) ((![1, 1, 10] : Fin 3 → ℝ) j) \
          Metric.ball ((![0, 5, 0] : Fin 3 → ℂ) i) ((![1, 1, 10] : Fin 3 → ℝ) i) ⊆
            ({0, 5}ᶜ : Set ℂ) := by
  have d01 : Disjoint (Metric.sphere (0 : ℂ) 1) (Metric.sphere (5 : ℂ) 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_sphere_iff_norm] at hx hx'
    have h := norm_sub_le x (x - 5)
    rw [sub_sub_cancel] at h
    norm_num at h hx
    linarith
  have d02 : Disjoint (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 10) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_sphere_iff_norm] at hx hx'
    linarith
  have d12 : Disjoint (Metric.sphere (5 : ℂ) 1) (Metric.sphere (0 : ℂ) 10) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_sphere_iff_norm] at hx hx'
    have h := norm_sub_norm_le x (x - 5)
    rw [sub_sub_cancel] at h
    norm_num at h hx'
    linarith
  have h0 : (0 : ℂ) ∉ ({0, 5}ᶜ : Set ℂ) := by simp
  have h5 : (5 : ℂ) ∉ ({0, 5}ᶜ : Set ℂ) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i
    · show Metric.sphere (0 : ℂ) 1 ⊆ ({0, 5}ᶜ : Set ℂ)
      intro x hx
      rw [mem_sphere_iff_norm] at hx
      rintro (rfl | rfl) <;> norm_num at hx
    · show Metric.sphere (5 : ℂ) 1 ⊆ ({0, 5}ᶜ : Set ℂ)
      intro x hx
      rw [mem_sphere_iff_norm] at hx
      rintro (rfl | rfl) <;> norm_num at hx
    · show Metric.sphere (0 : ℂ) 10 ⊆ ({0, 5}ᶜ : Set ℂ)
      intro x hx
      rw [mem_sphere_iff_norm] at hx
      rintro (rfl | rfl) <;> norm_num at hx
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact d01
    · exact d02
    · exact d01.symm
    · exact absurd rfl hij
    · exact d12
    · exact d02.symm
    · exact d12.symm
    · exact absurd rfl hij
  · intro i
    fin_cases i
    · exact fun h => h0 (h (Metric.mem_closedBall_self zero_le_one))
    · exact fun h => h5 (h (Metric.mem_closedBall_self zero_le_one))
    · exact fun h => h0 (h (Metric.mem_closedBall_self (by norm_num)))
  · intro i j hij hsub
    have c5 : (5 : ℂ) ∈ Metric.closedBall (0 : ℂ) 10 := by
      rw [mem_closedBall_iff_norm]
      norm_num
    have n05 : (0 : ℂ) ∉ Metric.ball (5 : ℂ) 1 := by
      rw [mem_ball_iff_norm]
      norm_num
    have n50 : (5 : ℂ) ∉ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_iff_norm]
      norm_num
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact absurd (hsub (Metric.mem_closedBall_self zero_le_one)) n05
    · exact fun h => h5 (h ⟨c5, n50⟩)
    · exact absurd (hsub (Metric.mem_closedBall_self zero_le_one)) n50
    · exact absurd rfl hij
    · exact fun h => h0 (h ⟨Metric.mem_closedBall_self (by norm_num), n05⟩)
    · exact absurd (hsub c5) n50
    · exact absurd (hsub (Metric.mem_closedBall_self (by norm_num))) n05
    · exact absurd rfl hij

/-- The three peripheral curves of the pair of pants, the plane without the points `0` and `5`,
form a primitive diagram with three curves: the circles of radius `1` around `0` and around `5`
and the circle of radius `10` around `0`. -/
theorem isPrimitiveDiagram_pants :
    IsPrimitiveDiagram ({x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1} ∪
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 5 1} ∪
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 10}) := by
  have e : ({x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1} ∪
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 5 1} ∪
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 10}) =
      ⋃ i : Fin 3, {x : ↥({0, 5}ᶜ : Set ℂ) |
        (x : ℂ) ∈ Metric.sphere ((![0, 5, 0] : Fin 3 → ℂ) i) ((![1, 1, 10] : Fin 3 → ℝ) i)} := by
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  rw [e]
  obtain ⟨h1, h2, h3, h4, h5⟩ := pants_circles
  exact isPrimitiveDiagram_iUnion_sphere _ _ h1 h2 h3 h4 h5

/-- In the plane without the points `0` and `5`, the circles of radius `1` and `2` around `0`
together form a multicurve that is not a primitive diagram: the two circles are parallel. -/
theorem not_isPrimitiveDiagram_pants_parallel :
    ¬ IsPrimitiveDiagram ({x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1} ∪
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 2}) := by
  have hS : ∀ s : ℝ, 0 < s → s < 5 → Metric.sphere (0 : ℂ) s ⊆ ({0, 5}ᶜ : Set ℂ) := by
    intro s hs hs5 x hx
    rw [mem_sphere_iff_norm] at hx
    rintro (rfl | rfl)
    · norm_num at hx
      exact hs.ne hx
    · norm_num at hx
      exact hs5.ne hx.symm
  intro h
  exact h.2 _ _ subset_union_left subset_union_right
    (PuncturedPlane.exists_isEmbedding_circle one_pos (hS 1 one_pos (by norm_num)))
    (PuncturedPlane.exists_isEmbedding_circle two_pos (hS 2 two_pos (by norm_num)))
    coboundAnnulus_pants_parallel

end Surface
