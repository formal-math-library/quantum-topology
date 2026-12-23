/-
A product disc with a loop that does not contract on each side is not parallel into the boundary.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HalfSpaceInvariance
import Canon.Lemmas.Manifold3.ProductDiscExamples.Ends
import Canon.Lemmas.TopManifold.Double
import Canon.Manifold3.ProductDisc
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible

/-!
# Discs that are not parallel into the boundary

A copy of the cube which parallels a square into the boundary has the rest of its boundary on the
boundary of the 3-manifold, so without the square it is open and closed in the complement of the
square; and it lies on one side of the square.  So the square is not parallel when its complement
has, on either side, a connected set that reaches the other side or carries a loop which does not
contract.

## Main results

* `SkeinStructure.Guts.isOpen_image_of_parallel`.
* `SkeinStructure.Guts.isEssentialProductDisc_of_sides`.
-/

open Set Topology Metric TopManifold Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

open Manifold3.ProductDiscWitness (Cube boundary_cube)

variable {X : Type*} [TopologicalSpace X]

/-- An injective map of an open set of space into a 3-manifold meets no boundary point. -/
theorem notMem_boundary_of_injOn {Y : Type*} [TopologicalSpace Y] {f : Y → X} {q : Y}
    (hf : Continuous f) (hinj : Function.Injective f)
    (hq : ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), q ∈ ψ.source) :
    f q ∉ boundary 3 X := by
  rintro ⟨Φ, hΦ, h0⟩
  obtain ⟨ψ, hψ⟩ := hq
  let V : Set (EuclideanSpace ℝ (Fin 3)) := ψ '' (ψ.source ∩ f ⁻¹' Φ.source)
  have hV : IsOpen V := ψ.isOpen_image_of_subset_source
    (ψ.open_source.inter (Φ.open_source.preimage hf)) inter_subset_left
  let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => (Φ (f (ψ.symm v))).1
  have hmem : ∀ v ∈ V, ψ.symm v ∈ ψ.source ∩ f ⁻¹' Φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [ψ.left_inv hy.1]
  have hT : ContinuousOn T V := by
    refine continuous_subtype_val.comp_continuousOn (Φ.continuousOn.comp
      (hf.comp_continuousOn (ψ.continuousOn_symm.mono ?_)) fun v hv => (hmem v hv).2)
    rintro _ ⟨y, hy, rfl⟩
    exact ψ.map_source hy.1
  have hTi : InjOn T V := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    simp only [T, ψ.left_inv hy.1, ψ.left_inv hy'.1] at h
    rw [hinj (Φ.injOn hy.2 hy'.2 (Subtype.ext h))]
  have ho := Brouwer.isOpen_image_of_injOn hV hT hTi
  have hin : (Φ (f q)).1 ∈ T '' V :=
    ⟨ψ q, ⟨q, ⟨hψ, hΦ⟩, rfl⟩, by simp only [T, ψ.left_inv hψ]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho _ hin
  obtain ⟨v, -, hv⟩ := hball
    (show (Φ (f q)).1 - (ε / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ ball _ ε by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, PiLp.norm_single]
      simp [abs_of_pos hε, half_lt_self hε])
  have h1 := (Φ (f (ψ.symm v))).2
  have h2 : (Φ (f (ψ.symm v))).1 0 = -(ε / 2) := by
    change T v 0 = _
    rw [hv]
    simp [h0]
  linarith

/-- A parallel region without its bottom is open. -/
theorem isOpen_image_of_parallel (hX : IsTopologicalManifold 3 X) {g : Cube → X}
    (hg : IsEmbedding g)
    (hbd : ∀ q : Cube, q.2 ≠ 0 →
      (q.1.1 = 0 ∨ q.1.1 = 1 ∨ q.1.2 = 0 ∨ q.1.2 = 1 ∨ q.2 = 1) → g q ∈ boundary 3 X) :
    IsOpen (g '' {q | q.2 ≠ 0}) := by
  let U : Set Cube := {q | q.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage continuous_snd
  have hcube : ∀ q : Cube, ∃ ψ : OpenPartialHomeomorph Cube (EuclideanHalfSpace 3),
      q ∈ ψ.source := fun q =>
    (isTopologicalManifold_square.prod_one
      isTopologicalManifold_unitInterval).exists_halfSpace_chart q
  have hUc : ∀ q : U, ∃ ψ : OpenPartialHomeomorph U (EuclideanHalfSpace 3), q ∈ ψ.source := by
    intro q
    obtain ⟨ψ, hψ⟩ := hcube q
    have : Nonempty U := ⟨q⟩
    exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans ψ,
      by simp [hψ]⟩
  have hopen : IsOpenMap fun q : U => g q := by
    refine isOpenMap_of_injective_of_boundary (n := 3) hUc hX.exists_halfSpace_chart
      (hg.continuous.comp continuous_subtype_val) (hg.injective.comp Subtype.val_injective)
      fun q => ?_
    rw [← mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal q]
    by_cases h : (q : Cube) ∈ boundary 3 Cube
    · refine iff_of_true ?_ h
      rw [boundary_cube] at h
      rcases h with e | e | e | e | e | e
      · exact hbd q q.2 (Or.inl e)
      · exact hbd q q.2 (Or.inr (Or.inl e))
      · exact hbd q q.2 (Or.inr (Or.inr (Or.inl e)))
      · exact hbd q q.2 (Or.inr (Or.inr (Or.inr (Or.inl e))))
      · exact absurd e q.2
      · exact hbd q q.2 (Or.inr (Or.inr (Or.inr (Or.inr e))))
    · refine iff_of_false (notMem_boundary_of_injOn hg.continuous hg.injective ?_) h
      obtain ⟨ψ, hψ⟩ := hcube q
      rcases exists_chart_of_mem_source ψ hψ with ⟨φ, hφ⟩ | ⟨φ, hφ, h0⟩
      · exact ⟨φ, hφ⟩
      · exact absurd ⟨φ, hφ, h0⟩ h
  rw [image_eq_range]
  exact hopen.isOpen_range

/-- A connected set off the bottom of a parallel region that meets the region lies in it. -/
theorem subset_range_of_parallel [T2Space X] (hX : IsTopologicalManifold 3 X) {g : Cube → X}
    (hg : IsEmbedding g)
    (hbd : ∀ q : Cube, q.2 ≠ 0 →
      (q.1.1 = 0 ∨ q.1.1 = 1 ∨ q.1.2 = 0 ∨ q.1.2 = 1 ∨ q.2 = 1) → g q ∈ boundary 3 X)
    {S : Set X} (hS : IsPreconnected S) (h0 : ∀ p, g (p, 0) ∉ S) (hne : (S ∩ range g).Nonempty) :
    S ⊆ range g := by
  have hG : ∀ x ∈ S, x ∈ range g → x ∈ g '' {q | q.2 ≠ 0} := by
    rintro _ hx ⟨⟨p, t⟩, rfl⟩
    exact ⟨(p, t), fun h : t = 0 => h0 p (h ▸ hx), rfl⟩
  refine (hS.subset_left_of_subset_union (isOpen_image_of_parallel hX hg hbd)
    (isCompact_range hg.continuous).isClosed.isOpen_compl ?_ (fun x hx => ?_) ?_).trans
      (image_subset_range _ _)
  · exact disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)
  · exact (em (x ∈ range g)).imp (hG x hx) id
  · exact hne.imp fun x hx => ⟨hx.1, hG x hx.1 hx.2⟩

/-- **A parallel region lies on one side** of a product neighbourhood of its bottom. -/
theorem exists_side_of_parallel [T2Space X] (hX : IsTopologicalManifold 3 X)
    {c : (I × I) × ℝ → X} (hc : IsOpenEmbedding c) {g : Cube → X} (hg : IsEmbedding g)
    (h0 : ∀ p, g (p, 0) = c (p, 0))
    (hbd : ∀ q : Cube, q.2 ≠ 0 →
      (q.1.1 = 0 ∨ q.1.1 = 1 ∨ q.1.2 = 0 ∨ q.1.2 = 1 ∨ q.2 = 1) → g q ∈ boundary 3 X) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ p u, c (p, u) ∈ range g ↔ 0 ≤ τ * u := by
  -- a half of the neighbourhood that meets the region lies in it
  have hhalf : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ p u, 0 < τ * u → c (p, u) ∈ range g →
      ∀ p' u', 0 < τ * u' → c (p', u') ∈ range g := by
    intro τ hτ p u hu h p' u' hu'
    have hS : IsPreconnected (c '' (univ ×ˢ {t | 0 < τ * t})) := by
      refine (isPreconnected_univ.prod ?_).image _ hc.continuous.continuousOn
      rcases hτ with rfl | rfl
      · simpa [Ioi] using (isPreconnected_Ioi : IsPreconnected (Ioi (0 : ℝ)))
      · simpa [Iio] using (isPreconnected_Iio : IsPreconnected (Iio (0 : ℝ)))
    refine subset_range_of_parallel hX hg hbd hS (fun p => ?_) ⟨_, ⟨(p, u), ⟨trivial, hu⟩, rfl⟩, h⟩
      ⟨(p', u'), ⟨trivial, hu'⟩, rfl⟩
    rintro ⟨⟨p', t⟩, ⟨-, ht⟩, h⟩
    have : t = 0 := congrArg Prod.snd (hc.injective (h.trans (h0 p)))
    simp [this] at ht
  have hzero : ∀ p, c (p, 0) ∈ range g := fun p => ⟨(p, 0), h0 p⟩
  let p₀ : I × I := (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hp₀ : p₀ ∉ boundary 2 (I × I) := by
    rw [isTopologicalManifold_unitInterval.boundary_prod_unitInterval, boundary_unitInterval]
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, p₀, Subtype.ext_iff,
      Icc.coe_zero, Icc.coe_one]
    norm_num
  -- near an inner point of its bottom the region is not a neighbourhood
  have hnot : ¬ ∀ p u, c (p, u) ∈ range g := by
    intro hsub
    let W : Set Cube := g ⁻¹' range c
    have hW : IsOpen W := hc.isOpen_range.preimage hg.continuous
    have hgo : IsOpenEmbedding fun q : W => g q := by
      refine ⟨hg.comp IsEmbedding.subtypeVal, ?_⟩
      have : range (fun q : W => g q) = range c :=
        Subset.antisymm (by rintro _ ⟨q, rfl⟩; exact q.2) <| by
          rintro _ ⟨⟨p, u⟩, rfl⟩
          obtain ⟨q, hq⟩ := hsub p u
          exact ⟨⟨q, (p, u), hq.symm⟩, hq⟩
      exact this ▸ hc.isOpen_range
    have hb : g (p₀, 0) ∈ boundary 3 X := by
      rw [show g (p₀, 0) = (fun q : W => g q) ⟨(p₀, 0), (p₀, 0), (h0 p₀).symm⟩ from rfl,
        mem_boundary_iff_of_isOpenEmbedding hgo,
        ← mem_boundary_iff_of_isOpenEmbedding hW.isOpenEmbedding_subtypeVal, boundary_cube]
      simp
    rw [h0, mem_boundary_iff_of_isOpenEmbedding hc] at hb
    refine hp₀ ((mem_boundary_prod_iff (k := 2) (m := 1) ?_ ?_).1 hb)
    · exact isTopologicalManifold_square.exists_halfSpace_chart p₀
    · exact ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ _⟩
  -- the region meets a half
  obtain ⟨τ, hτ, hall⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ p u, 0 < τ * u → c (p, u) ∈ range g := by
    have hcont : Continuous fun t : I => g (p₀, t) := hg.continuous.comp (by fun_prop)
    have hI : (0 : I) ∈ closure ({0}ᶜ : Set I) := by
      rw [closure_compl, interior_singleton]
      simp
    obtain ⟨t, ⟨⟨p, u⟩, hpu⟩, ht⟩ := mem_closure_iff_nhds.1 hI _
      ((hc.isOpen_range.preimage hcont).mem_nhds ⟨(p₀, 0), (h0 p₀).symm⟩)
    have hu : u ≠ 0 := by
      rintro rfl
      rw [← h0] at hpu
      exact ht (congrArg Prod.snd (hg.injective hpu)).symm
    rcases lt_or_gt_of_ne hu with h | h
    · exact ⟨-1, .inr rfl, hhalf _ (.inr rfl) p u (by linarith) ⟨_, hpu.symm⟩⟩
    · exact ⟨1, .inl rfl, hhalf _ (.inl rfl) p u (by linarith) ⟨_, hpu.symm⟩⟩
  refine ⟨τ, hτ, fun p u => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra! hu
    refine hnot fun p' u' => ?_
    rcases lt_trichotomy 0 (τ * u') with h' | h' | h'
    · exact hall p' u' h'
    · have : u' = 0 := by rcases hτ with rfl | rfl <;> simpa using h'.symm
      exact this ▸ hzero p'
    · exact hhalf (-τ) (by rcases hτ with rfl | rfl <;> norm_num) p u (by linarith) h p' u'
        (by linarith)
  · obtain h | h := h.lt_or_eq
    · exact hall p u h
    · have : u = 0 := by rcases hτ with rfl | rfl <;> simpa using h.symm
      exact this ▸ hzero p

/-- **A disc with essential sides.**  The middle of a bicollared square with exactly its two
horizontal sides in `P` is an essential product disc when on each side of it, off it, a connected
set through the collar either reaches the other side or carries a loop that does not contract. -/
theorem isEssentialProductDisc_of_sides [T2Space X] (hX : IsTopologicalManifold 3 X) {P Q : Set X}
    (hP : P ⊆ boundary 3 X) {c : (I × I) × ℝ → X} (hc : IsOpenEmbedding c)
    (hQ : range (fun p => c (p, 0)) = Q) (hcP : ∀ p, c (p, 0) ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    {p₀ : I × I}
    (hside : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∃ S : Set X, IsPreconnected S ∧ S ⊆ Qᶜ ∧
      c (p₀, τ) ∈ S ∧ (c (p₀, -τ) ∈ S ∨ ∃ γ : C(Circle, X), range γ ⊆ S ∧
        ∀ x, ¬ γ.Homotopic (ContinuousMap.const Circle x))) :
    IsEssentialProductDisc P Q := by
  refine ⟨c, hc, hQ, hcP, ?_⟩
  rintro ⟨g, hg, h0, hs, hv, h1⟩
  have hpar : closure (boundary 3 X \ P) ⊆ boundary 3 X := closure_minimal sdiff_subset
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x)
  have hbd : ∀ q : Cube, q.2 ≠ 0 →
      (q.1.1 = 0 ∨ q.1.1 = 1 ∨ q.1.2 = 0 ∨ q.1.2 = 1 ∨ q.2 = 1) → g q ∈ boundary 3 X := by
    rintro ⟨p, t⟩ - (e | e | e | e | e)
    · exact hpar (hv p t (Or.inl e))
    · exact hpar (hv p t (Or.inr e))
    · exact hP (hs p t (Or.inl e))
    · exact hP (hs p t (Or.inr e))
    · simp only at e; exact e ▸ h1 p
  obtain ⟨τ, hτ, hg'⟩ := exists_side_of_parallel hX hc hg h0 hbd
  obtain ⟨S, hS, hSQ, hτS, h⟩ := hside τ hτ
  have hSg : S ⊆ range g := subset_range_of_parallel hX hg hbd hS
    (fun p hp => hSQ hp (hQ ▸ ⟨p, (h0 p).symm⟩)) ⟨_, hτS, (hg' p₀ τ).2 (mul_self_nonneg τ)⟩
  rcases h with h | ⟨γ, hγS, hγ⟩
  · have h2 := (hg' p₀ (-τ)).1 (hSg h)
    rcases hτ with rfl | rfl <;> norm_num at h2
  · -- the cube is contractible, so a loop in it contracts
    have hγg : range γ ⊆ range g := hγS.trans hSg
    let e := hg.toHomeomorph
    let γ' : C(Circle, Cube) := (e.symm : C(range g, Cube)).comp
      ⟨fun u => ⟨γ u, hγg (mem_range_self u)⟩, γ.continuous.subtype_mk _⟩
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    obtain ⟨q, hq⟩ := (contractible_iff_id_nullhomotopic Cube).1 inferInstance
    refine hγ (g q) ?_
    have h2 := (ContinuousMap.Homotopic.refl (⟨g, hg.continuous⟩ : C(Cube, X))).comp
      (hq.comp (ContinuousMap.Homotopic.refl γ'))
    have e1 : (⟨g, hg.continuous⟩ : C(Cube, X)).comp γ' = γ := by
      ext u
      exact congrArg Subtype.val (e.apply_symm_apply _)
    simpa [e1] using h2

end SkeinStructure.Guts

end
