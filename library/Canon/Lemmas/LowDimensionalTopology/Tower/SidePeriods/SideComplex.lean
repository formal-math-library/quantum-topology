/-
A complex of bounded size for one side of a polyhedron.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ListedComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Mathlib.Analysis.Convex.Gauge
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A complex for one side of a polyhedron

Let a polyhedron `T` hold the frontier of a closed set `X` that contains it.  A large simplex `P`
holds `T` in its interior, and the rays outside `P` stay on one side of `T`, so `X` retracts onto
`X ∩ P`.  This part is a union of simplices of a complex of bounded size on `P`: a simplex off `T`
is connected after the removal of `T`.  A complex has weights: continuous functions that give each
point its barycentric coordinates in every simplex that holds it.

## Main results

* `LowDimensionalTopology.Tower.exists_weights_of_complex`: the weights.
* `LowDimensionalTopology.Tower.exists_sideComplex`: the complex and the retraction.
-/

open Set Metric

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The weights of a complex.** -/
theorem exists_weights_of_complex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (K : Finset (Finset V))
    (hind : ∀ s ∈ K, AffineIndependent ℝ ((↑) : s → V))
    (hint : ∀ s ∈ K, ∀ u ∈ K, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
      convexHull ℝ ((s : Set V) ∩ u)) :
    ∃ lam : V → V → ℝ,
      (∀ v, ContinuousOn (fun x => lam x v) (⋃ s ∈ K, convexHull ℝ (s : Set V))) ∧
      ∀ s ∈ K, ∀ x ∈ convexHull ℝ (s : Set V), (∀ v, 0 ≤ lam x v) ∧ (∀ v ∉ s, lam x v = 0) ∧
        ∑ v ∈ s, lam x v = 1 := by
  classical
  -- barycentric coordinates in each simplex, linear in the point and one
  have hL : ∀ s : K, ∃ L : (V × ℝ) →ₗ[ℝ] (↥(s : Finset V) → ℝ),
      ∀ w : ↥(s : Finset V) → ℝ, L (∑ v, w v • ((v : V), (1 : ℝ))) = w := fun s => by
    have hinj : LinearMap.ker (Fintype.linearCombination ℝ
        fun v : ↥(s : Finset V) => ((v : V), (1 : ℝ))) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      rw [Fintype.linearCombination_apply, Prod.ext_iff] at hw
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
        Prod.fst_zero, Prod.snd_zero] at hw
      funext v
      exact affineIndependent_iff.1 (hind s s.2) Finset.univ w hw.2 hw.1 v (Finset.mem_univ _)
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
    exact ⟨L, fun w => by
      rw [← Fintype.linearCombination_apply]
      exact congrArg (fun F : (↥(s : Finset V) → ℝ) →ₗ[ℝ] _ => F w) hL⟩
  choose L hL using hL
  let co : K → V → V → ℝ := fun s x v => if h : v ∈ (s : Finset V) then L s (x, 1) ⟨v, h⟩ else 0
  have hco : ∀ (s : K) (w : V → ℝ) (x : V), ∑ v ∈ (s : Finset V), w v = 1 →
      ∑ v ∈ (s : Finset V), w v • v = x → ∀ v,
        co s x v = if v ∈ (s : Finset V) then w v else 0 := by
    intro s w x h1 h2 v
    have h := hL s fun v => w v
    rw [show (∑ v : ↥(s : Finset V), w v • ((v : V), (1 : ℝ))) = (x, 1) from Prod.ext
      (by simp [Prod.fst_sum, Finset.sum_attach (s : Finset V) fun v => w v • v, h2])
      (by simp [Prod.snd_sum, Finset.sum_attach (s : Finset V) w, h1])] at h
    simp only [co]
    split_ifs with hv
    · exact congrFun h ⟨v, hv⟩
    · rfl
  have heq : ∀ (s u : K) (x : V), x ∈ convexHull ℝ ((s : Finset V) : Set V) →
      x ∈ convexHull ℝ ((u : Finset V) : Set V) → ∀ v, co s x v = co u x v := by
    intro s u x hs hu v
    have hz := hint s s.2 u u.2 ⟨hs, hu⟩
    rw [← Finset.coe_inter] at hz
    obtain ⟨w, -, hw1, hw2⟩ := Finset.mem_convexHull'.1 hz
    let w' : V → ℝ := fun v => if v ∈ (s : Finset V) ∩ u then w v else 0
    have hw' : ∀ r : K, (s : Finset V) ∩ u ⊆ r → co r x v = w' v := fun r hr => by
      rw [hco r w' x ((Finset.sum_subset hr fun v _ hv => if_neg hv).symm.trans
          ((Finset.sum_congr rfl fun v hv => if_pos hv).trans hw1))
        ((Finset.sum_subset hr fun v _ hv => by simp only [w', if_neg hv, zero_smul]).symm.trans
          ((Finset.sum_congr rfl fun v hv => by simp only [w', if_pos hv]).trans hw2))]
      split_ifs with hv
      · rfl
      · exact (if_neg fun h => hv (hr h)).symm
    rw [hw' s Finset.inter_subset_left, hw' u Finset.inter_subset_right]
  let lam : V → V → ℝ := fun x v =>
    if h : ∃ s : K, x ∈ convexHull ℝ ((s : Finset V) : Set V) then co h.choose x v else 0
  have hlam : ∀ (s : K) (x : V), x ∈ convexHull ℝ ((s : Finset V) : Set V) → ∀ v,
      lam x v = co s x v := fun s x hx v => by
    have h : ∃ s : K, x ∈ convexHull ℝ ((s : Finset V) : Set V) := ⟨s, hx⟩
    simp only [lam, dif_pos h]
    exact heq _ s x h.choose_spec hx v
  refine ⟨lam, fun v => ?_, fun s hs x hx => ?_⟩
  · rw [show (⋃ s ∈ K, convexHull ℝ (s : Set V)) =
      ⋃ s : K, convexHull ℝ ((s : Finset V) : Set V) by ext; simp]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun s => ((s : Finset V).finite_toSet.isCompact_convexHull ℝ).isClosed) fun s => ?_
    refine ContinuousOn.congr ?_ fun x hx => hlam s x hx v
    simp only [co]
    by_cases hv : v ∈ (s : Finset V)
    · simp only [dif_pos hv]
      exact ((continuous_apply _).comp ((L s).continuous_of_finiteDimensional.comp
        (continuous_id.prodMk continuous_const))).continuousOn
    · simp only [dif_neg hv]
      exact continuousOn_const
  · obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1 hx
    have h : ∀ v, lam x v = if v ∈ s then w v else 0 := fun v =>
      (hlam ⟨s, hs⟩ x hx v).trans (hco ⟨s, hs⟩ w x hw1 hw2 v)
    refine ⟨fun v => ?_, fun v hv => by rw [h, if_neg hv],
      (Finset.sum_congr rfl fun v hv => by rw [h, if_pos hv]).trans hw1⟩
    rw [h]
    split_ifs with hv
    exacts [hw0 v hv, le_rfl]

/-- A connected set that misses the polyhedron with the frontier of `X` and meets `X` lies in
it. -/
theorem subset_side {V : Type*} [TopologicalSpace V] {T X A : Set V} (hX : IsClosed X)
    (hfr : frontier X ⊆ T) (hA : IsPreconnected A) (hAT : Disjoint A T) (hne : (A ∩ X).Nonempty) :
    A ⊆ X := by
  have hint : ∀ a ∈ A, a ∈ X → a ∈ interior X := fun a ha haX => by
    by_contra h
    exact disjoint_left.1 hAT ha (hfr ⟨subset_closure haX, h⟩)
  obtain ⟨a, ha, haX⟩ := hne
  exact (hA.subset_left_of_subset_union isOpen_interior hX.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
    (fun b hb => (em (b ∈ X)).imp (hint b hb) id) ⟨a, ha, hint a ha haX⟩).trans interior_subset

/-- A point and a hull with the point in the interior of a larger one. -/
theorem exists_hull_nhds {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : Bornology.IsBounded T) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), S.card ≤ 4 ∧
      T ⊆ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈
        interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  obtain ⟨I, b, -⟩ := AffineBasis.exists_affineBasis ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have := b.finite
  have := Fintype.ofFinite I
  set a := Finset.univ.centroid ℝ b
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior a b.centroid_mem_interior_convexHull
  obtain ⟨R, hR, hTR⟩ : ∃ R > 0, T ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hT.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  let A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (R / ε) • (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - AffineMap.const ℝ _ a)
  have hA : ∀ x, A x = (R / ε) • (x - a) := fun x => by simp [A]
  refine ⟨Finset.univ.image (A ∘ b), Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, b.card_eq_finrank_add_one, finrank_euclideanSpace_fin]
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) R ⊆
      convexHull ℝ ((Finset.univ.image (A ∘ b) : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro y hy
    rw [Finset.coe_image, Finset.coe_univ, image_univ, range_comp, ← A.image_convexHull]
    refine ⟨a + (ε / R) • y, interior_subset (hball ?_), ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (div_pos hε hR).le, div_mul_eq_mul_div, div_lt_iff₀ hR]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hy) hε
    · rw [hA, add_sub_cancel_left, smul_smul]
      field_simp
      simp
  exact ⟨hTR.trans (isOpen_ball.subset_interior_iff.2 hsub),
    isOpen_ball.subset_interior_iff.2 hsub (mem_ball_self hR)⟩

/-- **A bounded complex on a side.**  A closed set with frontier in a polyhedron inside it retracts
onto the space of a bounded complex, rel the polyhedron. -/
theorem exists_sideComplex {t : ℕ} {T X : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPolyhedronWith t T) (hX : IsClosed X) (hTX : T ⊆ X) (hfr : frontier X ⊆ T) :
    ∃ (K : Finset (Finset (EuclideanSpace ℝ (Fin 3))))
      (r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      K.card ≤ ((2 * (64 + t * 64) + 1) ^ 3 + 1) ^ 4 ∧
      (∀ s ∈ K, s.Nonempty ∧ s.card ≤ 4 ∧
        AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3))) ∧
      (∀ s ∈ K, ∀ u ∈ K, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩ convexHull ℝ ↑u ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) ∧
      (⋃ s ∈ K, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) ⊆ X ∧
      Continuous r ∧ MapsTo r X (⋃ s ∈ K, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ x ∈ T, r x = x := by
  classical
  obtain ⟨S, hS, hTS, h0⟩ := exists_hull_nhds hP.isCompact.isBounded
  obtain ⟨n, hn, Q, hQ⟩ := hP
  choose ψ hψ using fun i : Fin n => exists_hull_coords (E := EuclideanSpace ℝ (Fin 3)) (d := 4)
    (S := Finset.univ.image (Q i)) (Finset.card_image_le.trans (by simp))
  let φ : Fin n × Fin (2 ^ 4 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1)) →
      EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ := fun q => ψ q.1 q.2
  have hTc : IsSignClosed φ T := hQ ▸ isSignClosed_iUnion fun i => by
    have h := IsSignClosed.of_comp (φ := φ) (e := fun j => (i, j)) (hψ i)
    rwa [Finset.coe_image, Finset.coe_univ, image_univ] at h
  obtain ⟨K₀, hcard, hK, hglue, hun, -, -⟩ :=
    exists_complex_of_hulls (fun _ : Unit => S) (fun _ => hS) φ
  rw [iUnion_const] at hun
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  -- the simplices in the side
  have hcov : ∀ x ∈ X, x ∈ P → ∃ s ∈ K₀, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ X ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hxX hxP
    rw [hun] at hxP
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxP
    obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1 hxs
    set u := s.filter fun v => 0 < w v
    have hsub : u ⊆ s := Finset.filter_subset _ _
    have hz : ∀ v ∈ s, v ∉ u → w v = 0 := fun v hv hvu => le_antisymm
      (not_lt.1 fun h => hvu (Finset.mem_filter.2 ⟨hv, h⟩)) (hw0 v hv)
    have hu1 : ∑ v ∈ u, w v = 1 := (Finset.sum_subset hsub hz).trans hw1
    have hu2 : ∑ v ∈ u, w v • v = x := (Finset.sum_subset hsub fun v hv hvu => by
      rw [hz v hv hvu, zero_smul]).trans hw2
    have hxu : x ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin 3))) :=
      Finset.mem_convexHull'.2 ⟨w, fun v hv => (Finset.mem_filter.1 hv).2.le, hu1, hu2⟩
    have hune : u.Nonempty := Finset.nonempty_of_sum_ne_zero (hu1.trans_ne one_ne_zero)
    have hu := (hK s hs).2.2.2.1 u hsub hune
    obtain ⟨-, -, -, -, a, ha, hsign⟩ := hK u hu
    refine ⟨u, hu, ?_, hxu⟩
    by_cases haT : a ∈ T
    · exact fun y hy => hTX (hTc a haT y (hsign y hy).1)
    -- the point is on a segment from the base that stops short of its end
    obtain ⟨z, hz, θ, hθ0, hθ1, hxz⟩ : ∃ z ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin 3))),
        ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ AffineMap.lineMap a z θ = x := by
      have hwa : 0 < w a := (Finset.mem_filter.1 ha).2
      rcases eq_or_ne (w a) 1 with h1 | h1
      · refine ⟨a, subset_convexHull ℝ _ ha, 0, le_rfl, one_pos, ?_⟩
        rw [AffineMap.lineMap_apply_zero, ← hu2, ← Finset.add_sum_erase u _ ha, h1, one_smul]
        refine (add_eq_left.2 (Finset.sum_eq_zero fun v hv => ?_)).symm
        have := Finset.single_le_sum (f := w) (fun v hv => (Finset.mem_filter.1
          (Finset.mem_of_mem_erase hv)).2.le) hv
        rw [← Finset.add_sum_erase u _ ha, h1] at hu1
        rw [show w v = 0 by linarith [(Finset.mem_filter.1 (Finset.mem_of_mem_erase hv)).2],
          zero_smul]
      have hle : w a ≤ 1 := hu1 ▸ Finset.single_le_sum (f := w)
        (fun v hv => (Finset.mem_filter.1 hv).2.le) ha
      have hθ : 0 < 1 - w a := by linarith [hle.lt_of_ne h1]
      refine ⟨∑ v ∈ u.erase a, ((1 - w a)⁻¹ * w v) • v,
        (convex_convexHull ℝ _).sum_mem (fun v hv => mul_nonneg (inv_nonneg.2 hθ.le)
          (Finset.mem_filter.1 (Finset.mem_of_mem_erase hv)).2.le) ?_
          (fun v hv => subset_convexHull ℝ _ (Finset.mem_of_mem_erase hv)),
        1 - w a, hθ.le, by linarith, ?_⟩
      · rw [← Finset.mul_sum]
        rw [← Finset.add_sum_erase u _ ha] at hu1
        field_simp
        linarith
      · rw [AffineMap.lineMap_apply_module, Finset.smul_sum, ← hu2, ← Finset.add_sum_erase u _ ha,
          sub_sub_cancel]
        refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
        rw [smul_smul, mul_inv_cancel_left₀ hθ.ne']
    have hopen : ∀ y ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin 3))), ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
        AffineMap.lineMap a y θ ∉ T := fun y hy θ h1 h2 h => haT (hTc _ h a (by
      rw [← (hsign y hy).2 θ h1 h2]
      exact IsSignFace.refl _))
    intro y hy
    -- the two half open segments from the base make a connected set off the polyhedron
    let A : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun y => AffineMap.lineMap a y '' Ico (0 : ℝ) 1
    have hA : ∀ y, IsPreconnected (A y) := fun y =>
      isPreconnected_Ico.image _ AffineMap.lineMap_continuous.continuousOn
    have haA : ∀ y, a ∈ A y := fun y => ⟨0, by simp, by simp⟩
    have hsub' := subset_side hX hfr ((hA z).union a (haA z) (haA y) (hA y)) (by
      rw [disjoint_left]
      rintro _ (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩)
      exacts [hopen z hz θ hθ.1 hθ.2, hopen y hy θ hθ.1 hθ.2])
      ⟨x, Or.inl ⟨θ, ⟨hθ0, hθ1⟩, hxz⟩, hxX⟩
    have hcl : y ∈ closure (A y) := by
      refine image_closure_subset_closure_image (AffineMap.lineMap_continuous) ⟨1, ?_, by simp⟩
      rw [closure_Ico zero_ne_one]
      simp
    exact hX.closure_subset_iff.2 (subset_union_right.trans hsub') hcl
  -- the retraction
  have hPc : IsClosed P := (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  have hnhds : P ∈ nhds (0 : EuclideanSpace ℝ (Fin 3)) := mem_interior_iff_mem_nhds.1 h0
  set ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => max 1 (gauge P x)
  have hρ : ∀ x, 0 < ρ x := fun x => one_pos.trans_le (le_max_left _ _)
  have hρc : Continuous ρ := continuous_const.max (continuous_gauge hconv hnhds)
  set r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => (ρ x)⁻¹ • x
  have hrP : ∀ x, r x ∈ P := fun x => by
    rw [← hPc.closure_eq, ← gauge_le_one_iff_mem_closure hconv hnhds,
      gauge_smul_of_nonneg (inv_nonneg.2 (hρ x).le), smul_eq_mul, inv_mul_le_one₀ (hρ x)]
    exact le_max_right _ _
  refine ⟨K₀.filter fun s => convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ X, r,
    (Finset.card_filter_le _ _).trans (hcard.trans ?_), fun s hs => ?_,
    fun s hs u hu => hglue s (Finset.mem_filter.1 hs).1 u (Finset.mem_filter.1 hu).1,
    iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2, (hρc.inv₀ fun x => (hρ x).ne').smul
      continuous_id, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, finrank_euclideanSpace_fin]
    norm_num
    gcongr
  · obtain ⟨h1, h2, h3, -⟩ := hK s (Finset.mem_filter.1 hs).1
    rw [finrank_euclideanSpace_fin] at h2
    exact ⟨h1, h2, h3⟩
  · have hrX : r x ∈ X := by
      rcases le_or_gt (gauge P x) 1 with h | h
      · rwa [show r x = x by simp [r, ρ, max_eq_left h]]
      refine subset_side hX hfr (isPreconnected_Icc.image (fun θ : ℝ => θ • x)
        (by fun_prop)) (disjoint_left.2 ?_) ⟨x, ⟨1, ⟨?_, le_rfl⟩, one_smul _ _⟩, hx⟩
        ⟨(ρ x)⁻¹, ⟨le_rfl, inv_le_one_of_one_le₀ (le_max_left _ _)⟩, rfl⟩
      · rintro _ ⟨θ, hθ, rfl⟩ hT
        have h1 : gauge P (θ • x) < 1 := interior_subset_gauge_lt_one P (hTS hT)
        have hθ0 : (0 : ℝ) ≤ θ := (inv_nonneg.2 (hρ x).le).trans hθ.1
        rw [gauge_smul_of_nonneg hθ0, smul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right hθ.1 (one_pos.trans h).le
        rw [show ρ x = gauge P x from max_eq_right h.le,
          inv_mul_cancel₀ (one_pos.trans h).ne'] at h2
        linarith
      · exact inv_le_one_of_one_le₀ (le_max_left _ _)
    obtain ⟨s, hs, hsX, hxs⟩ := hcov _ hrX (hrP x)
    exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hsX⟩, hxs⟩
  · have h1 : gauge P x ≤ 1 := (interior_subset_gauge_lt_one P (hTS hx)).le
    simp [r, ρ, max_eq_left h1]

end LowDimensionalTopology.Tower
