/-
The even skeins of the torus are central at the fourth roots of unity.
-/
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.Shadow.Span
import Canon.Lemmas.Skein.SqrtSignTwist
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.TorusEvenProduct
import Canon.Lemmas.Skein.TorusEvenSign
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Topology.CircleDegree

/-!
# The even skeins of the torus are central at the fourth roots of unity

By the product-to-sum formula two threaded elements `(p, q)_T` and `(r, s)_T` of the skein
algebra of the torus commute as soon as `A ^ (2 (p s - q r)) = 1`
(`Skein.torusThreaded_mul_comm_of_zpow_eq_one`).  Three threaded elements generate the algebra,
so that at `A ^ 4 = 1` the threaded elements of the pairs of even integers are central
(`Skein.torusThreaded_mem_center_of_even`), while at `A ^ 2 ≠ 1` the classes of the meridian and
of the longitude do not commute (`Skein.curveClass_torus_meridian_mul_longitude_ne`).

The two coordinates of the torus `Circle × Circle` are functions without zeros, and each of them
gives a sign twist of the skein algebra of the torus (`Skein.SkeinAlgebra.sqrtSignTwist`), a
homomorphism of algebras which multiplies the class of a curve by `-1` when the curve winds an
odd number of times around the factor and by `1` otherwise.

* Both twists fix the even skeins: an even diagram has an even total winding number around each
  factor (`Skein.TorusEven.twist_eq_self_of_mem_evenSubmodule`).
* The twist of a factor fixes the threaded element `(p, q)_T` when the entry of the pair for
  that factor is even and sends it to its negative otherwise
  (`Skein.TorusEven.twist_torusThreaded`).
* Hence four times an even skein is a combination of the unit and the threaded elements of the
  pairs of even integers.  When `A ^ 4 = 1` and `2` is invertible the even skeins of the torus
  are central (`Skein.evenSubmodule_torus_le_center`), and the class of the meridian, which is
  not central when moreover `A ^ 2 ≠ 1`, is not an even skein
  (`Skein.curveClass_torus_meridian_notMem_evenSubmodule`).

The class of two parallel meridians, an even skein, is not a scalar
(`Skein.curveClass_torus_two_meridians_notMem_span_one`).
-/

open Set Function SqrtSection Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section ProductToSum

open TorusProductToSum

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Two threaded elements of the skein algebra of the torus commute when `A ^ (2 d) = 1`, where
`d` is the determinant of the two pairs. -/
theorem torusThreaded_mul_comm_of_zpow_eq_one (v w : ℤ × ℤ) (h : A ^ (2 * det v w) = 1) :
    torusThreaded R A v * torusThreaded R A w = torusThreaded R A w * torusThreaded R A v := by
  have ht := torusThreaded_isThreadedFamily R A
  have hz : zp A (det v w) = zp A (-det v w) := by
    have e : A ^ det v w = A ^ (-det v w) := by
      rw [zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, ← two_mul]
      exact h
    simp only [zp, e]
  rw [ht.2.2 v w, ht.2.2 w v, det_swap v w, neg_neg, add_comm w v,
    ← torusThreaded_neg R A (w - v), neg_sub, hz]

/-- A threaded element of the skein algebra of the torus is central when `A ^ (2 d) = 1` for its
determinant `d` with every pair. -/
theorem torusThreaded_mem_center (v : ℤ × ℤ) (h : ∀ w : ℤ × ℤ, A ^ (2 * det v w) = 1) :
    torusThreaded R A v ∈ Subalgebra.center R (SkeinAlgebra Surface.torusOrientation R A) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  have hle : Algebra.adjoin R ({torusThreaded R A (0, 1), torusThreaded R A (1, 0),
      torusThreaded R A (1, 1)} : Set (SkeinAlgebra Surface.torusOrientation R A)) ≤
        Subalgebra.centralizer R {torusThreaded R A v} := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl | rfl) <;>
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact torusThreaded_mul_comm_of_zpow_eq_one R A v _ (h _)
  have hx : x ∈ Subalgebra.centralizer R
      ({torusThreaded R A v} : Set (SkeinAlgebra Surface.torusOrientation R A)) :=
    hle (by rw [adjoin_torusThreaded_eq_top]; exact Algebra.mem_top)
  exact ((Subalgebra.mem_centralizer_iff R).1 hx _ rfl).symm

/-- At `A ^ 4 = 1` the threaded element of a pair of even integers is central in the skein
algebra of the torus. -/
theorem torusThreaded_mem_center_of_even (hA : (A : R) ^ 4 = 1) {v : ℤ × ℤ} (h1 : Even v.1)
    (h2 : Even v.2) :
    torusThreaded R A v ∈ Subalgebra.center R (SkeinAlgebra Surface.torusOrientation R A) := by
  have hA' : A ^ 4 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hA, Units.val_one])
  refine torusThreaded_mem_center R A v fun w => ?_
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hd : 2 * det v w = 4 * (a * w.2 - b * w.1) := by
    simp only [det, ha, hb]
    ring
  rw [hd, zpow_mul, zpow_ofNat, hA', one_zpow]

/-- The square of the class of a curve of the torus is the threaded element of the doubled
slope, plus two. -/
theorem sq_curveClass_torusCurve_eq {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    curveClass Surface.torusOrientation R A (torusCurve u.1 u.2) ^ 2 =
      torusThreaded R A ((2 : ℤ) • u) + (2 : R) • 1 := by
  have e2 : (2 : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) =
      (2 : R) • 1 := by
    rw [Algebra.smul_def, mul_one, map_ofNat]
  rw [torusThreaded_two_zsmul R A hu, ← e2, sub_add_cancel]

/-- Over a non-zero ring the class of the two parallel meridians of the torus is not a scalar
multiple of the unit of the skein algebra. -/
theorem curveClass_torus_two_meridians_notMem_span_one [Nontrivial R] :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∉
      Submodule.span R {(1 : SkeinAlgebra Surface.torusOrientation R A)} := by
  obtain ⟨c, hc1, hc⟩ := exists_coord_torusThreaded R A
  intro hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have hrep : IsRep ((2 : ℤ) • ((1 : ℤ), (0 : ℤ))) := Or.inl (by simp)
  rw [curveClass_torus_meridian_pair,
    sq_curveClass_torusCurve_eq R A (u := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left] at ha
  have h := congrArg (c ((2 : ℤ) • ((1 : ℤ), (0 : ℤ)))) ha
  rw [map_smul, hc1, smul_zero, map_add, map_smul, hc1, smul_zero, add_zero,
    hc _ _ hrep hrep, if_pos rfl] at h
  exact zero_ne_one h

/-- When `A ^ 2 ≠ 1` the classes of the meridian `Circle × {1}` and of the longitude
`{1} × Circle` of the torus do not commute in the skein algebra of the torus: their two products
are `A (1, 1)_T + A⁻¹ (1, -1)_T` and `A⁻¹ (1, 1)_T + A (1, -1)_T`. -/
theorem curveClass_torus_meridian_mul_longitude_ne (hA : (A : R) ^ 2 ≠ 1) :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = 1} *
        curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1} ≠
      curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1} *
        curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = 1} := by
  have hm : {p : Circle × Circle | p.2 = 1} = torusCurve 1 0 := by
    rw [torusCurve_one_left]
    simp
  have hl : {p : Circle × Circle | p.1 = 1} = torusCurve 0 1 := by
    rw [torusCurve_one_right]
    simp
  rw [hm, hl, ← torusThreaded_of_isCoprime R A (isCoprime_one_left : IsCoprime (1 : ℤ) 0),
    ← torusThreaded_of_isCoprime R A (isCoprime_one_right : IsCoprime (0 : ℤ) 1)]
  intro h
  obtain ⟨c, -, hc⟩ := exists_coord_torusThreaded R A
  have ht := torusThreaded_isThreadedFamily R A
  have h1 := ht.2.2 (1, 0) (0, 1)
  have h2 := ht.2.2 (0, 1) (1, 0)
  have d1 : det ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ)) = 1 := by simp [det]
  have d2 : det ((0 : ℤ), (1 : ℤ)) ((1 : ℤ), (0 : ℤ)) = -1 := by simp [det]
  have e1 : (((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) : ℤ × ℤ) = (1, 1) := by simp
  have e2 : (((1 : ℤ), (0 : ℤ)) - ((0 : ℤ), (1 : ℤ)) : ℤ × ℤ) = (1, -1) := by simp
  have e3 : (((0 : ℤ), (1 : ℤ)) + ((1 : ℤ), (0 : ℤ)) : ℤ × ℤ) = (1, 1) := by simp
  have e4 : (((0 : ℤ), (1 : ℤ)) - ((1 : ℤ), (0 : ℤ)) : ℤ × ℤ) = -(1, -1) := by simp
  rw [d1, e1, e2] at h1
  rw [d2, e3, e4, neg_neg, torusThreaded_neg] at h2
  rw [h1, h2] at h
  have r1 : IsRep ((1 : ℤ), (1 : ℤ)) := Or.inl one_pos
  have r2 : IsRep ((1 : ℤ), (-1 : ℤ)) := Or.inl one_pos
  have hne : ((1 : ℤ), (1 : ℤ)) ≠ (1, -1) := by simp
  have h3 := congrArg (c (1, 1)) h
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hc _ _ r1 r1, hc _ _ r1 r2,
    if_pos rfl, if_neg hne, smul_zero, add_zero, smul_zero, add_zero, smul_eq_mul, mul_one,
    smul_eq_mul, mul_one, zp_one, zp_neg_one] at h3
  apply hA
  calc (A : R) ^ 2 = (A : R) * ((A⁻¹ : Rˣ) : R) := by rw [← h3, sq]
    _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

end ProductToSum

/-- A homomorphism of algebras that fixes `c` fixes `T_n (c)`, and one that sends `c` to `-c`
multiplies `T_n (c)` by `(-1) ^ n`, for the skein-normalised Chebyshev polynomials `T_n`. -/
theorem map_aeval_chebyshev_of_map_eq {R K : Type*} [CommRing R] [Ring K] [Algebra R K]
    (τ : K →ₐ[R] K) (c : K) (n : ℕ) :
    (τ c = c → τ (aeval c (Chebyshev.C R n)) = aeval c (Chebyshev.C R n)) ∧
      (τ c = -c → τ (aeval c (Chebyshev.C R n)) = (-1) ^ n * aeval c (Chebyshev.C R n)) := by
  refine ⟨fun h => by rw [← aeval_algHom_apply, h], fun h => ?_⟩
  have e : aeval (-c) (Chebyshev.C R n) = aeval c ((Chebyshev.C R n).comp (-X)) := by
    rw [aeval_comp, map_neg, aeval_X]
  rw [← aeval_algHom_apply, h, e, Chebyshev.C_comp_neg_X, map_mul, map_pow, map_neg, map_one]

namespace TorusEven

open TorusProductToSum

/-- The coordinate of the first factor of the torus is a continuous complex function. -/
theorem continuous_fst_coe : Continuous fun p : Circle × Circle => ((p.1 : Circle) : ℂ) :=
  continuous_subtype_val.comp continuous_fst

/-- The sign of a simple closed curve of the torus for the coordinate of the first factor is
`1` if the curve winds an even number of times around the first factor, and `-1` otherwise. -/
theorem pieceSign_range_fst (γ : C(Circle, Circle × Circle)) (hγ : Injective γ) :
    (Even (Circle.degree (ContinuousMap.fst.comp γ)) →
        pieceSign (fun p : Circle × Circle => ((p.1 : Circle) : ℂ)) (range γ) = 1) ∧
      (¬ Even (Circle.degree (ContinuousMap.fst.comp γ)) →
        pieceSign (fun p : Circle × Circle => ((p.1 : Circle) : ℂ)) (range γ) = -1) := by
  have h := hasSqrtOn_range_iff_even_degree ContinuousMap.fst γ hγ
  exact ⟨fun he => pieceSign_of_hasSqrtOn (h.2 he),
    fun he => pieceSign_of_not_hasSqrtOn fun hs => he (h.1 hs)⟩

/-- A framed link of the thickened torus whose underlying set is the product of an even diagram
with the segment of heights `[-1, 1]` has sign `1` for the coordinate of the first factor: an
even number of its components wind an odd number of times around the first factor. -/
theorem sqrtSign_fst_eq_one_of_isEvenDiagram {α : Set (Circle × Circle)}
    (hα : Surface.IsEvenDiagram α)
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
    (hL : (L : Set ((Circle × Circle) × ℝ)) = α ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => ((p.1.1 : Circle) : ℂ)) = 1 := by
  obtain ⟨⟨n, c, hc, hdisj, rfl⟩, heven⟩ := hα
  choose γ₀ hγ₀ using fun i => (hc i).1
  let γ : Fin n → C(Circle, Circle × Circle) := fun i => ⟨γ₀ i, (hγ₀ i).1.continuous⟩
  have hr : ∀ i, range (γ i) = c i := fun i => (hγ₀ i).2
  have hinj : ∀ i, Injective (γ i) := fun i => (hγ₀ i).1.injective
  have hdisj' : Pairwise (onFun Disjoint fun i => range (γ i)) := fun i j hij => by
    show Disjoint (range (γ i)) (range (γ j))
    rw [hr i, hr j]
    exact hdisj hij
  have hU : (⋃ i, range (γ i)) = ⋃ i, c i := iUnion_congr hr
  obtain ⟨m, hm, hgi⟩ := heven _ Surface.isSimpleClosedCurve_torus_longitude
  rw [← hU] at hgi hL
  have hsum :=
    Surface.TorusEven.even_sum_degree_fst_of_even_geometricIntersection hinj hdisj' hm hgi
  rw [FramedLink.sqrtSign_eq_prod_range (fun p : Circle × Circle => ((p.1 : Circle) : ℂ))
    hdisj' L hL, prod_sign_eq_one_of_even_sum Finset.univ
      (fun i => Circle.degree (ContinuousMap.fst.comp (γ i))) _
      fun i _ => pieceSign_range_fst (γ i) (hinj i), if_pos hsum]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The sign twist of the skein algebra of the torus for the coordinate of a factor: of the
first factor for `k = 0` and of the second for `k = 1`. -/
def twist (k : Fin 2) : SkeinAlgebra Surface.torusOrientation R A →ₐ[R]
    SkeinAlgebra Surface.torusOrientation R A :=
  if k = 0 then
    SkeinAlgebra.sqrtSignTwist Surface.torusOrientation R A
      (fun p : Circle × Circle => ((p.1 : Circle) : ℂ)) continuous_fst_coe
      fun p => Circle.coe_ne_zero p.1
  else
    SkeinAlgebra.sqrtSignTwist Surface.torusOrientation R A
      (fun p : Circle × Circle => ((p.2 : Circle) : ℂ)) continuous_snd_coe
      fun p => Circle.coe_ne_zero p.2

/-- The sign twist of the `k`-th factor multiplies the class of a subset `C` of the torus by the
sign, for the coordinate of that factor, of the framed link that the skein algebra attaches to
`C`: the link with underlying set `C × [-1, 1]` if there is one, and the empty link otherwise. -/
theorem twist_curveClass_of_sqrtSign (k : Fin 2) (C : Set (Circle × Circle))
    (s : ℤ)
    (h : (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (C ×ˢ Icc (-1 : ℝ) 1)).sqrtSign
          (fun p : (Circle × Circle) × ℝ =>
            if k = 0 then ((p.1.1 : Circle) : ℂ) else ((p.1.2 : Circle) : ℂ)) = s) :
    twist R A k (curveClass Surface.torusOrientation R A C) =
      (s : R) • curveClass Surface.torusOrientation R A C := by
  rw [curveClass_of_boundaryless]
  unfold twist
  by_cases hk : k = 0
  · rw [if_pos hk, SkeinAlgebra.sqrtSignTwist_mk]
    simp only [hk, if_true] at h
    rw [h]
  · rw [if_neg hk, SkeinAlgebra.sqrtSignTwist_mk]
    simp only [hk, if_false] at h
    rw [h]

/-- **The sign twists fix the even skeins of the torus.** -/
theorem twist_eq_self_of_mem_evenSubmodule (k : Fin 2)
    {x : SkeinAlgebra Surface.torusOrientation R A}
    (hx : x ∈ evenSubmodule Surface.torusOrientation R A) : twist R A k x = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨α, hα, rfl⟩
    rw [twist_curveClass_of_sqrtSign R A k α 1, Int.cast_one, one_smul]
    by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ),
        IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ α ×ˢ Icc (-1 : ℝ) 1 = bandSet b
    · by_cases hk : k = 0
      · simp only [hk, if_true]
        exact sqrtSign_fst_eq_one_of_isEvenDiagram hα _ (FramedLink.coe_ofSet h)
      · simp only [hk, if_false]
        exact sqrtSign_eq_one_of_isEvenDiagram hα _ (FramedLink.coe_ofSet h)
    · have e : FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (α ×ˢ Icc (-1 : ℝ) 1) =
          ∅ := by
        unfold FramedLink.ofSet
        rw [dif_neg h]
      rw [e, FramedLink.sqrtSign_empty]
  · rw [map_zero]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro r x _ hx
    rw [map_smul, hx]

/-- The winding number around the `k`-th factor of the pair `v`: its first entry for `k = 0` and
its second for `k = 1`. -/
def entry (k : Fin 2) (v : ℤ × ℤ) : ℤ := if k = 0 then v.1 else v.2

/-- The sign twist of the `k`-th factor multiplies the class of the curve of coprime slope
`(p, q)` of the torus by `1` if the curve winds an even number of times around the factor, and
by `-1` otherwise. -/
theorem twist_curveClass_torusCurve (k : Fin 2) {p q : ℤ} (h : IsCoprime p q) :
    (Even (entry k (p, q)) →
        twist R A k (curveClass Surface.torusOrientation R A (torusCurve p q)) =
          curveClass Surface.torusOrientation R A (torusCurve p q)) ∧
      (¬ Even (entry k (p, q)) →
        twist R A k (curveClass Surface.torusOrientation R A (torusCurve p q)) =
          -curveClass Surface.torusOrientation R A (torusCurve p q)) := by
  let γ : Fin 1 → C(Circle, Circle × Circle) := fun _ =>
    ⟨fun z => (z ^ p, z ^ q), (continuous_zpow p).prodMk (continuous_zpow q)⟩
  have hinj : Injective (γ 0) := (torusSlopeCurve p q h).injective
  have hcoe := coe_ofSet_torusCurve_prod_Icc h (by norm_num : (-1 : ℝ) < 1)
  have hL : ((FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (torusCurve p q ×ˢ Icc (-1 : ℝ) 1) :
        FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
          Set ((Circle × Circle) × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hcoe]
    show _ = (⋃ _ : Fin 1, range fun z : Circle => (z ^ p, z ^ q)) ×ˢ Icc (-1 : ℝ) 1
    rw [iUnion_const]
    rfl
  have e1 : ContinuousMap.fst.comp (γ 0) = ⟨fun z : Circle => z ^ p, continuous_zpow p⟩ := rfl
  have e2 : ContinuousMap.snd.comp (γ 0) = ⟨fun z : Circle => z ^ q, continuous_zpow q⟩ := rfl
  have hd : ∀ i j : Fin 1, i ≠ j → Disjoint (range (γ i)) (range (γ j)) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  by_cases hk : k = 0
  · have hs := FramedLink.sqrtSign_eq_prod_range
      (fun p : Circle × Circle => ((p.1 : Circle) : ℂ)) hd _ hL
    rw [Fin.prod_univ_one] at hs
    have hdeg : Circle.degree (ContinuousMap.fst.comp (γ 0)) = entry k (p, q) := by
      rw [e1, Circle.degree_zpow, entry, if_pos hk]
    refine ⟨fun he => ?_, fun he => ?_⟩
    · rw [twist_curveClass_of_sqrtSign R A k _ 1, Int.cast_one, one_smul]
      simp only [hk, if_true]
      rw [hs]
      exact (pieceSign_range_fst (γ 0) hinj).1 (hdeg ▸ he)
    · rw [twist_curveClass_of_sqrtSign R A k _ (-1), Int.cast_neg, Int.cast_one, neg_smul,
        one_smul]
      simp only [hk, if_true]
      rw [hs]
      exact (pieceSign_range_fst (γ 0) hinj).2 (hdeg ▸ he)
  · have hs := FramedLink.sqrtSign_eq_prod_range
      (fun p : Circle × Circle => ((p.2 : Circle) : ℂ)) hd _ hL
    rw [Fin.prod_univ_one] at hs
    have hdeg : Circle.degree (ContinuousMap.snd.comp (γ 0)) = entry k (p, q) := by
      rw [e2, Circle.degree_zpow, entry, if_neg hk]
    refine ⟨fun he => ?_, fun he => ?_⟩
    · rw [twist_curveClass_of_sqrtSign R A k _ 1, Int.cast_one, one_smul]
      simp only [hk, if_false]
      rw [hs]
      exact (pieceSign_range (γ 0) hinj).1 (hdeg ▸ he)
    · rw [twist_curveClass_of_sqrtSign R A k _ (-1), Int.cast_neg, Int.cast_one, neg_smul,
        one_smul]
      simp only [hk, if_false]
      rw [hs]
      exact (pieceSign_range (γ 0) hinj).2 (hdeg ▸ he)

set_option maxSynthPendingDepth 3 in
/-- **The sign twists on the threaded elements.**  The sign twist of the `k`-th factor fixes the
threaded element `(p, q)_T` of the skein algebra of the torus when the `k`-th entry of the pair
is even, and sends it to its negative when the entry is odd. -/
theorem twist_torusThreaded (k : Fin 2) (v : ℤ × ℤ) :
    (Even (entry k v) → twist R A k (torusThreaded R A v) = torusThreaded R A v) ∧
      (¬ Even (entry k v) → twist R A k (torusThreaded R A v) = -torusThreaded R A v) := by
  obtain ⟨n, u, hu, rfl⟩ := exists_eq_smul_primitive v
  have hent : entry k ((n : ℤ) • u) = n * entry k u := by
    unfold entry
    split_ifs <;> simp
  have hc := twist_curveClass_torusCurve R A k hu
  have hT := map_aeval_chebyshev_of_map_eq (twist R A k)
    (curveClass Surface.torusOrientation R A (torusCurve u.1 u.2)) n
  rw [torusThreaded_zsmul R A hu n, hent]
  by_cases hue : Even (entry k u)
  · exact ⟨fun _ => hT.1 (hc.1 hue), fun h => absurd (hue.mul_left _) h⟩
  · have hneg := hT.2 (hc.2 hue)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hn : Even n := by
        rcases Int.even_mul.1 h with h' | h'
        · exact (Int.even_coe_nat n).1 h'
        · exact absurd h' hue
      rw [hneg, hn.neg_one_pow, one_mul]
    · have hn : ¬ Even n := fun h' => h (((Int.even_coe_nat n).2 h').mul_right _)
      rw [hneg, (Nat.not_even_iff_odd.1 hn).neg_one_pow, neg_one_mul]

end TorusEven

open TorusEven TorusProductToSum in
/-- **The even skeins of the torus are central at the fourth roots of unity.**  Let `A ^ 4 = 1`
and let `2` be invertible in the ring of coefficients.  Then every element of the even skein
subspace of the torus commutes with every element of the skein algebra of the torus. -/
theorem evenSubmodule_torus_le_center (R : Type*) [CommRing R] (A : Rˣ) (hA : (A : R) ^ 4 = 1)
    (h2 : IsUnit (2 : R)) :
    evenSubmodule Surface.torusOrientation R A ≤
      Subalgebra.toSubmodule
        (Subalgebra.center R (SkeinAlgebra Surface.torusOrientation R A)) := by
  set Z := Subalgebra.center R (SkeinAlgebra Surface.torusOrientation R A) with hZ
  -- the composite of the two symmetrisations
  set Q : SkeinAlgebra Surface.torusOrientation R A →ₗ[R]
      SkeinAlgebra Surface.torusOrientation R A :=
    (LinearMap.id + (twist R A 0).toLinearMap) ∘ₗ (LinearMap.id + (twist R A 1).toLinearMap)
    with hQ
  have hQapp : ∀ y, Q y = (y + twist R A 1 y) + twist R A 0 (y + twist R A 1 y) := fun y => rfl
  -- its values are central
  have hQZ : ∀ y, Q y ∈ Z := by
    have hle : Submodule.map Q ⊤ ≤ Subalgebra.toSubmodule Z := by
      rw [← span_repFamily_torusThreaded_eq_top R A (span_curveClass_torus_eq_top R A),
        Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule]
      rcases o with _ | ⟨v, hv⟩
      · show Q 1 ∈ Z
        rw [hQapp, map_one, map_add, map_one]
        exact add_mem (add_mem (one_mem _) (one_mem _)) (add_mem (one_mem _) (one_mem _))
      · show Q (torusThreaded R A v) ∈ Z
        rw [hQapp]
        by_cases h1 : Even (entry 1 v)
        · rw [(twist_torusThreaded R A 1 v).1 h1, map_add]
          by_cases h0 : Even (entry 0 v)
          · rw [(twist_torusThreaded R A 0 v).1 h0]
            have hc : torusThreaded R A v ∈ Z :=
              torusThreaded_mem_center_of_even R A hA (by simpa [entry] using h0)
                (by simpa [entry] using h1)
            exact add_mem (add_mem hc hc) (add_mem hc hc)
          · rw [(twist_torusThreaded R A 0 v).2 h0]
            have e : torusThreaded R A v + torusThreaded R A v +
                (-torusThreaded R A v + -torusThreaded R A v) = 0 := by abel
            rw [e]
            exact zero_mem _
        · rw [(twist_torusThreaded R A 1 v).2 h1, add_neg_cancel, map_zero, add_zero]
          exact zero_mem _
    exact fun y => hle ⟨y, Submodule.mem_top, rfl⟩
  intro x hx
  have h0 := twist_eq_self_of_mem_evenSubmodule R A 0 hx
  have h1 := twist_eq_self_of_mem_evenSubmodule R A 1 hx
  have h4 : Q x = (2 : R) • (2 : R) • x := by
    rw [hQapp, h1, map_add, h0, two_smul, two_smul]
  obtain ⟨u, hu⟩ := h2
  have e : ((u⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * (u : R) * (u : R) = 1 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc ((u⁻¹ : Rˣ) : R) (u : R) (u : R), Units.inv_mul,
      one_mul, Units.inv_mul]
  have hx' : x = ((u⁻¹ : Rˣ) : R) • ((u⁻¹ : Rˣ) : R) • Q x := by
    rw [h4, ← hu, smul_smul, smul_smul, smul_smul, e, one_smul]
  rw [hx', Subalgebra.mem_toSubmodule]
  exact Z.smul_mem (Z.smul_mem (hQZ x) _) _

/-- When `A ^ 4 = 1`, `A ^ 2 ≠ 1` and `2` is invertible, the class of the meridian
`Circle × {1}` of the torus is not an even skein: it does not commute with the class of the
longitude, and the even skeins of the torus are central. -/
theorem curveClass_torus_meridian_notMem_evenSubmodule (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 = 1) (hA2 : (A : R) ^ 2 ≠ 1) (h2 : IsUnit (2 : R)) :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = 1} ∉
      evenSubmodule Surface.torusOrientation R A := fun h => by
  have hc := evenSubmodule_torus_le_center R A hA h2 h
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff] at hc
  exact curveClass_torus_meridian_mul_longitude_ne R A hA2 (hc _).symm

end Skein
