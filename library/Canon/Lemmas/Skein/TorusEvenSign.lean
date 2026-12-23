/-
A curve of the torus whose class is not an even skein.
-/
import Canon.Skein.Even
import Canon.Skein.Torus
import Canon.Surface.Torus
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.SqrtSignCurves
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.TorusEvenDegree

/-!
# The class of a curve of the torus which is not an even skein

On the torus `Circle × Circle` the coordinate `w` of the second factor is a function without
zeros.  Along a closed curve it has a continuous square root exactly when the curve winds an even
number of times around the second factor.  The sign character of the skein algebra for this
function (`Skein.SkeinAlgebra.sqrtSignChar`, at a parameter with `A + A⁻¹ = 1`) sends the class of
a vertical band over a system of disjoint curves to `(-1) ^ k`, where `k` is the number of curves
with an odd winding number.  It is `1` on every even diagram, since the winding numbers of an
even diagram have an even sum (`Surface.TorusEven.even_sum_degree_of_even_geometricIntersection`),
and `-1` on the curve `{1} × Circle`.  So the class of this curve is not an even skein when
`2 ≠ 0` in the ring of coefficients.

## Main results

* `Skein.TorusEven.sqrtSign_eq_one_of_isEvenDiagram`: the vertical link over an even diagram of
  the torus has sign `1` for the coordinate of the second factor.
* `Skein.TorusEven.curveClass_longitude_notMem_evenSubmodule`: the class of the longitude
  `{1} × Circle` is not an even skein of the torus, when `A + A⁻¹ = 1` and `2 ≠ 0`;
  `curveClass_longitude_notMem_evenSubmodule_of_algebra`: the same when this holds in an algebra
  over the ring of coefficients; `curveClass_longitude_notMem_evenSubmodule_laurent`: over
  Laurent polynomials with integer coefficients, at `A = T`.
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]

/-- A product of signs `1` and `-1`, the `i`-th being `1` exactly when the integer `d i` is
even, is `1` when the sum of the integers is even. -/
theorem prod_sign_eq_one_of_even_sum {ι : Type*} (s : Finset ι) (d σ : ι → ℤ)
    (hσ : ∀ i ∈ s, (Even (d i) → σ i = 1) ∧ (¬ Even (d i) → σ i = -1)) :
    ∏ i ∈ s, σ i = if Even (∑ i ∈ s, d i) then 1 else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ih fun i hi => hσ i (Finset.mem_insert_of_mem hi)]
    obtain ⟨h1, h2⟩ := hσ a (Finset.mem_insert_self a s)
    by_cases hda : Even (d a) <;> by_cases hs : Even (∑ i ∈ s, d i)
    · simp [h1 hda, hs, hda.add hs]
    · have : ¬ Even (d a + ∑ i ∈ s, d i) := fun h => hs ((Int.even_add.1 h).1 hda)
      simp [h1 hda, hs, this]
    · have : ¬ Even (d a + ∑ i ∈ s, d i) := fun h => hda ((Int.even_add.1 h).2 hs)
      simp [h2 hda, hs, this]
    · have : Even (d a + ∑ i ∈ s, d i) :=
        Int.even_add.2 ⟨fun h => absurd h hda, fun h => absurd h hs⟩
      simp [h2 hda, hs, this]

namespace TorusEven

/-- The coordinate of the second factor of the torus is a continuous complex function. -/
theorem continuous_snd_coe : Continuous fun p : Circle × Circle => ((p.2 : Circle) : ℂ) :=
  continuous_subtype_val.comp continuous_snd

/-- The sign of a simple closed curve of the torus for the coordinate of the second factor is
`1` if the curve winds an even number of times around the second factor, and `-1` otherwise. -/
theorem pieceSign_range (γ : C(Circle, Circle × Circle)) (hγ : Injective γ) :
    (Even (Circle.degree (ContinuousMap.snd.comp γ)) →
        pieceSign (fun p : Circle × Circle => ((p.2 : Circle) : ℂ)) (range γ) = 1) ∧
      (¬ Even (Circle.degree (ContinuousMap.snd.comp γ)) →
        pieceSign (fun p : Circle × Circle => ((p.2 : Circle) : ℂ)) (range γ) = -1) := by
  have h := hasSqrtOn_range_iff_even_degree ContinuousMap.snd γ hγ
  exact ⟨fun he => pieceSign_of_hasSqrtOn (h.2 he),
    fun he => pieceSign_of_not_hasSqrtOn fun hs => he (h.1 hs)⟩

/-- **Even diagrams of the torus have sign `1`.**  A framed link of the thickened torus whose
underlying set is the product of an even diagram with the segment of heights `[-1, 1]` has sign
`1` for the coordinate of the second factor: an even number of its components wind an odd number
of times around the second factor. -/
theorem sqrtSign_eq_one_of_isEvenDiagram {α : Set (Circle × Circle)}
    (hα : Surface.IsEvenDiagram α)
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
    (hL : (L : Set ((Circle × Circle) × ℝ)) = α ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => ((p.1.2 : Circle) : ℂ)) = 1 := by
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
  obtain ⟨m, hm, hgi⟩ := heven _ Surface.isSimpleClosedCurve_torus_meridian
  rw [← hU] at hgi hL
  have hsum := Surface.TorusEven.even_sum_degree_of_even_geometricIntersection hinj hdisj' hm hgi
  rw [FramedLink.sqrtSign_eq_prod_range (fun p : Circle × Circle => ((p.2 : Circle) : ℂ))
    hdisj' L hL, prod_sign_eq_one_of_even_sum Finset.univ
      (fun i => Circle.degree (ContinuousMap.snd.comp (γ i))) _
      fun i _ => pieceSign_range (γ i) (hinj i), if_pos hsum]

/-- The curve `{1} × Circle` of the torus winds once around the second factor: a framed link of
the thickened torus whose underlying set is the product of this curve with the segment of
heights `[-1, 1]` has sign `-1` for the coordinate of the second factor. -/
theorem sqrtSign_eq_neg_one_of_coe_eq_range_one
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
    (hL : (L : Set ((Circle × Circle) × ℝ)) =
      (range fun z : Circle => ((1 : Circle), z)) ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => ((p.1.2 : Circle) : ℂ)) = -1 := by
  let γ : Fin 1 → C(Circle, Circle × Circle) := fun _ => ⟨fun z => (1, z), by fun_prop⟩
  have hinj : Injective (γ 0) := fun z w h => congrArg Prod.snd h
  have hL' : (L : Set ((Circle × Circle) × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hL]
    show _ = (⋃ _ : Fin 1, range fun z : Circle => ((1 : Circle), z)) ×ˢ Icc (-1 : ℝ) 1
    rw [iUnion_const]
  rw [FramedLink.sqrtSign_eq_prod_range (fun p : Circle × Circle => ((p.2 : Circle) : ℂ))
    (fun i j hij => absurd (Subsingleton.elim i j) hij) L hL', Fin.prod_univ_one]
  refine (pieceSign_range (γ 0) hinj).2 ?_
  have e : ContinuousMap.snd.comp (γ 0) = ContinuousMap.id Circle := rfl
  rw [e, Circle.degree_id]
  decide

/-- The set of the points of the torus with first coordinate `1` is the curve `{1} × Circle`. -/
theorem setOf_fst_eq_one :
    {p : Circle × Circle | p.1 = 1} = range fun z : Circle => ((1 : Circle), z) := by
  ext ⟨z, w⟩
  simp [eq_comm]

/-- **A curve of the torus whose class is not an even skein.**  Let `A + A⁻¹ = 1` and `2 ≠ 0` in
the ring of coefficients.  The class of the longitude `{1} × Circle` in the skein algebra of the
torus is not an even skein: the sign character for the coordinate of the second factor is `1`
on the class of every even diagram, as is the sign character for the constant function `1`, and
the two characters differ on the class of the longitude. -/
theorem curveClass_longitude_notMem_evenSubmodule {R : Type*} [CommRing R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1} ∉
      evenSubmodule Surface.torusOrientation R A := by
  have hne : ∀ p : Circle × Circle, ((p.2 : Circle) : ℂ) ≠ 0 := fun p => Circle.coe_ne_zero p.2
  have hker : ∀ x ∈ evenSubmodule Surface.torusOrientation R A,
      SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
          (fun p : Circle × Circle => ((p.2 : Circle) : ℂ)) continuous_snd_coe hne hA x =
        SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
          (fun _ : Circle × Circle => (1 : ℂ)) continuous_const (fun _ => one_ne_zero) hA x := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, hα, rfl⟩
      rw [curveClass_of_boundaryless]
      rw [SkeinAlgebra.sqrtSignChar_mk, SkeinAlgebra.sqrtSignChar_mk, FramedLink.sqrtSign_one]
      congr 1
      by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ),
          IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ α ×ˢ Icc (-1 : ℝ) 1 = bandSet b
      · exact sqrtSign_eq_one_of_isEvenDiagram hα _ (FramedLink.coe_ofSet h)
      · have e : FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (α ×ˢ Icc (-1 : ℝ) 1) =
            ∅ := by
          unfold FramedLink.ofSet
          rw [dif_neg h]
        rw [e, FramedLink.sqrtSign_empty]
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro r x _ hx
      rw [map_smul, map_smul, hx]
  intro hmem
  have h := hker _ hmem
  have hcurve : torusCurve 0 1 = {p : Circle × Circle | p.1 = 1} := by
    rw [setOf_fst_eq_one]
    unfold torusCurve
    simp
  have hcoe := coe_ofSet_torusCurve_prod_Icc (p := 0) (q := 1) isCoprime_one_right
    (by norm_num : (-1 : ℝ) < 1)
  rw [hcurve, setOf_fst_eq_one] at hcoe
  rw [curveClass_of_boundaryless] at h
  rw [setOf_fst_eq_one, SkeinAlgebra.sqrtSignChar_mk, SkeinAlgebra.sqrtSignChar_mk,
    FramedLink.sqrtSign_one, sqrtSign_eq_neg_one_of_coe_eq_range_one _ hcoe] at h
  apply h2
  push_cast at h
  linear_combination -h

open TensorProduct in
/-- **The class of the longitude is not an even skein, by change of coefficients.**  Let the
ring of coefficients `R` have an algebra `R'` in which `2 ≠ 0` and the image of `A` satisfies
`A + A⁻¹ = 1` (for instance a quotient of `R` with these properties).  Then the class of the
longitude `{1} × Circle` in the skein algebra of the torus over `R` is not an even skein. -/
theorem curveClass_longitude_notMem_evenSubmodule_of_algebra {R : Type*} [CommRing R] (A : Rˣ)
    (R' : Type*) [CommRing R'] [Algebra R R']
    (hA : algebraMap R R' (A : R) + algebraMap R R' ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R') ≠ 0) :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1} ∉
      evenSubmodule Surface.torusOrientation R A := by
  set A' : R'ˣ := Units.map (algebraMap R R' : R →* R') A with hA'def
  have hA' : (A' : R') + ((A'⁻¹ : R'ˣ) : R') = 1 := by
    rw [hA'def, ← map_inv]
    exact hA
  -- the change of coefficients, on classes of curves and on even skeins
  have hφ : ∀ C : Set (Circle × Circle),
      SkeinModule.baseChangeEquiv (thickenedOrientation Surface.torusOrientation) R A R'
          (1 ⊗ₜ[R] curveClass Surface.torusOrientation R A C) =
        curveClass Surface.torusOrientation R' A' C := by
    intro C
    rw [curveClass_of_boundaryless, curveClass_of_boundaryless,
      SkeinModule.baseChangeEquiv_tmul_mk, one_smul]
  have hmem : ∀ x ∈ evenSubmodule Surface.torusOrientation R A,
      SkeinModule.baseChangeEquiv (thickenedOrientation Surface.torusOrientation) R A R'
        (1 ⊗ₜ[R] x) ∈ evenSubmodule Surface.torusOrientation R' A' := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, hα, rfl⟩
      rw [hφ]
      exact Submodule.subset_span ⟨α, hα, rfl⟩
    · rw [tmul_zero, map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [tmul_add, map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [tmul_smul, ← algebraMap_smul R' r ((1 : R') ⊗ₜ[R] x), map_smul]
      exact Submodule.smul_mem _ _ hx
  intro h
  have h' := hmem _ h
  rw [hφ] at h'
  exact curveClass_longitude_notMem_evenSubmodule A' hA' h2 h'

/-- **Over Laurent polynomials with integer coefficients**, at `A = T`, the class of the
longitude `{1} × Circle` in the skein algebra of the torus is not an even skein: the evaluation
at `T = 3` in the integers modulo `7` sends `A + A⁻¹` to `3 + 5 = 1`. -/
theorem curveClass_longitude_notMem_evenSubmodule_laurent (A : (LaurentPolynomial ℤ)ˣ)
    (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    curveClass Surface.torusOrientation (LaurentPolynomial ℤ) A {p : Circle × Circle | p.1 = 1} ∉
      evenSubmodule Surface.torusOrientation (LaurentPolynomial ℤ) A := by
  let u : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  let _ : Algebra (LaurentPolynomial ℤ) (ZMod 7) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 7)) u).toAlgebra
  refine curveClass_longitude_notMem_evenSubmodule_of_algebra A (ZMod 7) ?_ (by decide)
  have hu : Units.map (algebraMap (LaurentPolynomial ℤ) (ZMod 7) :
      LaurentPolynomial ℤ →* ZMod 7) A = u := by
    ext
    show LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 7)) u (A : LaurentPolynomial ℤ) = _
    rw [hA, LaurentPolynomial.eval₂_T, zpow_one]
  have h1 : algebraMap (LaurentPolynomial ℤ) (ZMod 7) (A : LaurentPolynomial ℤ) = 3 :=
    congrArg Units.val hu
  have h2 : algebraMap (LaurentPolynomial ℤ) (ZMod 7) ((A⁻¹ : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = 5 := by
    have h3 : algebraMap (LaurentPolynomial ℤ) (ZMod 7) ((A⁻¹ : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ) = ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) := by
      have := congrArg (fun v : (ZMod 7)ˣ => ((v⁻¹ : (ZMod 7)ˣ) : ZMod 7)) hu
      simpa [← map_inv] using this
    exact h3
  rw [h1, h2]
  decide

end TorusEven

end Skein
