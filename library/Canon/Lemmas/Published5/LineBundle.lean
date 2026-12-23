/-
Complex conjugations of the functions on the supermanifold of a complex line bundle.
-/
import Canon.Lemmas.Published5.BundleReversal
import Canon.Lemmas.Published5.RealForm
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Conjugations on the supermanifold of a complex line bundle

The functions on a supermanifold that is the complexification of a real one have a complex
conjugation.  On the supermanifold of a line bundle it multiplies a section without zeros by a
function without zeros.

## Main results

* `Published5.LineBundle.exists_conjugate_eq`: the factor of a section without zeros.
* `Published5.LineBundle.mul_eq_conj_mul`: how it depends on the section.
-/

open Complex Set TopologicalSpace Module
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Published5.LineBundle

open BundleReversal RealForm SmoothExterior

universe u

variable {p m : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin p)) X]
  {P : X → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)}

/-- An element of the exterior algebra of a line in `ℂ^m`. -/
theorem exists_eq_add {Q : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)} (hQ : Q * Q = Q)
    (h1 : finrank ℂ (LinearMap.range Q.toLinearMap) = 1) {w : ExteriorAlgebra ℂ (Fin m → ℂ)}
    (hw : ExteriorAlgebra.map Q.toLinearMap w = w) :
    ∃ c v, Q v = v ∧ w = algebraMap ℂ _ c + ExteriorAlgebra.ι ℂ v := by
  obtain ⟨F, K, hKF, hFK⟩ := exists_factorization hQ h1
  obtain ⟨c, v, hv⟩ := exists_eq_algebraMap_add_ι (ExteriorAlgebra.map K.toLinearMap w)
  refine ⟨c, F v, ?_, ?_⟩
  · rw [← hFK]
    exact congrArg F (DFunLike.congr_fun hKF v)
  · rw [← hw, ← hFK, ← map_map, hv, map_add, AlgHom.commutes, ExteriorAlgebra.map_apply_ι]
    rfl

theorem algebraMapInv_ι (v : Fin m → ℂ) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ v) = 0 :=
  ExteriorAlgebra.lift_ι_apply _ _ _ v

/-- The numerical part of a section. -/
def body {U : Opens X} (a : exteriorSections (p := p) P U) (y : U) : ℂ :=
  ExteriorAlgebra.algebraMapInv (a.1 y)

/-- The functions as sections of the exterior algebra. -/
def scalar {U : Opens X} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ g) : exteriorSections (p := p) P U :=
  ⟨fun y => algebraMap ℂ _ (g y), algebraMap_mem hg, fun _ => AlgHom.commutes _ _⟩

theorem contMDiff_body {U : Opens X} (a : exteriorSections (p := p) P U) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ (body a) :=
  contMDiff_apply a.2.1 ExteriorAlgebra.algebraMapInv.toLinearMap

/-- A section with numerical part without zeros is invertible. -/
theorem isUnit_of_body_ne_zero (hP : ∀ x, P x * P x = P x)
    (h1 : ∀ x, finrank ℂ (LinearMap.range (P x).toLinearMap) = 1) {U : Opens X}
    (a : exteriorSections (p := p) P U) (ha : ∀ y, body a y ≠ 0) : IsUnit a := by
  have hb := contMDiff_body a
  have hi : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ fun y => (body a y)⁻¹ :=
    fun y => ContDiffAt.comp_contMDiffAt (contDiffAt_inv ℝ (ha y)) (hb y)
  have hu : IsUnit (scalar (P := P) (body a) hb) := ⟨⟨scalar (body a) hb, scalar _ hi,
    Subtype.ext (funext fun y => by
      change algebraMap ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) (body a y) * algebraMap ℂ _ _ = 1
      rw [← map_mul, mul_inv_cancel₀ (ha y), map_one]),
    Subtype.ext (funext fun y => by
      change algebraMap ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) _ * algebraMap ℂ _ (body a y) = 1
      rw [← map_mul, inv_mul_cancel₀ (ha y), map_one])⟩, rfl⟩
  have hn : IsNilpotent (a - scalar (body a) hb) := ⟨2, Subtype.ext (funext fun y => by
    obtain ⟨c, v, -, h⟩ := exists_eq_add (hP y) (h1 y) (a.2.2 y)
    have hc : body a y = c := by
      rw [body, h, map_add, AlgHom.commutes, algebraMapInv_ι, add_zero]
      rfl
    change (a.1 y - algebraMap ℂ _ (body a y)) ^ 2 = 0
    rw [hc, h, add_sub_cancel_left, pow_two, ExteriorAlgebra.ι_sq_zero])⟩
  have := hn.isUnit_add_left_of_commute hu (Subtype.ext (funext fun y =>
    (Algebra.commutes (body a y) _).symm))
  rwa [add_sub_cancel] at this

theorem body_eq_zero_or_isUnit (hP : ∀ x, P x * P x = P x)
    (h1 : ∀ x, finrank ℂ (LinearMap.range (P x).toLinearMap) = 1) {U : Opens X}
    (a : exteriorSections (p := p) P U) (y : U) (ha : body a y ≠ 0) :
    ∃ (V : Opens X) (h : V ≤ U), y.1 ∈ V ∧ IsUnit (restrict (P := P) h a) := by
  let V : Opens X := ⟨Subtype.val '' {z : U | body a z ≠ 0}, U.2.isOpenMap_subtype_val _
    (isOpen_ne_fun (contMDiff_body a).continuous continuous_const)⟩
  have hV : V ≤ U := by rintro _ ⟨z, -, rfl⟩; exact z.2
  refine ⟨V, hV, ⟨y, ha, rfl⟩, isUnit_of_body_ne_zero hP h1 _ fun z => ?_⟩
  obtain ⟨w, hw, hwz⟩ := z.2
  have : Opens.inclusion hV z = w := Subtype.ext hwz.symm
  change ExteriorAlgebra.algebraMapInv (a.1 (Opens.inclusion hV z)) ≠ 0
  rw [this]
  exact hw

variable {U : Opens X}

/-- The sections of the bundle as odd functions. -/
def odd (s : U → Fin m → ℂ)
    (hs : ∀ j, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ fun y => s y j)
    (hPs : ∀ y : U, P y (s y) = s y) : exteriorSections (p := p) P U :=
  ⟨fun y => ExteriorAlgebra.ι ℂ (s y), ι_mem hs, fun y =>
    (ExteriorAlgebra.map_apply_ι _ _).trans (congrArg _ (hPs y))⟩

theorem parity_odd (s : U → Fin m → ℂ) (hs) (hPs : ∀ y : U, P y (s y) = s y) :
    parity (p := p) P U (odd s hs hPs) = -odd s hs hPs :=
  Subtype.ext (funext fun _ => CliffordAlgebra.involute_ι _)

/-- An odd function is a multiple of a section without zeros. -/
theorem exists_eq_scalar_mul (hP : ∀ x, P x * P x = P x)
    (h1 : ∀ x, finrank ℂ (LinearMap.range (P x).toLinearMap) = 1) (s : U → Fin m → ℂ) (hs)
    (hPs : ∀ y : U, P y (s y) = s y) (j : Fin m) (hj : ∀ y, s y j ≠ 0)
    (a : exteriorSections (p := p) P U) (ha : parity P U a = -a) :
    ∃ g hg, a = scalar g hg * odd s hs hPs := by
  let l : ExteriorAlgebra ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj j ∘ₗ ExteriorAlgebra.ιInv
  have hl : ∀ v, l (ExteriorAlgebra.ι ℂ v) = v j := fun v =>
    congrFun (ExteriorAlgebra.ι_leftInverse v) j
  have hi : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ fun y => (s y j)⁻¹ :=
    fun y => ContDiffAt.comp_contMDiffAt (contDiffAt_inv ℝ (hj y)) (hs j y)
  refine ⟨fun y => l (a.1 y) * (s y j)⁻¹, mul_contMDiff (contMDiff_apply a.2.1 l) hi,
    Subtype.ext (funext fun y => ?_)⟩
  obtain ⟨c, v, hv, h⟩ := exists_eq_add (hP y) (h1 y) (a.2.2 y)
  have h' : CliffordAlgebra.involute (a.1 y) = -a.1 y := congrFun (congrArg Subtype.val ha) y
  have hc : c = 0 := by
    have h2 := congrArg ExteriorAlgebra.algebraMapInv h'
    rw [h, map_add, AlgHom.commutes, show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v) = _ from
      CliffordAlgebra.involute_ι v, map_add, map_neg, map_neg, map_add, algebraMapInv_ι,
      AlgHom.commutes, neg_zero, add_zero] at h2
    exact self_eq_neg.1 h2
  rw [hc, map_zero, zero_add] at h
  let R := LinearMap.range (P y).toLinearMap
  obtain ⟨d, hd⟩ := (finrank_eq_one_iff_of_nonzero' (⟨s y, s y, hPs y⟩ : R)
    fun h0 => hj y (congrFun (congrArg Subtype.val h0) j)).1 (h1 y) ⟨v, v, hv⟩
  have hd' : d • s y = v := congrArg Subtype.val hd
  change a.1 y = algebraMap ℂ _ (l (a.1 y) * (s y j)⁻¹) * ExteriorAlgebra.ι ℂ (s y)
  rw [h, hl, ← hd', Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ (hj y), mul_one,
    map_smul, Algebra.smul_def]

/-- An even function is an ordinary function. -/
theorem eq_scalar_of_parity_eq (hP : ∀ x, P x * P x = P x)
    (h1 : ∀ x, finrank ℂ (LinearMap.range (P x).toLinearMap) = 1)
    (a : exteriorSections (p := p) P U) (ha : parity P U a = a) :
    a = scalar (body a) (contMDiff_body a) := Subtype.ext (funext fun y => by
  obtain ⟨c, v, hv, h⟩ := exists_eq_add (hP y) (h1 y) (a.2.2 y)
  have h' : CliffordAlgebra.involute (a.1 y) = a.1 y := congrFun (congrArg Subtype.val ha) y
  have hv0 : v = 0 := by
    have h2 := congrArg ExteriorAlgebra.ιInv h'
    rw [h, map_add, AlgHom.commutes, show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v) = _ from
      CliffordAlgebra.involute_ι v, map_add, map_neg, map_add] at h2
    have h3 : ExteriorAlgebra.ιInv (ExteriorAlgebra.ι ℂ v) = v := ExteriorAlgebra.ι_leftInverse v
    have h4 := add_left_cancel h2
    rw [h3] at h4
    exact self_eq_neg.1 h4.symm
  rw [hv0, map_zero, add_zero] at h
  change a.1 y = algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (a.1 y))
  rw [h, AlgHom.commutes]
  rfl)

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] [T2Space X] [SecondCountableTopology X]
  {hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) ∞ P}
  {hP : ∀ x, P x * P x = P x} {h1 : ∀ x, finrank ℂ (LinearMap.range (P x).toLinearMap) = 1}
  (σ : Conjugation (reversal hs hP h1))

/-- The conjugation of the sections of the exterior algebra. -/
def conjugate (U : Opens X) : exteriorSections (p := p) P U →+* exteriorSections (p := p) P U :=
  (σ.map U).toRingHom

theorem conjugate_restrict {V : Opens X} (h : U ≤ V) (a : exteriorSections (p := p) P V) :
    conjugate σ U (restrict h a) = restrict h (conjugate σ V a) :=
  σ.map_restrict h a

theorem conjugate_algebraMap (c : ℂ) :
    conjugate σ U (algebraMap ℂ _ c) = algebraMap ℂ _ (conj c) :=
  (σ.map_restrict (le_top : U ≤ ⊤) _).trans
    (congrArg (restrict (P := P) le_top) (σ.map_constants c))

theorem conjugate_parity (a : exteriorSections (p := p) P U) :
    conjugate σ U (parity P U a) = parity P U (conjugate σ U a) :=
  σ.map_parity U a

theorem conjugate_conjugate (a : exteriorSections (p := p) P U) :
    conjugate σ U (conjugate σ U a) = a :=
  σ.map_map U a

/-- A conjugation conjugates the values of functions. -/
theorem body_conjugate (a : exteriorSections (p := p) P U) (y : U) :
    body (conjugate σ U a) y = conj (body a y) := by
  by_contra h
  let b := a - algebraMap ℂ _ (body a y)
  have hb : body b y = 0 := by
    change ExteriorAlgebra.algebraMapInv (a.1 y - algebraMap ℂ _ (body a y)) = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  have hσb : body (conjugate σ U b) y ≠ 0 := by
    rw [show conjugate σ U b = conjugate σ U a - algebraMap ℂ _ (conj (body a y)) by
      rw [map_sub, conjugate_algebraMap]]
    change ExteriorAlgebra.algebraMapInv
      ((conjugate σ U a).1 y - algebraMap ℂ _ (conj (body a y))) ≠ 0
    rw [map_sub, AlgHom.commutes]
    exact sub_ne_zero.2 h
  obtain ⟨V, hV, hy, hu⟩ := body_eq_zero_or_isUnit hP h1 _ y hσb
  have h2 := hu.map (conjugate σ V)
  rw [conjugate_restrict, conjugate_conjugate] at h2
  let ev : exteriorSections (p := p) P V →+* ℂ :=
    (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := Fin m → ℂ)).toRingHom.comp
      ((Pi.evalRingHom (fun _ : V => ExteriorAlgebra ℂ (Fin m → ℂ)) ⟨y.1, hy⟩).comp
        (exteriorSections (p := p) P V).val.toRingHom)
  exact (h2.map ev).ne_zero hb

/-- A conjugation multiplies a section without zeros by a function without zeros. -/
theorem exists_conjugate_eq (s : U → Fin m → ℂ) (hs) (hPs : ∀ y : U, P y (s y) = s y) (j : Fin m)
    (hj : ∀ y, s y j ≠ 0) :
    ∃ g hg, conjugate σ U (odd s hs hPs) = scalar g hg * odd s hs hPs ∧ ∀ y, g y ≠ 0 := by
  obtain ⟨g, hg, h⟩ := LineBundle.exists_eq_scalar_mul hP h1 s hs hPs j hj
    (conjugate σ U (odd s hs hPs)) (by rw [← conjugate_parity, parity_odd, map_neg])
  refine ⟨g, hg, h, fun y hy => hj y ?_⟩
  have h2 := conjugate_conjugate σ (odd s hs hPs)
  rw [h, map_mul, h] at h2
  have h3 : (conjugate σ U (scalar g hg)).1 y * (algebraMap ℂ _ (g y) * ExteriorAlgebra.ι ℂ (s y)) =
      ExteriorAlgebra.ι ℂ (s y) := congrFun (congrArg Subtype.val h2) y
  rw [hy, map_zero, zero_mul, mul_zero] at h3
  have h4 := congrArg ExteriorAlgebra.ιInv h3
  rw [map_zero, show ExteriorAlgebra.ιInv (ExteriorAlgebra.ι ℂ (s y)) = s y from
    ExteriorAlgebra.ι_leftInverse (s y)] at h4
  rw [← h4, Pi.zero_apply]

/-- The factors of two sections on a common domain. -/
theorem mul_eq_conj_mul {V : Opens X} {s : U → Fin m → ℂ} {hs} {hPs : ∀ y : U, P y (s y) = s y}
    {t : V → Fin m → ℂ} {ht} {hPt : ∀ y : V, P y (t y) = t y} {g hg} {k hk}
    (hσs : conjugate σ U (odd s hs hPs) = scalar g hg * odd s hs hPs)
    (hσt : conjugate σ V (odd t ht hPt) = scalar k hk * odd t ht hPt)
    {W : Opens X} (hU : W ≤ U) (hV : W ≤ V) {h : W → ℂ}
    (hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ h)
    (hst : ∀ y : W, t ⟨y, hV y.2⟩ = h y • s ⟨y, hU y.2⟩) (y : W) (hy : s ⟨y, hU y.2⟩ ≠ 0) :
    k ⟨y, hV y.2⟩ * h y = conj (h y) * g ⟨y, hU y.2⟩ := by
  have e1 : restrict hV (odd t ht hPt) = scalar h hh * restrict hU (odd s hs hPs) :=
    Subtype.ext (funext fun y => by
      change ExteriorAlgebra.ι ℂ (t ⟨y, hV y.2⟩) = algebraMap ℂ _ (h y) *
        ExteriorAlgebra.ι ℂ (s ⟨y, hU y.2⟩)
      rw [hst, map_smul, Algebra.smul_def])
  have e2 : restrict hV (conjugate σ V (odd t ht hPt)) =
      conjugate σ W (scalar h hh) * restrict hU (conjugate σ U (odd s hs hPs)) := by
    rw [← conjugate_restrict, e1, (conjugate σ W).map_mul, conjugate_restrict]
  rw [hσt, hσs, eq_scalar_of_parity_eq hP h1 (conjugate σ W (scalar h hh))
    ((conjugate_parity σ _).symm.trans (congrArg _ (Subtype.ext (funext
      fun y => AlgHom.commutes _ _))))] at e2
  have e3 : algebraMap ℂ _ (k ⟨y, hV y.2⟩) * ExteriorAlgebra.ι ℂ (t ⟨y, hV y.2⟩) =
      algebraMap ℂ _ (body (conjugate σ W (scalar h hh)) y) * (algebraMap ℂ _ (g ⟨y, hU y.2⟩) *
        ExteriorAlgebra.ι ℂ (s ⟨y, hU y.2⟩)) := congrFun (congrArg Subtype.val e2) y
  have e4 : body (scalar (P := P) h hh) y = h y := AlgHom.commutes _ _
  rw [body_conjugate, e4, hst, ← mul_assoc, ← map_mul, ← Algebra.smul_def, ← Algebra.smul_def,
    ← map_smul, ← map_smul, smul_smul] at e3
  exact smul_left_injective ℂ hy ((ExteriorAlgebra.ι_inj ℂ _ _).1 e3)

end Published5.LineBundle
