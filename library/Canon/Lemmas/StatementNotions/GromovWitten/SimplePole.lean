import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.Coordinates
import Canon.Lemmas.FurtherNotions.StableMap.Criterion
import Canon.Lemmas.StatementNotions.GromovWitten.DegreeOne
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Functions with one simple pole on a curve

A function with one simple pole is a map of degree one to the projective line.

## Main results

* `StatementNotions.GromovWitten.exists_hom_of_mul_eq_one`: a function and its inverse, on two open
  parts that cover a scheme, are a map to the line.
* `StatementNotions.GromovWitten.isIso_of_simple_pole`: a map with one simple pole from an integral
  curve to the line is an isomorphism.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace GromovWitten MvPolynomial TensorProduct
open ClassicalLanglands (restrictFun restrictFun_restrictFun)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace StatementNotions.GromovWitten

/-- Functions on two open parts that agree on the common part are glued. -/
theorem exists_glued_function {X : Scheme.{u}} {U V : X.Opens} (a : Γ(X, U)) (b : Γ(X, V))
    (h : restrictFun (inf_le_left : U ⊓ V ≤ U) a = restrictFun (inf_le_right : U ⊓ V ≤ V) b) :
    ∃ c : Γ(X, U ⊔ V), restrictFun le_sup_left c = a ∧ restrictFun le_sup_right c = b :=
  ⟨(X.sheaf.objSupIsoProdEqLocus U V).inv ⟨(a, b), h⟩,
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst X.sheaf U V ⟨(a, b), h⟩,
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_snd X.sheaf U V ⟨(a, b), h⟩⟩

/-- Inverse functions on two open parts that cover a scheme, each invertible only on the common
part, are the coordinates of a map to the line. -/
theorem exists_hom_of_mul_eq_one {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (.of k))
    {U V : X.Opens} (hUV : U ⊔ V = ⊤) (b : Γ(X, U)) (w : Γ(X, V)) (hb : X.basicOpen b = U ⊓ V)
    (hw : X.basicOpen w = U ⊓ V)
    (hbw : restrictFun (inf_le_left : U ⊓ V ≤ U) b * restrictFun (inf_le_right : U ⊓ V ≤ V) w = 1) :
    ∃ (ζ : X ⟶ (projectiveLine k).left) (h₀ : ζ ⁻¹ᵁ standardChart k 0 = U)
      (h₁ : ζ ⁻¹ᵁ standardChart k 1 = V), ζ ≫ (projectiveLine k).hom = s ∧
      ζ.appLE (standardChart k 0) U h₀.ge (coordinateRatio k 0 1) = b ∧
      ζ.appLE (standardChart k 1) V h₁.ge (coordinateRatio k 1 0) = w := by
  let D : ProjectiveCoordinates s 1 :=
    { index := Fin 2
      pivot := id
      chart := ![U, V]
      iSup_chart := by
        rw [← hUV]
        exact le_antisymm (iSup_le fun i => by fin_cases i; exacts [le_sup_left, le_sup_right])
          (sup_le (le_iSup ![U, V] 0) (le_iSup ![U, V] 1))
      ratio := fun i => match i with
        | 0 => ![(1 : Γ(X, U)), b]
        | 1 => ![w, (1 : Γ(X, V))]
      ratio_pivot := fun i => by fin_cases i <;> rfl
      basicOpen_ratio := fun i j => by
        fin_cases i <;> fin_cases j
        · exact (Scheme.basicOpen_of_isUnit X isUnit_one).trans (inf_idem _).symm
        · exact hb
        · exact hw.trans (inf_comm U V)
        · exact (Scheme.basicOpen_of_isUnit X isUnit_one).trans (inf_idem _).symm
      ratio_mul := fun i j l => by
        fin_cases i <;> fin_cases j <;> fin_cases l
        · exact (congrArg (· * _) (map_one _)).trans (one_mul _)
        · exact (congrArg (· * _) (map_one _)).trans (one_mul _)
        · exact hbw.trans (map_one _).symm
        · exact (congrArg (_ * ·) (map_one _)).trans (mul_one _)
        · exact (congrArg (_ * ·) (map_one _)).trans (mul_one _)
        · have h := congrArg (restrictFun (inf_comm V U).le) hbw
          rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, map_one, mul_comm] at h
          exact h.trans (map_one _).symm
        · exact (congrArg (· * _) (map_one _)).trans (one_mul _)
        · exact (congrArg (· * _) (map_one _)).trans (one_mul _) }
  refine ⟨D.toProjectiveSpace, D.preimage_basicOpen (0 : Fin 2), D.preimage_basicOpen (1 : Fin 2),
    D.toProjectiveSpace_toBase, ?_, ?_⟩
  · rw [coordinateRatio_eq]
    exact D.appLE_coordinateRatio (0 : Fin 2) 1
  · rw [coordinateRatio_eq]
    exact D.appLE_coordinateRatio (1 : Fin 2) 0

/-- If a function `w` on an affine open vanishes in one point only, and the functions near this
point are those of a set `S` modulo `w`, then so are the functions on the affine open. -/
theorem exists_eq_add_mul {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens} (hU : IsAffineOpen U)
    (hVU : V ≤ U) {q : X} (hqV : q ∈ V) {w : Γ(X, U)}
    (hw : ∀ y ∈ U, y ≠ q → y ∈ X.basicOpen w) {S : Set Γ(X, U)}
    (hS : ∀ g : Γ(X, V), ∃ c ∈ S, ∃ h, g = restrictFun hVU c + restrictFun hVU w * h)
    (g : Γ(X, U)) : ∃ c ∈ S, ∃ h, g = c + w * h := by
  obtain ⟨c, hc, h, hg⟩ := hS (restrictFun hVU g)
  refine ⟨c, hc, ?_⟩
  suffices hI : g - c ∈ Ideal.span {w} by
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.1 hI
    exact ⟨h, by rw [← hh]; ring⟩
  let I : Ideal Γ(X, U) := (Ideal.span {w}).colon {g - c}
  have hI (s) : s ∈ I ↔ s * (g - c) ∈ Ideal.span {w} := Submodule.mem_colon_singleton
  suffices hI1 : I = ⊤ by
    have := (hI 1).1 (hI1 ▸ trivial)
    rwa [one_mul] at this
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  let p : Spec Γ(X, U) := ⟨m, hm.isPrime⟩
  have hp (s : Γ(X, U)) : hU.fromSpec p ∈ X.basicOpen s ↔ s ∉ m := by
    rw [← Scheme.Hom.mem_preimage, hU.fromSpec_preimage_basicOpen]
    rfl
  have hwm : w ∈ m := hIm ((hI w).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self w)))
  have hpq : hU.fromSpec p = q := by
    by_contra hpq
    exact (hp w).1 (hw _ (hU.range_fromSpec.le ⟨p, rfl⟩) hpq) hwm
  obtain ⟨s, hs, hqs⟩ := hU.exists_basicOpen_le ⟨q, hqV⟩ (hVU hqV)
  have := hU.isLocalization_basicOpen s
  have : Nonempty (X.basicOpen s) := ⟨⟨q, hqs⟩⟩
  obtain ⟨⟨h', _, n, rfl⟩, hh⟩ := IsLocalization.surj (Submonoid.powers s) (restrictFun hs h)
  have key : s ^ n * (g - c) = w * h' := by
    refine map_injective_of_isIntegral X (homOfLE (X.basicOpen_le s)) ?_
    have h1 := congrArg (restrictFun hs) hg
    simp only [map_add, map_mul, restrictFun_restrictFun] at h1
    have h2 : restrictFun hs h * restrictFun (X.basicOpen_le s) (s ^ n) =
      restrictFun (X.basicOpen_le s) h' := hh
    show restrictFun (X.basicOpen_le s) _ = restrictFun (X.basicOpen_le s) _
    rw [map_mul, map_mul, map_sub, ← h2]
    linear_combination restrictFun (X.basicOpen_le s) (s ^ n) * h1
  have hsn : s ^ n ∈ m := hIm ((hI _).2 (key ▸ Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self w)))
  exact (hp s).1 (hpq ▸ hqs) (hm.isPrime.mem_of_pow_mem n hsn)

/-- A finite torsion-free algebra over a principal ideal domain has rank one if its elements are
those of the domain modulo a single non-unit. -/
theorem finrank_eq_one_of_forall_exists {R B : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing B] [Nontrivial B] [Algebra R B] [Module.Finite R B]
    [Module.IsTorsionFree R B] {w : R} (hw : ¬ IsUnit w)
    (h : ∀ g : B, ∃ (c : R) (g' : B), g = algebraMap R B c + algebraMap R B w * g') :
    Module.finrank R B = 1 := by
  let S := R ⧸ Ideal.span {w}
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.2 (by rwa [Ne, Ideal.span_singleton_eq_top])
  refine le_antisymm ?_ (Module.finrank_pos (R := R) (M := B))
  rw [← Module.finrank_baseChange (R := S)]
  refine finrank_le_one (1 ⊗ₜ 1 : S ⊗[R] B) fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_smul _ _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, add_smul _ _ _⟩
  | tmul s g =>
    obtain ⟨c, g', rfl⟩ := h g
    have hw0 : algebraMap R S w = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self w)
    refine ⟨c • s, ?_⟩
    have h1 : s ⊗ₜ[R] (algebraMap R B w * g') = 0 := by
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
        hw0, zero_mul, TensorProduct.zero_tmul]
    rw [TensorProduct.tmul_add, h1, add_zero, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]

/-- **A map with one simple pole from an integral curve to the line is an isomorphism.** -/
theorem isIso_of_simple_pole {X : Scheme.{0}} (ψ : X ⟶ (projectiveLine ℂ).left) [IsProper ψ]
    [NoetherianSpace X] [IsIntegral X] (hdim : topologicalKrullDim X ≤ 1)
    {η : (projectiveLine ℂ).left} (hη : IsGenericPoint η Set.univ) {q : X} (hqcl : IsClosed {q})
    (hX : ∃ y, y ≠ q) (hne : ∀ y, ψ y ∈ standardChart ℂ 0 ↔ y ≠ q) {V : X.Opens} (hqV : q ∈ V)
    (hV : V ≤ ψ ⁻¹ᵁ standardChart ℂ 1)
    (hS : ∀ g : Γ(X, V), ∃ (c : Γ((projectiveLine ℂ).left, standardChart ℂ 1)) (h : Γ(X, V)),
      g = ψ.appLE _ V hV c + ψ.appLE _ V hV (coordinateRatio ℂ 1 0) * h) : IsIso ψ := by
  have := isIntegral_projectiveLine ℂ hη
  have := isPrincipalIdealRing_standardChart (k := ℂ) 1
  have := isDomain_standardChart ℂ 1
  have hchart : IsAffineOpen (standardChart ℂ 1) := isAffineOpen_standardChart ℂ 1
  let U : X.Opens := ψ ⁻¹ᵁ standardChart ℂ 1
  have hqU : q ∈ U := hV hqV
  have : Nonempty U := ⟨⟨q, hqU⟩⟩
  have : IsFinite ψ := isFinite_of_forall_ne ψ hdim fun p hp hp' => by
    obtain ⟨y, hy⟩ := hX
    have h1 : ψ y = p := (Set.ext_iff.1 hp' y).2 trivial
    have h2 : ψ q = p := (Set.ext_iff.1 hp' q).2 trivial
    exact (hne q).1 (h2 ▸ h1 ▸ (hne y).2 hy) rfl
  have hU : IsAffineOpen U := hchart.preimage ψ
  let R := Γ((projectiveLine ℂ).left, standardChart ℂ 1)
  let B := Γ(X, U)
  let := (ψ.app (standardChart ℂ 1)).hom.toAlgebra
  have : Module.Finite R B := RingHom.finite_algebraMap.1 (ψ.finite_app _ hchart)
  let w : R := coordinateRatio ℂ 1 0
  have hw (y : X) : y ∈ X.basicOpen (algebraMap R B w) ↔ y ∈ U ∧ y ≠ q := by
    have h1 : X.basicOpen (algebraMap R B w) = ψ ⁻¹ᵁ (projectiveLine ℂ).left.basicOpen w :=
      (ψ.preimage_basicOpen w).symm
    rw [h1, basicOpen_coordinateRatio_eq, ← hne]
    rfl
  have hwu : ¬ IsUnit (algebraMap R B w) := fun h => by
    exact ((hw q).1 ((X.basicOpen_of_isUnit h).ge hqU)).2 rfl
  have hinj : Function.Injective (algebraMap R B) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hker
    have hmax : (RingHom.ker (algebraMap R B)).IsMaximal :=
      (RingHom.ker_isPrime (algebraMap R B)).isMaximal hker
    have hwk : w ∉ RingHom.ker (algebraMap R B) := fun h => by
      obtain ⟨y, hy, hyq⟩ := nonempty_preirreducible_inter U.2 hqcl.isOpen_compl ⟨q, hqU⟩ hX
      have := (hw y).2 ⟨hy, hyq⟩
      rw [RingHom.mem_ker.1 h, Scheme.basicOpen_zero] at this
      exact this
    obtain ⟨v, p, hp, hvp⟩ := hmax.exists_inv hwk
    refine hwu (.of_mul_eq_one (algebraMap R B v) ?_)
    rw [← map_mul, ← map_one (algebraMap R B), ← hvp, map_add, RingHom.mem_ker.1 hp, add_zero,
      mul_comm]
  have : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hrank : Module.finrank R B = 1 := by
    refine finrank_eq_one_of_forall_exists (w := w) (fun h => hwu (h.map _)) fun g => ?_
    obtain ⟨_, ⟨c, rfl⟩, g', h⟩ := exists_eq_add_mul hU hV hqV (w := algebraMap R B w)
      (fun y hy hyq => (hw y).2 ⟨hy, hyq⟩) (S := Set.range (algebraMap R B)) (fun g => by
        obtain ⟨c, h, hg⟩ := hS g
        exact ⟨_, ⟨c, rfl⟩, h, hg⟩) g
    exact ⟨c, g', h⟩
  have h1 : ψ.finrank η = 1 :=
    (finrank_eq_sectionsRank ψ hchart (mem_standardChart ℂ hη 1)).trans hrank
  exact isIso_of_finrank_eq_one ψ hη hdim
    (FurtherNotions.StableMap.exists_eq_of_finrank_pos ψ hdim hη (h1 ▸ one_pos)) h1

end StatementNotions.GromovWitten
