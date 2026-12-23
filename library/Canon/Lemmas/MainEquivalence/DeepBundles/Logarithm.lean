import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.MainEquivalence.DeepBundles.OneParameterGroup
import Canon.Lemmas.MainEquivalence.DeepBundles.Triangular

/-!
# The logarithm of a unipotent group

In characteristic zero the points of a unipotent group are given by their logarithms: arbitrary
tangent vectors at the unit. The coordinates of the logarithm of a product at generators of the
functions are triangular.

## Main definitions

* `PositiveGradedBialgebra.IsPositiveGrading.log`: the logarithm of a point.

## Main results

* `PositiveGradedBialgebra.IsPositiveGrading.log_pointsMap`: the logarithm is natural.
* `PositiveGradedBialgebra.Generators.bijective_log`: the coordinates of logarithms are arbitrary.
* `PositiveGradedBialgebra.Generators.log_mul_sub_log_mul`: they are triangular.
-/

noncomputable section

open Polynomial HopfAlgebra
open scoped TensorProduct

namespace PositiveGradedBialgebra

variable {k H X B : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [CommRing B] [Algebra k B]

variable (k B) in
/-- The value of a polynomial at the infinitesimal. -/
def evalEps : B[X] →ₐ[k] DualNumber B :=
  (aeval DualNumber.eps).restrictScalars k

/-- The value of a polynomial at the infinitesimal has its constant term. -/
theorem fst_evalEps (p : B[X]) : (evalEps k B p).fst = p.coeff 0 := by
  change (aeval DualNumber.eps p).fst = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, TrivSqZeroExt.fst_add, hp, hq, coeff_add]
  | monomial n b => rcases n with _ | n <;> simp [aeval_monomial, pow_succ, coeff_monomial,
      TrivSqZeroExt.algebraMap_eq_inl']

/-- The value of a polynomial at the infinitesimal has its linear term. -/
theorem snd_evalEps (p : B[X]) : (evalEps k B p).snd = p.coeff 1 := by
  change (aeval DualNumber.eps p).snd = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, TrivSqZeroExt.snd_add, hp, hq, coeff_add]
  | monomial n b =>
    rcases n with _ | _ | n <;> simp [aeval_monomial, pow_succ, coeff_monomial,
      TrivSqZeroExt.algebraMap_eq_inl']

variable {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [CharZero k] [DecidableEq X] [GradedAlgebra 𝒜]

/-- The logarithm of a point of a unipotent group exists. -/
theorem IsPositiveGrading.exists_log (hA : IsPositiveGrading deg 𝒜) (g : Points k H B) :
    ∃ D : tangentSpace k H B, ∀ γ : Points k H B[X],
      (∀ m, pointsMap k H (evalNat k B m) γ = g ^ m) →
        tangentPoint D = pointsMap k H (evalEps k B) γ := by
  obtain ⟨γ, hγ⟩ := hA.exists_flow g
  obtain ⟨D, hD⟩ := exists_tangentPoint_eq (g := pointsMap k H (evalEps k B) γ) (by
    rw [← pow_zero g, ← hγ]
    refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
    change (evalEps k B (γ.toAlgHom a)).fst = evalNat k B 0 (γ.toAlgHom a)
    rw [fst_evalEps, evalNat_apply, Nat.cast_zero, coeff_zero_eq_eval_zero])
  exact ⟨D, fun γ' hγ' ↦ by
    rw [hD, points_ext_evalNat fun m ↦ (hγ m).trans (hγ' m).symm]⟩

/-- The logarithm of a point of a unipotent group. -/
def IsPositiveGrading.log (hA : IsPositiveGrading deg 𝒜) (g : Points k H B) : tangentSpace k H B :=
  (hA.exists_log g).choose

/-- The logarithm is the velocity of the one-parameter group through the point. -/
theorem IsPositiveGrading.tangentPoint_log (hA : IsPositiveGrading deg 𝒜) {g : Points k H B}
    {γ : Points k H B[X]} (hγ : ∀ m, pointsMap k H (evalNat k B m) γ = g ^ m) :
    tangentPoint (hA.log g) = pointsMap k H (evalEps k B) γ :=
  (hA.exists_log g).choose_spec γ hγ

/-- The value of the logarithm at a function. -/
theorem IsPositiveGrading.log_apply (hA : IsPositiveGrading deg 𝒜) {g : Points k H B}
    {γ : Points k H B[X]} (hγ : ∀ m, pointsMap k H (evalNat k B m) γ = g ^ m) (a : H) :
    (hA.log g : H →ₗ[k] B) a = (pointHom γ a).coeff 1 := by
  rw [← snd_evalEps (k := k), ← snd_tangentAlgHom, ← toAlgHom_tangentPoint, hA.tangentPoint_log hγ]
  rfl

/-- The logarithm is natural. -/
theorem IsPositiveGrading.log_pointsMap (hA : IsPositiveGrading deg 𝒜) {S : Type*} [CommRing S]
    [Algebra k S] (φ : B →ₐ[k] S) (g : Points k H B) :
    hA.log (pointsMap k H φ g) = tangentBaseChange φ (hA.log g) := by
  obtain ⟨γ, hγ⟩ := hA.exists_flow g
  refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
  rw [hA.log_apply (γ := pointsMap k H (mapAlgHom φ) γ) fun m ↦ ?_]
  · change _ = φ ((hA.log g : H →ₗ[k] B) a)
    rw [hA.log_apply hγ]
    exact coeff_map _ _
  · rw [← map_pow, ← hγ]
    refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
    change evalNat k S m (map φ.toRingHom (γ.toAlgHom a)) = φ (evalNat k B m (γ.toAlgHom a))
    rw [evalNat_apply, evalNat_apply, ← map_natCast φ.toRingHom, eval_map_apply]
    rfl

/-- The logarithm of the unit. -/
theorem IsPositiveGrading.log_one (hA : IsPositiveGrading deg 𝒜) :
    hA.log (1 : Points k H B) = 0 := by
  refine tangentPoint_injective ?_
  rw [hA.tangentPoint_log (γ := 1) fun m ↦ by rw [map_one, one_pow], map_one, tangentPoint_zero]

namespace Generators

variable {I : Type*} (G : Generators (k := k) 𝒜 I)

/-- If two points agree below the level of a coordinate, then the coordinates of their logarithms
differ as their coordinates do. -/
theorem log_sub_log (hA : IsPositiveGrading deg 𝒜) {i : I} {g g' : Points k H B}
    (h : G.Agree (deg := deg) (deg (G.degree i)) g g') :
    (hA.log g : H →ₗ[k] B) (G.elem i) - (hA.log g' : H →ₗ[k] B) (G.elem i) =
      G.coord g i - G.coord g' i := by
  obtain ⟨γ, hγ⟩ := hA.exists_flow g
  obtain ⟨γ', hγ'⟩ := hA.exists_flow g'
  have hm (m : ℕ) : G.Agree (deg := deg) (deg (G.degree i)) (g ^ m) (g' ^ m) ∧
      G.coord (g ^ m) i - G.coord (g' ^ m) i = m * (G.coord g i - G.coord g' i) := by
    induction m with
    | zero => exact ⟨fun _ _ ↦ by rw [pow_zero, pow_zero], by simp⟩
    | succ m ih =>
      refine ⟨by rw [pow_succ, pow_succ]; exact G.agree_mul hA ih.1 h, ?_⟩
      rw [pow_succ, pow_succ, G.coord_mul_sub hA ih.1 h, ih.2]
      push_cast
      ring
  have hp : γ.toAlgHom (G.elem i) - γ'.toAlgHom (G.elem i) =
      Polynomial.C (G.coord g i - G.coord g' i) * Polynomial.X :=
    eq_of_forall_eval_natCast k fun m ↦ by
      rw [eval_sub, eval_mul, eval_C, eval_X, mul_comm, ← (hm m).2, ← hγ m, ← hγ' m,
        ← evalNat_apply (k := k), ← evalNat_apply (k := k)]
      rfl
  have hD := congrArg (fun p : Points k H (DualNumber B) ↦ (p.toAlgHom (G.elem i)).snd)
    (hA.tangentPoint_log hγ)
  have hD' := congrArg (fun p : Points k H (DualNumber B) ↦ (p.toAlgHom (G.elem i)).snd)
    (hA.tangentPoint_log hγ')
  simp only [toAlgHom_tangentPoint, snd_tangentAlgHom, Points.toAlgHom_pointsMap,
    AlgHom.comp_apply, snd_evalEps] at hD hD'
  rw [hD, hD', ← coeff_sub, hp]
  simp

/-- Two points agree below a level if and only if their logarithms do. -/
theorem agree_iff_log (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g g' : Points k H B} :
    G.Agree (deg := deg) n g g' ↔ ∀ i, deg (G.degree i) < n →
      (hA.log g : H →ₗ[k] B) (G.elem i) = (hA.log g' : H →ₗ[k] B) (G.elem i) := by
  refine ⟨fun h i hi ↦ sub_eq_zero.1 ?_, fun h i hi ↦ ?_⟩
  · rw [G.log_sub_log hA (h.mono G hi.le), h i hi, sub_self]
  · induction hd : (deg (G.degree i)).toNat using Nat.strong_induction_on generalizing i with
    | _ d ih =>
      have hi' : G.Agree (deg := deg) (deg (G.degree i)) g g' := fun j hj ↦ ih _ (by
        have := G.zero_lt_deg_degree hA j
        omega) j (hj.trans hi) rfl
      rw [← sub_eq_zero, ← G.log_sub_log hA hi', h i hi, sub_self]

/-- The coordinates of the logarithm of a point at the generators are arbitrary. -/
theorem bijective_log [Finite I] (hA : IsPositiveGrading deg 𝒜) :
    Function.Bijective fun (g : Points k H B) i ↦ (hA.log g : H →ₗ[k] B) (G.elem i) := by
  have h : Function.Bijective fun (x : I → B) i ↦
      (hA.log ((G.pointsEquiv hA).symm x) : H →ₗ[k] B) (G.elem i) :=
    bijective_of_sub_eq (fun i ↦ (deg (G.degree i)).toNat) (v := fun _ ↦ id)
      (fun _ ↦ Function.bijective_id) fun i x y h ↦ by
        refine (G.log_sub_log hA fun j hj ↦ ?_).trans ?_ <;>
          rw [coord_pointsEquiv_symm, coord_pointsEquiv_symm]
        · have := G.zero_lt_deg_degree hA j
          exact h j (by omega)
        · rfl
  convert h.comp (G.pointsEquiv hA).bijective using 1
  exact funext fun g ↦ by rw [Function.comp_apply, Equiv.symm_apply_apply]

/-- A point is determined by its logarithm. -/
theorem _root_.PositiveGradedBialgebra.IsPositiveGrading.log_injective
    (hA : IsPositiveGrading deg 𝒜) : Function.Injective (hA.log (B := B)) := fun g g' h ↦ by
  obtain ⟨I, ⟨G⟩⟩ := exists_generators 𝒜
  exact G.ext_coord hA fun i ↦ (G.agree_iff_log hA).2 (fun j _ ↦ by rw [h]) i
    (lt_add_one (deg (G.degree i)))

/-- Changes of the factors change the logarithm of the product at a generator by the sum, if the
logarithms agree at the generators of lower level. -/
theorem log_mul_sub_log_mul (hA : IsPositiveGrading deg 𝒜) {i : I} {g g' h h' : Points k H B}
    (hg : G.Agree (deg := deg) (deg (G.degree i)) g g')
    (hh : G.Agree (deg := deg) (deg (G.degree i)) h h') :
    (hA.log (g * h) : H →ₗ[k] B) (G.elem i) - (hA.log (g' * h') : H →ₗ[k] B) (G.elem i) =
      ((hA.log g : H →ₗ[k] B) (G.elem i) - (hA.log g' : H →ₗ[k] B) (G.elem i)) +
        ((hA.log h : H →ₗ[k] B) (G.elem i) - (hA.log h' : H →ₗ[k] B) (G.elem i)) := by
  rw [G.log_sub_log hA (G.agree_mul hA hg hh), G.log_sub_log hA hg, G.log_sub_log hA hh,
    G.coord_mul_sub hA hg hh]

end Generators

end PositiveGradedBialgebra
