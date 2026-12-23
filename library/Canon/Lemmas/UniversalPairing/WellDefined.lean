/-
Unions and the universal pairing on classes of manifolds bounded by a given one.
-/
import Canon.Bordism.UniversalPairing
import Canon.Lemmas.UniversalPairing.Union

/-!
# Existence and uniqueness of the universal pairing

Every two `S`-manifolds have a union, whose class depends on their classes alone, so exactly one
sesquilinear form is the universal pairing along `S`, and it is Hermitian.

## Main results

* `BordismB.SigmaManifold.exists_isUnion`: every two `S`-manifolds have a union.
* `BordismB.SigmaManifold.IsUnion.mk_eq_mk`: its class depends on the two classes alone.
* `BordismB.existsUnique_isUniversalPairing`: exactly one form is the universal pairing.
* `BordismB.IsUniversalPairing.apply_swap`: it is Hermitian.
-/

open scoped ComplexConjugate

noncomputable section

namespace BordismB

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- Every two `S`-manifolds have a union along `S`. -/
theorem SigmaManifold.exists_isUnion (A B : SigmaManifold S) :
    ∃ X : ClosedOrientedManifold (m + 1), A.IsUnion B X := by
  obtain ⟨a, ha⟩ := A.exists_isCollar
  obtain ⟨b, hb⟩ := B.exists_isCollar
  obtain ⟨X, i, j, h⟩ := SigmaManifold.exists_isUnionAlong ha hb
  exact ⟨X, a, b, i, j, h⟩

/-- The class of a union depends on the classes of the two pieces alone. -/
theorem SigmaManifold.IsUnion.mk_eq_mk {A A' B B' : SigmaManifold S}
    {X X' : ClosedOrientedManifold (m + 1)}
    (hA : SigmaManifold.Class.mk A = SigmaManifold.Class.mk A')
    (hB : SigmaManifold.Class.mk B = SigmaManifold.Class.mk B')
    (h : A.IsUnion B X) (h' : A'.IsUnion B' X') : DiffeoClass.mk X = DiffeoClass.mk X' :=
  DiffeoClass.mk_eq_mk.2
    (h.diffeomorphic_of_equiv (Class.mk_eq_mk.1 hA) (Class.mk_eq_mk.1 hB) h')

/-- **Exactly one sesquilinear form is the universal pairing along `S`**: its values on the
basis are the classes of the unions, and it is the extension by the two linearities. -/
theorem existsUnique_isUniversalPairing (S : ClosedOrientedManifold m) :
    ∃! f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ),
      IsUniversalPairing S f := by
  have hU : ∀ P Q : SigmaManifold.Class S, ∃ U : DiffeoClass (m + 1), ∀ A B X,
      SigmaManifold.Class.mk A = P → SigmaManifold.Class.mk B = Q → A.IsUnion B X →
      DiffeoClass.mk X = U := by
    intro P Q
    obtain ⟨A₀, rfl⟩ : ∃ A₀, SigmaManifold.Class.mk A₀ = P := Quotient.exists_rep P
    obtain ⟨B₀, rfl⟩ : ∃ B₀, SigmaManifold.Class.mk B₀ = Q := Quotient.exists_rep Q
    obtain ⟨X₀, hX₀⟩ := A₀.exists_isUnion B₀
    exact ⟨DiffeoClass.mk X₀, fun A B X hA hB h => h.mk_eq_mk hA hB hX₀⟩
  choose U hU using hU
  let f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ) :=
    Finsupp.lsum ℂ fun P => LinearMap.toSpanSingleton ℂ _
      { toFun := fun y => y.sum fun Q b => Finsupp.single (U P Q) (conj b)
        map_add' := fun x y => Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by simp
        map_smul' := fun c x => by
          rw [Finsupp.sum_smul_index' fun _ => by simp, Finsupp.smul_sum]
          simp }
  have hf : IsUniversalPairing S f := by
    intro A B X h
    rw [hU _ _ A B X rfl rfl h]
    simp [f, LinearMap.toSpanSingleton]
  refine ⟨f, hf, fun g hg => ?_⟩
  refine Finsupp.lhom_ext fun P a => LinearMap.ext fun y => ?_
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | single Q b =>
    obtain ⟨A, rfl⟩ : ∃ A, SigmaManifold.Class.mk A = P := Quotient.exists_rep P
    obtain ⟨B, rfl⟩ : ∃ B, SigmaManifold.Class.mk B = Q := Quotient.exists_rep Q
    obtain ⟨X, hX⟩ := A.exists_isUnion B
    have ha : Finsupp.single (SigmaManifold.Class.mk A) a =
        a • Finsupp.single (SigmaManifold.Class.mk A) (1 : ℂ) := by simp
    have hb : Finsupp.single (SigmaManifold.Class.mk B) b =
        b • Finsupp.single (SigmaManifold.Class.mk B) (1 : ℂ) := by simp
    rw [ha, hb]
    simp only [LinearMap.smul_apply, LinearMap.map_smulₛₗ, RingHom.id_apply]
    rw [hg A B X hX, hf A B X hX]

/-- The universal pairing is Hermitian for the conjugation which reverses every manifold. -/
theorem IsUniversalPairing.apply_swap
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) (x y : SigmaManifold.Class S →₀ ℂ) :
    f y x = DiffeoClass.reverseConj (m + 1) (f x y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single P a =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | single Q b =>
      obtain ⟨A, rfl⟩ : ∃ A, SigmaManifold.Class.mk A = P := Quotient.exists_rep P
      obtain ⟨B, rfl⟩ : ∃ B, SigmaManifold.Class.mk B = Q := Quotient.exists_rep Q
      obtain ⟨X, hX⟩ := A.exists_isUnion B
      have ha : Finsupp.single (SigmaManifold.Class.mk A) a =
          a • Finsupp.single (SigmaManifold.Class.mk A) (1 : ℂ) := by simp
      have hb : Finsupp.single (SigmaManifold.Class.mk B) b =
          b • Finsupp.single (SigmaManifold.Class.mk B) (1 : ℂ) := by simp
      rw [ha, hb]
      simp only [LinearMap.smul_apply, LinearMap.map_smulₛₗ, RingHom.id_apply]
      rw [hf A B X hX, hf B A X.reverse hX.symm_reverse]
      simp [DiffeoClass.reverseConj, DiffeoClass.reverse_mk, mul_comm]

end BordismB
