/-
Correction of endomorphisms of an associated bundle by their action on invariant forms.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramFrame
import Canon.Lemmas.FurtherProofs.SemistableCriterion.GenericTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Derivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.FormMatrix
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Forms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.RowAverage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.RowForms

/-!
# Corrections of endomorphisms of an associated bundle

An endomorphism of the bundle associated with a torsor over a field acts on the forms that
invariant forms of the representation define.  For a linearly reductive group there is a map from
forms to endomorphisms that gives back an endomorphism with the same action.  The map is an average
of one for the representation, so it is integral for every torsor of which the given one is a base
change.

## Main definition and result

* `SatakeTheory.CoarseFunctor.Lambda.standardForm`: a form with given values on the standard rows.
* `SatakeTheory.CoarseFunctor.Lambda.exists_formLift`
-/

noncomputable section

open Module HopfAlgebra
open scoped Matrix

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

/-- A form is determined by its values on a generating family of rows. -/
theorem sum_prod_mul_eq {R ι : Type*} [CommRing R] [Fintype ι] {n p : ℕ}
    {W : Matrix (Fin n) ι R} {V : Matrix ι (Fin n) R} (h : W * V = 1) (t : (Fin p → Fin n) → R)
    (J : Fin p → Fin n) :
    ∑ A : Fin p → ι, (∏ s, W (J s) (A s)) * ∑ I, t I * ∏ s, V (A s) (I s) = t J := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 (I : Fin p → Fin n) :
      ∑ A : Fin p → ι, (∏ s, W (J s) (A s)) * (t I * ∏ s, V (A s) (I s)) =
        if J = I then t I else 0 := by
    have h2 : ∑ A : Fin p → ι, (∏ s, W (J s) (A s)) * (t I * ∏ s, V (A s) (I s)) =
        t I * ∏ s, (W * V) (J s) (I s) := by
      simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
    rw [h2, h]
    split_ifs with hJ
    · subst hJ
      simp
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hJ
      rw [Finset.prod_eq_zero (f := fun s ↦ (1 : Matrix (Fin n) (Fin n) R) (J s) (I s))
        (Finset.mem_univ s) (Matrix.one_apply_ne hs), mul_zero]
  simp [h1]

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {n : ℕ} {c : Fin n → Fin n → H} {μ : H →ₗ[k] k}

/-- The multilinear form with the values `β` on the standard rows, over an algebra. -/
def standardForm {p : ℕ} (β : (Fin p → Fin n) → k) (R : Type*) [CommRing R] [Algebra k R] :
    MultilinearMap R (fun _ : Fin p ↦ Fin n → R) R :=
  ∑ I, algebraMap k R (β I) • (MultilinearMap.mkPiAlgebra R (Fin p) R).compLinearMap fun l ↦
    LinearMap.proj (I l)

/-- The values of a form on rows. -/
theorem standardForm_apply {p : ℕ} (β : (Fin p → Fin n) → k) {R : Type*} [CommRing R] [Algebra k R]
    (w : Fin p → Fin n → R) : standardForm β R w = ∑ I, β I • ∏ l, w l (I l) := by
  simp [standardForm, Algebra.smul_def]

/-- The form on an associated bundle in terms of the standard rows. -/
theorem algebraMap_rowForm_eq (Q : AffineTorsor k H F) {p : ℕ} {β : (Fin p → Fin n) → k}
    (hβ : IsInvariantForm c β) (v : Fin p → Q.rows c) :
    algebraMap F Q (Q.rowForm hβ v) = standardForm β Q fun l ↦ (v l : Fin n → Q) := by
  rw [Q.algebraMap_rowForm, standardForm_apply]

/-- Replacing one of several sections. -/
theorem update_coe_rows (Q : AffineTorsor k H F) {p : ℕ} (v : Fin p → Q.rows c) (s : Fin p)
    (u : Q.rows c) : Function.update (fun l ↦ (v l : Fin n → Q)) s u =
      fun l ↦ (Function.update v s u l : Fin n → Q) :=
  (Function.comp_update Subtype.val v s u).symm

/-- The value of an invariant form at an average is an average. -/
theorem rowForm_update_rowAverage (hμ : RightComodule.IsNormalizedIntegral μ)
    (hc : FDComod.IsComatrix (k := k) c) (Q : AffineTorsor k H F) {p : ℕ} {β : (Fin p → Fin n) → k}
    (hβ : IsInvariantForm c β) (v : Fin p → Q.rows c) (s : Fin p) (w : Fin n → Q) :
    Q.rowForm hβ (Function.update v s (Q.rowAverage hμ hc w)) =
      Q.average hμ (standardForm β Q (Function.update (fun l ↦ (v l : Fin n → Q)) s w)) := by
  induction w using Q.rows_induction hc with
  | zero => simp
  | add w w' hw hw' => rw [map_add, MultilinearMap.map_update_add, MultilinearMap.map_update_add,
      map_add, hw, hw']
  | smul f u =>
    rw [Q.rowAverage_smul, MultilinearMap.map_update_smul, MultilinearMap.map_update_smul,
      update_coe_rows, ← algebraMap_rowForm_eq, smul_eq_mul, smul_eq_mul, mul_comm f,
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- **A map from forms to endomorphisms of an associated bundle** that gives back an endomorphism
with the same action on the invariant forms.  Its values are combinations of sections over any base
with the values of the forms on such sections as coefficients. -/
theorem exists_formLift (hμ : RightComodule.IsNormalizedIntegral μ)
    (hc : FDComod.IsComatrix (k := k) c) (Q : AffineTorsor k H F) {α : Type*} [Fintype α]
    {p : α → ℕ} {β : ∀ l, (Fin (p l) → Fin n) → k} (hβ : ∀ l, IsInvariantForm c (β l)) :
    ∃ ψ : (∀ l, MultilinearMap F (fun _ : Fin (p l) ↦ Q.rows c) F) →ₗ[F] Q.rows c →ₗ[F] Q.rows c,
      (∀ X l, derive (Q.rowForm (hβ l)) (ψ fun m ↦ derive (Q.rowForm (hβ m)) X) =
        derive (Q.rowForm (hβ l)) X) ∧
      ∀ {B : Type u} [CommRing B] [Algebra k B] {φ : B →ₐ[k] F} {P : AffineTorsor k H B}
        (g : AffineTorsor.Hom φ P Q) (γ : ∀ l, MultilinearMap F (fun _ : Fin (p l) ↦ Q.rows c) F)
        (S : AddSubgroup (Q.rows c)),
        (∀ l (v : Fin (p l) → P.rows c) w, γ l (fun s ↦ g.mapRows (v s)) • g.mapRows w ∈ S) →
          ∀ v, ψ γ (g.mapRows v) ∈ S := by
  have : Module.Finite F (Q.rows c) := Q.isTorsor.finite_equivariantRows hc
  let b : Basis (Fin n) F (Q.rows c) := finBasisOfFinrankEq F _ (Q.finrank_rows hc)
  obtain ⟨W, hW⟩ := Q.exists_rowsMatrix_leftInverse hc b.span_eq
  obtain ⟨y, hy⟩ := exists_formDeriv_eq.{u, _, u} β
  -- the values of a form on the standard rows
  let E {p : ℕ} (γ : MultilinearMap F (fun _ : Fin p ↦ Q.rows c) F) (J : Fin p → Fin n) : Q :=
    ∑ A : Fin p → Fin n, γ (fun s ↦ b (A s)) • ∏ s, W (J s) (A s)
  have hb (v : Q.rows c) (a : Fin n) :
      ∑ j, W j a * (v : Fin n → Q) j = algebraMap F Q (b.repr v a) := by
    have h1 (i : Fin n) : ∑ j, W j a * (b i : Fin n → Q) j = if i = a then 1 else 0 := by
      rw [← Matrix.one_apply, ← mul_eq_one_comm.1 hW, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    conv_lhs => rw [← b.sum_repr v]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, h1]
    simp [Algebra.smul_def]
  have hE {p : ℕ} (γ : MultilinearMap F (fun _ : Fin p ↦ Q.rows c) F) (v : Fin p → Q.rows c) :
      ∑ J, E γ J * ∏ s, (v s : Fin n → Q) (J s) = algebraMap F Q (γ v) := by
    conv_rhs => rw [← sum_smul_coordForm (b := b) γ]
    simp only [E, Finset.sum_mul, smul_mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    have h1 (A : Fin p → Fin n) : ∑ J : Fin p → Fin n,
        ∏ s, W (J s) (A s) * (v s : Fin n → Q) (J s) =
          ∏ s, algebraMap F Q (b.repr (v s) (A s)) := by
      simp only [← hb, Fintype.prod_sum]
    simp_rw [← Finset.smul_sum, h1]
    simp only [sum_apply, smul_apply, coordForm_apply, map_sum, map_prod, smul_eq_mul, map_mul,
      Algebra.smul_def]
  have hE' {p : ℕ} (γ : MultilinearMap F (fun _ : Fin p ↦ Q.rows c) F) {t : (Fin p → Fin n) → Q}
      (ht : ∀ v : Fin p → Q.rows c,
        algebraMap F Q (γ v) = ∑ J, t J * ∏ s, (v s : Fin n → Q) (J s)) : E γ = t := by
    funext J
    rw [← sum_prod_mul_eq hW t J]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Algebra.smul_def, mul_comm, ht]
    rfl
  let N (γ : ∀ l, MultilinearMap F (fun _ : Fin (p l) ↦ Q.rows c) F) : Matrix (Fin n) (Fin n) Q :=
    Matrix.of fun i j ↦ ∑ m, ∑ I, y m I i j • E (γ m) I
  have hN γ γ' : N (γ + γ') = N γ + N γ' := Matrix.ext fun i j ↦ by
    simp [N, E, add_smul, Finset.sum_add_distrib]
  have hN' (r : F) γ : N (r • γ) = r • N γ := Matrix.ext fun i j ↦ by
    simp [N, E, Finset.smul_sum, smul_smul, smul_comm r, mul_comm r]
  let ψ : (∀ l, MultilinearMap F (fun _ : Fin (p l) ↦ Q.rows c) F) →ₗ[F]
      Q.rows c →ₗ[F] Q.rows c :=
    LinearMap.mk₂ F (fun γ v ↦ Q.rowAverage hμ hc ((v : Fin n → Q) ᵥ* N γ))
      (fun γ γ' v ↦ by rw [hN, Matrix.vecMul_add, map_add])
      (fun r γ v ↦ by rw [hN', Matrix.vecMul_smul, map_smul])
      (fun γ v v' ↦ by rw [Submodule.coe_add, Matrix.add_vecMul, map_add])
      fun r γ v ↦ by rw [Submodule.coe_smul, Matrix.smul_vecMul, map_smul]
  refine ⟨ψ, fun X l ↦ MultilinearMap.ext fun v ↦ ?_, fun {B} _ _ φ P g γ S hS v ↦ ?_⟩
  · obtain ⟨M, hM, -⟩ := existsUnique_rowMatrix hc X
    have hX (m) (v : Fin (p m) → Q.rows c) : algebraMap F Q (derive (Q.rowForm (hβ m)) X v) =
        ∑ J, formDeriv (fun i j ↦ M i j) (β m) J * ∏ s, (v s : Fin n → Q) (J s) := by
      rw [derive_apply, map_sum, ← sum_update_vecMul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Q.algebraMap_rowForm, hM, update_coe_rows]
    have hNX : formDeriv (fun i j ↦ N (fun m ↦ derive (Q.rowForm (hβ m)) X) i j) (β l) =
        formDeriv (fun i j ↦ M i j) (β l) := by
      refine Eq.trans ?_ (hy (fun i j ↦ M i j) l)
      simp only [N, Matrix.of_apply, fun m ↦ hE' _ (hX m)]
    rw [derive_apply]
    refine (Finset.sum_congr rfl fun s _ ↦ rowForm_update_rowAverage hμ hc Q (hβ l) v s _).trans ?_
    simp only [← map_sum, standardForm_apply]
    rw [sum_update_vecMul, hNX, ← hX, Q.average_algebraMap]
  · have : Module.Finite B (P.rows c) := P.isTorsor.finite_equivariantRows hc
    obtain ⟨a, f, hf⟩ := Module.Finite.exists_fin (R := B) (M := P.rows c)
    obtain ⟨U, hU⟩ := P.exists_rowsMatrix_leftInverse hc hf
    have hU' : U.map g.toAlgHom * (P.rowsMatrix f).map g.toAlgHom = 1 := by
      rw [← Matrix.map_mul, hU, Matrix.map_one _ (map_zero _) (map_one _)]
    have hEf (m) (J : Fin (p m) → Fin n) : E (γ m) J = ∑ A : Fin (p m) → Fin a,
        γ m (fun s ↦ g.mapRows (f (A s))) • g.toAlgHom (∏ s, U (J s) (A s)) := by
      rw [← sum_prod_mul_eq hU' (E (γ m)) J]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Algebra.smul_def, ← hE, mul_comm, map_prod]
      rfl
    have h : ψ γ (g.mapRows v) = ∑ m, ∑ A : Fin (p m) → Fin a,
        γ m (fun s ↦ g.mapRows (f (A s))) • g.mapRows (P.rowAverage hμ hc fun j ↦
          ∑ i, ∑ J : Fin (p m) → Fin n, y m J i j • ((v : Fin n → P) i * ∏ s, U (J s) (A s))) := by
      simp only [← g.rowAverage_apply, ← map_smul, ← map_sum]
      refine congrArg (Q.rowAverage hμ hc) (funext fun j ↦ ?_)
      have h1 : ((g.mapRows v : Fin n → Q) ᵥ* N γ) j = ∑ i, g.toAlgHom ((v : Fin n → P) i) *
          ∑ m, ∑ J, y m J i j • E (γ m) J := rfl
      rw [h1]
      simp only [hEf, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, map_sum, map_smul,
        map_mul, Finset.mul_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
      rw [mul_smul_comm, mul_smul_comm, smul_comm]
    rw [h]
    exact sum_mem fun m _ ↦ sum_mem fun A _ ↦ hS m _ _

end SatakeTheory.CoarseFunctor.Lambda
