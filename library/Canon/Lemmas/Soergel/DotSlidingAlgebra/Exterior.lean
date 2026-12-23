/-
Homomorphisms and derivations of exterior algebras over a smaller ring.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Derivation.Basic

/-!
# The exterior algebra of a free module over a smaller ring

The exterior algebra of a free module over a commutative `k`-algebra `S` is the free graded
commutative algebra over `S` with odd generators.  Here its homomorphisms to other `k`-algebras and
its graded derivations are described by values on `S` and on the generators.

## Main results

* `ExteriorAlgebra.exists_algHom`: homomorphisms.
* `ExteriorAlgebra.existsUnique_derivation`: graded derivations.
-/

open Matrix

noncomputable section

namespace ExteriorAlgebra

variable {k S A ι : Type*} [CommRing k] [CommRing S] [Algebra k S] [Ring A] [Algebra k A]

section Triangular

variable {R : Type*} [Ring R] (a b c a' b' c' : R)

/-- The upper triangular matrix with diagonal entries `a`, `c` and entry `b` above them. -/
def triangular : Matrix (Fin 2) (Fin 2) R := !![a, b; 0, c]

theorem triangular_mul : triangular a b c * triangular a' b' c' =
    triangular (a * a') (a * b' + b * c') (c * c') := by
  simp [triangular]

theorem triangular_add : triangular a b c + triangular a' b' c' =
    triangular (a + a') (b + b') (c + c') := by
  simp [triangular]

theorem triangular_neg : -triangular a b c = triangular (-a) (-b) (-c) := by
  simp [triangular]

theorem triangular_zero : triangular (0 : R) 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem triangular_one : triangular (1 : R) 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem smul_triangular {k : Type*} [CommRing k] [Algebra k R] (r : k) :
    r • triangular a b c = triangular (r • a) (r • b) (r • c) := by
  simp [triangular]

variable {a b c a' b' c'} in
theorem triangular_congr (ha : a = a') (hb : b = b') (hc : c = c') :
    triangular a b c = triangular a' b' c' := by
  rw [ha, hb, hc]

end Triangular

section Generators

variable [DecidableEq ι]

variable (S) in
/-- The generator of the exterior algebra of a free module with index `i`. -/
def gen (i : ι) : ExteriorAlgebra S (ι → S) := ExteriorAlgebra.ι S (Pi.single i 1)

theorem gen_mul_self (i : ι) : gen S i * gen S i = 0 := ExteriorAlgebra.ι_sq_zero _

theorem gen_mul_gen (i j : ι) : gen S i * gen S j = -(gen S j * gen S i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

variable [Fintype ι]

theorem ι_eq_sum (v : ι → S) :
    ExteriorAlgebra.ι S v = ∑ i, algebraMap S (ExteriorAlgebra S (ι → S)) (v i) * gen S i := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.smul_def, gen, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- An additive property that holds for the coefficients and the generators, and for products,
holds everywhere. -/
theorem induction_gen {p : ExteriorAlgebra S (ι → S) → Prop}
    (hS : ∀ s, p (algebraMap S _ s)) (hgen : ∀ i, p (gen S i)) (hmul : ∀ a b, p a → p b → p (a * b))
    (hadd : ∀ a b, p a → p b → p (a + b)) (a : ExteriorAlgebra S (ι → S)) : p a := by
  have h0 : p 0 := by simpa using hS 0
  refine ExteriorAlgebra.induction hS (fun v => ?_) hmul hadd a
  rw [ι_eq_sum]
  exact Finset.sum_induction _ p hadd h0 fun i _ => hmul _ _ (hS _) (hgen i)

/-- **Homomorphisms from an exterior algebra**, over a smaller ring: the coefficients and the
generators may go to any elements with the relations of an exterior algebra. -/
theorem exists_algHom (f : S →ₐ[k] A) (ξ : ι → A) (hf : ∀ s i, Commute (f s) (ξ i))
    (hsq : ∀ i, ξ i * ξ i = 0) (hξ : ∀ i j, ξ i * ξ j = -(ξ j * ξ i)) :
    ∃ Φ : ExteriorAlgebra S (ι → S) →ₐ[k] A,
      (∀ s, Φ (algebraMap S _ s) = f s) ∧ ∀ i, Φ (gen S i) = ξ i := by
  let C : Subalgebra k A := Subalgebra.centralizer k (Set.range f)
  have hfC (s) : f s ∈ C := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have hξC (i) : ξ i ∈ C := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    exact hf t i
  let fC : S →ₐ[k] C := f.codRestrict C hfC
  let : Algebra S C := fC.toRingHom.toAlgebra' fun s c => Subtype.ext
    (Subalgebra.mem_centralizer_iff k |>.1 c.2 _ ⟨s, rfl⟩)
  have : IsScalarTower k S C := IsScalarTower.of_algebraMap_eq fun r => (fC.commutes r).symm
  let ξC (i : ι) : C := ⟨ξ i, hξC i⟩
  let g : (ι → S) →ₗ[S] C := Fintype.linearCombination S ξC
  have hg (v : ι → S) : g v * g v = 0 := by
    rw [Fintype.linearCombination_apply, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp h => hp ?_)
      (fun _ _ => by simp) fun _ _ => rfl
    · have h : ξC p.1 * ξC p.2 = -(ξC p.2 * ξC p.1) := Subtype.ext (hξ _ _)
      simp only [smul_mul_smul_comm]
      rw [h, mul_comm (v p.1), smul_neg, neg_add_cancel]
    · have h1 : p.2 = p.1 := congrArg Prod.fst h
      have h2 : ξC p.1 * ξC p.1 = 0 := Subtype.ext (hsq _)
      rw [h1, smul_mul_smul_comm, h2, smul_zero]
  let Φ : ExteriorAlgebra S (ι → S) →ₐ[S] C := ExteriorAlgebra.lift S ⟨g, hg⟩
  refine ⟨C.val.comp (Φ.restrictScalars k), fun s => ?_, fun i => ?_⟩
  · exact congrArg Subtype.val (Φ.commutes s)
  · refine (congrArg Subtype.val (ExteriorAlgebra.lift_ι_apply S g hg _)).trans ?_
    simp [g, ξC, Fintype.linearCombination_apply_single]

omit [DecidableEq ι] [Fintype ι] in
theorem algebraMap_smul_eq (c : k) (s : S) : algebraMap S (ExteriorAlgebra S (ι → S)) (c • s) =
    c • algebraMap S (ExteriorAlgebra S (ι → S)) s :=
  map_smul (IsScalarTower.toAlgHom k S (ExteriorAlgebra S (ι → S))) c s

/-- **Derivations of an exterior algebra**, over a smaller ring: a derivation of the coefficients
with odd values extends to a unique graded derivation with any given even values on the
generators. -/
theorem existsUnique_derivation (δ : Derivation k S (ExteriorAlgebra S (ι → S))) (r : ι → S)
    (hδ : ∀ s i, δ s * gen S i = -(gen S i * δ s)) :
    ∃! D : ExteriorAlgebra S (ι → S) →ₗ[k] ExteriorAlgebra S (ι → S),
      (∀ s, D (algebraMap S _ s) = δ s) ∧ (∀ i, D (gen S i) = algebraMap S _ (r i)) ∧
        ∀ a b, D (a * b) = D a * b + CliffordAlgebra.involute a * D b := by
  have hc (s : S) (a : ExteriorAlgebra S (ι → S)) :
      algebraMap S _ s * a = a * algebraMap S _ s := Algebra.commutes s a
  let f : S →ₐ[k] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra S (ι → S)) :=
    AlgHom.ofLinearMap
      { toFun := fun s => triangular (algebraMap S _ s) (δ s) (algebraMap S _ s)
        map_add' := fun s t => by rw [triangular_add, map_add, map_add]
        map_smul' := fun c s =>
          (triangular_congr (algebraMap_smul_eq c s) (δ.map_smul c s)
            (algebraMap_smul_eq c s)).trans (smul_triangular _ _ _ _).symm }
      ((triangular_congr (map_one _) δ.map_one_eq_zero (map_one _)).trans triangular_one)
      fun s t => by
        refine Eq.trans ?_ (triangular_mul _ _ _ _ _ _).symm
        refine triangular_congr (map_mul _ _ _) ?_ (map_mul _ _ _)
        rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, hc t]
  have hf (s) : f s = triangular (algebraMap S _ s) (δ s) (algebraMap S _ s) := rfl
  obtain ⟨Φ, hΦ, hΦξ⟩ := exists_algHom f
    (fun i => triangular (-gen S i) (algebraMap S _ (r i)) (gen S i))
    (fun s i => by
      rw [Commute, SemiconjBy, hf, triangular_mul, triangular_mul]
      refine triangular_congr (hc _ _) ?_ (hc _ _)
      rw [hδ, hc s, neg_mul, add_comm])
    (fun i => by
      rw [triangular_mul, neg_mul_neg, gen_mul_self, neg_mul, hc, neg_add_cancel, triangular_zero])
    (fun i j => by
      rw [triangular_mul, triangular_mul, triangular_neg, neg_mul_neg, neg_mul_neg]
      refine triangular_congr (gen_mul_gen i j) ?_ (gen_mul_gen i j)
      rw [hc (r i), hc (r j), neg_add, neg_mul, neg_mul, neg_neg, add_comm])
  have h (a) : ∃ b, Φ a = triangular (CliffordAlgebra.involute a) b a := by
    induction a using induction_gen with
    | hS s => exact ⟨_, (hΦ s).trans (triangular_congr (AlgHom.commutes _ s).symm rfl rfl)⟩
    | hgen i => exact ⟨_, (hΦξ i).trans
        (triangular_congr (CliffordAlgebra.involute_ι _).symm rfl rfl)⟩
    | hmul a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨_, by rw [map_mul, map_mul, ha, hb, triangular_mul]⟩
    | hadd a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨_, by rw [map_add, map_add, ha, hb, triangular_add]⟩
  have h (a) : Φ a = triangular (CliffordAlgebra.involute a) (Φ a 0 1) a := by
    obtain ⟨b, hb⟩ := h a
    rw [hb]
    rfl
  refine ⟨{ toFun := fun a => Φ a 0 1
            map_add' := fun a b => by simp
            map_smul' := fun c a => by simp },
    ⟨fun s => congrArg (fun M => M 0 1) (hΦ s), fun i => congrArg (fun M => M 0 1) (hΦξ i),
      fun a b => ?_⟩, fun D hD => LinearMap.ext fun a => ?_⟩
  · show Φ (a * b) 0 1 = Φ a 0 1 * b + _ * Φ b 0 1
    rw [map_mul, h a, h b, triangular_mul]
    exact add_comm _ _
  · show D a = Φ a 0 1
    induction a using induction_gen with
    | hS s => exact (hD.1 s).trans (congrArg (fun M => M 0 1) (hΦ s)).symm
    | hgen i => exact (hD.2.1 i).trans (congrArg (fun M => M 0 1) (hΦξ i)).symm
    | hmul a b ha hb =>
      rw [hD.2.2, ha, hb, map_mul, h a, h b, triangular_mul]
      exact add_comm _ _
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]; rfl

end Generators
end ExteriorAlgebra

end
