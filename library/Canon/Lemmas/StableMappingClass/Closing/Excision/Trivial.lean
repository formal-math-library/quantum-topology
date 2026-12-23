/-
Integral chains of a group with trivial action, degree by degree.
-/
import Canon.Lemmas.StableMappingClass.Closing.Induced
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Integral chains with trivial action

A chain of degree one is, up to boundaries, the combination of generators given by homomorphisms
to `ℤ` dual to them, a chain is a boundary when each of its components is one, and a group with
vanishing homology in a degree has all cycles of that degree boundaries.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp CategoryTheory

/-- A chain all of whose components are boundaries in their own degree is a boundary, when the
levels have zero differential. -/
theorem Ladder.exists_d_eq (L : Ladder) (hL : ∀ p (v : L.V p), (L.V p).d v = 0) (x : L.tot)
    (h : ∀ n, ∃ w, (L.φ n).f w = x n) : ∃ W, L.tot.d W = x := by
  classical
  choose w hw using h
  refine ⟨∑ n ∈ DFinsupp.support x, L.inc (n + 1) (w n), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← DirectSum.sum_support_of x]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [L.tot_d_inc_succ, hL, smul_zero, map_zero, zero_add, hw]
  rfl

/-- The components of a cycle are cycles, when the levels have zero differential. -/
theorem Ladder.φ_apply_eq_zero (L : Ladder) (hL : ∀ p (v : L.V p), (L.V p).d v = 0) {x : L.tot}
    (hx : L.tot.d x = 0) (n : ℕ) : (L.φ n).f (x (n + 1)) = 0 := by
  have h := L.totD_apply x n
  rw [hL, smul_zero, zero_add] at h
  rw [← h, show L.totD x = 0 from hx]
  rfl

variable (G : Type) [Group G]

/-- The integers with trivial action. -/
abbrev trivCx : GCx G := modCx (1 : G →* AddMonoid.End ℤ)

/-- The integral chains of degree `n`. -/
abbrev TrivDeg (n : ℕ) : Type := (Fin n → G) →₀ ℤ

variable {G} {H : Type} [Group H]

/-- A homomorphism as an equivariant map of the trivial modules. -/
@[reducible]
def trivMap (f : G →* H) : GHom f (trivCx G) (trivCx H) :=
  modHom _ _ (AddMonoidHom.id ℤ) fun _ _ => rfl

/-- The trivial levels have zero differential. -/
theorem trivCx_level_d (n : ℕ) (v : (chainsLadder (trivCx G)).V n) :
    ((chainsLadder (trivCx G)).V n).d v = 0 :=
  modCx_chains_d _ n v

/-- The boundary of a generator with trivial action. -/
theorem bdry_triv_single (n : ℕ) (g : Fin (n + 1) → G) (m : ℤ) :
    bdry (trivCx G) n (single g m) = single (fun i => g i.succ) m +
      ∑ k : Fin (n + 1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) • single (k.contractNth (· * ·) g) m :=
  bdry_single (trivCx G) n g m

/-- The boundary is the differential of inhomogeneous chains. -/
theorem inhomogeneousChains_d_triv (n : ℕ) (v : TrivDeg G (n + 1)) :
    (ConcreteCategory.hom ((groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).d (n + 1) n)) v =
      bdry (trivCx G) n v := by
  rw [bdry_eq]
  simp only [ChainComplex.of_d]
  rfl

/-- Vanishing homology makes cycles boundaries. -/
theorem exists_bdry_eq_of_isZero {n : ℕ}
    (h : Limits.IsZero (groupHomology (Rep.trivial ℤ G ℤ) (n + 1))) (v : TrivDeg G (n + 1))
    (hv : bdry (trivCx G) n v = 0) : ∃ w, bdry (trivCx G) (n + 1) w = v := by
  have he : (groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]; exact h
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at he
  obtain ⟨w, hw⟩ := he v ((inhomogeneousChains_d_triv n v).trans hv)
  exact ⟨w, (inhomogeneousChains_d_triv (n + 1) w).symm.trans hw⟩

/-- The boundary in degree zero vanishes. -/
theorem bdry_triv_zero (v : TrivDeg G 1) : bdry (trivCx G) 0 v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single g m =>
    rw [bdry_triv_single]
    simp [Subsingleton.elim (fun i : Fin 0 => g i.succ) (Fin.contractNth 0 (· * ·) g)]

/-- The chain of one element. -/
def oneChain (x : G) : TrivDeg G 1 := single (fun _ => x) 1

/-- A boundary in degree one. -/
theorem bdry_pair (x y : G) (m : ℤ) :
    bdry (trivCx G) 1 (single (Fin.cons x fun _ => y) m) =
      m • oneChain y - m • oneChain (x * y) + m • oneChain x := by
  rw [bdry_triv_single, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).contractNth (· * ·) (Fin.cons x fun _ => y) = fun _ => x * y :=
    funext fun i => by obtain rfl := Fin.fin_one_eq_zero i; simp [Fin.contractNth]
  have h1 : (1 : Fin 2).contractNth (· * ·) (Fin.cons x fun _ => y) = fun _ => x :=
    funext fun i => by obtain rfl := Fin.fin_one_eq_zero i; simp [Fin.contractNth]
  simp [h0, h1, oneChain]
  abel

/-- The additive map of degree one chains of a function on the group. -/
def oneEval {A : Type} [AddCommGroup A] (e : G → A) : TrivDeg G 1 →+ A :=
  Finsupp.liftAddHom fun g => zmultiplesHom A (e (g 0))

omit [Group G] in
/-- The value on a generator. -/
@[simp]
theorem oneEval_single {A : Type} [AddCommGroup A] (e : G → A) (g : Fin 1 → G) (m : ℤ) :
    oneEval e (single g m) = m • e (g 0) := by
  simp [oneEval]

omit [Group G] in
/-- The value on the chain of one element. -/
@[simp]
theorem oneEval_oneChain {A : Type} [AddCommGroup A] (e : G → A) (x : G) :
    oneEval e (oneChain x) = e x := by
  simp [oneChain]

/-- A homomorphism kills boundaries. -/
theorem oneEval_bdry {A : Type} [AddCommGroup A] (e : G → A) (he : ∀ x y, e (x * y) = e x + e y)
    (w : TrivDeg G 2) : oneEval e (bdry (trivCx G) 1 w) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single g m =>
    have hg : g = Fin.cons (g 0) fun _ => g 1 := funext fun i => by fin_cases i <;> rfl
    rw [hg, bdry_pair, map_add, map_sub, map_zsmul, map_zsmul, map_zsmul, oneEval_oneChain,
      oneEval_oneChain, oneEval_oneChain, he, smul_add]
    abel

/-- **Chains of degree one modulo boundaries** are read off from homomorphisms to `ℤ` dual to
generators. -/
theorem exists_bdry_eq_sub {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → G)
    (hgen : Subgroup.closure (Set.range x) = ⊤) (e : ι → G → ℤ)
    (he : ∀ i a b, e i (a * b) = e i a + e i b) (hdual : ∀ i j, e i (x j) = if i = j then 1 else 0)
    (v : TrivDeg G 1) :
    ∃ w, bdry (trivCx G) 1 w = v - ∑ i, oneEval (e i) v • oneChain (x i) := by
  let Ψ : TrivDeg G 1 →+ TrivDeg G 1 :=
    AddMonoidHom.id _ - ∑ i, (zmultiplesHom _ (oneChain (x i))).comp (oneEval (e i))
  have hΨ : ∀ v, Ψ v = v - ∑ i, oneEval (e i) v • oneChain (x i) := fun v => by simp [Ψ]
  let S : AddSubgroup (TrivDeg G 1) := (bdry (trivCx G) 1).range.comap Ψ
  have hB : ∀ w, bdry (trivCx G) 1 w ∈ S := fun w => ⟨w, by simp [hΨ, oneEval_bdry _ (he _)]⟩
  have hpair : ∀ a b, oneChain b - oneChain (a * b) + oneChain a ∈ S := fun a b => by
    have h := hB (single (Fin.cons a fun _ => b) (1 : ℤ))
    erw [bdry_pair] at h
    simpa only [one_smul] using h
  have hmul : ∀ a b, oneChain a ∈ S → oneChain b ∈ S → oneChain (a * b) ∈ S := fun a b ha hb => by
    convert sub_mem (add_mem hb ha) (hpair a b) using 1
    abel
  have hone : oneChain (1 : G) ∈ S := by
    simpa using hpair 1 1
  let K : Subgroup G :=
    { carrier := {a | oneChain a ∈ S}
      mul_mem' := fun {a b} ha hb => hmul a b ha hb
      one_mem' := hone
      inv_mem' := fun {a} ha => by
        change oneChain a⁻¹ ∈ S
        have h := sub_mem (add_mem (hpair a⁻¹ a) hone) ha
        rw [inv_mul_cancel] at h
        convert h using 1
        abel }
  have hK : K = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨0, ?_⟩
    rw [hΨ, map_zero]
    simp [hdual, ite_smul]
  have hS : v ∈ S := by
    induction v using Finsupp.induction_linear with
    | zero => exact zero_mem S
    | add a b ha hb => exact add_mem ha hb
    | single g m =>
      have hg : g 0 ∈ K := hK ▸ Subgroup.mem_top _
      have := zsmul_mem (show oneChain (g 0) ∈ S from hg) m
      convert this using 1
      rw [oneChain, smul_single, smul_eq_mul, mul_one]
      congr 1
      exact funext fun i => by rw [Fin.fin_one_eq_zero i]
  obtain ⟨w, hw⟩ := hS
  exact ⟨w, hw.trans (hΨ v)⟩

end StableMappingClass.Closing
