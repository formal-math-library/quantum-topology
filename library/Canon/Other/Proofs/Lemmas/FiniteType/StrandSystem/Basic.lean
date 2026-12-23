import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Systems of modules with substitutions of strands

A strand system assigns a module to every number of strands and a linear map to every substitution
of strands, functorially, such that the alternating sum over the ways of emptying more strands
than its degree vanishes. Chord diagrams on strands of a fixed order form one, and so do the
tensor powers of an enveloping algebra cut off in a filtration degree.

## Main definitions

* `Canon.FiniteType.StrandSystem`: modules with substitutions of strands and a degree bound.
* `Canon.FiniteType.StrandSystem.coboundary`: the coboundary from two strands to three.
* `Canon.FiniteType.StrandSystem.restrict`, `Canon.FiniteType.StrandSystem.quotient`: subsystems
  and quotient systems.
-/

noncomputable section

namespace Canon.FiniteType

/-- A condition that holds of one strand only selects that strand. -/
theorem filter_finRange_eq_singleton {m : ℕ} {p : Fin m → Prop} [DecidablePred p] {s : Fin m}
    (h : ∀ t, p t ↔ t = s) : (List.finRange m).filter (fun t => decide (p t)) = [s] := by
  rw [List.filter_congr (q := (· == s)) fun t _ => by simp [h, beq_eq_decide], List.filter_beq,
    List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange _)]
  rfl

/-- The strands over each place of an embedding followed by an embedding. -/
theorem flatMap_filter_embedding {a b c : ℕ} (ι : Fin a ↪ Fin b) (κ : Fin b ↪ Fin c)
    (j : Fin c) :
    (((List.finRange b).filter fun t => κ t = j).flatMap fun t =>
        (List.finRange a).filter fun s => ι s = t) =
      (List.finRange a).filter fun s => κ (ι s) = j := by
  by_cases h : ∃ t, κ t = j
  · obtain ⟨t, rfl⟩ := h
    rw [filter_finRange_eq_singleton (fun u => κ.injective.eq_iff), List.flatMap_singleton]
    simp
  · rw [List.filter_eq_nil_iff.2 fun u _ => by simpa using fun e => h ⟨u, e⟩, List.flatMap_nil]
    exact (List.filter_eq_nil_iff.2 fun u _ => by simpa using fun e => h ⟨ι u, e⟩).symm

/-- Modules `V m`, one for each number `m` of strands, with a linear map for every substitution
`σ`, which makes the new strand `j` out of copies of the old strands listed by `σ j`, and a
bound on the number of strands that an element can occupy. -/
structure StrandSystem (k : Type*) [CommRing k] (V : ℕ → Type*) [∀ m, AddCommGroup (V m)]
    [∀ m, Module k (V m)] where
  /-- The number of strands that an element can occupy. -/
  degree : ℕ
  /-- The map of a substitution. -/
  subst {a b : ℕ} (σ : Fin b → List (Fin a)) : V a →ₗ[k] V b
  /-- Replacing every strand by itself changes nothing. -/
  subst_id {a : ℕ} (x : V a) : subst (fun j => [j]) x = x
  /-- Substitutions compose. -/
  subst_subst {a b c : ℕ} (σ : Fin b → List (Fin a)) (τ : Fin c → List (Fin b)) (x : V a) :
    subst τ (subst σ x) = subst (fun j => (τ j).flatMap σ) x
  /-- More strands than the degree cannot all be occupied. -/
  alternatingSum {a : ℕ} (T : Finset (Fin a)) (hT : degree < T.card) (x : V a) :
    ∑ U ∈ T.powerset, (-1 : k) ^ U.card •
      subst (fun j => if j ∈ U then [] else [j]) x = 0

namespace StrandSystem

variable {k : Type*} [CommRing k] {V : ℕ → Type*} [∀ m, AddCommGroup (V m)]
  [∀ m, Module k (V m)] (S : StrandSystem k V) {a b c : ℕ}

/-- Pulling back along a map of strands. -/
def pull (f : Fin b → Fin a) : V a →ₗ[k] V b :=
  S.subst fun j => [f j]

/-- Adding bare strands along an injection. -/
def extend (ι : Fin a ↪ Fin b) : V a →ₗ[k] V b :=
  S.subst fun j => (List.finRange a).filter fun s => ι s = j

/-- Deleting the strand `i`. -/
def delete (i : Fin (a + 1)) : V (a + 1) →ₗ[k] V a :=
  S.pull i.succAbove

/-- Doubling the strand `i`. -/
def double (i : Fin a) : V a →ₗ[k] V (a + 1) :=
  S.pull i.predAbove

/-- Moving the strand `s` to the place `σ s`. -/
def permute (σ : Equiv.Perm (Fin a)) : V a →ₗ[k] V a :=
  S.pull σ.symm

/-- The coboundary `ψ₂₃ + (id ⊗ Δ)ψ - (Δ ⊗ id)ψ - ψ₁₂` of an element on two strands. -/
def coboundary : V 2 →ₗ[k] V 3 :=
  S.extend (Fin.succEmb 2) + S.double 1 - S.double 0 - S.extend Fin.castSuccEmb

theorem pull_pull (f : Fin b → Fin a) (g : Fin c → Fin b) (x : V a) :
    S.pull g (S.pull f x) = S.pull (f ∘ g) x := by
  rw [pull, pull, S.subst_subst]
  simp [pull]

theorem pull_id (x : V a) : S.pull id x = x :=
  S.subst_id x

theorem extend_extend (ι : Fin a ↪ Fin b) (κ : Fin b ↪ Fin c) (x : V a) :
    S.extend κ (S.extend ι x) = S.extend (ι.trans κ) x := by
  rw [extend, extend, S.subst_subst]
  simp only [flatMap_filter_embedding, extend, Function.Embedding.trans_apply]

theorem permute_eq_extend (σ : Equiv.Perm (Fin a)) (x : V a) :
    S.permute σ x = S.extend σ.toEmbedding x := by
  rw [permute, pull, extend]
  congr 2
  funext j
  exact (filter_finRange_eq_singleton fun t => σ.eq_symm_apply.symm).symm

theorem permute_permute (σ τ : Equiv.Perm (Fin a)) (x : V a) :
    S.permute τ (S.permute σ x) = S.permute (σ.trans τ) x :=
  S.pull_pull _ _ x

theorem permute_extend (ι : Fin a ↪ Fin b) (σ : Equiv.Perm (Fin b)) (x : V a) :
    S.permute σ (S.extend ι x) = S.extend (ι.trans σ.toEmbedding) x := by
  rw [permute_eq_extend, extend_extend]

theorem extend_permute (σ : Equiv.Perm (Fin a)) (ι : Fin a ↪ Fin b) (x : V a) :
    S.extend ι (S.permute σ x) = S.extend (σ.toEmbedding.trans ι) x := by
  rw [permute_eq_extend, extend_extend]

/-- The system on submodules that all substitutions respect. -/
def restrict (W : ∀ m, Submodule k (V m))
    (h : ∀ {a b} (σ : Fin b → List (Fin a)), ∀ x ∈ W a, S.subst σ x ∈ W b) :
    StrandSystem k fun m => W m where
  degree := S.degree
  subst σ := (S.subst σ).restrict (h σ)
  subst_id x := Subtype.ext (S.subst_id x.1)
  subst_subst σ τ x := Subtype.ext (S.subst_subst σ τ x.1)
  alternatingSum T hT x := Subtype.ext (by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero,
      LinearMap.coe_restrict_apply] using S.alternatingSum T hT x.1)

@[simp]
theorem restrict_degree (W : ∀ m, Submodule k (V m))
    (h : ∀ {a b} (σ : Fin b → List (Fin a)), ∀ x ∈ W a, S.subst σ x ∈ W b) :
    (S.restrict W h).degree = S.degree :=
  rfl

@[simp]
theorem coe_restrict_subst (W : ∀ m, Submodule k (V m))
    (h : ∀ {a b} (σ : Fin b → List (Fin a)), ∀ x ∈ W a, S.subst σ x ∈ W b)
    (σ : Fin b → List (Fin a)) (x : W a) :
    ((S.restrict W h).subst σ x : V b) = S.subst σ x :=
  rfl

/-- The system on quotients by submodules that all substitutions respect. -/
def quotient (K : ∀ m, Submodule k (V m))
    (h : ∀ {a b} (σ : Fin b → List (Fin a)), ∀ x ∈ K a, S.subst σ x ∈ K b) :
    StrandSystem k fun m => V m ⧸ K m where
  degree := S.degree
  subst σ := Submodule.mapQ _ _ (S.subst σ) (h σ)
  subst_id x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => rw [Submodule.mapQ_apply, S.subst_id]
  subst_subst σ τ x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, S.subst_subst]
  alternatingSum T hT x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul]
      simp only [← Submodule.mkQ_apply, ← map_sum, S.alternatingSum T hT x, map_zero]

@[simp]
theorem quotient_subst_mk (K : ∀ m, Submodule k (V m))
    (h : ∀ {a b} (σ : Fin b → List (Fin a)), ∀ x ∈ K a, S.subst σ x ∈ K b)
    (σ : Fin b → List (Fin a)) (x : V a) :
    (S.quotient K h).subst σ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (S.subst σ x) :=
  rfl

end StrandSystem

end Canon.FiniteType
