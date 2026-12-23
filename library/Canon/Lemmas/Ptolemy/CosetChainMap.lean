/-
Chain maps from generic tuples of cosets to chains relative to cosets.
-/
import Canon.Lemmas.Ptolemy.CosetChains
import Canon.Lemmas.Ptolemy.TupleTarget

/-!
# Chain maps from tuples of cosets

An equivariant map from a complex with a permuted basis to an exact complex, given in low degrees,
extends to all degrees. For the tuples of cosets in general position and the chains of `SL(n, ℂ)`
relative to cosets, a choice of edges between any two cosets and of triangles on their boundaries
extends to a chain map.

Route: the source fills the edges, triangles and tetrahedra by explicit paths and cells; here only
the fillings of degree one and two are prescribed, and those above are chosen by exactness.

## Main results

* `EquivariantChain.exists_chainMap_extending`: extension from low degrees.
* `Ptolemy.CosetChains.exists_chainMap`: chain maps from the tuples.
-/

open Finsupp

noncomputable section

namespace EquivariantChain

variable {G : Type*} [Group G] {S : ℕ → Type*} [∀ n, MulAction G (S n)] {T : ℕ → Type*}
  [∀ n, AddCommGroup (T n)] [∀ n, DistribMulAction G (T n)]
  {d : ∀ n, S (n + 1) → S n →₀ ℤ} {δ : ∀ n, T (n + 1) →+ T n}

/-- An equivariant map that commutes with the boundaries in low degrees extends to an equivariant
chain map. -/
theorem exists_chainMap_extending (hd : ∀ n (g : G) s, d n (g • s) = mapDomain (g • ·) (d n s))
    (hdd : ∀ n s, linearCombination ℤ (d n) (d (n + 1) s) = 0)
    (hfree : ∀ n (g : G) (s : S (n + 1)), g • s = s → g = 1)
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t) (f : ∀ n, S n → T n) (m : ℕ)
    (hf : ∀ n ≤ m + 1, ∀ (g : G) s, f n (g • s) = g • f n s)
    (hcomm : ∀ n ≤ m, ∀ s, δ n (f (n + 1) s) = linearCombination ℤ (f n) (d n s)) :
    ∃ ψ : ∀ n, S n → T n, IsChainMap (G := G) d δ ψ ∧ ∀ n ≤ m + 1, ψ n = f n := by
  let Good : ∀ n, (S n → T n) → Prop := fun n a =>
    ((∀ (g : G) s, a (g • s) = g • a s) ∧ ∀ s, ∃ t, δ n t = linearCombination ℤ a (d n s)) ∧
      (n ≤ m + 1 → a = f n)
  have good₀ : Good 0 (f 0) :=
    ⟨⟨hf 0 (Nat.zero_le _), fun s => ⟨f 1 s, hcomm 0 (Nat.zero_le _) s⟩⟩, fun _ => rfl⟩
  have step : ∀ n (a : {a : S n → T n // Good n a}),
      ∃ b : {b : S (n + 1) → T (n + 1) // Good (n + 1) b},
        ∀ s, δ n (b.1 s) = linearCombination ℤ a.1 (d n s) := fun n a => by
    obtain ⟨b, hb, hb', hbf⟩ : ∃ b : S (n + 1) → T (n + 1),
        (∀ (g : G) s, b (g • s) = g • b s) ∧
          (∀ s, δ n (b s) = linearCombination ℤ a.1 (d n s)) ∧
          (n + 1 ≤ m + 1 → b = f (n + 1)) := by
      by_cases h : n + 1 ≤ m + 1
      · exact ⟨f (n + 1), hf _ h, fun s => by rw [a.2.2 (by omega), hcomm n (by omega)],
          fun _ => rfl⟩
      · obtain ⟨b, hb, hb'⟩ := exists_equivariant_lift hδ (hfree n) _
          (fun g s => by rw [hd, linearCombination_mapDomain_smul a.1 a.2.1.1]) a.2.1.2
        exact ⟨b, hb, hb', fun h' => absurd h' h⟩
    refine ⟨⟨b, ⟨hb, fun s => hexact n _ ?_⟩, hbf⟩, hb'⟩
    rw [boundary_linearCombination hb', hdd, map_zero]
  choose next hnext using step
  let F : ∀ n, {a : S n → T n // Good n a} := fun n => Nat.rec ⟨f 0, good₀⟩ next n
  exact ⟨fun n => (F n).1, ⟨fun n => (F n).2.1.1, fun n s => hnext n (F n) s⟩,
    fun n hn => (F n).2.2 hn⟩

end EquivariantChain

namespace CuspChains.TupleSystem

variable {G X : Type*} [Group G] [MulAction G X] (Q : TupleSystem G X)

/-- The linear extension of the boundary of one tuple is the boundary. -/
theorem linearCombination_boundary_single (k : ℕ) (z : Q.Simplex (k + 1) →₀ ℤ) :
    linearCombination ℤ (fun x => Q.boundary k (single x 1)) z = Q.boundary k z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single x m => rw [linearCombination_single, ← map_smul, smul_single_one]

/-- The boundary of a boundary vanishes. -/
theorem boundary_boundary_single (k : ℕ) (x : Q.Simplex (k + 2)) :
    Q.boundary k (Q.boundary (k + 1) (single x 1)) = 0 := by
  refine Eq.trans ?_ (DecoratedSimplex.sum_sum_succAbove fun e : Fin (k + 1) → Fin (k + 3) =>
    open scoped Classical in
    if he : StrictMono e then
      single (⟨x.1 ∘ e, Q.comp_mem e he x.2⟩ : Q.Simplex k) (1 : ℤ) else 0)
  simp only [boundary_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos ((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove j))]
  rfl

end CuspChains.TupleSystem

namespace Ptolemy.CosetChains

open Matrix EquivariantChain

variable {n : ℕ} {h : ∀ g : SpecialLinearGroup (Fin n) ℂ, ∃ a : SpecialLinearGroup (Fin n) ℂ,
  ∀ y : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n, g • y = a • y}

/-- **An equivariant choice in degrees one and two extends to a chain map.** -/
theorem exists_chainMap
    (f₁ : (cosetTuples h).Simplex 1 → CosetChains n 1)
    (f₂ : (cosetTuples h).Simplex 2 → CosetChains n 2)
    (hf₁ : ∀ (a : SpecialLinearGroup (Fin n) ℂ) x, f₁ (a • x) = a • f₁ x)
    (hf₂ : ∀ (a : SpecialLinearGroup (Fin n) ℂ) x, f₂ (a • x) = a • f₂ x)
    (h₁ : ∀ x, boundary n 0 (f₁ x) = point n (x.1 1) - point n (x.1 0))
    (h₂ : ∀ x, boundary n 1 (f₂ x) =
      linearCombination ℤ f₁ ((cosetTuples h).boundary 1 (single x 1))) :
    ∃ ψ : ∀ k, (cosetTuples h).Simplex k → CosetChains n k,
      IsChainMap (G := SpecialLinearGroup (Fin n) ℂ)
        (fun k x => (cosetTuples h).boundary k (single x 1)) (boundary n) ψ ∧
      (∀ x, ψ 0 x = point n (x.1 0)) ∧ ψ 1 = f₁ ∧ ψ 2 = f₂ := by
  let f : ∀ k, (cosetTuples h).Simplex k → CosetChains n k
    | 0 => fun x => point n (x.1 0)
    | 1 => f₁
    | 2 => f₂
    | _ + 3 => fun _ => 0
  obtain ⟨ψ, hψ, hψf⟩ := exists_chainMap_extending (G := SpecialLinearGroup (Fin n) ℂ)
    (d := fun k x => (cosetTuples h).boundary k (single x 1)) (δ := boundary n)
    (fun k a x => by rw [← (cosetTuples h).boundary_smul, mapDomain_single])
    (fun k x => by
      rw [(cosetTuples h).linearCombination_boundary_single,
        (cosetTuples h).boundary_boundary_single])
    (fun k a x hx => eq_one_of_smul_eq_of_mem x.2 fun i => congrFun (congrArg Subtype.val hx) i)
    (boundary_smul n) (exists_boundary_eq n) f 1
    (fun k hk a x => by
      match k, hk, x with
      | 0, _, x => exact point_smul n a (x.1 0)
      | 1, _, x => exact hf₁ a x
      | 2, _, x => exact hf₂ a x)
    (fun k hk x => by
      match k, hk, x with
      | 0, _, x =>
        rw [(cosetTuples h).boundary_single, Fin.sum_univ_two, map_add, map_smul, map_smul,
          linearCombination_single, linearCombination_single]
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
        exact (h₁ x).trans (sub_eq_add_neg _ _)
      | 1, _, x => exact h₂ x)
  exact ⟨ψ, hψ, fun x => congrFun (hψf 0 (by omega)) x, hψf 1 (by omega), hψf 2 (by omega)⟩

end Ptolemy.CosetChains

end
