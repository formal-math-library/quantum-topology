/-
Chains of tuples of points of a convex set and their barycentric subdivision.
-/
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tuples of points of a convex set

For a convex set of a real vector space the barycentre gives centres for the subdivision of
chains of tuples. The affine map of a tuple from the standard simplex carries barycentric
subdivision to this subdivision. An iterated subdivision of a cycle differs from it by a
boundary, and every entry stays in each convex set that contains the entries of the chain.

* `Convex.tupleCentre`: the barycentre of a tuple in a convex set.
* `Convex.affineTuple`: the affine map of a tuple.
* `TupleComplex.EntriesIn`: all entries of the tuples of a chain lie in a set.
* `TupleComplex.exists_bdry_eq_sub_sd_iterate`: a cycle and its subdivision are homologous by a
  chain with entries in the same sets.
-/

open Finsupp

namespace TupleComplex

variable {V : Type*} {k : ℕ} {S : Set V}

/-- All entries of all tuples of a chain lie in a set. -/
def EntriesIn (S : Set V) {k : ℕ} (c : Chain V k) : Prop := ∀ w ∈ c.support, ∀ i, w i ∈ S

/-- Sums keep the entries in the set. -/
theorem EntriesIn.add {c d : Chain V k} (hc : EntriesIn S c) (hd : EntriesIn S d) :
    EntriesIn S (c + d) := by
  classical
  intro w hw
  rcases Finset.mem_union.1 (support_add hw) with h | h
  exacts [hc w h, hd w h]

/-- Differences keep the entries in the set. -/
theorem EntriesIn.sub {c d : Chain V k} (hc : EntriesIn S c) (hd : EntriesIn S d) :
    EntriesIn S (c - d) := by
  classical
  intro w hw
  rcases Finset.mem_union.1 (support_sub hw) with h | h
  exacts [hc w h, hd w h]

/-- A linear map that keeps the entries of single tuples in a set keeps those of chains. -/
theorem EntriesIn.map_linear {l : ℕ} {c : Chain V k} (hc : EntriesIn S c)
    (φ : Chain V k →ₗ[ℤ] Chain V l) (hφ : ∀ w, (∀ i, w i ∈ S) → EntriesIn S (φ (single w 1))) :
    EntriesIn S (φ c) := by
  classical
  intro w hw
  obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 (SingularSubdivision.support_apply_subset φ c hw)
  exact hφ v (hc v hv) w hwv

/-- A single tuple with entries in the set. -/
theorem entriesIn_single {w : Fin k → V} (hw : ∀ i, w i ∈ S) (a : ℤ) :
    EntriesIn S (single w a) := fun v hv => by
  rw [Finset.mem_singleton.1 (support_single_subset hv)]
  exact hw

/-- The boundary keeps the entries in the set. -/
theorem EntriesIn.bdry {c : Chain V (k + 1)} (hc : EntriesIn S c) :
    EntriesIn S (TupleComplex.bdry V k c) := by
  classical
  refine hc.map_linear _ fun w hw => ?_
  rw [bdry_single]
  intro v hv
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_finsetSum hv)
  rw [Finset.mem_singleton.1 (support_single_subset (support_smul hi))]
  exact fun j => hw _

/-- The cone from a point of the set keeps the entries in the set. -/
theorem EntriesIn.cone {c : Chain V k} (hc : EntriesIn S c) {b : V} (hb : b ∈ S) :
    EntriesIn S (TupleComplex.cone b k c) := fun w hw => by
  obtain ⟨v, hv, rfl⟩ := SingularSubdivision.exists_of_mem_support_cone b k c hw
  exact Fin.cases (by simpa using hb) fun j => by simpa using hc v hv j

variable {ctr : ∀ k : ℕ, (Fin (k + 1) → V) → V}

/-- Subdivision with centres in the set keeps the entries in the set. -/
theorem EntriesIn.sd (hctr : ∀ k v, (∀ i, v i ∈ S) → ctr k v ∈ S) :
    ∀ {k : ℕ} {c : Chain V k}, EntriesIn S c → EntriesIn S (TupleComplex.sd ctr k c)
  | 0, c, hc => by simpa [TupleComplex.sd_zero] using hc
  | k + 1, c, hc => hc.map_linear _ fun w hw => by
      rw [sd_single]
      exact (EntriesIn.sd hctr (entriesIn_single hw 1).bdry).cone (hctr k w hw)

/-- Iterated subdivision keeps the entries in the set. -/
theorem EntriesIn.sd_iterate (hctr : ∀ k v, (∀ i, v i ∈ S) → ctr k v ∈ S) {c : Chain V k}
    (hc : EntriesIn S c) : ∀ m : ℕ, EntriesIn S ((TupleComplex.sd ctr k)^[m] c)
  | 0 => hc
  | m + 1 => by
      rw [Function.iterate_succ_apply']
      exact (hc.sd_iterate hctr m).sd hctr

/-- The homotopy of subdivision with centres in the set keeps the entries in the set. -/
theorem EntriesIn.hty (hctr : ∀ k v, (∀ i, v i ∈ S) → ctr k v ∈ S) :
    ∀ {k : ℕ} {c : Chain V k}, EntriesIn S c → EntriesIn S (TupleComplex.hty ctr k c)
  | 0, c, _ => by simp [TupleComplex.hty_zero, EntriesIn]
  | k + 1, c, hc => hc.map_linear _ fun w hw => by
      rw [hty_single]
      exact ((entriesIn_single hw 1).sub
        (EntriesIn.hty hctr (entriesIn_single hw 1).bdry)).cone (hctr k w hw)

variable (ctr) in
/-- For a cycle the homotopy of subdivision has boundary the cycle minus its subdivision. -/
theorem bdry_hty_of_cycle : ∀ (k : ℕ) (c : Chain V (k + 1)), TupleComplex.bdry V k c = 0 →
    TupleComplex.bdry V (k + 1) (TupleComplex.hty ctr (k + 1) c) =
      c - TupleComplex.sd ctr (k + 1) c
  | 0, c, _ => bdry_hty_zero ctr c
  | k + 1, c, h => by
      have := TupleComplex.bdry_hty ctr k c
      rwa [h, map_zero, add_zero] at this

variable (ctr) in
/-- Iterated subdivision of a cycle is a cycle. -/
theorem bdry_sd_iterate (c : Chain V (k + 1)) (m : ℕ) :
    TupleComplex.bdry V k ((TupleComplex.sd ctr (k + 1))^[m] c) =
      (TupleComplex.sd ctr k)^[m] (TupleComplex.bdry V k c) :=
  Function.Semiconj.iterate_right (f := TupleComplex.bdry V k)
    (fun c => TupleComplex.bdry_sd ctr k c) m c

/-- A cycle and its iterated subdivision differ by the boundary of a chain whose entries lie in
every set closed under centres that contains those of the tuples of the cycle. -/
theorem exists_bdry_eq_sub_sd_iterate (c : Chain V (k + 1)) (hc : TupleComplex.bdry V k c = 0)
    (P : (Fin (k + 2) → V) → Prop)
    (hP : ∀ w ∈ c.support, ∃ S : Set V, (∀ i, w i ∈ S) ∧ (∀ k v, (∀ i, v i ∈ S) → ctr k v ∈ S) ∧
      ∀ v, (∀ i, v i ∈ S) → P v) (m : ℕ) :
    ∃ H : Chain V (k + 2), TupleComplex.bdry V (k + 1) H =
        c - (TupleComplex.sd ctr (k + 1))^[m] c ∧ ∀ v ∈ H.support, P v := by
  classical
  refine ⟨∑ i ∈ Finset.range m, TupleComplex.hty ctr (k + 1)
    ((TupleComplex.sd ctr (k + 1))^[i] c), ?_, fun v hv => ?_⟩
  · rw [map_sum, Finset.sum_congr rfl fun i _ => (bdry_hty_of_cycle ctr k
      ((TupleComplex.sd ctr (k + 1))^[i] c) ?_)]
    · simp only [← Function.iterate_succ_apply' (TupleComplex.sd ctr (k + 1))]
      rw [Finset.sum_range_sub' fun i => (TupleComplex.sd ctr (k + 1))^[i] c]
      rfl
    · rw [bdry_sd_iterate, hc]
      exact Function.iterate_fixed (map_zero _) i
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_finsetSum hv)
    let φ : Chain V (k + 1) →ₗ[ℤ] Chain V (k + 2) :=
      TupleComplex.hty ctr (k + 1) ∘ₗ (TupleComplex.sd ctr (k + 1)) ^ i
    have hφ : ∀ c, φ c = TupleComplex.hty ctr (k + 1) ((TupleComplex.sd ctr (k + 1))^[i] c) :=
      fun c => by simp [φ, Module.End.pow_apply]
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.1
      (SingularSubdivision.support_apply_subset φ c ((hφ c).symm ▸ hi))
    obtain ⟨S, hwS, hS, hSP⟩ := hP w hw
    exact hSP v ((((entriesIn_single hwS 1).sd_iterate hS i).hty hS) v (hφ _ ▸ hvw))

end TupleComplex

namespace Convex

open SingularSubdivision TupleComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)

/-- The barycentre of a tuple of points of a convex set. -/
noncomputable def tupleCentre (k : ℕ) (w : Fin (k + 1) → C) : C :=
  ⟨∑ i, (stdSimplex.barycenter : Splx k) i • (w i : E),
    hC.sum_mem (fun i _ => stdSimplex.zero_le _ i) (stdSimplex.sum_eq_one _)
      fun i _ => (w i).2⟩

/-- A convex set keeps the barycentres of its tuples. -/
theorem tupleCentre_mem {S : Set E} (hS : Convex ℝ S) (k : ℕ) (w : Fin (k + 1) → C)
    (hw : ∀ i, (w i : E) ∈ S) : (hC.tupleCentre k w : E) ∈ S :=
  hS.sum_mem (fun i _ => stdSimplex.zero_le _ i) (stdSimplex.sum_eq_one _) fun i _ => hw i

/-- The affine map of a tuple of points of a convex set. -/
noncomputable def affineTuple {n : ℕ} (w : Fin (n + 1) → C) : C(Splx n, C) where
  toFun t := ⟨∑ i, t i • (w i : E),
    hC.sum_mem (fun i _ => t.2.1 i) (stdSimplex.sum_eq_one t) fun i _ => (w i).2⟩
  continuous_toFun := (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const).subtype_mk _

/-- The affine map of a tuple sends the vertices to the tuple. -/
theorem affineTuple_vertex {n : ℕ} (w : Fin (n + 1) → C) (i : Fin (n + 1)) :
    hC.affineTuple w (stdSimplex.vertex i) = w i :=
  Subtype.ext (by simp [affineTuple, Pi.single_apply])

/-- The affine map of a tuple carries barycentres to barycentres. -/
theorem affineTuple_bary {n : ℕ} (w : Fin (n + 1) → C) (k : ℕ) (v : Fin (k + 1) → Splx n) :
    hC.affineTuple w (bary k v) = hC.tupleCentre k (hC.affineTuple w ∘ v) := by
  refine Subtype.ext ?_
  change ∑ l, bary k v l • (w l : E) = ∑ i, _ • ∑ l, v i l • (w l : E)
  simp only [bary, affine_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The affine map of a tuple carries iterated subdivisions to iterated subdivisions. -/
theorem map_affineTuple_sd_iterate {n : ℕ} (w : Fin (n + 1) → C) (m : ℕ) :
    TupleComplex.map (hC.affineTuple w) (n + 1)
        ((sd bary (n + 1))^[m] (single (fun i => (stdSimplex.vertex i : Splx n)) 1)) =
      (sd hC.tupleCentre (n + 1))^[m] (single w 1) := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, map_single]
    exact congrArg (single · 1) (funext (hC.affineTuple_vertex w))
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      map_sd bary hC.tupleCentre _ (hC.affineTuple_bary w)]

end Convex
