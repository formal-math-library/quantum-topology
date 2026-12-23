import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ClaspStep
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.TubeDisc
import Mathlib.Algebra.BigOperators.Fin

/-!
# The chains of the model put on a closure of the handles

On a closure of the commutators of the handles whose loops lie in their blocks each chain is built
member by member, the first a meridian circle of the round circle over the centre of its block,
each other a meridian circle of the one before.

## Main definitions

* `Canon.memberSets`, `Canon.chainClasps`: the members and the clasps of the chains.

## Main results

* `Canon.chainsBraid_eq_claspProd`, `Canon.IsBlockPlacing.isClosureOn_chains`
-/

noncomputable section

open Set Metric Function Complex

namespace Canon

/-- The members of the first `m` chains, of the lengths `len`, in their blocks. -/
def memberSets (y : ℕ → ℂ) (ρ : ℝ) (len : ℕ → ℕ) (m : ℕ) :
    List (Set (EuclideanSpace ℝ (Fin 3))) :=
  (List.range m).flatMap fun i => (List.range (len i)).map (memberCore (y i) ρ)

/-- The positions that each member of the first `m` chains clasps, the first beginning after
`o`. -/
def chainClasps (o : ℕ) (len : ℕ → ℕ) (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range (len i)).map fun k =>
    (if k = 0 then 0 else o + (∑ j ∈ Finset.range i, len j) + k,
      o + (∑ j ∈ Finset.range i, len j) + k + 1)

variable {y : ℕ → ℂ} {ρ : ℝ} {len : ℕ → ℕ}

theorem memberSets_succ (m : ℕ) : memberSets y ρ len (m + 1) =
    memberSets y ρ len m ++ (List.range (len m)).map (memberCore (y m) ρ) := by
  simp [memberSets, List.range_succ]

theorem length_memberSets (m : ℕ) :
    (memberSets y ρ len m).length = ∑ j ∈ Finset.range m, len j := by
  induction m with
  | zero => rfl
  | succ m ih => simp [memberSets_succ, ih, Finset.sum_range_succ]

theorem mem_memberSets {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : X ∈ memberSets y ρ len m) : ∃ i < m, ∃ k, X = memberCore (y i) ρ k := by
  simp only [memberSets, List.mem_flatMap, List.mem_range, List.mem_map] at hX
  obtain ⟨i, hi, k, -, rfl⟩ := hX
  exact ⟨i, hi, k, rfl⟩

theorem chainClasps_succ (o m : ℕ) : chainClasps o len (m + 1) = chainClasps o len m ++
    (List.range (len m)).map fun k => (if k = 0 then 0 else o + (∑ j ∈ Finset.range m, len j) + k,
      o + (∑ j ∈ Finset.range m, len j) + k + 1) := by
  simp [chainClasps, List.range_succ]

theorem mem_chainClasps {m : ℕ} {d : ℕ × ℕ} (hd : d ∈ chainClasps 0 len m) :
    d.1 < d.2 ∧ d.2 ≤ ∑ j ∈ Finset.range m, len j := by
  simp only [chainClasps, List.mem_flatMap, List.mem_range, List.mem_map] at hd
  obtain ⟨i, hi, k, hk, rfl⟩ := hd
  have h := Finset.sum_le_sum_of_subset (f := len) (Finset.range_subset_range.2 hi)
  rw [Finset.sum_range_succ] at h
  constructor
  · show (if k = 0 then 0 else _) < 0 + (∑ j ∈ Finset.range i, len j) + k + 1
    split_ifs <;> omega
  · show 0 + (∑ j ∈ Finset.range i, len j) + k + 1 ≤ _
    omega

/-- The clasps of the chains in the model braid. -/
theorem chainsBraid_eq_claspProd (n : ℕ) : ∀ (cs : List (List ℤ)) (o : ℕ),
    BraidGroup.chainsBraid n cs o =
      BraidGroup.claspProd n (chainClasps o (fun i => (cs.getD i []).length) cs.length)
  | [], _ => rfl
  | c :: cs, o => by
    rw [BraidGroup.chainsBraid, chainsBraid_eq_claspProd n cs (o + c.length)]
    simp only [chainClasps, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ, BraidGroup.claspProd_append,
      Finset.sum_range_zero, add_zero, Finset.sum_range_succ']
    congr 1
    · simp [BraidGroup.chainBraid, BraidGroup.claspProd, Function.comp_def]
    · congr 1
      refine List.flatMap_congr fun i _ => List.map_congr_left fun k _ => ?_
      simp [add_assoc, add_left_comm, add_comm]

/-- A set in a list that is not empty is a member. -/
private theorem getD_mem {X : Type*} {l : List (Set X)} {q : ℕ} {v : X} (h : v ∈ l.getD q ∅) :
    l.getD q ∅ ∈ l := by
  by_cases hq : q < l.length
  · rw [List.getD_eq_getElem _ _ hq]
    exact List.getElem_mem hq
  · rw [List.getD_eq_default _ _ (not_lt.1 hq)] at h
    exact absurd h (notMem_empty v)

/-- Distinct components of a link have distinct sets of points. -/
private theorem range_curve_ne {M : Link} {p q : Fin M.numComponents} (h : q ≠ p) :
    range (M.curve q) ≠ range (M.curve p) := fun e => by
  obtain ⟨t, ht⟩ : M.curve q 0 ∈ range (M.curve p) := e ▸ mem_range_self 0
  exact h (M.eq_imp p q t 0 ht).1.symm

namespace IsBlockPlacing

variable {N : ℕ}

theorem memberCore_disjoint (hy : IsBlockPlacing (fun i : Fin N => y i) ρ) (j : Fin N) (k : ℕ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ memberCore (y j) ρ k) :
    SphereThree.firstCoord (toSphereThree v) ∈ closedBall (y j) (2 * ρ) := by
  obtain ⟨z, rfl⟩ := hv
  exact hy.firstCoord_mem_closedBall j
    ((norm_chainTube_snd_lt k (q := (z, (0 : ℂ))) (by simp)).le.trans one_le_two)

/-- From a closure of the handles to one of chains and handles. -/
theorem isClosureOn_chains (hy : IsBlockPlacing (fun i : Fin N => y i) ρ)
    (hray : ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (1 : ℝ) (1 / ‖y i‖),
      (t : ℂ) * y i ∉ closedBall (y j) (2 * ρ))
    {h m : ℕ} (hm : m ≤ N) {B : List (Set (EuclideanSpace ℝ (Fin 3)))}
    (hB : ∀ X ∈ B, ∀ v ∈ X, ∃ j : Fin N, m ≤ (j : ℕ) ∧
      SphereThree.firstCoord (toSphereThree v) ∈ closedBall (y j) (2 * ρ))
    (base : (BraidGroup.handlesBraid (2 * h + 1) h 0).IsClosureOn
      fun q => (range roundCircle :: B).getD q ∅) :
    ∀ i ≤ m, ∀ n, n = 1 + (memberSets y ρ len i).length + 2 * h →
      (BraidGroup.claspProd n (chainClasps 0 len i) *
        BraidGroup.handlesBraid n h (memberSets y ρ len i).length).IsClosureOn
          fun q => (range roundCircle :: (memberSets y ρ len i ++ B)).getD q ∅ := by
  intro i
  induction i with
  | zero =>
    intro _ n hn
    obtain rfl : n = 2 * h + 1 := by
      simp [memberSets] at hn
      omega
    simpa [memberSets, chainClasps] using base
  | succ i ih =>
    intro hi
    set L := (memberSets y ρ len i).length with hL
    have hLs : L = ∑ j ∈ Finset.range i, len j := length_memberSets i
    obtain ⟨I, hI⟩ : ∃ I : Fin N, (I : ℕ) = i := ⟨⟨i, by omega⟩, rfl⟩
    suffices key : ∀ k ≤ len i, ∀ n, n = 1 + (L + k) + 2 * h →
        (BraidGroup.claspProd n (chainClasps 0 len i ++ (List.range k).map fun k =>
          (if k = 0 then 0 else 0 + L + k, 0 + L + k + 1)) *
          BraidGroup.handlesBraid n h (L + k)).IsClosureOn fun q => (range roundCircle ::
            (memberSets y ρ len i ++ (List.range k).map (memberCore (y i) ρ) ++ B)).getD q ∅ by
      intro n hn
      rw [memberSets_succ, chainClasps_succ, ← hLs]
      rw [memberSets_succ, List.length_append, List.length_map, List.length_range] at hn
      simpa only [List.length_append, List.length_map, List.length_range] using key _ le_rfl n hn
    intro k
    induction k with
    | zero =>
      intro _ n hn
      simpa using ih (by omega) n (by simpa using hn)
    | succ k ihk =>
      intro hk n hn
      set A := memberSets y ρ len i ++ (List.range k).map (memberCore (y i) ρ) with hA
      have hAl : A.length = L + k := by simp [A, hL]
      have hstep := BraidGroup.IsClosureOn.clasp (n' := n) (X := memberCore (y i) ρ k)
        (s := if k = 0 then 0 else 0 + L + k) (n := 1 + A.length + 2 * h) rfl (by omega)
        (fun d hd => ?_) (by split_ifs <;> omega) (by rw [hAl]; exact ihk (by omega) _ rfl)
        fun M e hM p hp => ?_
      · rw [hAl] at hstep
        have h1 : A ++ [memberCore (y i) ρ k] =
            memberSets y ρ len i ++ (List.range (k + 1)).map (memberCore (y i) ρ) := by
          simp [A, List.range_succ]
        rw [h1] at hstep
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
          show L + (k + 1) = L + k + 1 from rfl]
        simpa [zero_add, List.range_succ] using hstep
      · rcases List.mem_append.1 hd with hd | hd
        · have := mem_chainClasps hd
          exact ⟨this.1, by omega⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
          rw [List.mem_range] at hj
          constructor
          · show (if j = 0 then 0 else 0 + L + j) < 0 + L + j + 1
            split_ifs <;> omega
          · show 0 + L + j + 1 ≤ _
            omega
      · -- the parent and the others
        have hcase : ∀ q ≠ e p, ∀ v ∈ range (M.curve q),
            range (M.curve q) = range roundCircle ∨
              (∃ j < k, range (M.curve q) = memberCore (y i) ρ j) ∨
              ∃ j : Fin N, j ≠ I ∧
                SphereThree.firstCoord (toSphereThree v) ∈ closedBall (y j) (2 * ρ) := by
          intro q hq v hv
          obtain ⟨q, rfl⟩ := e.surjective q
          rw [hM q] at hv ⊢
          have hmem := getD_mem hv
          rcases List.mem_cons.1 hmem with hc | hc
          · exact .inl hc
          rcases List.mem_append.1 hc with hc | hc
          · rcases List.mem_append.1 hc with hc | hc
            · obtain ⟨j, hj, l, e'⟩ := mem_memberSets hc
              obtain ⟨J, hJ⟩ : ∃ J : Fin N, (J : ℕ) = j := ⟨⟨j, by omega⟩, rfl⟩
              refine .inr (.inr ⟨J, fun c => by rw [c] at hJ; omega,
                hy.memberCore_disjoint J l ?_⟩)
              rw [hJ, ← e']
              exact hv
            · obtain ⟨j, hj, e'⟩ := List.mem_map.1 hc
              exact .inr (.inl ⟨j, List.mem_range.1 hj, e'.symm⟩)
          · obtain ⟨j, hj, hjv⟩ := hB _ hc v hv
            exact .inr (.inr ⟨j, fun c => by rw [c, hI] at hj; omega, hjv⟩)
        have hnot : ∀ q ≠ e p, ∀ v ∈ range (M.curve q), ∀ j : Fin N, j ≠ I →
            SphereThree.firstCoord (toSphereThree v) ∈ closedBall (y j) (2 * ρ) →
              SphereThree.firstCoord (toSphereThree v) ∉ closedBall (y I) (2 * ρ) :=
          fun q _ v _ j hj h1 h2 => Set.disjoint_left.1 (hy.disjoint hj) h1 h2
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hpc : range (M.curve (e p)) = range roundCircle := by
            rw [hM, hp, if_pos rfl, List.getD_cons_zero]
          obtain ⟨η, h1, h2⟩ := hy.exists_disc_roundCircle (M := M) (p := e p) I hpc
            fun q hq v hv t ht hvt => by
              rcases hcase q hq v hv with hc | ⟨j, hj, -⟩ | ⟨j, hjI, hjv⟩
              · exact range_curve_ne hq (hc.trans hpc.symm)
              · exact Nat.not_lt_zero j hj
              · exact hray I j hjI.symm t ht (hvt ▸ hjv)
          exact ⟨η, h1, by rw [h2, hI]⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hkpos
          have hpc : range (M.curve (e p)) = memberCore (y I) ρ k := by
            rw [hM, hp, if_neg (by omega), show 0 + L + (1 + k) = (L + k) + 1 by omega,
              List.getD_cons_succ, List.getD_append _ _ _ _ (by omega), hA,
              List.getD_append_right _ _ _ _ (by omega),
              show L + k - (memberSets y ρ len i).length = k by omega,
              List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hI]
          obtain ⟨η, h1, h2⟩ := hy.exists_disc_chainTube (M := M) (p := e p) I k hpc fun q hq => by
            by_cases hc : range (M.curve q) = range roundCircle
            · exact .inl hc.subset
            by_cases hj : ∃ j < k, range (M.curve q) = memberCore (y I) ρ j
            · exact .inr (.inl hj)
            refine .inr (.inr fun v hv => ?_)
            rcases hcase q hq v hv with h' | ⟨j, hjk, h'⟩ | ⟨j, hjI, hjv⟩
            · exact absurd h' hc
            · rcases Nat.lt_or_ge j k with hlt | hge
              · exact absurd ⟨j, hlt, by rw [hI]; exact h'⟩ hj
              · obtain rfl : j = k := by omega
                exact absurd (h'.trans (by rw [hpc, hI])) (range_curve_ne hq)
            · exact hnot q hq v hv j hjI hjv
          exact ⟨η, h1, by rw [h2, hI, add_comm 1 k]⟩

end IsBlockPlacing

end Canon

end
