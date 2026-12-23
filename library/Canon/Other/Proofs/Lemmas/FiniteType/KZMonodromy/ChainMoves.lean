import Canon.Other.Proofs.Lemmas.FiniteType.KZ.PhiProduct
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.CollapseChain
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.CollapseProperties
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.TripleCollapse

/-!
# Moves between chains of collapses

Two neighbouring steps of a chain at separated pairs change places without changing the solution,
and regrouping three neighbours multiplies the solution by the associator of their chords.

## Main definitions

* `Canon.NilpotentODE.chainPos`: where a point stands after the collapses of a list.
* `Canon.NilpotentODE.tripleAt`: the three clusters from a position on.

## Main results

* `Canon.NilpotentODE.IsCollapseChain.commute`: what commutes with the family commutes with the
  solution of a chain.
* `Canon.NilpotentODE.IsCollapseChain.swap`: separated steps change places.
* `Canon.NilpotentODE.IsCollapseChain.pullFront`: a step right of a full chain moves before it.
* `Canon.NilpotentODE.IsCollapseChain.regroup`: the associator between two bracketings.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_merge merge_mem merge_of_ne
  merge_isInfinitesimalBraidFamily)

/-- The position of a point after the collapses of a list, each collapse given by the position of
its left point among the points left. -/
def chainPos : List ℕ → ℕ → ℕ
  | [], a => a
  | i :: l, a => chainPos l (if a ≤ i then a else a - 1)

/-- The positions `k`, `k + 1`, `k + 2` as three clusters, all others bare. -/
def tripleAt (k a : ℕ) : Fin 4 :=
  if a = k then 0 else if a = k + 1 then 1 else if a = k + 2 then 2 else 3

/-- The first of three clusters is the position `k`. -/
theorem tripleAt_eq_zero {k a : ℕ} : tripleAt k a = 0 ↔ a = k := by
  rw [tripleAt]
  split_ifs with h₁ h₂ h₃ <;> simp_all [Fin.ext_iff]

/-- The middle one of three clusters is the position `k + 1`. -/
theorem tripleAt_eq_one {k a : ℕ} : tripleAt k a = 1 ↔ a = k + 1 := by
  rw [tripleAt]
  split_ifs with h₁ h₂ h₃ <;> simp_all [Fin.ext_iff]

/-- The last of three clusters is the position `k + 2`. -/
theorem tripleAt_eq_two {k a : ℕ} : tripleAt k a = 2 ↔ a = k + 2 := by
  rw [tripleAt]
  split_ifs with h₁ h₂ h₃ <;> simp_all [Fin.ext_iff]

/-- Collapsing one list and then another. -/
theorem chainPos_append : ∀ (l l' : List ℕ) (a : ℕ),
    chainPos (l ++ l') a = chainPos l' (chainPos l a)
  | [], _, _ => rfl
  | _ :: l, l', _ => chainPos_append l l' _

/-- A full chain shifted by `c` collapses the positions from `c` to `c + M - 1` to `c`. -/
theorem chainPos_map_add (c : ℕ) : ∀ {P : List ℕ} {M : ℕ}, IsFullChain M P → 1 ≤ M → ∀ a,
    chainPos (P.map (· + c)) a = if a < c then a else if a < c + M then c else a + 1 - M
  | [], M, h, h1, a => by
    obtain rfl : M = 1 := le_antisymm h h1
    simp only [List.map_nil, chainPos]
    split_ifs <;> omega
  | i :: P, M, h, h1, a => by
    have hi := h.1
    simp only [List.map_cons, chainPos, chainPos_map_add c h.2 (show 1 ≤ M - 1 by omega)]
    split_ifs <;> omega

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {n : ℕ}

/-- A collapse only sees the values on ordered configurations. -/
theorem IsCollapse.congr {i : Fin n} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}
    {G G₂ : (Fin (n + 1) → ℝ) → 𝔸} {G' G₂' : (Fin n → ℝ) → 𝔸} (h : IsCollapse i T G G')
    (hG : EqOn G G₂ (orderedConfigs (n + 1))) (hG' : EqOn G' G₂' (orderedConfigs n)) :
    IsCollapse i T G₂ G₂' := fun p hp => by
  obtain ⟨b, hb, hmem⟩ := exists_splitPair_interval i hp
  rw [← hG' hp]
  refine (h p hp).congr' (eventually_of_mem (Ioo_mem_nhdsGT hb) fun w hw => ?_)
  rw [hG (splitPair_mem_orderedConfigs i (hmem w (Ioo_subset_Ico_self hw)) hw.1)]

/-- The pair of the first step lies among the points. -/
theorem IsCollapseChain.add_two_le {N : ℕ} {T : Fin N → Fin N → 𝔸} {G : (Fin N → ℝ) → 𝔸}
    {a : ℕ} {l : List ℕ} (h : IsCollapseChain T G (a :: l)) : a + 2 ≤ N := by
  cases h with
  | collapse i _ _ _ _ _ _ _ => have := i.isLt; omega

/-- The first collapse of a chain. -/
theorem IsCollapseChain.uncons {T : Fin (n + 1) → Fin (n + 1) → 𝔸}
    {G : (Fin (n + 1) → ℝ) → 𝔸} {i : Fin n} {l : List ℕ}
    (h : IsCollapseChain T G ((i : ℕ) :: l)) :
    ∃ G', IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1)) ∧ IsCollapse i T G G' ∧
      IsCollapseChain (merge i.predAbove T) G' l := by
  generalize hl : ((i : ℕ) :: l) = l₀ at h
  cases h with
  | base => simp at hl
  | collapse i' _ _ G' l' hG hc h' =>
    obtain ⟨hi, rfl⟩ := List.cons.inj hl
    obtain rfl := Fin.ext hi
    exact ⟨G', hG, hc, h'⟩

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸} {M : ℕ}

/-- An element commuting with the family commutes with the solution of a chain. -/
theorem IsCollapseChain.commute (hM : IsNilpotentSpace I M) {N : ℕ} {T : Fin N → Fin N → 𝔸}
    {G : (Fin N → ℝ) → 𝔸} {l : List ℕ} (h : IsCollapseChain T G l)
    (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I) {x : 𝔸}
    (hx : ∀ a b, Commute x (T a b)) {p : Fin N → ℝ} (hp : p ∈ orderedConfigs N) :
    Commute x (G p) := by
  induction h with
  | base T G hN h => rw [h p hp]; exact Commute.one_right x
  | collapse i T G G' l hG hc _ ih =>
    exact hc.commute hM hT hI hG hx (fun q hq => ih (merge_isInfinitesimalBraidFamily hT _)
      (merge_mem hI _) (commute_merge _ hx) hq) hp

/-- Two neighbouring steps at separated pairs change places. -/
theorem IsCollapseChain.swap (hM : IsNilpotentSpace I M) {N : ℕ} {T : Fin N → Fin N → 𝔸}
    {G : (Fin N → ℝ) → 𝔸} {a b : ℕ} {l : List ℕ} (h : IsCollapseChain T G (a :: b :: l))
    (hab : a + 1 ≤ b) (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I) :
    IsCollapseChain T G ((b + 1) :: a :: l) := by
  cases h with
  | collapse i T G G' _ hG c h' =>
    cases h' with
    | @collapse N' k _ _ G'' _ _ c' h'' =>
      have hk := k.isLt
      set j : Fin (N' + 1) := ⟨(k : ℕ) + 1, by omega⟩
      set i' : Fin N' := ⟨(i : ℕ), by omega⟩
      have hij : (i : ℕ) + 2 ≤ (j : ℕ) := by simp only [j]; omega
      have hj : (k : ℕ) + 1 = (j : ℕ) := rfl
      have hi : (i' : ℕ) = (i : ℕ) := rfl
      have hf := predAbove_comm_of_separated hij hj hi
      have hff : merge i'.predAbove (merge j.predAbove T) =
          merge k.predAbove (merge i.predAbove T) := by rw [merge_merge, merge_merge, hf]
      obtain ⟨G₂', hG₂', c₂'⟩ := exists_isCollapse i' hM (merge_isInfinitesimalBraidFamily hT _)
        (merge_mem hI _) (G' := G'') (by rw [hff]; exact h''.isJointSolutionOn)
        (natCast_mem_orderedConfigs N')
      obtain ⟨G₂, hG₂, c₂⟩ :=
        exists_isCollapse j hM hT hI hG₂' (natCast_mem_orderedConfigs (N' + 1))
      have he : EqOn G G₂ (orderedConfigs (N' + 2)) := eqOn_collapse_collapse hM hT hI
        (splitDir_eq_of_separated hij hj) (splitDir_eq_of_separated' hij hi) hf
        (doubleDir_comm_of_separated hij hj hi) hG hG₂ c c' c₂ c₂' (natCast_mem_orderedConfigs N')
      exact .collapse j T G G₂' _ hG (c₂.congr he.symm (eqOn_refl _ _))
        (.collapse i' _ G₂' G'' l hG₂' c₂' (by rw [hff]; exact h''))

/-- A step just right of a full chain moves before it. -/
theorem IsCollapseChain.pullFront (hM : IsNilpotentSpace I M) {c : ℕ} {l : List ℕ} :
    ∀ {P : List ℕ} {m : ℕ}, IsFullChain m P → 1 ≤ m → ∀ {N : ℕ} {T : Fin N → Fin N → 𝔸}
      {G : (Fin N → ℝ) → 𝔸}, IsInfinitesimalBraidFamily T → (∀ a b, T a b ∈ I) →
      IsCollapseChain T G (P.map (· + c) ++ (c + 1) :: l) →
        IsCollapseChain T G ((c + m) :: (P.map (· + c) ++ l))
  | [], m, hP, hm, _, _, _, _, _, h => by
    obtain rfl : m = 1 := le_antisymm hP hm
    exact h
  | i :: P, m, hP, hm, N, T, G, hT, hI, h => by
    have hi := hP.1
    simp only [List.map_cons, List.cons_append] at h ⊢
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := h.add_two_le; omega⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin N, (j : ℕ) = i + c :=
      ⟨⟨i + c, by have := h.add_two_le; omega⟩, rfl⟩
    rw [← hj] at h
    obtain ⟨G', hG, hc, h'⟩ := h.uncons
    have := (IsCollapseChain.collapse j T G G' _ hG hc (pullFront hM hP.2 (by omega)
      (merge_isInfinitesimalBraidFamily hT _) (merge_mem hI _) h')).swap hM (by omega) hT hI
    rwa [show c + (m - 1) + 1 = c + m by omega, hj] at this

omit [CompleteSpace 𝔸] [NormedAlgebra ℂ 𝔸] in
/-- The merged chord of two clusters of one point each. -/
theorem merge_singleton {m : ℕ} {f : Fin n → Fin m} {T : Fin n → Fin n → 𝔸} {u v : Fin m}
    {a b : Fin n} (huv : u ≠ v) (ha : ∀ x, f x = u ↔ x = a) (hb : ∀ x, f x = v ↔ x = b) :
    merge f T u v = T a b := by
  simp [merge_of_ne _ _ huv, ha, hb, Finset.filter_eq']

/-- Regrouping three neighbours: the solution changes by their associator. -/
theorem IsCollapseChain.regroup (hM : IsNilpotentSpace I M) {k : ℕ} {l : List ℕ} :
    ∀ {pre : List ℕ} {N : ℕ} {T : Fin N → Fin N → 𝔸} {G : (Fin N → ℝ) → 𝔸},
      IsInfinitesimalBraidFamily T → (∀ a b, T a b ∈ I) →
      IsCollapseChain T G (pre ++ k :: k :: l) →
      ∃ Y, IsCollapseChain T Y (pre ++ (k + 1) :: k :: l) ∧ ∀ x ∈ orderedConfigs N,
        G x = Y x * phi (merge (fun a => tripleAt k (chainPos pre a)) T 0 1)
          (merge (fun a => tripleAt k (chainPos pre a)) T 1 2)
  | [], N, T, G, hT, hI, h => by
    simp only [List.nil_append] at h ⊢
    cases h with
    | collapse i₁ T G G' _ hG c h' =>
      generalize hl : ((i₁ : ℕ) :: l) = l₀ at h'
      cases h' with
      | base => simp at hl
      | @collapse N' i _ _ G'' l' hG' c' h'' =>
        obtain ⟨hii, rfl⟩ := List.cons.inj hl
        obtain rfl : i₁ = i.castSucc := Fin.ext (by simpa using hii)
        set A := pairChord i.castSucc T
        set B := pairChord i.succ T
        have hff : merge i.predAbove (merge i.succ.predAbove T) =
            merge i.predAbove (merge i.castSucc.predAbove T) := by
          rw [merge_merge, merge_merge, predAbove_triple]
        obtain ⟨Y', hY', cY'⟩ := exists_isCollapse i hM (merge_isInfinitesimalBraidFamily hT _)
          (merge_mem hI _) (G' := G'') (by rw [hff]; exact h''.isJointSolutionOn)
          (natCast_mem_orderedConfigs N')
        obtain ⟨Y, hY, cY⟩ :=
          exists_isCollapse i.succ hM hT hI hY' (natCast_mem_orderedConfigs (N' + 1))
        have hfA : merge (fun a : Fin (N' + 2) => tripleAt (i.castSucc : ℕ) (chainPos [] a))
            T 0 1 = A := by
          refine merge_singleton (by decide) (fun x => ?_) fun x => ?_ <;>
            simp only [chainPos, tripleAt_eq_zero, tripleAt_eq_one] <;>
            simp [Fin.ext_iff]
        have hfB : merge (fun a : Fin (N' + 2) => tripleAt (i.castSucc : ℕ) (chainPos [] a))
            T 1 2 = B := by
          refine merge_singleton (by decide) (fun x => ?_) fun x => ?_ <;>
            simp only [chainPos, tripleAt_eq_one, tripleAt_eq_two] <;>
            simp [Fin.ext_iff]
        refine ⟨Y, ?_, fun x hx => ?_⟩
        · have : IsCollapseChain T Y ((i.succ : ℕ) :: (i : ℕ) :: l) :=
            .collapse i.succ T Y Y' _ hY cY
              (.collapse i _ Y' G'' l hY' cY' (by rw [hff]; exact h''))
          simpa using this
        rw [hfA, hfB]
        have hφ : ∀ p ∈ orderedConfigs N', Commute (phi A B) (G'' p) := fun p hp => by
          refine h''.commute hM (merge_isInfinitesimalBraidFamily
            (merge_isInfinitesimalBraidFamily hT _) _) (merge_mem (merge_mem hI _) _)
            (fun a b => (commute_phi hM (hI _ _) (hI _ _) ?_ ?_).symm) hp
          · exact (commute_merge _ (commute_pairChord_merge _ hT) a b).symm
          · rw [← hff]
            exact (commute_merge _ (commute_pairChord_merge _ hT) a b).symm
        exact eqOn_triple_collapse i (p := fun a => ((a : ℕ) : ℝ)) (Y' := fun x => Y' x * phi A B)
          (Y'' := fun x => G'' x * phi A B) hM hT hI hG (isJointSolutionOn_mul_const hY _)
          hG' (isJointSolutionOn_mul_const hY' _) h''.isJointSolutionOn
          (by rw [hff]; exact isJointSolutionOn_mul_const h''.isJointSolutionOn _) c c'
          (cY.mul_const _ _) (cY'.mul_const _ _) (natCast_mem_orderedConfigs N')
          (hφ _ (natCast_mem_orderedConfigs N')).eq.symm hx
  | i :: pre, N, T, G, hT, hI, h => by
    simp only [List.cons_append] at h ⊢
    cases h with
    | @collapse N' j T G G' _ hG c h' =>
      obtain ⟨Y', hY', he⟩ := regroup hM (merge_isInfinitesimalBraidFamily hT _) (merge_mem hI _) h'
      obtain ⟨Y, hY, cY⟩ :=
        exists_isCollapse j hM hT hI hY'.isJointSolutionOn (natCast_mem_orderedConfigs N')
      refine ⟨Y, .collapse j T Y Y' _ hY cY hY', fun x hx => ?_⟩
      have hf : (fun a : Fin (N' + 1) => tripleAt k (chainPos ((j : ℕ) :: pre) a)) =
          (fun a : Fin N' => tripleAt k (chainPos pre a)) ∘ j.predAbove := funext fun a => by
        simp [chainPos, predAbove_val]
      rw [hf, ← merge_merge]
      exact c.eqOn j hM hT hI hG (isJointSolutionOn_mul_const hY _)
        ((cY.mul_const j _).congr (eqOn_refl _ _) fun p hp => (he p hp).symm)
        (natCast_mem_orderedConfigs N') hx

end Canon.NilpotentODE
