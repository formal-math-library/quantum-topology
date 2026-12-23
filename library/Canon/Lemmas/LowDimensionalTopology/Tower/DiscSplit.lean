/-
Flat discs split into triangles at their corners.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.KeptDiscs.Move

/-!
# The triangles of a flat disc

A flat disc has a corner on each edge across it.  A triangle is one triangle of its corners, a
square is cut by a diagonal into two.  Every point of the disc has weights on the corners of one
of the triangles, and only one system of such weights.

## Main definitions

* `LowDimensionalTopology.Tower.crossingPairs`, `LowDimensionalTopology.Tower.discPieces`: the corners and triangles
  of a type, as edges of the tetrahedron.
* `LowDimensionalTopology.Tower.discCorner`: the corner of a disc on an edge.

## Main results

* `LowDimensionalTopology.Tower.exists_discWeights`: weights on the corners of a triangle.
* `LowDimensionalTopology.Tower.eq_of_discWeights`: they are unique.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The edges of a tetrahedron across the discs of a type, from the separated corners. -/
def crossingPairs (k : Fin 7) : Finset (Fin 4 × Fin 4) :=
  separatedCorners k ×ˢ (separatedCorners k)ᶜ

/-- The triangles into which a disc of a type is cut, by the edges at their corners: a square is
cut by the diagonal from the edge at the corner `0`. -/
def discPieces : Fin 7 → Finset (Finset (Fin 4 × Fin 4))
  | 0 => {{(0, 1), (0, 2), (0, 3)}}
  | 1 => {{(1, 0), (1, 2), (1, 3)}}
  | 2 => {{(2, 0), (2, 1), (2, 3)}}
  | 3 => {{(3, 0), (3, 1), (3, 2)}}
  | 4 => {{(0, 2), (1, 3), (1, 2)}, {(0, 2), (1, 3), (0, 3)}}
  | 5 => {{(0, 1), (2, 3), (2, 1)}, {(0, 1), (2, 3), (0, 3)}}
  | 6 => {{(0, 1), (3, 2), (3, 1)}, {(0, 1), (3, 2), (0, 2)}}

/-- A crossing pair leads from a separated corner to another. -/
theorem mem_crossingPairs {k : Fin 7} {e : Fin 4 × Fin 4} :
    e ∈ crossingPairs k ↔ e.1 ∈ separatedCorners k ∧ e.2 ∉ separatedCorners k := by
  simp [crossingPairs]

/-- A piece has three corners on crossing edges, which reach every corner. -/
theorem discPieces_spec : ∀ k : Fin 7, (discPieces k).card ≤ 2 ∧ ∀ p ∈ discPieces k,
    p ⊆ crossingPairs k ∧ p.card = 3 ∧ ∀ c : Fin 4, ∃ e ∈ p, c = e.1 ∨ c = e.2 := by
  refine fun k => ⟨by revert k; decide +kernel, fun p hp => ?_⟩
  fin_cases k <;> simp [discPieces] at hp <;> (try casesm* _ ∨ _) <;> subst hp <;> decide +kernel

/-- Every corner of a disc is in a piece. -/
theorem exists_discPiece_mem :
    ∀ k : Fin 7, ∀ e ∈ crossingPairs k, ∃ p ∈ discPieces k, e ∈ p := by
  decide +kernel

/-- Two pieces at a corner share a second corner. -/
theorem exists_common_mem_discPieces : ∀ k : Fin 7, ∀ p ∈ discPieces k, ∀ q ∈ discPieces k,
    ∀ e ∈ p, e ∈ q → ∃ e' ∈ p, e' ≠ e ∧ e' ∈ q := by
  intro k p hp q hq
  fin_cases k <;> simp [discPieces] at hp hq <;> (try casesm* _ ∨ _) <;> subst_vars <;>
    decide +kernel

/-- A corner in a face is on one side there, and the side is in one piece. -/
theorem exists_sideInFace : ∀ k : Fin 7, ∀ e ∈ crossingPairs k, ∀ c : Fin 4, c ≠ e.1 → c ≠ e.2 →
    ∃ e' ∈ crossingPairs k, e' ≠ e ∧ c ≠ e'.1 ∧ c ≠ e'.2 ∧
      (∀ e'' ∈ crossingPairs k, c ≠ e''.1 → c ≠ e''.2 → e'' = e ∨ e'' = e') ∧
      ((discPieces k).filter fun p => {e, e'} ⊆ p).card = 1 := by
  decide +kernel

/-- Two corners of a piece in no common face span the diagonal, which is in two pieces. -/
theorem card_discPieces_diagonal : ∀ k : Fin 7, ∀ p ∈ discPieces k, ∀ e ∈ p, ∀ e' ∈ p, e ≠ e' →
    (∀ c : Fin 4, c = e.1 ∨ c = e.2 ∨ c = e'.1 ∨ c = e'.2) →
      ((discPieces k).filter fun q => {e, e'} ⊆ q).card = 2 := by
  intro k p hp
  fin_cases k <;> simp [discPieces] at hp <;> (try casesm* _ ∨ _) <;> subst_vars <;> decide +kernel

/-- Two edges across in one face reach its three corners. -/
theorem eq_end_of_ne : ∀ k : Fin 7, ∀ e ∈ crossingPairs k, ∀ e' ∈ crossingPairs k, e ≠ e' →
    ∀ c : Fin 4, c ≠ e.1 → c ≠ e.2 → c ≠ e'.1 → c ≠ e'.2 →
      ∀ b, b ≠ c → b = e.1 ∨ b = e.2 ∨ b = e'.1 ∨ b = e'.2 := by
  decide +kernel

/-- A type is one of a triangle or one of a square. -/
theorem discPieces_shape : ∀ k : Fin 7,
    (∃ a b c d : Fin 4, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      crossingPairs k = {(a, b), (a, c), (a, d)} ∧
      discPieces k = {{(a, b), (a, c), (a, d)}}) ∨
    ∃ a a' b b' : Fin 4, (a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a' ≠ b ∧ a' ≠ b' ∧ b ≠ b') ∧
      crossingPairs k = {(a, b), (a, b'), (a', b), (a', b')} ∧
      discPieces k = {{(a, b), (a', b'), (a', b)}, {(a, b), (a', b'), (a, b')}} := by
  decide +kernel

/-- Four different corners are all the corners. -/
private theorem cases_of_four : ∀ a b c d : Fin 4,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d → ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := by
  decide

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ} {k : Fin 7} {j : ℕ} {e : Fin 4 × Fin 4}

/-- The place of the disc `j` of a type on an edge. -/
def discRatio (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (j : ℕ) (e : Fin 4 × Fin 4) : ℝ :=
  ((j : ℝ) + 1 - discWeight x t k e.1) / edgeGaps x t e.1 e.2

/-- The corner of the disc `j` of a type on an edge. -/
def discCorner (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (j : ℕ) (e : Fin 4 × Fin 4) :
    Fin 4 → ℝ :=
  edgePoint e.1 e.2 (discRatio x t k j e)

variable (hx : IsDiscNumbers x) (hj : j < x (t, k.castLE (by norm_num)))
include hx hj

/-- No corner of the tetrahedron has the level of a disc. -/
theorem discWeight_ne (b : Fin 4) : discWeight x t k b ≠ (j : ℝ) + 1 := by
  have hs := isLevelSplit_discWeight hx t k
  have h₁ : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  have h₂ : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  by_cases hb : b ∈ separatedCorners k
  · have := hs.nonpos b hb
    intro h
    linarith
  · have := hs.le b hb
    intro h
    linarith

omit hx hj in
/-- A corner is the crossing of its disc and edge. -/
theorem discCorner_eq_discSpot (x : τ × Fin 10 → ℕ) (t : τ) (j : ℕ) (he : e ∈ crossingPairs k) :
    discCorner x t k j e = discSpot x t k j ⟨e, mem_crossingPairs.1 he⟩ :=
  rfl

/-- A corner lies inside its edge. -/
theorem discRatio_mem_Ioo (he : e ∈ crossingPairs k) : discRatio x t k j e ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, -, h₁, h₂, -⟩ := discSpot_spec hx hj ⟨e, mem_crossingPairs.1 he⟩
  rw [← discCorner_eq_discSpot x t j he] at h₁ h₂
  have hne : e.1 ≠ e.2 := fun h => (mem_crossingPairs.1 he).2 (h ▸ (mem_crossingPairs.1 he).1)
  simp [discCorner, edgePoint, hne] at h₁
  simp [discCorner, edgePoint, hne.symm] at h₂
  exact ⟨h₂, h₁⟩

omit hx hj in
/-- The ends of a crossing pair are different. -/
theorem fst_ne_snd_of_mem (he : e ∈ crossingPairs k) : e.1 ≠ e.2 := fun h => by
  rw [mem_crossingPairs] at he
  exact he.2 (h ▸ he.1)

/-- A corner has its weight at the two ends of its edge. -/
theorem discCorner_ne_zero_iff (he : e ∈ crossingPairs k) (i : Fin 4) :
    discCorner x t k j e i ≠ 0 ↔ i = e.1 ∨ i = e.2 := by
  obtain ⟨h₀, h₁⟩ := discRatio_mem_Ioo hx hj he
  have hne := fst_ne_snd_of_mem he
  rcases eq_or_ne i e.1 with rfl | hi
  · simp [discCorner, edgePoint, hne, (sub_pos.2 h₁).ne']
  rcases eq_or_ne i e.2 with rfl | hi'
  · simp [discCorner, edgePoint, hne.symm, h₀.ne']
  · simp [discCorner, edgePoint, hi, hi']

/-- Different edges give different corners. -/
theorem discCorner_injOn : InjOn (discCorner x t k j) (crossingPairs k) := by
  intro e he e' he' h
  rw [Finset.mem_coe] at he he'
  have hiff : ∀ i, (i = e.1 ∨ i = e.2) ↔ (i = e'.1 ∨ i = e'.2) := fun i => by
    rw [← discCorner_ne_zero_iff hx hj he, ← discCorner_ne_zero_iff hx hj he', h]
  have hm := mem_crossingPairs.1 he
  have hm' := mem_crossingPairs.1 he'
  rcases (hiff e.1).1 (Or.inl rfl) with g | g
  · rcases (hiff e.2).1 (Or.inr rfl) with g' | g'
    · exact absurd (g' ▸ hm'.1) hm.2
    · exact Prod.ext g g'
  · exact absurd (g ▸ hm.1) hm'.2

/-- A corner is a point of its disc. -/
theorem discCorner_mem (he : e ∈ crossingPairs k) :
    discCorner x t k j e ∈ stdSimplex ℝ (Fin 4) ∧
      discLevel x t k (discCorner x t k j e) = (j : ℝ) + 1 := by
  obtain ⟨h₁, -, -, -, h₂⟩ := discSpot_spec hx hj ⟨e, mem_crossingPairs.1 he⟩
  exact ⟨h₁, (discLevel_eq_sum k _).trans h₂⟩

/-- Weights on corners that give a point of the tetrahedron have sum one. -/
theorem sum_discWeights {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    {u : Fin 4 × Fin 4 → ℝ} {p : Finset (Fin 4 × Fin 4)} (hp : p ⊆ crossingPairs k)
    (hu : ∑ e ∈ p, u e • discCorner x t k j e = y) : ∑ e ∈ p, u e = 1 := by
  rw [← hy.2, ← hu]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.mul_sum, (discCorner_mem hx hj (hp he)).1.2, mul_one]

/-- Two points of one level that differ at one corner at most are one. -/
theorem eq_of_level {y z : Fin 4 → ℝ} {a : Fin 4}
    (hy : ∑ i, y i * (discWeight x t k i - ((j : ℝ) + 1)) = 0)
    (hz : ∑ i, z i * (discWeight x t k i - ((j : ℝ) + 1)) = 0)
    (h : ∀ i, i ≠ a → z i = y i) : z = y := by
  have h' : (z a - y a) * (discWeight x t k a - ((j : ℝ) + 1)) = 0 := by
    rw [← Finset.sum_eq_single (s := Finset.univ)
      (f := fun i => (z i - y i) * (discWeight x t k i - ((j : ℝ) + 1))) a
      (fun i _ hi => by simp [h i hi]) (by simp)]
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  funext i
  rcases eq_or_ne i a with rfl | hi
  · rcases mul_eq_zero.1 h' with g | g
    · linarith
    · exact absurd (sub_eq_zero.1 g) (discWeight_ne hx hj i)
  · exact h i hi

/-- Combinations of corners have the level of the disc. -/
theorem sum_level_discCorner {p : Finset (Fin 4 × Fin 4)} (hp : p ⊆ crossingPairs k)
    (u : Fin 4 × Fin 4 → ℝ) :
    ∑ i, (∑ e ∈ p, u e • discCorner x t k j e) i *
      (discWeight x t k i - ((j : ℝ) + 1)) = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  obtain ⟨h₁, h₂⟩ := discCorner_mem hx hj (hp he)
  rw [discLevel_eq_sum] at h₂
  simp only [mul_assoc, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, h₁.2, h₂]
  ring

/-- **Weights on a piece**: every point of a disc has weights on the corners of a piece. -/
theorem exists_discWeights {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    (hl : discLevel x t k y = (j : ℝ) + 1) :
    ∃ p ∈ discPieces k, ∃ u : Fin 4 × Fin 4 → ℝ, (∀ e, 0 ≤ u e) ∧ (∀ e ∉ p, u e = 0) ∧
      ∑ e ∈ p, u e • discCorner x t k j e = y := by
  classical
  have hyl : ∑ i, y i * (discWeight x t k i - ((j : ℝ) + 1)) = 0 := by
    rw [discLevel_eq_sum] at hl
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy.2, hl]
    ring
  rcases discPieces_shape k with ⟨a, b, c, d, hne, hc, hp⟩ | ⟨a, a', b, b', hne, hc, hp⟩
  · set P : Finset (Fin 4 × Fin 4) := {(a, b), (a, c), (a, d)}
    set u : Fin 4 × Fin 4 → ℝ := fun e => if e ∈ P then y e.2 / discRatio x t k j e else 0
    refine ⟨P, by simp [hp], u, fun e => ?_, fun e he => if_neg he, ?_⟩
    · simp only [u]
      split_ifs with he
      · exact div_nonneg (hy.1 _) (discRatio_mem_Ioo hx hj (hc ▸ he)).1.le
      · exact le_rfl
    refine eq_of_level hx hj (a := a) hyl (sum_level_discCorner hx hj hc.ge u) fun i hi => ?_
    have hr : ∀ {e}, e ∈ P → discRatio x t k j e ≠ 0 := fun he =>
      (discRatio_mem_Ioo hx hj (hc ▸ he)).1.ne'
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
    rcases (cases_of_four a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩ i).resolve_left hi with
      rfl | rfl | rfl
    · simp [u, P, discCorner, edgePoint, hbc, hbd, hcd, hab.symm,
        hr (show (a, i) ∈ P by simp [P])]
    · simp [u, P, discCorner, edgePoint, hbc, hbd, hcd, hac.symm, hbc.symm,
        hr (show (a, i) ∈ P by simp [P])]
    · simp [u, P, discCorner, edgePoint, hbc, hbd, hcd, had.symm, hbd.symm,
        hcd.symm, hr (show (a, i) ∈ P by simp [P])]
  · obtain ⟨haa, hab, hab', ha'b, ha'b', hbb⟩ := hne
    have hfour := cases_of_four a a' b b' ⟨haa, hab, hab', ha'b, ha'b', hbb⟩
    have hr : ∀ e ∈ ({(a, b), (a, b'), (a', b), (a', b')} : Finset (Fin 4 × Fin 4)),
        0 < discRatio x t k j e ∧ discRatio x t k j e < 1 := fun e he =>
      discRatio_mem_Ioo hx hj (hc ▸ he)
    obtain ⟨r₁, s₁⟩ := hr (a, b) (by simp)
    obtain ⟨r₂, s₂⟩ := hr (a, b') (by simp)
    obtain ⟨r₃, s₃⟩ := hr (a', b) (by simp)
    obtain ⟨r₄, s₄⟩ := hr (a', b') (by simp)
    set ρ := discRatio x t k j
    have n₁ := (sub_pos.2 s₁).ne'
    have n₂ := (sub_pos.2 s₂).ne'
    have n₄ := (sub_pos.2 s₄).ne'
    rcases le_total (y a / (1 - ρ (a, b))) (y b / ρ (a, b)) with h | h
    · set P : Finset (Fin 4 × Fin 4) := {(a, b), (a', b'), (a', b)}
      set u₁ := y a / (1 - ρ (a, b))
      set u : Fin 4 × Fin 4 → ℝ := fun e => if e = (a, b) then u₁
        else if e = (a', b') then y b' / ρ (a', b')
        else if e = (a', b) then (y b - u₁ * ρ (a, b)) / ρ (a', b) else 0
      have hu₀ : 0 ≤ y b - u₁ * ρ (a, b) := by
        have := (le_div_iff₀ r₁).1 h
        linarith
      refine ⟨P, by simp [hp, P], u, fun e => ?_, fun e he => ?_, ?_⟩
      · simp only [u]
        split_ifs
        exacts [div_nonneg (hy.1 a) (sub_pos.2 s₁).le, div_nonneg (hy.1 b') r₄.le,
          div_nonneg hu₀ r₃.le, le_rfl]
      · simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at he
        simp [u, he]
      refine eq_of_level hx hj (a := a') hyl (sum_level_discCorner hx hj (by
        rw [hc]; simp [P, Finset.insert_subset_iff]) u) fun i hi => ?_
      rcases hfour i with rfl | rfl | rfl | rfl
      · simp [u, P, u₁, discCorner, edgePoint, ← show ρ = discRatio x t k j from rfl, haa, hab,
          hab', hbb, haa.symm, hbb.symm, n₁]
      · exact absurd rfl hi
      · simp [u, P, u₁, discCorner, edgePoint, ← show ρ = discRatio x t k j from rfl, haa,
          hbb, haa.symm, hbb.symm, hab.symm, ha'b.symm, r₃.ne']
      · simp [u, P, u₁, discCorner, edgePoint, ← show ρ = discRatio x t k j from rfl, haa,
          hbb, haa.symm, hbb.symm, hab'.symm, ha'b'.symm, r₄.ne']
    · set P : Finset (Fin 4 × Fin 4) := {(a, b), (a', b'), (a, b')}
      set u₁ := y b / ρ (a, b)
      set u : Fin 4 × Fin 4 → ℝ := fun e => if e = (a, b) then u₁
        else if e = (a', b') then y a' / (1 - ρ (a', b'))
        else if e = (a, b') then (y a - u₁ * (1 - ρ (a, b))) / (1 - ρ (a, b')) else 0
      have hu₀ : 0 ≤ y a - u₁ * (1 - ρ (a, b)) := by
        have := (le_div_iff₀ (sub_pos.2 s₁)).1 h
        linarith
      refine ⟨P, by simp [hp, P], u, fun e => ?_, fun e he => ?_, ?_⟩
      · simp only [u]
        split_ifs
        exacts [div_nonneg (hy.1 b) r₁.le, div_nonneg (hy.1 a') (sub_pos.2 s₄).le,
          div_nonneg hu₀ (sub_pos.2 s₂).le, le_rfl]
      · simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at he
        simp [u, he]
      refine eq_of_level hx hj (a := b') hyl (sum_level_discCorner hx hj (by
        rw [hc]; simp [P, Finset.insert_subset_iff]) u) fun i hi => ?_
      rcases hfour i with rfl | rfl | rfl | rfl
      · simp [u, P, u₁, discCorner, edgePoint, ← show ρ = discRatio x t k j from rfl, haa, hab,
          hab', hbb, haa.symm, hbb.symm, n₂]
      · simp [u, P, u₁, discCorner, edgePoint, ← show ρ = discRatio x t k j from rfl, haa,
          ha'b, ha'b', hbb, haa.symm, hbb.symm, n₄]
      · simp [u, P, u₁, discCorner, edgePoint, ← show ρ = discRatio x t k j from rfl, haa,
          hbb, haa.symm, hbb.symm, hab.symm, ha'b.symm, r₁.ne']
      · exact absurd rfl hi

/-- **The weights are unique**: two systems, each on the corners of a piece, are one. -/
theorem eq_of_discWeights {p q : Finset (Fin 4 × Fin 4)} (hp : p ∈ discPieces k)
    (hq : q ∈ discPieces k) {u v : Fin 4 × Fin 4 → ℝ} (hu₀ : ∀ e, 0 ≤ u e) (hv₀ : ∀ e, 0 ≤ v e)
    (hu : ∀ e ∉ p, u e = 0) (hv : ∀ e ∉ q, v e = 0)
    (h : ∑ e ∈ p, u e • discCorner x t k j e = ∑ e ∈ q, v e • discCorner x t k j e) :
    u = v := by
  classical
  have hpc := ((discPieces_spec k).2 p hp).1
  have hqc := ((discPieces_spec k).2 q hq).1
  rw [Finset.sum_subset hpc fun e _ he => by rw [hu e he, zero_smul],
    Finset.sum_subset hqc fun e _ he => by rw [hv e he, zero_smul]] at h
  suffices hd : ∀ e ∈ crossingPairs k, u e = v e by
    funext e
    by_cases he : e ∈ crossingPairs k
    · exact hd e he
    · rw [hu e fun g => he (hpc g), hv e fun g => he (hqc g)]
  have hi : ∀ i, ∑ e ∈ crossingPairs k, u e * discCorner x t k j e i =
      ∑ e ∈ crossingPairs k, v e * discCorner x t k j e i := fun i => by
    simpa using congrFun h i
  set ρ := discRatio x t k j
  rcases discPieces_shape k with ⟨a, b, c, d, hne, hc, -⟩ | ⟨a, a', b, b', hne, hc, hd⟩
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
    have hr : ∀ e ∈ crossingPairs k, ρ e ≠ 0 := fun e he =>
      (discRatio_mem_Ioo hx hj he).1.ne'
    rw [hc] at hi hr ⊢
    have e₁ := hi b
    have e₂ := hi c
    have e₃ := hi d
    simp [discCorner, edgePoint, ← show ρ = discRatio x t k j from rfl, hbc, hbd,
      hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] at e₁ e₂ e₃
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [e₁.resolve_right (hr _ (by simp)), e₂.resolve_right (hr _ (by simp)),
      e₃.resolve_right (hr _ (by simp))]
  · obtain ⟨haa, hab, hab', ha'b, ha'b', hbb⟩ := hne
    have hr : ∀ e ∈ crossingPairs k, 0 < ρ e ∧ ρ e < 1 := fun e he =>
      discRatio_mem_Ioo hx hj he
    rw [hc] at hi hr ⊢
    obtain ⟨r₁, s₁⟩ := hr (a, b) (by simp)
    obtain ⟨r₂, s₂⟩ := hr (a, b') (by simp)
    obtain ⟨r₃, s₃⟩ := hr (a', b) (by simp)
    obtain ⟨r₄, s₄⟩ := hr (a', b') (by simp)
    have e₁ := hi a
    have e₂ := hi b
    have e₃ := hi b'
    simp [discCorner, edgePoint, ← show ρ = discRatio x t k j from rfl, haa, hab, hab',
      hbb, hab.symm, hab'.symm, ha'b.symm, ha'b'.symm, hbb.symm] at e₁ e₂ e₃
    have hone : ∀ {w : Fin 4 × Fin 4 → ℝ} {s}, s ∈ discPieces k → (∀ e ∉ s, w e = 0) →
        w (a, b') = 0 ∨ w (a', b) = 0 := by
      intro w s hs hw
      rw [hd, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Or.inl (hw _ (by simp [Prod.ext_iff, haa, hbb.symm]))
      · exact Or.inr (hw _ (by simp [Prod.ext_iff, haa.symm, hbb]))
    have h₁ : u (a, b) = v (a, b) := by
      rcases lt_trichotomy (u (a, b)) (v (a, b)) with g | g | g
      · have k₁ : v (a, b') < u (a, b') := by nlinarith
        have k₂ : v (a', b) < u (a', b) := by nlinarith
        rcases hone hp hu with z | z <;> linarith [hv₀ (a, b'), hv₀ (a', b)]
      · exact g
      · have k₁ : u (a, b') < v (a, b') := by nlinarith
        have k₂ : u (a', b) < v (a', b) := by nlinarith
        rcases hone hq hv with z | z <;> linarith [hu₀ (a, b'), hu₀ (a', b)]
    have h₂ : u (a, b') = v (a, b') := by
      rw [h₁] at e₁
      exact mul_right_cancel₀ (sub_pos.2 s₂).ne' (by linarith)
    have h₃ : u (a', b) = v (a', b) := by
      rw [h₁] at e₂
      exact mul_right_cancel₀ r₃.ne' (by linarith)
    have h₄ : u (a', b') = v (a', b') := by
      rw [h₂] at e₃
      exact mul_right_cancel₀ r₄.ne' (by linarith)
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption

end LowDimensionalTopology.Tower
