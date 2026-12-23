import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCycles
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSegment
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChainSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagSimplices
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Ribbon cycles from closed chains of corners

A closed chain of distinct corners, each two consecutive spanning a flag, is a ribbon cycle: the
weights run affinely from corner to corner. They do not repeat within a period because a flag has
at most two corners.

## Main definitions

* `Canon.cyclicInterpolation`, `Canon.cornerWeights`.

## Main results

* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_ribbonCycle`.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

section Interpolation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The periodic curve running affinely through `v 0, …, v m` in equal times over a period. -/
def cyclicInterpolation (v : ℕ → E) (m : ℕ) (t : ℝ) : E :=
  v 0 + ∑ j ∈ Finset.range m,
    (projIcc 0 1 zero_le_one (m * Int.fract t - j) : ℝ) • (v (j + 1) - v j)

theorem periodic_cyclicInterpolation (v : ℕ → E) (m : ℕ) :
    Periodic (cyclicInterpolation v m) 1 := fun t => by
  simp [cyclicInterpolation, Int.fract_add_one]

variable {v : ℕ → E} {m : ℕ}

theorem interpolation_piece {i : ℕ} (hi : i < m) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    v 0 + ∑ j ∈ Finset.range m,
        (projIcc 0 1 zero_le_one ((i : ℝ) + θ - j) : ℝ) • (v (j + 1) - v j) =
      (1 - θ) • v i + θ • v (i + 1) := by
  have hlt : ∀ j, j < i →
      (projIcc 0 1 zero_le_one ((i : ℝ) + θ - j) : ℝ) = 1 := fun j hj => by
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj
    rw [projIcc_of_right_le _ (by linarith [hθ.1])]
  have hgt : ∀ j, i + 1 ≤ j →
      (projIcc 0 1 zero_le_one ((i : ℝ) + θ - j) : ℝ) = 0 := fun j hj => by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj
    rw [projIcc_of_le_left _ (by linarith [hθ.2])]
  have hrest : ∑ j ∈ Finset.Ico (i + 1) m,
      (projIcc 0 1 zero_le_one ((i : ℝ) + θ - j) : ℝ) • (v (j + 1) - v j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hgt j (Finset.mem_Ico.1 hj).1, zero_smul]
  rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ m by omega), hrest, add_zero,
    Finset.sum_range_succ, Finset.sum_congr rfl fun j hj => by
      rw [hlt j (Finset.mem_range.1 hj), one_smul],
    Finset.sum_range_sub, projIcc_of_mem _ (by simpa using hθ)]
  simp only [add_sub_cancel_left, smul_sub, sub_smul, one_smul]
  abel

theorem cyclicInterpolation_piece (hper : v m = v 0) {i : ℕ} (hi : i < m) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    cyclicInterpolation v m ((1 - θ) * ((i : ℝ) / m) + θ * (((i + 1 : ℕ) : ℝ) / m)) =
      (1 - θ) • v i + θ • v (i + 1) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have ht : (1 - θ) * ((i : ℝ) / m) + θ * (((i + 1 : ℕ) : ℝ) / m) = ((i : ℝ) + θ) / m := by
    push_cast; field_simp; ring
  rw [ht]
  by_cases h1 : ((i : ℝ) + θ) / m < 1
  · rw [cyclicInterpolation, Int.fract_eq_self.2 ⟨by have := hθ.1; positivity, h1⟩,
      mul_div_cancel₀ _ hm.ne', interpolation_piece hi hθ]
  · rw [not_lt, one_le_div hm] at h1
    have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    obtain rfl : θ = 1 := le_antisymm hθ.2 (by linarith)
    obtain rfl : m = i + 1 := by
      have : (m : ℝ) ≤ (i + 1 : ℕ) := by push_cast; linarith
      exact le_antisymm (by exact_mod_cast this) hi
    rw [show ((i : ℝ) + 1) / ((i + 1 : ℕ) : ℝ) = 0 + 1 by push_cast; field_simp; ring,
      periodic_cyclicInterpolation v (i + 1) 0, cyclicInterpolation, Int.fract_zero, mul_zero,
      Finset.sum_eq_zero fun j _ => by
        rw [projIcc_of_le_left _ (by simp), zero_smul]]
    simp [hper]

theorem exists_cyclicInterpolation_eq (hm : 0 < m) (t : ℝ) :
    ∃ i < m, ∃ θ ∈ Ico (0 : ℝ) 1, Int.fract t = ((i : ℝ) + θ) / m ∧
      cyclicInterpolation v m t = (1 - θ) • v i + θ • v (i + 1) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h0 : 0 ≤ m * Int.fract t := mul_nonneg hm'.le (Int.fract_nonneg t)
  refine ⟨⌊(m : ℝ) * Int.fract t⌋₊, ?_, (m : ℝ) * Int.fract t - ⌊(m : ℝ) * Int.fract t⌋₊,
    ⟨sub_nonneg.2 (Nat.floor_le h0), sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _)⟩, ?_, ?_⟩
  · refine (Nat.floor_lt h0).2 ?_
    nlinarith [Int.fract_lt_one t]
  · rw [add_sub_cancel]; field_simp
  · rw [← interpolation_piece ((Nat.floor_lt h0).2 (by nlinarith [Int.fract_lt_one t]))
      ⟨sub_nonneg.2 (Nat.floor_le h0), (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _)).le⟩,
      cyclicInterpolation]
    simp only [add_sub_cancel]

theorem continuous_cyclicInterpolation [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (hper : v m = v 0) : Continuous (cyclicInterpolation v m) := by
  refine ContinuousOn.comp_fract'' (f := fun r : ℝ => v 0 + ∑ j ∈ Finset.range m,
    (projIcc 0 1 zero_le_one (m * r - j) : ℝ) • (v (j + 1) - v j)) ?_ ?_
  · exact (continuous_const.add (continuous_finsetSum _ fun j _ =>
      (continuous_subtype_val.comp (continuous_projIcc.comp
        ((continuous_const.mul continuous_id).sub continuous_const))).smul
        continuous_const)).continuousOn
  · rw [Finset.sum_eq_zero fun j _ => by rw [projIcc_of_le_left _ (by simp), zero_smul],
      Finset.sum_congr rfl fun j hj => by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_range.1 hj)
        rw [projIcc_of_right_le _ (by linarith), one_smul],
      Finset.sum_range_sub, hper, sub_self]

end Interpolation

/-- The weights on the core and off it at a corner. -/
def cornerWeights {V ι : Type} [DecidableEq ι] (vtx : Finset V → ι) (δ : ℝ) (p : RibbonCorner V) :
    (ι → ℝ) × (ι → ℝ) :=
  (Pi.single (vtx p.1) 1, δ • Pi.single (vtx p.2.1) 1 + (1 - δ) • Pi.single (vtx p.2.2) 1)

section Corners

variable {V : Type} [LinearOrder V] {K : Set (Finset V)} {C : Finset V} {G : Finset (Finset V)}
  (hG : ∀ g ∈ G, IsMiddleFace K C g)
include hG

/-- A flag has at most two corners. -/
theorem IsRibbonCorner.eq_or_eq_or_eq {Φ : Finset (Finset V)} (hΦ : Φ.card = 4)
    {p q r : RibbonCorner V} (hp : IsRibbonCorner K C G p) (hq : IsRibbonCorner K C G q)
    (hr : IsRibbonCorner K C G r)
    (hmem : ∀ c ∈ [p, q, r], c.1 ∈ Φ ∧ c.2.1 ∈ Φ ∧ c.2.2 ∈ Φ) : p = q ∨ p = r ∨ q = r := by
  classical
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmem
  by_contra hne
  push Not at hne
  set S := Φ.filter (· ⊆ C)
  set X := Φ.filter fun s => ¬s ⊆ C ∧ s ∉ G
  set Y := Φ.filter fun s => ¬s ⊆ C ∧ s ∈ G
  have hsum : S.card + (X.card + Y.card) ≤ 4 := by
    rw [← hΦ, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (by grind)
    · exact Finset.disjoint_left.2 fun s hs hs' => by grind
    · exact Finset.disjoint_left.2 fun s hs hs' => by grind
  have hsub : ({p, q, r} : Finset (RibbonCorner V)) ⊆ S ×ˢ (X ×ˢ Y) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_product, S, X, Y,
      Finset.mem_filter]
    have key : ∀ c : RibbonCorner V, IsRibbonCorner K C G c →
        c.1 ∈ Φ ∧ c.2.1 ∈ Φ ∧ c.2.2 ∈ Φ →
        (c.1 ∈ Φ ∧ c.1 ⊆ C) ∧ (c.2.1 ∈ Φ ∧ ¬c.2.1 ⊆ C ∧ c.2.1 ∉ G) ∧
          c.2.2 ∈ Φ ∧ ¬c.2.2 ⊆ C ∧ c.2.2 ∈ G := fun c hc hm =>
      ⟨⟨hm.1, hc.core_subset⟩, ⟨hm.2.1, hc.middle.not_subset, hc.middle_notMem⟩, hm.2.2,
        (hG _ hc.side_mem).not_subset, hc.side_mem⟩
    exact ⟨key p hp hmem.1, key q hq hmem.2.1, key r hr hmem.2.2⟩
  have h3 : ({p, q, r} : Finset (RibbonCorner V)).card = 3 := by
    simp [hne.1, hne.2.1, hne.2.2]
  have := Finset.card_le_card hsub
  rw [h3, Finset.card_product, Finset.card_product] at this
  have : S.card ≤ 4 := by omega
  have : X.card ≤ 4 := by omega
  have : Y.card ≤ 4 := by omega
  interval_cases S.card <;> interval_cases X.card <;> omega

/-- A corner is known by its three simplices. -/
theorem IsRibbonCorner.eq_of_subset {p q : RibbonCorner V} (hp : IsRibbonCorner K C G p)
    (hq : IsRibbonCorner K C G q) (h : ∀ s, (s = p.1 ∨ s = p.2.1 ∨ s = p.2.2) →
      (s = q.1 ∨ s = q.2.1 ∨ s = q.2.2)) : p = q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rcases h _ (.inl rfl) with e | e | e
    · exact e
    · exact absurd (e ▸ hp.core_subset) hq.middle.not_subset
    · exact absurd (e ▸ hp.core_subset) (hG _ hq.side_mem).not_subset
  · rcases h _ (.inr (.inl rfl)) with e | e | e
    · exact absurd (e ▸ hq.core_subset) hp.middle.not_subset
    · exact e
    · exact absurd (e ▸ hq.side_mem) hp.middle_notMem
  · rcases h _ (.inr (.inr rfl)) with e | e | e
    · exact absurd (e ▸ hq.core_subset) (hG _ hp.side_mem).not_subset
    · exact absurd (e ▸ hp.side_mem) hq.middle_notMem
    · exact e

/-- Along a closed chain of at least three distinct corners no flag is passed twice. -/
theorem injOn_cornerFlag {P : ℕ → RibbonCorner V} {m : ℕ} (hm : 3 ≤ m)
    (hP : ∀ i, IsRibbonCorner K C G (P i)) (hinj : ∀ i j, P i = P j → i % m = j % m)
    (hstep : ∀ i < m, IsRibbonStep (P i) (P (i + 1))) :
    InjOn (fun i => cornerFlag (P i) (P (i + 1))) (Iio m) := by
  intro i hi j hj e
  simp only [Set.mem_Iio] at hi hj
  have hin : ∀ a b : RibbonCorner V,
      (a.1 ∈ cornerFlag a b ∧ a.2.1 ∈ cornerFlag a b ∧ a.2.2 ∈ cornerFlag a b) ∧
        b.1 ∈ cornerFlag a b ∧ b.2.1 ∈ cornerFlag a b ∧ b.2.2 ∈ cornerFlag a b := fun a b => by
    simp [cornerFlag]
  have hkey : ∀ a : RibbonCorner V, (a.1 ∈ cornerFlag (P i) (P (i + 1)) ∧
      a.2.1 ∈ cornerFlag (P i) (P (i + 1)) ∧ a.2.2 ∈ cornerFlag (P i) (P (i + 1))) →
      IsRibbonCorner K C G a → a = P i ∨ a = P (i + 1) := fun a ha hac => by
    rcases IsRibbonCorner.eq_or_eq_or_eq hG (hstep i hi).card_flag (hP i) (hP (i + 1)) hac (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(hin _ _).1, (hin _ _).2, ha⟩) with e' | e' | e'
    exacts [absurd e' (hstep i hi).ne, Or.inl e'.symm, Or.inr e'.symm]
  simp only at e
  have h₁ := hkey (P j) (e ▸ (hin _ _).1) (hP j)
  have h₂ := hkey (P (j + 1)) (e ▸ (hin _ _).2) (hP _)
  rcases h₁ with h₁ | h₁
  · have := hinj _ _ h₁
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    exact this.symm
  rcases h₂ with h₂ | h₂
  · have e₁ := hinj _ _ h₁
    have e₂ := hinj _ _ h₂
    rw [Nat.mod_eq_of_lt hj] at e₁
    rw [Nat.mod_eq_of_lt hi] at e₂
    rcases Nat.lt_or_ge (i + 1) m with a | a <;> rcases Nat.lt_or_ge (j + 1) m with b | b
    all_goals first
      | (rw [Nat.mod_eq_of_lt a] at e₁)
      | (rw [show i + 1 = m by omega, Nat.mod_self] at e₁)
    all_goals first
      | (rw [Nat.mod_eq_of_lt b] at e₂; omega)
      | (rw [show j + 1 = m by omega, Nat.mod_self] at e₂; omega)
  · exact absurd (h₁.trans h₂.symm) (hstep j hj).ne

end Corners

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {δ : ℝ}
  {vtx : Finset (Fin T.numVertices) → Fin T'.numVertices}
  {G : Finset (Finset (Fin T.numVertices))}
  {p q : RibbonCorner (Fin T.numVertices)}

/-- The simplices of a corner are faces. -/
theorem mem_faces_of_isRibbonCorner
    (hG : ∀ g ∈ G, IsMiddleFace T.complex.faces C g)
    (hp : IsRibbonCorner T.complex.faces C G p) :
    p.1 ∈ T.complex.faces ∧ p.2.1 ∈ T.complex.faces ∧ p.2.2 ∈ T.complex.faces :=
  ⟨(T.complex.isRelLowerSet_faces hp.middle.mem).2 hp.core_le hp.core_nonempty, hp.middle.mem,
    (hG _ hp.side_mem).mem⟩

theorem cornerWeights_nonneg (hδ : δ ∈ Ioo (0 : ℝ) 1) (p : RibbonCorner (Fin T.numVertices))
    (u : Fin T'.numVertices) :
    0 ≤ (cornerWeights vtx δ p).1 u ∧ 0 ≤ (cornerWeights vtx δ p).2 u := by
  have h₁ := hδ.1.le
  have h₂ := sub_nonneg.2 hδ.2.le
  simp only [cornerWeights, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> split_ifs <;> simp [h₁, h₂]

/-- The vertices with weight at a corner are those of its simplices. -/
theorem cornerWeights_ne_zero_iff (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s)
    (hG : ∀ g ∈ G, IsMiddleFace T.complex.faces C g)
    (hp : IsRibbonCorner T.complex.faces C G p) (u : Fin T'.numVertices) :
    (cornerWeights vtx δ p).1 u ≠ 0 ∨ (cornerWeights vtx δ p).2 u ≠ 0 ↔
      F u = p.1 ∨ F u = p.2.1 ∨ F u = p.2.2 := by
  obtain ⟨k₁, k₂, k₃⟩ := mem_faces_of_isRibbonCorner hG hp
  have key : ∀ s ∈ T.complex.faces, F u = s ↔ u = vtx s := fun s hs =>
    ⟨fun e => h.injective (e.trans (hvtx s hs).symm), fun e => e ▸ hvtx s hs⟩
  rw [key _ k₁, key _ k₂, key _ k₃]
  simp only [cornerWeights, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h₁ := hδ.1
  have h₂ := sub_pos.2 hδ.2
  split_ifs <;> simp_all <;> linarith

/-- The weights of a corner lie in each simplex on its vertices. -/
theorem cornerWeights_mem_closedSimplex (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s)
    (hG : ∀ g ∈ G, IsMiddleFace T.complex.faces C g)
    (hp : IsRibbonCorner T.complex.faces C G p) {s : Finset (Fin T'.numVertices)}
    (hs : ∀ u, (F u = p.1 ∨ F u = p.2.1 ∨ F u = p.2.2) → u ∈ s) :
    (cornerWeights vtx δ p).1 ∈ closedSimplex s ∧ (cornerWeights vtx δ p).2 ∈ closedSimplex s := by
  have hsupp := cornerWeights_ne_zero_iff h hδ hvtx hG hp
  refine ⟨⟨⟨fun u => (cornerWeights_nonneg hδ p u).1, ?_⟩,
      fun u hu => of_not_not fun e => hu (hs u ((hsupp u).1 (.inl e)))⟩,
    ⟨⟨fun u => (cornerWeights_nonneg hδ p u).2, ?_⟩,
      fun u hu => of_not_not fun e => hu (hs u ((hsupp u).1 (.inr e)))⟩⟩
  · simp [cornerWeights]
  · simp [cornerWeights, Finset.sum_add_distrib, Pi.single_apply]

/-- At a corner the weights split between core and outside, and the share off the side is the
given one. -/
theorem cornerWeights_split (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s)
    (hG : ∀ g ∈ G, IsMiddleFace T.complex.faces C g)
    (hp : IsRibbonCorner T.complex.faces C G p) :
    (∀ u, ¬F u ⊆ C → (cornerWeights vtx δ p).1 u = 0) ∧
      (∀ u, F u ⊆ C → (cornerWeights vtx δ p).2 u = 0) ∧
      ∑ u ∈ middleVertices F C \ Finset.univ.filter (fun u => F u ∈ G),
        (cornerWeights vtx δ p).2 u = δ := by
  classical
  obtain ⟨k₁, k₂, k₃⟩ := mem_faces_of_isRibbonCorner hG hp
  refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
  · simp only [cornerWeights]
    rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hu (by rw [hvtx _ k₁]; exact hp.core_subset)
  · simp only [cornerWeights, Pi.add_apply, Pi.smul_apply]
    rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne]
    · simp
    · rintro rfl
      exact (hG _ hp.side_mem).not_subset (hvtx _ k₃ ▸ hu)
    · rintro rfl
      exact hp.middle.not_subset (hvtx _ k₂ ▸ hu)
  · have hx : vtx p.2.1 ∈ middleVertices F C \ Finset.univ.filter (fun u => F u ∈ G) := by
      simp [middleVertices, hvtx _ k₂, hp.middle.not_subset, hp.middle.inter_nonempty,
        show p.2.1 ∉ G from hp.middle_notMem]
    have hg : vtx p.2.2 ∉ middleVertices F C \ Finset.univ.filter (fun u => F u ∈ G) := by
      simp [hvtx _ k₃, show p.2.2 ∈ G from hp.side_mem]
    simp [cornerWeights, Finset.sum_add_distrib, Pi.single_apply, hx, hg]

/-- Strictly between two corners of a step the vertices with weight are those of the flag. -/
theorem image_support_between (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s)
    (hG : ∀ g ∈ G, IsMiddleFace T.complex.faces C g)
    (hp : IsRibbonCorner T.complex.faces C G p) (hq : IsRibbonCorner T.complex.faces C G q)
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (s : Finset (Fin T.numVertices)) :
    (∃ u, (((1 - θ) • cornerWeights vtx δ p + θ • cornerWeights vtx δ q).1 u ≠ 0 ∨
        ((1 - θ) • cornerWeights vtx δ p + θ • cornerWeights vtx δ q).2 u ≠ 0) ∧ F u = s) ↔
      if θ = 0 then s = p.1 ∨ s = p.2.1 ∨ s = p.2.2 else s ∈ cornerFlag p q := by
  have hsp := cornerWeights_ne_zero_iff h hδ hvtx hG hp
  have hsq := cornerWeights_ne_zero_iff h hδ hvtx hG hq
  obtain ⟨a₁, a₂, a₃⟩ := mem_faces_of_isRibbonCorner hG hp
  obtain ⟨b₁, b₂, b₃⟩ := mem_faces_of_isRibbonCorner hG hq
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs with h0
  · subst h0
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    refine ⟨fun ⟨u, hu, e⟩ => e ▸ (hsp u).1 hu, fun hs => ?_⟩
    rcases hs with rfl | rfl | rfl
    exacts [⟨_, (hsp _).2 (.inl (hvtx _ a₁)), hvtx _ a₁⟩,
      ⟨_, (hsp _).2 (.inr (.inl (hvtx _ a₂))), hvtx _ a₂⟩,
      ⟨_, (hsp _).2 (.inr (.inr (hvtx _ a₃))), hvtx _ a₃⟩]
  · have hθ0 : 0 < θ := hθ.1.lt_of_ne (Ne.symm h0)
    have hθ1 : 0 < 1 - θ := sub_pos.2 hθ.2
    have hpos : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ((1 - θ) * a + θ * b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0) :=
      fun a b ha hb => by
        rw [Ne, add_eq_zero_iff_of_nonneg (mul_nonneg hθ1.le ha) (mul_nonneg hθ0.le hb)]
        simp only [mul_eq_zero, hθ1.ne', hθ0.ne', false_or]
        tauto
    have hn := cornerWeights_nonneg (vtx := vtx) hδ
    have hiff : ∀ u : Fin T'.numVertices,
        ((1 - θ) * (cornerWeights vtx δ p).1 u + θ * (cornerWeights vtx δ q).1 u ≠ 0 ∨
          (1 - θ) * (cornerWeights vtx δ p).2 u + θ * (cornerWeights vtx δ q).2 u ≠ 0) ↔
        (F u = p.1 ∨ F u = p.2.1 ∨ F u = p.2.2) ∨ (F u = q.1 ∨ F u = q.2.1 ∨ F u = q.2.2) :=
      fun u => by
        rw [hpos _ _ (hn p u).1 (hn q u).1, hpos _ _ (hn p u).2 (hn q u).2, or_or_or_comm, hsp, hsq]
    simp only [hiff, cornerFlag, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨u, hu, e⟩ => e ▸ (by tauto), fun hs => ?_⟩
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, .inl (.inl (hvtx _ a₁)), hvtx _ a₁⟩,
      ⟨_, .inl (.inr (.inl (hvtx _ a₂))), hvtx _ a₂⟩,
      ⟨_, .inl (.inr (.inr (hvtx _ a₃))), hvtx _ a₃⟩,
      ⟨_, .inr (.inl (hvtx _ b₁)), hvtx _ b₁⟩,
      ⟨_, .inr (.inr (.inl (hvtx _ b₂))), hvtx _ b₂⟩,
      ⟨_, .inr (.inr (.inr (hvtx _ b₃))), hvtx _ b₃⟩]

/-- The interpolated weights of a closed chain of corners do not repeat within a period. -/
theorem injOn_cornerInterpolation (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s)
    (hG : ∀ g ∈ G, IsMiddleFace T.complex.faces C g)
    {P : ℕ → RibbonCorner (Fin T.numVertices)} {m : ℕ} (hm : 3 ≤ m)
    (hP : ∀ i, IsRibbonCorner T.complex.faces C G (P i))
    (hinj : ∀ i j, P i = P j → i % m = j % m)
    (hstep : ∀ i < m, IsRibbonStep (P i) (P (i + 1))) :
    InjOn (cyclicInterpolation (fun i => cornerWeights (ι := Fin T'.numVertices) vtx δ (P i)) m)
      (Ico (0 : ℝ) 1) ∧
      ∀ i < m, cornerWeights (ι := Fin T'.numVertices) vtx δ (P i) ≠
        cornerWeights vtx δ (P (i + 1)) := by
  have heq : ∀ i j,
      cornerWeights (ι := Fin T'.numVertices) vtx δ (P i) = cornerWeights vtx δ (P j) →
      P i = P j := fun i j e => by
    refine IsRibbonCorner.eq_of_subset hG (hP i) (hP j) fun s hs => ?_
    have hsK : s ∈ T.complex.faces := by
      obtain ⟨a₁, a₂, a₃⟩ := mem_faces_of_isRibbonCorner hG (hP i)
      rcases hs with rfl | rfl | rfl <;> assumption
    have := (cornerWeights_ne_zero_iff h hδ hvtx hG (hP i) (vtx s)).2 (by rwa [hvtx s hsK])
    rw [e, cornerWeights_ne_zero_iff h hδ hvtx hG (hP j), hvtx s hsK] at this
    exact this
  have hne : ∀ i < m, cornerWeights (ι := Fin T'.numVertices) vtx δ (P i) ≠
      cornerWeights vtx δ (P (i + 1)) := fun i hi e => (hstep i hi).ne (heq _ _ e)
  refine ⟨fun t ht t' ht' e => ?_, hne⟩
  have hex := exists_cyclicInterpolation_eq (m := m)
    (v := fun i => cornerWeights (ι := Fin T'.numVertices) vtx δ (P i)) (by omega)
  obtain ⟨i, hi, θ, hθ, ft, et⟩ := hex t
  obtain ⟨j, hj, θ', hθ', ft', et'⟩ := hex t'
  rw [Int.fract_eq_self.2 ⟨ht.1, ht.2⟩] at ft
  rw [Int.fract_eq_self.2 ⟨ht'.1, ht'.2⟩] at ft'
  rw [et, et'] at e
  suffices i = j ∧ θ = θ' by rw [ft, ft', this.1, this.2]
  have hs : ∀ s, (if θ = 0 then s = (P i).1 ∨ s = (P i).2.1 ∨ s = (P i).2.2
      else s ∈ cornerFlag (P i) (P (i + 1))) ↔
      if θ' = 0 then s = (P j).1 ∨ s = (P j).2.1 ∨ s = (P j).2.2
      else s ∈ cornerFlag (P j) (P (j + 1)) := fun s => by
    rw [← image_support_between h hδ hvtx hG (hP i) (hP (i + 1)) hθ,
      ← image_support_between h hδ hvtx hG (hP j) (hP (j + 1)) hθ', e]
  have hsmall : ∀ k, ({(P k).1, (P k).2.1, (P k).2.2} : Finset _).card ≤ 3 := fun k =>
    Finset.card_le_three
  by_cases hθ0 : θ = 0 <;> by_cases hθ0' : θ' = 0 <;>
    simp only [hθ0, hθ0', if_true, if_false] at hs
  · have := hinj i j (IsRibbonCorner.eq_of_subset hG (hP i) (hP j) fun s => (hs s).1)
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    exact ⟨this, hθ0.trans hθ0'.symm⟩
  · have hcard := (hstep j hj).card_flag
    have : cornerFlag (P j) (P (j + 1)) ⊆ {(P i).1, (P i).2.1, (P i).2.2} := fun s hs' => by
      simpa using (hs s).2 hs'
    have := Finset.card_le_card this
    have := hsmall i
    omega
  · have hcard := (hstep i hi).card_flag
    have : cornerFlag (P i) (P (i + 1)) ⊆ {(P j).1, (P j).2.1, (P j).2.2} := fun s hs' => by
      simpa using (hs s).1 hs'
    have := Finset.card_le_card this
    have := hsmall j
    omega
  · obtain rfl := injOn_cornerFlag hG hm hP hinj hstep hi hj (Finset.ext hs)
    refine ⟨rfl, by_contra fun hne' => hne i hi ?_⟩
    have : (θ - θ') • (cornerWeights (ι := Fin T'.numVertices) vtx δ (P (i + 1)) -
        cornerWeights vtx δ (P i)) = 0 := by
      rw [← sub_eq_zero.2 e]
      simp only [sub_smul, smul_sub, one_smul]
      abel
    exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne'))).symm

/-- A closed chain of corners gives a ribbon cycle through their weights. -/
theorem IsFlagSubdivision.exists_ribbonCycle (h : T.IsFlagSubdivision T' F)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s)
    (hG : ∀ g ∈ G, IsMiddleFace T.complex.faces C g)
    (hGc : ∀ g ∈ G, g.card = 3 ∨ g.card = 4)
    (hup : ∀ g ∈ G, ∀ x ∈ T.complex.faces, g ⊆ x → x ∈ G)
    {P : ℕ → RibbonCorner (Fin T.numVertices)} {m : ℕ} (hm : 3 ≤ m) (hper : P m = P 0)
    (hP : ∀ i, IsRibbonCorner T.complex.faces C G (P i))
    (hinj : ∀ i j, P i = P j → i % m = j % m)
    (hstep : ∀ i < m, IsRibbonStep (P i) (P (i + 1))) :
    ∃ R : RibbonCycle F C δ, R.side = Finset.univ.filter (fun u => F u ∈ G) ∧
      ∀ i < m, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ lam : ℝ,
      R.curve lam ((1 - θ) * ((i : ℝ) / m) + θ * (((i + 1 : ℕ) : ℝ) / m)) =
        (1 - θ) • ((1 - lam) • (cornerWeights vtx δ (P i)).1 +
            lam • (cornerWeights vtx δ (P i)).2) +
          θ • ((1 - lam) • (cornerWeights vtx δ (P (i + 1))).1 +
            lam • (cornerWeights vtx δ (P (i + 1))).2) := by
  classical
  set v : ℕ → (Fin T'.numVertices → ℝ) × (Fin T'.numVertices → ℝ) :=
    fun i => cornerWeights vtx δ (P i) with hvdef
  have hv : v m = v 0 := congrArg (cornerWeights vtx δ) hper
  set Z := cyclicInterpolation v m
  have hmpos : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hmpos
  have hflagK : ∀ i, ∀ s ∈ cornerFlag (P i) (P (i + 1)), s ∈ T.complex.faces := fun i s hs => by
    obtain ⟨a₁, a₂, a₃⟩ := mem_faces_of_isRibbonCorner hG (hP i)
    obtain ⟨b₁, b₂, b₃⟩ := mem_faces_of_isRibbonCorner hG (hP (i + 1))
    simp only [cornerFlag, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  set piece : ℕ → Finset (Fin T'.numVertices) :=
    fun i => (cornerFlag (P i) (P (i + 1))).image vtx
  have himg : ∀ i, (piece i).image F = cornerFlag (P i) (P (i + 1)) := fun i => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun s hs => hvtx s (hflagK i s hs)).trans Finset.image_id
  have hpiece : ∀ i < m, piece i ∈ T'.complex.faces ∧ (piece i).card = 4 := fun i hi => by
    refine ⟨h.mem_faces_iff.2 ⟨Finset.Nonempty.image ⟨(P i).1, by simp [cornerFlag]⟩ _,
      fun a ha b hb => ?_⟩, ?_⟩
    · exact (hstep i hi).chain _ (himg i ▸ Finset.mem_image_of_mem F ha) _
        (himg i ▸ Finset.mem_image_of_mem F hb)
    · rw [← (hstep i hi).card_flag, ← himg i, Finset.card_image_of_injective _ h.injective]
  have hconv : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
      ((1 - θ) • v i + θ • v (i + 1)).1 ∈ closedSimplex (piece i) ∧
        ((1 - θ) • v i + θ • v (i + 1)).2 ∈ closedSimplex (piece i) := fun i θ hθ => by
    have hmem : ∀ j, (j = i ∨ j = i + 1) → ∀ u,
        (F u = (P j).1 ∨ F u = (P j).2.1 ∨ F u = (P j).2.2) → u ∈ piece i := fun j hj u hu => by
      obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 (show F u ∈ (piece i).image F by
        rw [himg]
        rcases hj with rfl | rfl <;> rcases hu with e | e | e <;> simp [cornerFlag, e])
      exact h.injective hwu ▸ hw
    obtain ⟨⟨a₁, b₁⟩, a₂, b₂⟩ :=
      cornerWeights_mem_closedSimplex h hδ hvtx hG (hP i) (hmem i (.inl rfl))
    obtain ⟨⟨a₁', b₁'⟩, a₂', b₂'⟩ :=
      cornerWeights_mem_closedSimplex h hδ hvtx hG (hP (i + 1)) (hmem (i + 1) (.inr rfl))
    exact ⟨⟨convex_stdSimplex ℝ _ a₁ a₁' (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ),
      fun u hu => by simp [hvdef, b₁ u hu, b₁' u hu]⟩,
      convex_stdSimplex ℝ _ a₂ a₂' (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ),
      fun u hu => by simp [hvdef, b₂ u hu, b₂' u hu]⟩
  have hsplit := fun j => cornerWeights_split (δ := δ) hvtx hG (hP j)
  have hbreak : ∀ i < m, ∀ θ ∈ Icc (0 : ℝ) 1,
      Z ((1 - θ) * ((i : ℝ) / m) + θ * (((i + 1 : ℕ) : ℝ) / m)) = (1 - θ) • v i + θ • v (i + 1) :=
    fun i hi θ hθ => cyclicInterpolation_piece hv hi hθ
  have hend : ∀ i < m, Z ((i : ℝ) / m) = v i ∧ Z (((i + 1 : ℕ) : ℝ) / m) = v (i + 1) :=
    fun i hi => ⟨by simpa using hbreak i hi 0 ⟨le_rfl, zero_le_one⟩,
      by simpa using hbreak i hi 1 ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨hZinj, hne⟩ := injOn_cornerInterpolation h hδ hvtx hG hm hP hinj hstep
  have hcont := continuous_cyclicInterpolation (E := (Fin T'.numVertices → ℝ) ×
    (Fin T'.numVertices → ℝ)) hv
  have hZ := exists_cyclicInterpolation_eq (v := v) hmpos
  refine ⟨{ side := Finset.univ.filter fun u => F u ∈ G
            coreWeight := fun t => (Z t).1
            outerWeight := fun t => (Z t).2
            numPieces := m
            breaks := fun k => (k : ℕ) / m
            piece := fun k => piece k
            side_subset := fun u hu => by
              have := hG _ (Finset.mem_filter.1 hu).2
              simp [middleVertices, this.not_subset, this.inter_nonempty]
            mem_side_of_subset := fun u hu w _ huw => Finset.mem_filter.2 ⟨Finset.mem_univ w,
              hup _ (Finset.mem_filter.1 hu).2 _ (h.face_mem w) huw⟩
            card_side_inter_le := fun s hs => ?_
            continuous_coreWeight := continuous_fst.comp hcont
            continuous_outerWeight := continuous_snd.comp hcont
            periodic_coreWeight := fun t => congrArg Prod.fst (periodic_cyclicInterpolation v m t)
            periodic_outerWeight := fun t => congrArg Prod.snd (periodic_cyclicInterpolation v m t)
            exists_face := fun t => ?_
            coreWeight_off := fun t u hu => ?_
            outerWeight_core := fun t u hu => ?_
            sum_outerWeight := fun t => ?_
            strictMono_breaks := fun a b hab => div_lt_div_of_pos_right (Nat.cast_lt.2 hab) hm'
            breaks_zero := by simp
            breaks_last := by simp [hm'.ne']
            three_le := hm
            piece_mem := fun k => hpiece k k.2
            injective_piece := fun a b e => Fin.ext (injOn_cornerFlag hG hm hP hinj hstep a.2 b.2
              ((himg a).symm.trans ((congrArg _ e).trans (himg b))))
            mapsTo_piece := fun k t ht => ?_
            affine_piece := fun k θ hθ => ?_
            ne_piece := fun k => by
              simp only [Fin.val_castSucc, Fin.val_succ, (hend k k.2).1, (hend k k.2).2,
                Prod.mk.eta]
              exact hne k k.2
            injOn := fun t ht t' ht' e => hZinj ht ht'
              (Prod.ext (congrArg Prod.fst e :) (congrArg Prod.snd e :)) },
    rfl, fun i hi θ hθ lam => ?_⟩
  · set S := (Finset.univ.filter fun u => F u ∈ G) ∩ s
    calc S.card = (S.image F).card := (Finset.card_image_of_injective _ h.injective).symm
      _ = ((S.image F).image Finset.card).card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro a ha b hb hab
          simp only [S, Finset.coe_image, Finset.coe_inter, mem_image, mem_inter_iff,
            Finset.mem_coe] at ha hb
          obtain ⟨u, ⟨-, hu⟩, rfl⟩ := ha
          obtain ⟨w, ⟨-, hw⟩, rfl⟩ := hb
          rcases h.chain s hs u hu w hw with hs' | hs'
          exacts [Finset.eq_of_subset_of_card_le hs' hab.ge,
            (Finset.eq_of_subset_of_card_le hs' hab.le).symm]
      _ ≤ ({3, 4} : Finset ℕ).card := Finset.card_le_card fun c hc => by
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hc
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
          simpa using hGc _ (Finset.mem_filter.1 (Finset.mem_inter.1 hu).1).2
      _ ≤ 2 := Finset.card_le_two
  · obtain ⟨i, hi, θ, hθ, -, e⟩ := hZ t
    exact ⟨piece i, (hpiece i hi).1, by rw [show Z t = _ from e]; exact hconv i θ ⟨hθ.1, hθ.2.le⟩⟩
  · obtain ⟨i, -, θ, -, -, e⟩ := hZ t
    rw [show Z t = _ from e]
    simp [hvdef, (hsplit i).1 u hu, (hsplit (i + 1)).1 u hu]
  · obtain ⟨i, -, θ, -, -, e⟩ := hZ t
    rw [show Z t = _ from e]
    simp [hvdef, (hsplit i).2.1 u hu, (hsplit (i + 1)).2.1 u hu]
  · obtain ⟨i, -, θ, -, -, e⟩ := hZ t
    rw [show Z t = _ from e]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hvdef, (hsplit i).2.2, (hsplit (i + 1)).2.2]
    ring
  · simp only [Fin.val_castSucc, Fin.val_succ] at ht
    obtain ⟨lo, hi'⟩ := ht
    have hθ : t * m - (k : ℕ) ∈ Icc (0 : ℝ) 1 := by
      rw [div_le_iff₀ hm'] at lo
      rw [le_div_iff₀ hm'] at hi'
      push_cast at hi'
      constructor <;> linarith
    have et : t = (1 - (t * m - (k : ℕ))) * ((k : ℕ) / m : ℝ) +
        (t * m - (k : ℕ)) * ((((k : ℕ) + 1 : ℕ) : ℝ) / m) := by push_cast; field_simp; ring
    have e := hbreak k k.2 _ hθ
    rw [← et] at e
    simpa only [e] using hconv k _ hθ
  · simp only [Fin.val_castSucc, Fin.val_succ]
    rw [hbreak k k.2 θ hθ, (hend k k.2).1, (hend k k.2).2]
    simp
  · show (1 - lam) • (Z _).1 + lam • (Z _).2 = _
    rw [hbreak i hi θ hθ]
    simp only [hvdef, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_add,
      smul_smul, mul_comm lam, mul_comm (1 - lam)]
    abel

end SmoothTriangulation

end Canon

end
