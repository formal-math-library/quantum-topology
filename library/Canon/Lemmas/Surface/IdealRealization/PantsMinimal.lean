/-
Triangular curves of the cone of a pants pattern meet the pants curves as seldom as possible.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsItinerary
import Canon.Lemmas.Surface.IdealRealization.PantsWalls
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurve.SubSystem
import Canon.Lemmas.Surface.CurveSystemDisc

/-!
# Triangular curves of the cone meet the pants curves as seldom as possible

Let `T` be a triangulation of a surface `S` by the pattern of a pants decomposition, with one
vertex on each pants curve, and `lam` its restriction to the complement `U` of the vertices.
Let a normal curve system of `lam` have corner numbers in the cone, positive on the loops and
with the triangle inequalities in every pair of pants.  Then each of its curves crosses every
pants curve as seldom as any closed curve of `U` which is freely homotopic to it in `S`: the
walls of the pants curves (`Surface.PuncturedIdealTriangulation.exists_pantsWalls`) and the wall
itinerary of the curve
(`Surface.IdealTriangulation.IsNormalSystem.exists_isWallItinerary_of_cone`) are the input of
`Surface.IsWallItinerary.ncard_le_encard_of_loopHomotopic`.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.encard_range_inter_edgeSet`: the points of a cut
  closed curve on an edge are counted by its cut times in a period.
* `Surface.IdealTriangulation.IsNormalSystem.ncard_le_encard_of_loopHomotopic`: a curve of a
  triangular system of the cone has at most as many cut times on the loop of a pants curve as a
  freely homotopic closed curve has parameters on this loop.
* `Surface.IdealTriangulation.IsNormalSystem.not_loopHomotopic_const_of_cone`,
  `Surface.IdealTriangulation.IsNormalSystem.isSmoothMulticurve_image_val_of_cone`: no curve of
  a triangular system of the cone is freely homotopic to a constant curve in the surface; the
  system sweeps out a smooth multicurve of the surface.
* `Surface.IdealTriangulation.IsNormalSystem.encard_inter_edgeSet_le_of_loopHomotopic`,
  `Surface.IdealTriangulation.IsNormalSystem.encard_inter_edgeSet_le_of_equiv_loopHomotopic`: a
  triangular system of the cone has at most as many points on the loop of a pants curve as a
  curve system which is freely homotopic to it, curve by curve.
-/

open scoped Manifold ContDiff Topology
open Set Sum TopologicalSpace

noncomputable section

namespace Surface

/-- The parameters in a period at which a closed curve, injective up to its period, lies in a
set are as many as its points in the set. -/
theorem encard_setOf_mem_Ico_eq_of_periodic {X : Type*} {δ : ℝ → X} (hper : Function.Periodic δ 1)
    (hinj : ∀ s s', δ s = δ s' → ∃ K : ℤ, s' = s + K) (A : Set X) :
    {x ∈ Ico (0 : ℝ) 1 | δ x ∈ A}.encard = (range δ ∩ A).encard := by
  have himg : δ '' {x ∈ Ico (0 : ℝ) 1 | δ x ∈ A} = range δ ∩ A := by
    ext z
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact ⟨mem_range_self x, hx⟩
    · rintro ⟨⟨s, rfl⟩, hz⟩
      have h1 : δ (Int.fract s) = δ s := by
        have h2 := (hper.int_mul (-⌊s⌋)) s
        rw [← h2]
        congr 1
        rw [Int.fract]
        push_cast
        ring
      refine ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩, h1⟩
      rw [h1]
      exact hz
  rw [← himg]
  refine (Set.InjOn.encard_image ?_).symm
  intro x hx x' hx' heq
  obtain ⟨K, hK⟩ := hinj x x' heq
  have h1 : (K : ℝ) < 1 := by linarith [hx.1.1, hx'.1.2]
  have h2 : (-1 : ℝ) < K := by linarith [hx.1.2, hx'.1.1]
  have h3 : K < 1 := by exact_mod_cast h1
  have h4 : -1 < K := by exact_mod_cast h2
  have h5 : K = 0 := by omega
  rw [hK, h5, Int.cast_zero, add_zero]

namespace IdealTriangulation

section Count

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The points of a cut closed curve, injective up to its period, on an edge are as many as
its cut times in a period at which it enters a face through a side on this edge. -/
theorem IsCutStructure.encard_range_inter_edgeSet (h : lam.IsCutStructure γ m t f a b y)
    (hper : Function.Periodic γ 1) (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) (e : E) :
    (range γ ∩ lam.edgeSet e).encard =
      ({k : ℤ | 0 ≤ k ∧ k < m ∧ lam.side (f k) (a k) = e}.ncard : ℕ∞) := by
  have hm : (0 : ℤ) < m := by exact_mod_cast h.pos
  have hfin : {k : ℤ | 0 ≤ k ∧ k < m ∧ lam.side (f k) (a k) = e}.Finite :=
    (Set.finite_Ico (0 : ℤ) m).subset fun k hk => ⟨hk.1, hk.2.1⟩
  have hedge : ∀ k, γ (t k) ∈ lam.edgeSet (lam.side (f k) (a k)) := fun k =>
    mem_edgeSet_iff_isSidePoint.2 ⟨f k, a k, _, rfl, h.isSidePoint_start k⟩
  have himg : (fun k => γ (t k)) '' {k : ℤ | 0 ≤ k ∧ k < m ∧ lam.side (f k) (a k) = e} =
      range γ ∩ lam.edgeSet e := by
    ext z
    constructor
    · rintro ⟨k, ⟨-, -, hk⟩, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      rw [← hk]
      exact hedge k
    · rintro ⟨⟨s, rfl⟩, hz⟩
      obtain ⟨k, rfl⟩ := (h.mem_edgeSet_iff s).1 ⟨e, hz⟩
      have hk : k % m = k + -(k / m) * m := by
        have := Int.emod_add_mul_ediv k m
        linarith
      refine ⟨k % m, ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, ?_⟩, ?_⟩
      · rw [hk, h.f_add_mul, h.a_add_mul]
        by_contra hne
        exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) (hedge k) hz
      · change γ (t (k % m)) = γ (t k)
        rw [hk, h.t_add_mul]
        have h2 := (hper.int_mul (-(k / m))) (t k)
        rw [mul_one] at h2
        exact h2
  rw [← himg, hfin.cast_ncard_eq]
  refine Set.InjOn.encard_image ?_
  rintro k ⟨hk0, hkm, -⟩ k' ⟨hk'0, hk'm, -⟩ heq
  obtain ⟨K, hK⟩ := h.exists_eq_add_mul hinj heq
  have hK0 : K = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : K * m ≤ -1 * m := by nlinarith
      omega
    · have : 1 * (m : ℤ) ≤ K * m := by nlinarith
      omega
  rw [hK, hK0, zero_mul, add_zero]

end Count

section Pants

variable {P Γ : Type*} [DecidableEq Γ] {S : Type*} [TopologicalSpace S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {μ : Γ → S → ℝ}

/-- Off the vertices, the mass at a curve of a pants pattern is `1` exactly on the loop of the
curve. -/
theorem mass_eq_one_iff_mem_edgeSet (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0) (c : Γ) (z : U) :
    μ c (z : S) = 1 ↔ z ∈ lam.edgeSet (inl c) := by
  constructor
  · intro h
    obtain ⟨g, x, rfl⟩ := lam.exists_faceMap_eq z
    rw [hμ] at h
    by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
    · exact absurd h (Q.mass_lt_one g c x.2.1 hpos).ne
    · rw [not_forall] at hpos
      obtain ⟨i, hi⟩ := hpos
      have hi0 : (x : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
        rw [show i + 1 + 2 = i by fin_cases i <;> rfl]
        exact le_antisymm (not_lt.1 hi) (x.2.1.1 i)
      have h1 := (Q.mass_eq_one_iff g c x.2 hi0).1 h
      rw [← hlam] at h1
      rw [← h1]
      exact lam.faceMap_mem_edgeSet hi0
  · rintro ⟨g, k, x, hside, hk, rfl⟩
    rw [hμ]
    rw [hlam] at hside
    exact (Q.mass_eq_one_iff g c x.2 hk).2 hside

variable [ChartedSpace (EuclideanHalfSpace 2) S] [Finite Γ] {V : Set S} {n : ℕ}
  {γ : Fin n → ℝ → U} {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → P × (Bool ⊕ Fin 3)}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **A triangular curve of the cone crosses the pants curves as seldom as possible.**  Let `T`
be a triangulation of the surface `S` by a pants pattern and `lam` its restriction to the
complement `U` of the vertices.  Let a normal curve system of `lam`, cut at the edges, have
corner numbers `x` in the cone, positive on the loops and with the triangle inequalities in
every pair of pants.  Then a closed curve of `U` which is freely homotopic in `S` to a curve of
the system lies on the loop of a pants curve, in a period, at least as often as this curve has
cut times on the loop. -/
theorem IsNormalSystem.ncard_le_encard_of_loopHomotopic
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, inr j) (if Q.colour p then 1 else 2) ≤
      x (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, inr (j + 2)) (if Q.colour p then 1 else 2))
    (i : Fin n) {δ : ℝ → U} (hH : LoopHomotopic (fun τ => (γ i τ : S)) fun τ => (δ τ : S))
    (c : Γ) :
    ({k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c}.ncard : ℕ∞) ≤
      {τ ∈ Ico (0 : ℝ) 1 | δ τ ∈ lam.edgeSet (inl c)}.encard := by
  obtain ⟨μ, s, hμT, hsT, hW⟩ := T.exists_pantsWalls Q hT
  have hμ : ∀ c g (z : idealTriangle), μ c (lam.faceMap g z : S) =
      ∑ k, if Q.vert g k = c then (z : Fin 3 → ℝ) k else 0 := fun c g z => by
    rw [hface, hμT]
    rfl
  have hs : ∀ c g (z : idealTriangle), 1 / 2 < μ c (lam.faceMap g z : S) →
      s c (lam.faceMap g z : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g z : S)) := fun c g z => by
    rw [hface]
    exact hsT c g (toSimplex z)
  obtain ⟨m', t', j, ε, hI, hcount⟩ :=
    hn.exists_isWallItinerary_of_cone hcs hlam hμ hs hN hcone hpos htri i
  have h1 := hI.ncard_le_encard_of_loopHomotopic hW hH c
  rw [hcount c] at h1
  have h2 : {τ | τ ∈ Ico (0 : ℝ) 1 ∧ (δ τ : S) ∈ {z | μ c z = 1}} =
      {τ ∈ Ico (0 : ℝ) 1 | δ τ ∈ lam.edgeSet (inl c)} := by
    ext τ
    simp only [Set.mem_ofPred_eq]
    rw [mass_eq_one_iff_mem_edgeSet hlam hμ c (δ τ)]
  rw [h2] at h1
  exact h1

/-- **A triangular system of the cone meets the pants curves as seldom as possible.**  A normal
curve system of the triangulation of a pants pattern with corner numbers in the cone, positive
on the loops and with the triangle inequalities, has at most as many points on the loop of a
pants curve as a curve system of the complement of the vertices which is freely homotopic to
it in the surface, curve by curve. -/
theorem IsNormalSystem.encard_inter_edgeSet_le_of_loopHomotopic
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, inr j) (if Q.colour p then 1 else 2) ≤
      x (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, inr (j + 2)) (if Q.colour p then 1 else 2))
    {γ' : Fin n → ℝ → U} (hγ' : IsCurveSystem γ')
    (hH : ∀ i, LoopHomotopic (fun τ => (γ i τ : S)) fun τ => (γ' i τ : S)) (c : Γ) :
    ((⋃ i, range (γ i)) ∩ lam.edgeSet (inl c)).encard ≤
      ((⋃ i, range (γ' i)) ∩ lam.edgeSet (inl c)).encard := by
  have hdisj : ∀ {δ : Fin n → ℝ → U}, IsCurveSystem δ →
      Pairwise (Function.onFun Disjoint fun i => range (δ i) ∩ lam.edgeSet (inl c)) := by
    intro δ hδ i j hij
    refine Set.disjoint_left.2 ?_
    rintro z ⟨⟨τ, rfl⟩, -⟩ ⟨⟨τ', hτ'⟩, -⟩
    exact hij (hδ.eq_imp i j τ τ' hτ'.symm).1
  rw [Set.iUnion_inter, Set.iUnion_inter, Set.encard_iUnion_of_finite (hdisj hn.toIsCurveSystem),
    Set.encard_iUnion_of_finite (hdisj hγ'), finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [(hcs i).encard_range_inter_edgeSet (hn.periodic i) (fun s s' h => (hn.eq_imp i i s s' h).2),
    ← encard_setOf_mem_Ico_eq_of_periodic (hγ'.periodic i)
      (fun s s' h => (hγ'.eq_imp i i s s' h).2)]
  exact hn.ncard_le_encard_of_loopHomotopic T hT hlam hface hcs hN hcone hpos htri i (hH i) c

/-- A triangular system of the cone has at most as many points on the loop of a pants curve as
a curve system whose curves correspond bijectively to its curves, each curve of the first being
freely homotopic in the surface to its partner run forwards or backwards. -/
theorem IsNormalSystem.encard_inter_edgeSet_le_of_equiv_loopHomotopic
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, inr j) (if Q.colour p then 1 else 2) ≤
      x (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, inr (j + 2)) (if Q.colour p then 1 else 2))
    {n' : ℕ} {γ' : Fin n' → ℝ → U} (hγ' : IsCurveSystem γ') (σ : Fin n ≃ Fin n')
    {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hH : ∀ i, LoopHomotopic (fun τ => (γ i τ : S)) fun τ => (γ' (σ i) (ε i * τ) : S))
    (c : Γ) :
    ((⋃ i, range (γ i)) ∩ lam.edgeSet (inl c)).encard ≤
      ((⋃ i, range (γ' i)) ∩ lam.edgeSet (inl c)).encard := by
  obtain ⟨hsys, hU⟩ := hγ'.comp_equiv_mul σ hε
  rw [← hU]
  exact hn.encard_inter_edgeSet_le_of_loopHomotopic T hT hlam hface hcs hN hcone hpos htri hsys
    hH c

/-- **The curves of a triangular system of the cone are essential.**  No curve of a normal
curve system of the triangulation of a pants pattern with corner numbers in the cone, positive
on the loops and with the triangle inequalities, is freely homotopic in the surface to a
constant curve: it crosses two different pants curves, and a constant curve does not lie on
both. -/
theorem IsNormalSystem.not_loopHomotopic_const_of_cone
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, inr j) (if Q.colour p then 1 else 2) ≤
      x (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, inr (j + 2)) (if Q.colour p then 1 else 2))
    (i : Fin n) (z : S) : ¬ LoopHomotopic (fun τ => (γ i τ : S)) fun _ => z := by
  intro hH
  obtain ⟨μ, s, hμT, hsT, hW⟩ := T.exists_pantsWalls Q hT
  have hμ : ∀ c g (w : idealTriangle), μ c (lam.faceMap g w : S) =
      ∑ k, if Q.vert g k = c then (w : Fin 3 → ℝ) k else 0 := fun c g w => by
    rw [hface, hμT]
    rfl
  have hs : ∀ c g (w : idealTriangle), 1 / 2 < μ c (lam.faceMap g w : S) →
      s c (lam.faceMap g w : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g w : S)) := fun c g w => by
    rw [hface]
    exact hsT c g (toSimplex w)
  obtain ⟨m', t', j, ε, hI, hne, -⟩ :=
    hn.exists_isWallItinerary_forall_ne_of_cone hcs hlam hμ hs hN hcone hpos htri i
  -- the constant curve lies on every pants curve which the curve crosses
  have hz : ∀ k : ℤ, 0 ≤ k → k < m' → μ (j k) z = 1 := by
    intro k hk0 hkm
    by_contra hzk
    have h1 := hI.ncard_le_encard_of_loopHomotopic hW hH (j k)
    have h2 : {τ | τ ∈ Ico (0 : ℝ) 1 ∧ z ∈ {w | μ (j k) w = 1}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun τ hτ => hzk hτ.2
    rw [h2, Set.encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero] at h1
    have hfin : {k' : ℤ | 0 ≤ k' ∧ k' < m' ∧ j k' = j k}.Finite :=
      (Set.finite_Ico (0 : ℤ) m').subset fun k' hk' => ⟨hk'.1, hk'.2.1⟩
    have h3 : k ∈ {k' : ℤ | 0 ≤ k' ∧ k' < m' ∧ j k' = j k} := ⟨hk0, hkm, rfl⟩
    rw [(Set.ncard_eq_zero hfin).1 h1] at h3
    exact h3
  have hm' : (0 : ℤ) < m' := by exact_mod_cast hI.pos
  have hne0 : j 1 ≠ j 0 := by
    have := hne 0
    rwa [zero_add] at this
  by_cases h1m : m' = 1
  · have h1 := hI.j_add 0
    rw [h1m, Nat.cast_one, zero_add] at h1
    exact hne0 h1
  · have h0 := hz 0 le_rfl hm'
    have h1 := hz 1 zero_le_one (by omega)
    exact Set.disjoint_left.1 (hW.pairwise_disjoint hne0) (hW.subset _ h1) (hW.subset _ h0)

/-- **A triangular system of the cone sweeps out a smooth multicurve of the surface.**  The
image in the surface of the subset swept out by a normal curve system of the triangulation of a
pants pattern with corner numbers in the cone, positive on the loops and with the triangle
inequalities, is a smooth multicurve: none of its components bounds a disc. -/
theorem IsNormalSystem.isSmoothMulticurve_image_val_of_cone [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, inr j) (if Q.colour p then 1 else 2) ≤
      x (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, inr (j + 2)) (if Q.colour p then 1 else 2)) :
    IsSmoothMulticurve (Subtype.val '' (⋃ i, range (γ i)) : Set S) := by
  rw [image_val_iUnion_range]
  exact hn.toIsCurveSystem.coe_opens.isSmoothMulticurve_of_forall_not_loopHomotopic fun i z =>
    hn.not_loopHomotopic_const_of_cone T hT hlam hface hcs hN hcone hpos htri i z

end Pants

end IdealTriangulation

end Surface
