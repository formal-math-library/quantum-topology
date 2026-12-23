/-
The value of a crossing cocycle of an edge on a cut curve, and of the crossing cocycle of a
front arc of a pair of pants on an arc of a cut curve.
-/
import Canon.Lemmas.Covering.CrossingCount
import Canon.Lemmas.Surface.IdealRealization.PantsRegions
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy
import Canon.Lemmas.Surface.PantsPattern.ArcFaceSum

/-!
# Counting the crossings of a cut curve with an edge

A closed curve cut by the edges of an ideal triangulation
(`Surface.IdealTriangulation.IsCutStructure`) meets an edge only at its cut times, and there it
passes from one face at the edge to the other.  So the value on a segment of the curve of a
crossing cocycle of the edge (`Separation.exists_crossing_cocycle_on`) is a sum over the cut
points of the segment on the edge, each counted with the sign of the face which the curve
enters (`Separation.segOn_eq_ofAdd_sum_of_crossings`).

For a triangulation by a pants pattern and an arc of a cut curve in a pair of pants, which
crosses the faces `Surface.PantsPattern.arcFace p i₀ n₀ r l`, the crossings of a front arc are
the steps between the front triangle and a hole triangle, and the sum is evaluated block by
block (`Surface.PantsPattern.sum_arcFace_succ`): the front arc between the port of one end of
the arc and the third port is crossed once in every turn of the arc around the curve at this
end, always in the same direction.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.segOn_eq_ofAdd_sum_of_side`: the value of a
  crossing cocycle of an edge on a segment of a cut curve, as a sum over its cut points.
* `Surface.IdealTriangulation.IsCutStructure.segOn_seam_eq`: the value of the crossing cocycle
  of a front arc of a pair of pants on an arc of a cut curve: the number of turns of the arc
  around the curve at the port of the front arc, with a sign.
-/

open Set Filter Topology VanKampen Separation

namespace Surface

namespace IdealTriangulation

section Edge

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S V F E} {S' : Type*} [TopologicalSpace S']
  {lam : IdealTriangulation S' F E} {ι : S' → S} {δ : ℝ → S'} {m : ℕ} {t : ℤ → ℝ}
  {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- A point of the ideal triangle lies on one side at most. -/
private theorem eq_of_apply_add_two_eq_zero {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    {k k' : Fin 3} (hk : x (k + 2) = 0) (hk' : x (k' + 2) = 0) : k = k' := by
  have hsum : x 0 + x 1 + x 2 = 1 := by
    have := hx.1.2
    rwa [Fin.sum_univ_three] at this
  have h0 := hx.2 0
  have h1 := hx.2 1
  have h2 := hx.2 2
  fin_cases k <;> fin_cases k' <;> first
    | rfl
    | (exfalso
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
         Fin.reduceAdd] at hk hk'
       first
         | exact h0 (by linarith)
         | exact h1 (by linarith)
         | exact h2 (by linarith))

/-- Every time between the times `t J₀` and `t (J₀ + n + 1)` lies between `t (J₀ + l)` and
`t (J₀ + l + 1)` for some `l ≤ n`. -/
private theorem exists_mem_Icc_of_mem_Icc (t : ℤ → ℝ) (J₀ : ℤ) (n : ℕ) {u : ℝ}
    (hu : u ∈ Icc (t J₀) (t (J₀ + (n + 1 : ℕ)))) :
    ∃ l : ℕ, l ≤ n ∧ u ∈ Icc (t (J₀ + l)) (t (J₀ + l + 1)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa using hu⟩
  | succ n ih =>
    rcases le_or_gt u (t (J₀ + (n + 1 : ℕ))) with hle | hlt
    · obtain ⟨l, hl, hlu⟩ := ih ⟨hu.1, hle⟩
      exact ⟨l, hl.trans (Nat.le_succ n), hlu⟩
    · refine ⟨n + 1, le_rfl, hlt.le, ?_⟩
      have e : J₀ + ((n + 1 : ℕ) : ℤ) + 1 = J₀ + ((n + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      exact hu.2

/-- A point of a piece of a cut curve lies on a set which, in the face of the piece, is the
union of the sides with the label `e`, exactly when it is an end of the piece on such a
side. -/
private theorem IsCutStructure.mem_iff_of_mem_Icc (h : lam.IsCutStructure δ m t f a b y)
    (hside : lam.side = T.side)
    (hface : ∀ (g : F) (x : idealTriangle), ι (lam.faceMap g x) = T.faceMap g (toSimplex x))
    {L : Set S} {e : E} {j : ℤ}
    (hL : ∀ x : stdSimplex ℝ (Fin 3), (∀ l, (x : Fin 3 → ℝ) l ≠ 1) →
      (T.faceMap (f j) x ∈ L ↔ ∃ l, T.side (f j) l = e ∧ (x : Fin 3 → ℝ) (l + 2) = 0))
    {u : ℝ} (hu : u ∈ Icc (t j) (t (j + 1))) :
    ι (δ u) ∈ L ↔ (u = t j ∧ lam.side (f j) (a j) = e) ∨
      (u = t (j + 1) ∧ lam.side (f j) (b j) = e) := by
  obtain ⟨hmem, hγ⟩ := h.lift j u hu
  rw [← hγ, hface, hL _ (fun l => hmem.2 l), hside]
  constructor
  · rintro ⟨l, hl, h0⟩
    have h0' : y j u (l + 2) = 0 := h0
    rcases hu.1.eq_or_lt with heq | hlt1
    · refine Or.inl ⟨heq.symm, ?_⟩
      have hst := h.start j
      rw [heq] at hst
      rwa [← eq_of_apply_add_two_eq_zero hmem h0' hst]
    · rcases hu.2.eq_or_lt with heq | hlt2
      · refine Or.inr ⟨heq, ?_⟩
        have hst := h.stop j
        rw [← heq] at hst
        rwa [← eq_of_apply_add_two_eq_zero hmem h0' hst]
      · exact absurd h0' (h.pos_of_mem_Ioo j u ⟨hlt1, hlt2⟩ _).ne'
  · rintro (⟨rfl, hs⟩ | ⟨rfl, hs⟩)
    · exact ⟨a j, hs, h.start j⟩
    · exact ⟨b j, hs, h.stop j⟩

/-- The sign of a side function of the edge `e` at a point of an open piece of a cut curve
near a side of its face with the label `e`. -/
private theorem IsCutStructure.neg_iff_of_mem_Ioo (h : lam.IsCutStructure δ m t f a b y)
    (hface : ∀ (g : F) (x : idealTriangle), ι (lam.faceMap g x) = T.faceMap g (toSimplex x))
    {L N : Set S} {σ : S → ℝ} (hσ : ∀ z ∈ N, σ z = 0 ↔ z ∈ L) {e : E} {D : Bool} {j : ℤ}
    (hL : ∀ x : stdSimplex ℝ (Fin 3), (∀ l, (x : Fin 3 → ℝ) l ≠ 1) →
      (T.faceMap (f j) x ∈ L ↔ ∃ l, T.side (f j) l = e ∧ (x : Fin 3 → ℝ) (l + 2) = 0))
    (hD : ∀ (l : Fin 3) (x : stdSimplex ℝ (Fin 3)), T.side (f j) l = e →
      T.faceMap (f j) x ∈ N → (x : Fin 3 → ℝ) (l + 2) < 1 / 2 →
      if D then 0 ≤ σ (T.faceMap (f j) x) else σ (T.faceMap (f j) x) ≤ 0)
    {u : ℝ} (hu : u ∈ Ioo (t j) (t (j + 1))) (huN : ι (δ u) ∈ N) {l : Fin 3}
    (hl : T.side (f j) l = e) (hlt : y j u (l + 2) < 1 / 2) :
    σ (ι (δ u)) < 0 ↔ D = false := by
  obtain ⟨hmem, hγ⟩ := h.lift j u ⟨hu.1.le, hu.2.le⟩
  have hz : ι (δ u) = T.faceMap (f j) (toSimplex ⟨y j u, hmem⟩) := by rw [← hγ, hface]
  have hnL : ι (δ u) ∉ L := by
    rw [hz, hL _ (fun l => hmem.2 l)]
    rintro ⟨l', -, h0⟩
    exact (h.pos_of_mem_Ioo j u hu _).ne' h0
  have hne : σ (ι (δ u)) ≠ 0 := fun h0 => hnL ((hσ _ huN).1 h0)
  have hsg := hD l (toSimplex ⟨y j u, hmem⟩) hl (hz ▸ huN) hlt
  rw [← hz] at hsg
  cases D
  · simp only [Bool.false_eq_true, if_false] at hsg
    simpa using lt_of_le_of_ne hsg hne
  · simp only [if_true] at hsg
    simpa using hsg

/-- **The value of a crossing cocycle of an edge on a cut curve.**  Let a closed curve be cut
by the edges of an ideal triangulation whose characteristic maps are, through a map `ι`, those
of the closed triangles of `T`.  Let `Θ` be a crossing cocycle of a set `L` inside `Y`, with
side function `σ` on the open neighbourhood `N` of the part of `L` in `Y`, and let `G` be a set
of faces which lie in `Y`, in which `L` is the union of the sides with the label `e`, and in
each of which `σ` has near these sides the sign given by `D`: not negative if `D g` is `true`,
not positive otherwise, the two faces at the edge `e` having different signs.  Then the value
of `Θ` on a segment of the curve made of pieces in faces of `G`, which neither starts nor ends
on the edge `e`, is the number of its cut points on `e` at which it enters a face with the sign
`true`, minus the number of those at which it enters a face with the sign `false`. -/
theorem IsCutStructure.segOn_eq_ofAdd_sum_of_side [DecidableEq E]
    (h : lam.IsCutStructure δ m t f a b y) (hside : lam.side = T.side)
    (hface : ∀ (g : F) (x : idealTriangle), ι (lam.faceMap g x) = T.faceMap g (toSimplex x))
    {Y L N : Set S} {σ : S → ℝ} (hN : IsOpen N) (hσ : ∀ z ∈ N, σ z = 0 ↔ z ∈ L)
    (hLN : L ∩ Y ⊆ N) {Θ : ∀ x y : S, Path x y → Multiplicative ℤ} (hΘ : IsCocycleOn Y Θ)
    (hΘL : ∀ {x y : S} (q : Path x y), (∀ u, q u ∈ Y) → (∀ u, q u ∉ L) → Θ _ _ q = 1)
    (hΘN : ∀ {x y : S} (q : Path x y), (∀ u, q u ∈ Y) → (∀ u, q u ∈ N) → Θ _ _ q =
      Multiplicative.ofAdd ((if σ y < 0 then 0 else 1) - if σ x < 0 then 0 else 1 : ℤ))
    {G : Set F} {e : E} {D : F → Bool} (hY : ∀ g ∈ G, ∀ x, T.faceMap g x ∈ Y)
    (hL : ∀ g ∈ G, ∀ x : stdSimplex ℝ (Fin 3), (∀ l, (x : Fin 3 → ℝ) l ≠ 1) →
      (T.faceMap g x ∈ L ↔ ∃ l, T.side g l = e ∧ (x : Fin 3 → ℝ) (l + 2) = 0))
    (hD : ∀ g ∈ G, ∀ (l : Fin 3) (x : stdSimplex ℝ (Fin 3)), T.side g l = e →
      T.faceMap g x ∈ N → (x : Fin 3 → ℝ) (l + 2) < 1 / 2 →
      if D g then 0 ≤ σ (T.faceMap g x) else σ (T.faceMap g x) ≤ 0)
    (hDne : ∀ g ∈ G, ∀ g' ∈ G, ∀ l l' : Fin 3, (g, l) ≠ (g', l') → T.side g l = e →
      T.side g' l' = e → D g ≠ D g')
    {J₀ : ℤ} {n : ℕ} (hf : ∀ l : ℕ, l ≤ n → f (J₀ + l) ∈ G)
    (ha : lam.side (f J₀) (a J₀) ≠ e) (hb : lam.side (f (J₀ + n)) (b (J₀ + n)) ≠ e) :
    segOn Θ (fun u => ι (δ u)) (t J₀) (t (J₀ + (n + 1 : ℕ))) =
      Multiplicative.ofAdd (∑ l ∈ Finset.range n,
        if lam.side (f (J₀ + (l + 1 : ℕ))) (a (J₀ + (l + 1 : ℕ))) = e then
          (if D (f (J₀ + (l + 1 : ℕ))) then 1 else -1 : ℤ) else 0) := by
  classical
  have hcont : Continuous fun u => ι (δ u) := (h.isPiecewiseLift (T := T) hface).continuous
  have hmono := h.strictMono
  have hinv : ∀ j, Function.invFun t (t j) = j := Function.leftInverse_invFun hmono.injective
  have hcast : ∀ l : ℕ, J₀ + ((l + 1 : ℕ) : ℤ) = J₀ + l + 1 := fun l => by push_cast; ring
  have hfG : ∀ l : ℕ, l < n → f (J₀ + l + 1) ∈ G := fun l hl => hcast l ▸ hf (l + 1) hl
  -- the points of the segment lie in the faces of `G`
  have hFY : ∀ u ∈ Icc (t J₀) (t (J₀ + (n + 1 : ℕ))), ι (δ u) ∈ Y := by
    intro u hu
    obtain ⟨l, hl, hlu⟩ := exists_mem_Icc_of_mem_Icc t J₀ n hu
    obtain ⟨hmem, hγ⟩ := h.lift _ u hlu
    rw [← hγ, hface]
    exact hY _ (hf l hl) _
  -- the times at which the segment is on the edge
  set I : Finset ℕ := (Finset.range n).filter fun l =>
    lam.side (f (J₀ + (l + 1 : ℕ))) (a (J₀ + (l + 1 : ℕ))) = e with hI
  set τ : ℕ → ℝ := fun l => t (J₀ + (l + 1 : ℕ)) with hτ
  have hτinj : Function.Injective τ := fun l l' hll => by
    have := hmono.injective hll
    omega
  have hmemI : ∀ {l : ℕ}, l ∈ I ↔ l < n ∧ lam.side (f (J₀ + l + 1)) (a (J₀ + l + 1)) = e := by
    intro l
    rw [hI, Finset.mem_filter, Finset.mem_range, hcast]
  have hFL : ∀ u ∈ Icc (t J₀) (t (J₀ + (n + 1 : ℕ))), ι (δ u) ∈ L ↔ u ∈ I.image τ := by
    intro u hu
    obtain ⟨l, hl, hlu⟩ := exists_mem_Icc_of_mem_Icc t J₀ n hu
    rw [h.mem_iff_of_mem_Icc hside hface (hL _ (hf l hl)) hlu, Finset.mem_image]
    constructor
    · rintro (⟨rfl, hs⟩ | ⟨rfl, hs⟩)
      · rcases Nat.eq_zero_or_pos l with rfl | hpos
        · exact absurd (by simpa using hs) ha
        · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
          refine ⟨l', hmemI.2 ⟨by omega, ?_⟩, ?_⟩
          · rw [← hcast]; exact hs
          · rfl
      · have hln : l ≠ n := by
          rintro rfl
          exact hb hs
        refine ⟨l, hmemI.2 ⟨by omega, ?_⟩, ?_⟩
        · rw [← h.side_eq]; exact hs
        · simp only [hτ, hcast]
    · rintro ⟨l', hl', rfl⟩
      obtain ⟨hl'n, hs⟩ := hmemI.1 hl'
      simp only [hτ, hcast] at hlu ⊢
      have h1 : J₀ + (l : ℤ) ≤ J₀ + l' + 1 := hmono.le_iff_le.1 hlu.1
      have h2 : J₀ + (l' : ℤ) + 1 ≤ J₀ + l + 1 := hmono.le_iff_le.1 hlu.2
      rcases (by omega : l = l' + 1 ∨ l = l') with rfl | rfl
      · refine Or.inl ⟨by push_cast; ring_nf, ?_⟩
        rw [hcast]; exact hs
      · refine Or.inr ⟨rfl, ?_⟩
        rw [h.side_eq]; exact hs
  have hab : t J₀ ≤ t (J₀ + (n + 1 : ℕ)) := hmono.monotone (by omega)
  have hS : ∀ x ∈ I.image τ, x ∈ Ioo (t J₀) (t (J₀ + (n + 1 : ℕ))) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    have := (hmemI.1 hl).1
    exact ⟨hmono (by omega), hmono (by omega)⟩
  -- the point of the curve at such a time, and the signs on its two sides
  have hτN : ∀ l ∈ I, ι (δ (τ l)) ∈ N := fun l hl =>
    hLN ⟨(hFL _ (Ioo_subset_Icc_self (hS _ (Finset.mem_image_of_mem τ hl)))).2
      (Finset.mem_image_of_mem τ hl),
      hFY _ (Ioo_subset_Icc_self (hS _ (Finset.mem_image_of_mem τ hl)))⟩
  have hleft : ∀ x ∈ I.image τ, ∀ᶠ u in 𝓝[<] x,
      (σ (ι (δ u)) < 0 ↔ D (f (Function.invFun t x)) = true) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hln, hs⟩ := hmemI.1 hl
    have hτl : τ l = t (J₀ + l + 1) := by simp only [hτ, hcast]
    rw [hτl, hinv]
    have hlt := hmono (lt_add_one (J₀ + (l : ℤ)))
    have hsb : T.side (f (J₀ + l)) (b (J₀ + l)) = e := by
      rw [← hside, h.side_eq]; exact hs
    have h0 : y (J₀ + l) (t (J₀ + l + 1)) (b (J₀ + l) + 2) = 0 := h.stop _
    have hc : ContinuousWithinAt (fun u => y (J₀ + l) u (b (J₀ + l) + 2))
        (Icc (t (J₀ + l)) (t (J₀ + l + 1))) (t (J₀ + l + 1)) :=
      (continuous_apply _).continuousAt.comp_continuousWithinAt
        ((h.contDiffOn _).continuousOn _ ⟨hlt.le, le_rfl⟩)
    have hev : ∀ᶠ u in 𝓝[<] (t (J₀ + l + 1)), y (J₀ + l) u (b (J₀ + l) + 2) < 1 / 2 := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hlt]
      exact (hc.eventually (gt_mem_nhds (show
        y (J₀ + l) (t (J₀ + l + 1)) (b (J₀ + l) + 2) < 1 / 2 by rw [h0]; norm_num))).filter_mono
        (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hNev : ∀ᶠ u in 𝓝[<] (t (J₀ + l + 1)), ι (δ u) ∈ N :=
      (hcont.continuousAt.eventually (hN.mem_nhds (hτl ▸ hτN l hl))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT hlt, hev, hNev] with u hu hu2 hu3
    rw [h.neg_iff_of_mem_Ioo hface hσ (hL _ (hf l hln.le)) (hD _ (hf l hln.le)) hu hu3 hsb hu2]
    have hne := hDne _ (hf l hln.le) _ (hfG l hln) (b (J₀ + l)) (a (J₀ + l + 1))
      (h.side_ne _) hsb (by rw [← hside]; exact hs)
    revert hne
    generalize D (f (J₀ + l)) = d₁
    generalize D (f (J₀ + l + 1)) = d₂
    cases d₁ <;> cases d₂ <;> simp
  have hright : ∀ x ∈ I.image τ, ∀ᶠ u in 𝓝[>] x,
      (σ (ι (δ u)) < 0 ↔ D (f (Function.invFun t x)) = false) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hln, hs⟩ := hmemI.1 hl
    have hτl : τ l = t (J₀ + l + 1) := by simp only [hτ, hcast]
    rw [hτl, hinv]
    have hlt := hmono (lt_add_one (J₀ + (l : ℤ) + 1))
    have hsa : T.side (f (J₀ + l + 1)) (a (J₀ + l + 1)) = e := by
      rw [← hside]; exact hs
    have hG : f (J₀ + l + 1) ∈ G := hfG l hln
    have h0 : y (J₀ + l + 1) (t (J₀ + l + 1)) (a (J₀ + l + 1) + 2) = 0 := h.start _
    have hc : ContinuousWithinAt (fun u => y (J₀ + l + 1) u (a (J₀ + l + 1) + 2))
        (Icc (t (J₀ + l + 1)) (t (J₀ + l + 1 + 1))) (t (J₀ + l + 1)) :=
      (continuous_apply _).continuousAt.comp_continuousWithinAt
        ((h.contDiffOn _).continuousOn _ ⟨le_rfl, hlt.le⟩)
    have hev : ∀ᶠ u in 𝓝[>] (t (J₀ + l + 1)),
        y (J₀ + l + 1) u (a (J₀ + l + 1) + 2) < 1 / 2 := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
      exact (hc.eventually (gt_mem_nhds (show
        y (J₀ + l + 1) (t (J₀ + l + 1)) (a (J₀ + l + 1) + 2) < 1 / 2 by
          rw [h0]; norm_num))).filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hNev : ∀ᶠ u in 𝓝[>] (t (J₀ + l + 1)), ι (δ u) ∈ N :=
      (hcont.continuousAt.eventually (hN.mem_nhds (hτl ▸ hτN l hl))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT hlt, hev, hNev] with u hu hu2 hu3
    exact h.neg_iff_of_mem_Ioo hface hσ (hL _ hG) (hD _ hG) hu hu3 hsa hu2
  rw [segOn_eq_ofAdd_sum_of_crossings hN hLN hΘ hΘL hΘN hab hcont.continuousOn hFY hS hFL
    hleft hright, Finset.sum_image fun l _ l' _ hll => hτinj hll, hI, Finset.sum_filter]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  simp only [hτ, hinv]

end Edge

section Seam

variable {P Γ : Type*} {S : Type*} [TopologicalSpace S] {V : Set S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : TopologicalSpace.Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ} {μ : Γ → S → ℝ} {γ : ℝ → U} {m : ℕ} {t : ℤ → ℝ}
  {f : ℤ → P × (Bool ⊕ Fin 3)} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The sides of the triangles of a pair of pants on the front arc which starts at the port
`x`: one side of the front triangle and one side of the hole triangle at the port `x`. -/
private theorem side_eq_inr_false_iff (Q : PantsPattern P Γ) (p : P) (g : Bool ⊕ Fin 3)
    (l x : Fin 3) :
    Q.side (p, g) l = .inr (p, x, false) ↔
      (g = .inl false ∧ l = if Q.colour p then Fin.rev x else x) ∨
        (g = .inr x ∧ l = if Q.colour p then 2 else 0) := by
  have key : ∀ (c : Bool) (g : Bool ⊕ Fin 3) (l x : Fin 3),
      PantsPattern.localSide c g l = .inr (x, false) ↔
        (g = .inl false ∧ l = if c then Fin.rev x else x) ∨
          (g = .inr x ∧ l = if c then 2 else 0) := by
    decide
  rw [PantsPattern.side_eq, ← key]
  rcases PantsPattern.localSide (Q.colour p) g l with j | z <;> simp

/-- The front triangle and the hole triangle at the port `x` of a pair of pants have only the
front arc which starts at the port `x` in common. -/
private theorem side_inr_eq_of_side_inl_false_eq (Q : PantsPattern P Γ) (p : P)
    {x l l' : Fin 3} (h : Q.side (p, .inl false) l = Q.side (p, .inr x) l') :
    Q.side (p, .inr x) l' = .inr (p, x, false) := by
  have h1 : Q.side (p, .inr x) l' =
      .inr (p, if false = Q.colour p then l else Fin.rev l, false) := h.symm
  rcases (side_eq_inr_false_iff Q p _ _ _).1 h1 with ⟨h0, -⟩ | ⟨h0, -⟩
  · exact absurd h0 (by simp)
  · rw [h1, ← Sum.inr.inj h0]

/-- The count of a step of an arc from the triangle `g` to the triangle `g'` of a pair of pants
at the front arc between the ports `i` and `k`: the arc is crossed by the steps between the
front triangle and the hole triangle at the port at which it starts, with a sign given by the
direction of the step and by the order of the two ports. -/
private def seamStep (i k : Fin 3) (g g' : Bool ⊕ Fin 3) : ℤ :=
  if g = .inl false ∧ g' = .inr (if k = i + 1 then i else k) then (if k = i + 2 then -1 else 1)
  else if g = .inr (if k = i + 1 then i else k) ∧ g' = .inl false then
    (if k = i + 2 then 1 else -1)
  else 0

/-- The counts of the steps of a turn around the first curve of an arc, of its passage, and of
a turn backwards around its second curve, at the front arc between one of the two curves and
the third curve of the pair of pants. -/
private theorem seamStep_sum : ∀ i₀ n₀ k i : Fin 3, n₀ ≠ i₀ → k ≠ i₀ → k ≠ n₀ →
    (i = i₀ ∨ i = n₀) →
    seamStep i k (.inr i₀) (.inl true) + seamStep i k (.inl true) (.inr (i₀ - 1)) +
        seamStep i k (.inr (i₀ - 1)) (.inl false) + seamStep i k (.inl false) (.inr i₀) =
      (if i = i₀ then 1 else 0) ∧
    seamStep i k (.inr i₀) (.inl true) + seamStep i k (.inl true) (.inr n₀) = 0 ∧
    seamStep i k (.inr n₀) (.inl false) + seamStep i k (.inl false) (.inr (n₀ - 1)) +
        seamStep i k (.inr (n₀ - 1)) (.inl true) + seamStep i k (.inl true) (.inr n₀) =
      if i = i₀ then 0 else -1 := by
  decide

/-- **The value of the crossing cocycle of a front arc on an arc of a cut curve.**  Let `Θ` be
a crossing cocycle, inside the pair of pants `p` with its collars, of a set `L` which in the
triangles of `p` is the front arc between the ports `i` and `k`, with a side function `σ` which
near this arc is not negative in the front triangle and not positive in the hole triangles if
`k = i + 2`, and the other way round if `k = i + 1`.  Let an arc of a cut curve cross the faces
`PantsPattern.arcFace p i₀ n₀ r l` for `l < 4 * r + 4 * s + 3`, from the curve at the port `i₀`
to the curve at the port `n₀`, and let `k` be the third port.  Then the value of `Θ` on the arc
is the number `r` of its turns around the first curve if `i = i₀`, and minus the number `s` of
its turns around the second curve if `i = n₀`. -/
theorem IsCutStructure.segOn_seam_eq (h : lam.IsCutStructure γ m t f a b y)
    (hside : lam.side = T.side)
    (hface : ∀ g (x : idealTriangle), (lam.faceMap g x : S) = T.faceMap g (toSimplex x))
    (hT : T.side = Q.side) {p : P}
    (hY : ∀ (g : Bool ⊕ Fin 3) (x : stdSimplex ℝ (Fin 3)),
      T.faceMap (p, g) x ∈ T.pantsCollar Q μ p)
    {i k : Fin 3} {L N : Set S} {σ : S → ℝ} (hN : IsOpen N) (hσ : ∀ z ∈ N, σ z = 0 ↔ z ∈ L)
    (hLN : L ∩ T.pantsCollar Q μ p ⊆ N)
    (hLf : ∀ (g : Bool ⊕ Fin 3) (x : stdSimplex ℝ (Fin 3)), (∀ l, (x : Fin 3 → ℝ) l ≠ 1) →
      (T.faceMap (p, g) x ∈ L ↔
        ∃ l, Q.side (p, g) l = PuncturedIdealTriangulation.frontArc p i k ∧
          (x : Fin 3 → ℝ) (l + 2) = 0))
    (hfront : ∀ (l : Fin 3) (x : stdSimplex ℝ (Fin 3)),
      Q.side (p, .inl false) l = PuncturedIdealTriangulation.frontArc p i k →
      T.faceMap (p, .inl false) x ∈ N → (x : Fin 3 → ℝ) (l + 2) < 1 / 2 →
      if k = i + 2 then 0 ≤ σ (T.faceMap (p, .inl false) x)
      else σ (T.faceMap (p, .inl false) x) ≤ 0)
    (hhole : ∀ (j l : Fin 3) (x : stdSimplex ℝ (Fin 3)),
      Q.side (p, .inr j) l = PuncturedIdealTriangulation.frontArc p i k →
      T.faceMap (p, .inr j) x ∈ N → (x : Fin 3 → ℝ) (l + 2) < 1 / 2 →
      if k = i + 2 then σ (T.faceMap (p, .inr j) x) ≤ 0
      else 0 ≤ σ (T.faceMap (p, .inr j) x))
    {Θ : ∀ a b : S, Path a b → Multiplicative ℤ} (hΘ : IsCocycleOn (T.pantsCollar Q μ p) Θ)
    (hΘL : ∀ {x y : S} (q : Path x y), (∀ u, q u ∈ T.pantsCollar Q μ p) → (∀ u, q u ∉ L) →
      Θ _ _ q = 1)
    (hΘN : ∀ {x y : S} (q : Path x y), (∀ u, q u ∈ T.pantsCollar Q μ p) → (∀ u, q u ∈ N) →
      Θ _ _ q =
        Multiplicative.ofAdd ((if σ y < 0 then 0 else 1) - if σ x < 0 then 0 else 1 : ℤ))
    {J₀ : ℤ} {i₀ n₀ : Fin 3} {r s : ℕ}
    (hf : ∀ l : ℕ, l < 4 * r + 4 * s + 3 → f (J₀ + l) = PantsPattern.arcFace p i₀ n₀ r l)
    (ha : (lam.side (f J₀) (a J₀)).isLeft)
    (hb : (lam.side (f (J₀ + (4 * r + 4 * s + 2 : ℕ)))
      (b (J₀ + (4 * r + 4 * s + 2 : ℕ)))).isLeft)
    (hn₀ : n₀ ≠ i₀) (hki : k ≠ i₀) (hkn : k ≠ n₀) (hi : i = i₀ ∨ i = n₀) :
    segOn Θ (fun u => (γ u : S)) (t J₀) (t (J₀ + (4 * r + 4 * s + 3 : ℕ))) =
      Multiplicative.ofAdd (if i = i₀ then (r : ℤ) else -s) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin 3, x = if k = i + 1 then i else k := ⟨_, rfl⟩
  have he : (PuncturedIdealTriangulation.frontArc p i k : Γ ⊕ P × Fin 3 × Bool) =
      .inr (p, x, false) := by
    rw [hx]
    rfl
  rw [he] at hfront
  simp only [he] at hLf hhole
  let D : P × (Bool ⊕ Fin 3) → Bool := fun g =>
    if g.2 = .inl false then decide (k = i + 2) else !decide (k = i + 2)
  have hY' : ∀ g ∈ {g : P × (Bool ⊕ Fin 3) | g.1 = p}, ∀ x,
      T.faceMap g x ∈ T.pantsCollar Q μ p := by
    rintro ⟨p', g⟩ (rfl : p' = p) x
    exact hY g x
  have hL' : ∀ g ∈ {g : P × (Bool ⊕ Fin 3) | g.1 = p}, ∀ z : stdSimplex ℝ (Fin 3),
      (∀ l, (z : Fin 3 → ℝ) l ≠ 1) → (T.faceMap g z ∈ L ↔
        ∃ l, T.side g l = .inr (p, x, false) ∧ (z : Fin 3 → ℝ) (l + 2) = 0) := by
    rintro ⟨p', g⟩ (rfl : p' = p) z hz
    rw [hLf g z hz, hT]
  have hD' : ∀ g ∈ {g : P × (Bool ⊕ Fin 3) | g.1 = p}, ∀ (l : Fin 3)
      (z : stdSimplex ℝ (Fin 3)), T.side g l = .inr (p, x, false) → T.faceMap g z ∈ N →
      (z : Fin 3 → ℝ) (l + 2) < 1 / 2 →
      if D g then 0 ≤ σ (T.faceMap g z) else σ (T.faceMap g z) ≤ 0 := by
    rintro ⟨p', g⟩ (rfl : p' = p) l z hl hzN hlt
    rw [hT] at hl
    rcases g with (_ | _) | j
    · have := hfront l z hl hzN hlt
      by_cases hk : k = i + 2 <;> simpa [D, hk] using this
    · rcases (side_eq_inr_false_iff Q p' _ _ _).1 hl with ⟨h0, -⟩ | ⟨h0, -⟩ <;>
        exact absurd h0 (by simp)
    · have := hhole j l z hl hzN hlt
      by_cases hk : k = i + 2 <;> simpa [D, hk] using this
  have hDne : ∀ g ∈ {g : P × (Bool ⊕ Fin 3) | g.1 = p},
      ∀ g' ∈ {g : P × (Bool ⊕ Fin 3) | g.1 = p}, ∀ l l' : Fin 3, (g, l) ≠ (g', l') →
      T.side g l = .inr (p, x, false) → T.side g' l' = .inr (p, x, false) → D g ≠ D g' := by
    rintro ⟨p', g⟩ (rfl : p' = p) ⟨p'', g'⟩ (rfl : p'' = p') l l' hne hl hl'
    rw [hT, side_eq_inr_false_iff] at hl hl'
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp [D]
    · simp [D]
    · exact absurd rfl hne
  have hf' : ∀ l : ℕ, l ≤ 4 * r + 4 * s + 2 →
      f (J₀ + l) ∈ {g : P × (Bool ⊕ Fin 3) | g.1 = p} := fun l hl => by
    rw [hf l (by omega)]
    exact PantsPattern.arcFace_fst ..
  have ha' : lam.side (f J₀) (a J₀) ≠ .inr (p, x, false) := fun h' => by
    rw [h'] at ha
    exact absurd ha (by simp)
  have hb' : lam.side (f (J₀ + (4 * r + 4 * s + 2 : ℕ))) (b (J₀ + (4 * r + 4 * s + 2 : ℕ))) ≠
      .inr (p, x, false) := fun h' => by
    rw [h'] at hb
    exact absurd hb (by simp)
  rw [show (4 * r + 4 * s + 3 : ℕ) = 4 * r + 4 * s + 2 + 1 from rfl,
    h.segOn_eq_ofAdd_sum_of_side (T := T) (ι := Subtype.val) hside hface hN hσ hLN hΘ hΘL hΘN
      hY' hL' hD' hDne hf' ha' hb']
  refine congrArg _ ?_
  -- the terms of the sum are the counts of the steps between the faces of the arc
  have hterm : ∀ l ∈ Finset.range (4 * r + 4 * s + 2),
      (if lam.side (f (J₀ + (l + 1 : ℕ))) (a (J₀ + (l + 1 : ℕ))) = .inr (p, x, false) then
        (if D (f (J₀ + (l + 1 : ℕ))) then 1 else -1 : ℤ) else 0) =
      seamStep i k (PantsPattern.arcFace p i₀ n₀ r l).2
        (PantsPattern.arcFace p i₀ n₀ r (l + 1)).2 := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    have hcast : J₀ + (l : ℤ) + 1 = J₀ + ((l + 1 : ℕ) : ℤ) := by push_cast; ring
    have hse := h.side_eq (J₀ + l)
    have hsn := h.side_ne (J₀ + l)
    rw [hcast] at hse hsn
    rw [hside, hT] at hse ⊢
    obtain ⟨g₁, hg₁⟩ : ∃ g₁, PantsPattern.arcFace p i₀ n₀ r l = (p, g₁) :=
      ⟨_, Prod.ext (PantsPattern.arcFace_fst ..) rfl⟩
    obtain ⟨g₂, hg₂⟩ : ∃ g₂, PantsPattern.arcFace p i₀ n₀ r (l + 1) = (p, g₂) :=
      ⟨_, Prod.ext (PantsPattern.arcFace_fst ..) rfl⟩
    rw [hf l (by omega), hg₁] at hse hsn
    rw [hf (l + 1) (by omega), hg₂] at hse hsn
    rw [hf (l + 1) (by omega), hg₁, hg₂]
    generalize a (J₀ + ((l + 1 : ℕ) : ℤ)) = a' at hse hsn ⊢
    generalize b (J₀ + (l : ℤ)) = b' at hse hsn
    by_cases hc : Q.side (p, g₂) a' = .inr (p, x, false)
    · rw [if_pos hc]
      have hc' : Q.side (p, g₁) b' = .inr (p, x, false) := hse.trans hc
      rw [side_eq_inr_false_iff] at hc hc'
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hsn
      · subst hx
        by_cases hk : k = i + 2 <;> simp [D, seamStep, hk]
      · subst hx
        by_cases hk : k = i + 2 <;> simp [D, seamStep, hk]
      · exact absurd rfl hsn
    · rw [if_neg hc]
      symm
      unfold seamStep
      rw [← hx, if_neg, if_neg]
      · rintro ⟨h1, h2⟩
        simp only at h1 h2
        subst h1 h2
        exact hc (hse.symm.trans (side_inr_eq_of_side_inl_false_eq Q p hse.symm))
      · rintro ⟨h1, h2⟩
        simp only at h1 h2
        subst h1 h2
        exact hc (side_inr_eq_of_side_inl_false_eq Q p hse)
  obtain ⟨hA, hP, hB⟩ := seamStep_sum i₀ n₀ k i hn₀ hki hkn hi
  rw [Finset.sum_congr rfl hterm, PantsPattern.sum_arcFace_succ
    (fun g g' => seamStep i k g.2 g'.2) p i₀ n₀ r s]
  simp only [hA, hP, hB]
  split_ifs <;> simp

end Seam

end IdealTriangulation

end Surface
