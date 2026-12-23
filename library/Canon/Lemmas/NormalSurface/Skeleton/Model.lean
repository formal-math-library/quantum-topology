/-
Flat pieces of given numbers in one tetrahedron.
-/
import Canon.Lemmas.NormalSurface.Skeleton.Trace
import Canon.Lemmas.NormalSurface.Skeleton.Arrangement
import Canon.Lemmas.NormalSurface.Gluing.PieceArcs

/-!
# The layered model in a tetrahedron

Compatible numbers of pieces, with at most one octagon, are realised by flat discs near the
corners and across the middle and by the model octagon, in such a way that the arc of a piece at
a corner of a face has the number `NormalSurface.pieceLayer` counted from that corner.

## Main results

* `NormalSurface.exists_layered_pieces`: the pieces and their numbered arcs.
-/

open Set Function

namespace NormalSurface

/-- The saddle vanishes only where no coordinate exceeds nine tenths. -/
theorem le_of_octagonValue_eq_zero {π : Equiv.Perm (Fin 4)} {y : stdSimplex ℝ (Fin 4)}
    (h : octagonValue π y = 0) (i : Fin 4) : (y : Fin 4 → ℝ) i ≤ 9 / 10 := by
  obtain ⟨k, rfl⟩ := π.surjective i
  have hs : (y : Fin 4 → ℝ) (π 0) + (y : Fin 4 → ℝ) (π 1) + (y : Fin 4 → ℝ) (π 2) +
      (y : Fin 4 → ℝ) (π 3) = 1 := by
    rw [← coord_sum y, ← Equiv.sum_comp π, Fin.sum_univ_four]
  have h0 := coord_nonneg y (π 0)
  have h1 := coord_nonneg y (π 1)
  have h2 := coord_nonneg y (π 2)
  have h3 := coord_nonneg y (π 3)
  simp only [octagonValue] at h
  by_contra hlt
  push Not at hlt
  fin_cases k <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hlt <;>
    nlinarith [mul_nonneg h0 h1, mul_nonneg h2 h3]

/-- A flat disc is where the coordinates of its corners have the given sum. -/
theorem affineValue_level (P : Finset (Fin 4)) (r : ℝ) (y : stdSimplex ℝ (Fin 4)) :
    affineValue (fun i => r - if i ∈ P then 1 else 0) y = r - ∑ i ∈ P, (y : Fin 4 → ℝ) i := by
  simp [affineValue, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul,
    Finset.sum_ite_mem, coord_sum y]

/-- The level of a flat disc: triangles are near their corners, squares in the middle, and both
are numbered outwards from the side of their corners. -/
noncomputable def flatLevel (N : ℕ) (k : Fin 10) (j : ℕ) : ℝ :=
  if k.val < 4 then 1 - (j + 1) / (10 * (N + 1)) else 3 / 5 - (j + 1) / (5 * (N + 1))

/-- The bounds of the levels. -/
theorem flatLevel_mem {N j : ℕ} (k : Fin 10) (hj : j < N) :
    (k.val < 4 → 9 / 10 < flatLevel N k j ∧ flatLevel N k j < 1) ∧
      (¬k.val < 4 → 2 / 5 < flatLevel N k j ∧ flatLevel N k j < 3 / 5) := by
  have hj' : ((j : ℝ) + 1) < N + 1 := by exact_mod_cast Nat.succ_lt_succ hj
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h1 : 0 < ((j : ℝ) + 1) / (10 * (N + 1)) := by positivity
  have h2 : ((j : ℝ) + 1) / (10 * (N + 1)) < 1 / 10 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h3 : ((j : ℝ) + 1) / (5 * (N + 1)) = 2 * (((j : ℝ) + 1) / (10 * (N + 1))) := by
    field_simp
    ring
  constructor <;> intro hk
  · rw [flatLevel, if_pos hk]
    constructor <;> linarith
  · rw [flatLevel, if_neg hk, h3]
    constructor <;> linarith

/-- The levels decrease. -/
theorem flatLevel_lt {N i j : ℕ} (k : Fin 10) (h : i < j) :
    flatLevel N k j < flatLevel N k i := by
  have h' : (i : ℝ) + 1 < j + 1 := by exact_mod_cast Nat.succ_lt_succ h
  unfold flatLevel
  split_ifs <;> gcongr

open TetrahedralGluing in
/-- **Compatible numbers of pieces have a layered model in a tetrahedron.** -/
theorem exists_layered_pieces {τ : Type} {x : τ × Fin 10 → ℕ} (hx : IsCompatible x) (t : τ)
    (hoct : ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        ∀ a, ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
          ∀ p : Σ k : Fin 10, Fin (x (t, k)), D p ∩ faceSet a =
            ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x (t, p.1, (p.2 : ℕ)) a b i), L b i := by
  classical
  let R : Fin 10 → ℕ → ℝ := fun k j => flatLevel (x (t, k)) k j
  let Z : Fin 10 → ℕ → Set (stdSimplex ℝ (Fin 4)) := fun k j =>
    if h : k.val < 7 then
      {y | affineValue (fun i => R k j - if i ∈ separatedCorners ⟨k, h⟩ then 1 else 0) y = 0}
    else {y | octagonValue (octagonPerm ⟨k.val - 7, by omega⟩) y = 0}
  have hZd : ∀ k j (h : k.val < 7) y,
      y ∈ Z k j ↔ ∑ i ∈ separatedCorners ⟨k, h⟩, (y : Fin 4 → ℝ) i = R k j := fun k j h y => by
    simp only [Z, dif_pos h, mem_ofPred_eq, affineValue_level]
    rw [sub_eq_zero, eq_comm]
  have hZo : ∀ k j (_ : ¬k.val < 7) y, y ∈ Z k j → ∀ i, (y : Fin 4 → ℝ) i ≤ 9 / 10 :=
    fun k j h y hy => by
      simp only [Z, dif_neg h, mem_ofPred_eq] at hy
      exact le_of_octagonValue_eq_zero hy
  have hone : ∀ k (j j' : Fin (x (t, k))), ¬k.val < 7 → j = j' := fun k j j' h => by
    obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
      ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    have := (Finset.single_le_sum (f := fun o : Fin 3 => x (t, o.natAdd 7))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans hoct
    exact Fin.ext (by omega)
  let D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)) := fun p => Z p.1 p.2
  -- the types
  have htype : ∀ p, IsPieceOfType p.1 (D p) := by
    rintro ⟨k, j⟩
    have hR := flatLevel_mem k j.2
    by_cases h : k.val < 7
    · have hk : k = (⟨k, h⟩ : Fin 7).castLE (Nat.le_add_right 7 3) := rfl
      rw [show IsPieceOfType k = IsDiscSeparating (separatedCorners ⟨k, h⟩) by
        conv_lhs => rw [hk]
        exact isPieceOfType_disc _]
      refine ⟨Homeomorph.refl _, fun i => R k j - if i ∈ separatedCorners ⟨k, h⟩ then 1 else 0,
        isFacePreserving_refl, fun i hi => ?_, fun i hi => ?_, ?_⟩
      · simp only [hi, if_true]
        rcases em (k.val < 4) with h4 | h4
        exacts [by linarith [(hR.1 h4).2], by linarith [(hR.2 h4).2]]
      · simp only [hi, if_false]
        rcases em (k.val < 4) with h4 | h4
        exacts [by linarith [(hR.1 h4).1], by linarith [(hR.2 h4).1]]
      · simp [D, Z, h]
    · have hk : k = (⟨k.val - 7, by omega⟩ : Fin 3).natAdd 7 := Fin.ext (by simp; omega)
      rw [show IsPieceOfType k = IsOctagonOfType (octagonPerm ⟨k.val - 7, by omega⟩) by
        conv_lhs => rw [hk]
        exact isPieceOfType_octagon _]
      exact ⟨Homeomorph.refl _, isFacePreserving_refl, by simp [D, Z, h]⟩
  -- disjointness
  have hcorner : ∀ {k : Fin 10} {j : ℕ} {y} (h : k.val < 4), y ∈ Z k j →
      (y : Fin 4 → ℝ) ⟨k, h⟩ = R k j := fun {k j y} h hy => by
    rw [hZd k j (by omega)] at hy
    rw [← hy, show separatedCorners ⟨k, by omega⟩ = {⟨k, h⟩} from
      (by decide : ∀ v : Fin 4, separatedCorners (v.castLE (Nat.le_add_right 4 3)) = {v}) ⟨k, h⟩,
      Finset.sum_singleton]
  have htri : ∀ p q : Σ k : Fin 10, Fin (x (t, k)), p.1.val < 4 → p.1 ≠ q.1 →
      Disjoint (D p) (D q) := by
    rintro ⟨k, j⟩ ⟨l, m⟩ hk hkl
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have hv : 9 / 10 < (y : Fin 4 → ℝ) ⟨k, hk⟩ :=
      hcorner hk hy ▸ ((flatLevel_mem k j.2).1 hk).1
    by_cases hl : l.val < 4
    · have hw : 9 / 10 < (y : Fin 4 → ℝ) ⟨l, hl⟩ :=
        hcorner hl hy' ▸ ((flatLevel_mem l m.2).1 hl).1
      have hne : (⟨k, hk⟩ : Fin 4) ≠ ⟨l, hl⟩ := fun e => hkl (Fin.ext (Fin.mk.inj_iff.1 e))
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {⟨k.val, hk⟩, ⟨l.val, hl⟩})
        fun i _ _ => coord_nonneg y i
      rw [Finset.sum_pair hne, coord_sum] at this
      linarith
    by_cases hl7 : l.val < 7
    · obtain ⟨hlo, hhi⟩ := (flatLevel_mem l m.2).2 hl
      have hsum := (hZd l m hl7 y).1 hy'
      by_cases hvP : (⟨k, hk⟩ : Fin 4) ∈ separatedCorners ⟨l, hl7⟩
      · have := Finset.single_le_sum (fun i _ => coord_nonneg y i) hvP
        rw [hsum] at this
        linarith
      · have := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ (insert (⟨k.val, hk⟩ : Fin 4) (separatedCorners ⟨l, hl7⟩)))
          fun i _ _ => coord_nonneg y i
        rw [Finset.sum_insert hvP, coord_sum, hsum] at this
        linarith
    · linarith [hZo l m hl7 y hy' ⟨k, hk⟩]
  have hdisj : Pairwise fun p q => Disjoint (D p) (D q) := by
    rintro ⟨k, j⟩ ⟨l, m⟩ hne
    by_cases hkl : k = l
    · subst hkl
      have hjm : (j : ℕ) ≠ m := fun e => hne (by rw [Fin.ext e])
      by_cases h : k.val < 7
      · refine Set.disjoint_left.2 fun y hy hy' => ?_
        have e : R k j = R k m := ((hZd k j h y).1 hy).symm.trans ((hZd k m h y).1 hy')
        rcases lt_or_gt_of_ne hjm with hlt | hlt
        exacts [(flatLevel_lt k hlt).ne e.symm, (flatLevel_lt k hlt).ne e]
      · exact absurd (congrArg Fin.val (hone k j m h)) hjm
    · rcases lt_or_ge k.val 4 with hk | hk
      · exact htri _ _ hk hkl
      rcases lt_or_ge l.val 4 with hl | hl
      · exact (htri _ _ hl (Ne.symm hkl)).symm
      rcases hx t k l hk hl hkl with h0 | h0
      exacts [(Fin.cast h0 j).elim0, (Fin.cast h0 m).elim0]
  refine ⟨D, htype, hdisj, fun a => ?_⟩
  -- the arcs, numbered through their pieces
  choose A hA hA0 hAd hAU using fun p => (htype p).exists_trace a
  have hsub : ∀ p b, A p b ⊆ D p := fun p b y hy =>
    ((hAU p).symm.subset (mem_iUnion.2 ⟨b, hy⟩)).1
  have hpiece : ∀ b i, i < arcSum x (t, a) b →
      ∃ p : Σ k : Fin 10, Fin (x (t, k)), IsPieceArc x (t, p.1, (p.2 : ℕ)) a b i := fun b i hi => by
    obtain ⟨⟨_, k, j⟩, rfl, hp⟩ := hx.exists_isPieceArc hi
    exact ⟨⟨k, j, hp.1⟩, hp⟩
  choose P hP using hpiece
  let L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4)) := fun b i =>
    if hi : i < arcSum x (t, a) b then A (P b i hi) b else ∅
  have hL : ∀ {b i} {p : Σ k : Fin 10, Fin (x (t, k))},
      IsPieceArc x (t, p.1, (p.2 : ℕ)) a b i → L b i = A p b := fun {b i p} hp => by
    have he := hx.isPieceArc_inj (hP b i hp.lt_arcSum) hp rfl
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Prod.mk.inj he).2
    simp only [L, dif_pos hp.lt_arcSum]
    exact congrArg (A · b) (Sigma.ext e1 ((Fin.heq_ext_iff (by rw [e1])).2 e2))
  -- the end of an arc
  have hend : ∀ (p : Σ k : Fin 10, Fin (x (t, k))) b c, c ≠ a → c ≠ b → arcNumber p.1 a b = 1 →
      ∀ u ∈ D p ∩ edgeOf b c,
        (∀ h : p.1.val < 7, (u : Fin 4 → ℝ) c =
          if b ∈ separatedCorners ⟨p.1, h⟩ then 1 - R p.1 p.2 else R p.1 p.2) ∧
        (¬p.1.val < 4 → 1 / 10 ≤ (u : Fin 4 → ℝ) c) := by
    rintro ⟨k, j⟩ b c hca hcb hk u ⟨hu, hue⟩
    have hbc : (u : Fin 4 → ℝ) b + (u : Fin 4 → ℝ) c = 1 := by
      rw [← coord_sum u, ← Finset.sum_pair (f := fun i => (u : Fin 4 → ℝ) i) hcb.symm]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hue i hi.1 hi.2
    have hd : ∀ h : k.val < 7, (u : Fin 4 → ℝ) c =
        if b ∈ separatedCorners ⟨k, h⟩ then 1 - R k j else R k j := fun h => by
      have hPc : (b ∈ separatedCorners ⟨k, h⟩) ↔ c ∉ separatedCorners ⟨k, h⟩ :=
        (by decide : ∀ (s : Fin 7) (a b c : Fin 4), c ≠ a → c ≠ b →
          arcNumber (s.castLE (Nat.le_add_right 7 3)) a b = 1 →
            (b ∈ separatedCorners s ↔ c ∉ separatedCorners s)) ⟨k, h⟩ a b c hca hcb hk
      have hsum := (hZd k j h u).1 hu
      by_cases hb : b ∈ separatedCorners ⟨k, h⟩
      · rw [Finset.sum_eq_single_of_mem b hb fun i hi hib =>
          hue i hib fun e => hPc.1 hb (e ▸ hi)] at hsum
        rw [if_pos hb]
        linarith
      · have hc : c ∈ separatedCorners ⟨k, h⟩ := not_not.1 fun hc => hb (hPc.2 hc)
        rw [Finset.sum_eq_single_of_mem c hc fun i hi hic =>
          hue i (fun e => hb (e ▸ hi)) hic] at hsum
        rw [if_neg hb]
        exact hsum
    refine ⟨hd, fun h4 => ?_⟩
    by_cases h7 : k.val < 7
    · obtain ⟨hlo, hhi⟩ := (flatLevel_mem k j.2).2 h4
      rw [hd h7]
      split_ifs <;> linarith
    · linarith [hZo k j h7 u hu b]
  refine ⟨L, ⟨fun b i hi => ?_, fun b i hi b' i' hi' hne => ?_,
    fun b c hca hcb i i' hlt hi' u hu v hv => ?_⟩, fun p => ?_⟩
  · rw [hL (hP b i hi)]
    exact hA _ b (hP b i hi).2.1
  · rw [hL (hP b i hi), hL (hP b' i' hi')]
    by_cases he : P b i hi = P b' i' hi'
    · rw [he]
      refine hAd _ fun hb => hne ?_
      subst hb
      rw [← (hP b i hi).2.2, ← (hP b i' hi').2.2, he]
    · exact (hdisj he).mono (hsub _ _) (hsub _ _)
  · have hi := hlt.trans hi'
    rw [hL (hP b i hi)] at hu
    rw [hL (hP b i' hi')] at hv
    obtain ⟨hj, hk, hlayer⟩ := hP b i hi
    obtain ⟨hj', hk', hlayer'⟩ := hP b i' hi'
    obtain ⟨hu1, hu2⟩ := hend _ b c hca hcb hk u ⟨hsub _ _ hu.1, hu.2⟩
    obtain ⟨hv1, hv2⟩ := hend _ b c hca hcb hk' v ⟨hsub _ _ hv.1, hv.2⟩
    revert hu1 hu2 hv1 hv2
    generalize P b i hi = p at hj hk hlayer
    generalize P b i' hi' = q at hj' hk' hlayer'
    obtain ⟨k, j⟩ := p
    obtain ⟨l, m⟩ := q
    intro hu1 hu2 hv1 hv2
    dsimp only at hu1 hu2 hv1 hv2 hj hk hlayer hj' hk' hlayer'
    rcases eq_or_isMiddleType_of_arcNumber hk with hkb | hkm
    · -- the nearer piece is a triangle at the corner
      have hk4 : k.val < 4 := by omega
      have hbk : b ∈ separatedCorners ⟨k, by omega⟩ :=
        (by decide : ∀ v : Fin 4, v ∈ separatedCorners (v.castLE (Nat.le_add_right 4 3))) b |>
          fun h =>
            (show (⟨k.val, by omega⟩ : Fin 7) = b.castLE (Nat.le_add_right 4 3) from Fin.ext hkb) ▸ h
      rw [hu1 (by omega), if_pos hbk]
      obtain ⟨hlo, -⟩ := (flatLevel_mem k j.2).1 hk4
      rcases eq_or_isMiddleType_of_arcNumber hk' with hlb | hlm
      · obtain rfl : k = l := Fin.ext (hkb.trans hlb.symm)
        simp only [pieceLayer, if_pos hkb] at hlayer hlayer'
        rw [hv1 (by omega), if_pos hbk]
        exact sub_lt_sub_left (flatLevel_lt k (by omega)) 1
      · unfold IsMiddleType at hlm
        linarith [hv2 (by omega)]
    · unfold IsMiddleType at hkm
      rcases eq_or_isMiddleType_of_arcNumber hk' with hlb | hlm
      · -- the farther piece would be nearer
        exfalso
        have hbl : b.castLE (by norm_num) = l := Fin.ext hlb.symm
        simp only [pieceLayer, if_neg (show k.val ≠ b.val by omega), hbl] at hlayer
        simp only [pieceLayer, if_pos hlb] at hlayer'
        split_ifs at hlayer <;> omega
      · unfold IsMiddleType at hlm
        obtain rfl : k = l := by
          by_contra hne
          rcases hx t k l hkm hlm hne with h0 | h0 <;> omega
        have hkb : k.val ≠ b.val := by omega
        by_cases h7 : k.val < 7
        · rw [hu1 h7, hv1 h7]
          have hbP : b ∈ separatedCorners ⟨k, h7⟩ ↔ (b.val = 0 ∨ b.val = k.val - 3) :=
            (by decide : ∀ (s : Fin 7) (b : Fin 4), 4 ≤ s.val →
              (b ∈ separatedCorners s ↔ (b.val = 0 ∨ b.val = s.val - 3))) ⟨k, h7⟩ b hkm
          by_cases hb : b ∈ separatedCorners ⟨k, h7⟩
          · simp only [pieceLayer, if_neg hkb, hbP.1 hb, not_true, and_false, if_false]
              at hlayer hlayer'
            rw [if_pos hb, if_pos hb]
            exact sub_lt_sub_left (flatLevel_lt k (by omega)) 1
          · simp only [pieceLayer, if_neg hkb, h7, mt hbP.2 hb, not_false_iff, and_true, if_true]
              at hlayer hlayer'
            rw [if_neg hb, if_neg hb]
            exact flatLevel_lt k (by omega)
        · rw [hone k j m h7] at hlayer
          omega
  · rw [hAU p]
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨b, hy⟩
      have hb : arcNumber p.1 a b = 1 := by
        by_contra hb
        rw [hA0 p b hb] at hy
        exact hy
      have hp : IsPieceArc x (t, p.1, (p.2 : ℕ)) a b (pieceLayer x t p.1 p.2 b) :=
        ⟨p.2.2, hb, rfl⟩
      exact ⟨b, _, hp, (hL hp).symm ▸ hy⟩
    · rintro ⟨b, i, hp, hy⟩
      exact ⟨b, hL hp ▸ hy⟩

end NormalSurface
