/-
The class of a framed bundle of strands that carries one mark: the block of curls of the mark.
-/
import Canon.Lemmas.Tangle.FramedBundle
import Canon.Lemmas.Tangle.MorseOneStd
import Canon.Lemmas.Tangle.MorseOneIsotopy
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Tangle.Ribbon.TwistClass

/-!
# The class of a marked bundle of strands

A framed tangle whose diagram has no node is a bundle of strands. If its framing numbers are
`n` on one arc and `0` on the others, its class is the class of the word of `|n|` curls on the
strand of that arc: `TangleB.FramedHom.Stacking.isClassOf_wordClass_twistSlabs_of_isMorseWord_nil`.
The position of the arc among the strands is read on the level of any of its points, as for a
mark (`TangleB.IsMarkAt`). The case of a tangle that consists of vertical strands in the plane
`y = 0` is `TangleB.FramedHom.Stacking.isClassOf_wordClass_twistSlabs_of_vertical`.

* `TangleB.IsMorseWord.endsMatch_strands_apply`: a matching of the end points of a bundle with
  those of the vertical strands sends an arc to the strand whose number is the number of strands
  on the left of the arc.
* `TangleB.IsMorseWord.botWord_eq_of_isStrandWord`: the word on the bottom line of a bundle, read
  on the level of a point.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- **The number of a marked strand.** Let the diagram of `T` read as the empty word, and let a
bijection `σ` between its arcs and the vertical strands with the sign word `w` match the end
points. If the level of a point of the arc `i₀` reads as the word `L` on the left of this point,
then `σ` sends `i₀` to the strand number `L.length`. -/
theorem IsMorseWord.endsMatch_strands_apply {w : List Bool} {T : TangleB w.length 0}
    (h : T.IsMorseWord []) {σ : Equiv.Perm (Fin w.length)} (hσ : T.EndsMatch (strands w) σ)
    (i₀ : Fin w.length) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {L : List Bool}
    (hL : T.IsStrandWord 0 (T.arc i₀ t₀).1 (T.arc i₀ t₀).2.2 L) : (σ i₀ : ℕ) = L.length := by
  have hB := h.isBundle
  choose d hd using fun i => T.exists_isStrandArc i (hB.2.1 i)
  choose u hu using fun i => (hd i).exists_isLevelParam (T.arc_snd_snd_mem_Icc i₀ ht₀)
  have hu₀ : u i₀ = t₀ := ((hu i₀).2.2.1 t₀ ht₀ rfl).symm
  obtain ⟨A, hA, hpw, hf2⟩ := hL.exists_arcs hu fun i _ _ => ⟨d i, hd i⟩
  -- the end points on the bottom face
  have hbot : ∀ i, (T.endPoint (i, d i)).2.2 = 0 := by
    intro i
    have h01 := (hd i).height_zero_one
    show (T.arc i (if d i then 1 else 0)).2.2 = 0
    cases hdi : d i <;> simp [hdi] at h01 ⊢
    · exact h01.1
    · exact h01.2
  have hface : ∀ i j, T.IsTopEnd (i, d i) ↔ T.IsTopEnd (j, d j) := by
    intro i j
    have hi : ¬ T.IsTopEnd (i, d i) := fun e => T.height_pos.ne ((hbot i).symm.trans e)
    have hj : ¬ T.IsTopEnd (j, d j) := fun e => T.height_pos.ne ((hbot j).symm.trans e)
    exact ⟨fun e => absurd e hi, fun e => absurd e hj⟩
  have hend : ∀ i j, (T.endPoint (i, d i)).1 < (T.endPoint (j, d j)).1 ↔ σ i < σ j := by
    intro i j
    rw [← hσ.lt_iff (hface i j)]
    show (1 / 2 + ((σ i : ℕ) : ℝ)) < 1 / 2 + ((σ j : ℕ) : ℝ) ↔ _
    rw [add_lt_add_iff_left, Nat.cast_lt, Fin.lt_def]
  have hne : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (T.arc i t) ≠ proj (T.arc j t') := fun i j hij t ht t' ht' e =>
    hij (hB.2.2 i j t ht t' ht' (congrArg Prod.snd e : (proj (T.arc i t)).2 = _)
      (congrArg Prod.fst e : (proj (T.arc i t)).1 = _))
  have harc : ∀ i j, T.ArcLT i j → (T.endPoint (i, d i)).1 < (T.endPoint (j, d j)).1 := by
    intro i j hij
    refine hij _ ?_ _ ?_ ((hbot i).trans (hbot j).symm)
    · cases d i <;> simp
    · cases d j <;> simp
  -- the order on the level of the point is the order of the end points
  have hlt : ∀ i, i ≠ i₀ → ((T.arc i (u i)).1 < (T.arc i₀ (u i₀)).1 ↔ σ i < σ i₀) := by
    intro i hi
    constructor
    · intro hx
      exact (hend i i₀).1 (harc i i₀ ((hd i).arcLT_of_lt (hu i) (hu i₀) (hne i i₀ hi) hx))
    · intro hs
      by_contra hx
      have hx' : (T.arc i₀ (u i₀)).1 < (T.arc i (u i)).1 := by
        refine lt_of_le_of_ne (not_lt.1 hx) fun e => hi ?_
        exact (hB.2.2 i₀ i _ (hu i₀).1 _ (hu i).1 ((hu i₀).2.1.trans (hu i).2.1.symm) e).symm
      exact lt_asymm hs ((hend i₀ i).1
        (harc i₀ i ((hd i₀).arcLT_of_lt (hu i₀) (hu i) (hne i₀ i (Ne.symm hi)) hx')))
  have hmem : ∀ i, i ∈ A ↔ σ i < σ i₀ := by
    intro i
    rw [hA, ← hu₀]
    constructor
    · rintro ⟨-, hx⟩
      have hi : i ≠ i₀ := by
        rintro rfl
        exact lt_irrefl _ hx
      exact (hlt i hi).1 hx
    · intro hs
      have hi : i ≠ i₀ := by
        rintro rfl
        exact lt_irrefl _ hs
      exact ⟨(T.fst_mem_Ioo_of_mem_jets (Or.inl ⟨i, u i, (hu i).1, rfl⟩)).1, (hlt i hi).2 hs⟩
  -- counting the arcs on the left
  have hnd : A.Nodup := hpw.imp fun {i j} hij e => by
    subst e
    exact lt_irrefl _ hij
  have hfin : A.toFinset = (Finset.Iio (σ i₀)).map σ.symm.toEmbedding := by
    ext i
    rw [List.mem_toFinset, hmem, Finset.mem_map_equiv, Finset.mem_Iio]
    simp
  calc (σ i₀ : ℕ) = (Finset.Iio (σ i₀)).card := (Fin.card_Iio _).symm
    _ = A.toFinset.card := by rw [hfin, Finset.card_map]
    _ = A.length := List.toFinset_card_of_nodup hnd
    _ = L.length := hf2.length_eq

/-- **The bottom word of a bundle, read on a level.** If the diagram of `T` reads as the empty
word, the word of signs on its bottom line is the word of the level of any point of an arc: the
strands on the left of the point, the direction of the arc at the point, and the strands on its
right. -/
theorem IsMorseWord.botWord_eq_of_isStrandWord {T : TangleB a c} (h : T.IsMorseWord [])
    (i₀ : Fin a) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {L R : List Bool}
    (hL : T.IsStrandWord 0 (T.arc i₀ t₀).1 (T.arc i₀ t₀).2.2 L)
    (hR : T.IsStrandWord (T.arc i₀ t₀).1 T.width (T.arc i₀ t₀).2.2 R) :
    T.botWord = L ++ decide ((deriv (T.arc i₀) t₀).2.2 < 0) :: R := by
  have hz := T.arc_snd_snd_mem_Icc i₀ ht₀
  obtain ⟨l, hl⟩ := h.exists_isLevelWord hz
  obtain ⟨l₀, hl₀⟩ := h.exists_isLevelWord_zero
  have hjet : (T.arc i₀ t₀, deriv (T.arc i₀) t₀) ∈ T.jets := Or.inl ⟨i₀, t₀, ht₀, rfl⟩
  obtain ⟨L', R', hlLR, hL', hR'⟩ := hl.2.split_of_mem
    (j := (T.arc i₀ t₀, deriv (T.arc i₀) t₀)) ⟨hjet, rfl, T.fst_mem_Ioo_of_mem_jets hjet⟩
  have hw : T.IsWordIn 0 T.width 0 (T.arc i₀ t₀).2.2 [] [] :=
    ⟨[], [], List.Pairwise.nil, fun z hz' => absurd hz' List.not_mem_nil, List.Forall₂.nil, rfl,
      fun z hz' _ => ⟨h.exists_isLevelWord ⟨hz'.1, hz'.2.trans hz.2⟩,
        fun m hm => absurd hm List.not_mem_nil⟩⟩
  have hp : l₀ = l := hw.isPath hz.1 le_rfl hz.2 hl₀ hl
  rw [← hl₀.eq_botWord, hp, hlLR, hL.unique hL', hR.unique hR']

namespace FramedHom.Stacking

variable (G : Stacking)

/-- The class of a marked bundle of strands, for a tangle whose number of arcs is the length of
the word on its bottom line. -/
private theorem isClassOf_wordClass_twistSlabs_of_endsMatch (n : ℤ) (s : Bool) (L R : List Bool)
    {X : FramedTangleB (L ++ s :: R).length 0} (hX : X.toTangleB.IsMorseWord [])
    (hb : X.botWord = L ++ s :: R)
    (hfn : ∀ σ : Equiv.Perm (Fin (L ++ s :: R).length),
      X.toTangleB.EndsMatch (TangleB.strands (L ++ s :: R)) σ →
      ∀ i, X.framingNumber i = if (σ i : ℕ) = L.length then (n : ℝ) else 0) :
    (G.wordClass (twistSlabs n s L R) (TangleB.isPath_twistSlabs n s L R)).IsClassOf X := by
  obtain ⟨Y, hY⟩ : ∃ Y : FramedTangleB (L ++ s :: R).length 0,
      Y = (FramedTangleB.strands (L ++ s :: R)).twistArcs
        fun i => if (i : ℕ) = L.length then n else 0 := ⟨_, rfl⟩
  have hYt : Y.toTangleB = TangleB.strands (L ++ s :: R) := by
    rw [hY]
    rfl
  have hYn : ∀ i, Y.framingNumber i = ((if (i : ℕ) = L.length then n else 0 : ℤ) : ℝ) := by
    rw [hY]
    exact fun i => FramedTangleB.framingNumber_twistArcs_strands _ _ i
  have hcl := G.isClassOf_tensor_twistArcs n s L R
  rw [← hY, ← G.wordClass_twistSlabs n s L R (TangleB.isPath_twistSlabs n s L R)] at hcl
  refine hcl.of_freeEndIsotopic
    (FramedTangleB.freeEndIsotopic_of_isMorseWord_nil_of_framingNumber_eq hX ?_ ?_
      fun σ hσ i => ?_).symm
  · rw [hYt]
    exact isMorseWord_strands _
  · rw [hYt]
    exact hb.trans (strands_botWord _).symm
  · rw [hYt] at hσ
    rw [hYn, hfn σ hσ i]
    split_ifs <;> simp

/-- **The class of a marked bundle of strands.** Let `X` be a framed tangle whose diagram reads
as the empty word, so that `X` is a bundle of strands, and let its framing numbers be `n` on the
arc `i₀` and `0` on the other arcs. Then the class of `X` is the class of the word of `|n|`
curls on a strand between passive strands: the direction of the strand is that of the arc `i₀`
at any of its points, and the passive strands are those on the left and on the right of this
point on its level. -/
theorem isClassOf_wordClass_twistSlabs_of_isMorseWord_nil {X : FramedTangleB a c}
    (hX : X.toTangleB.IsMorseWord []) (i₀ : Fin a) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    {L R : List Bool} (n : ℤ)
    (hL : X.toTangleB.IsStrandWord 0 (X.arc i₀ t₀).1 (X.arc i₀ t₀).2.2 L)
    (hR : X.toTangleB.IsStrandWord (X.arc i₀ t₀).1 X.width (X.arc i₀ t₀).2.2 R)
    (hn : ∀ i, X.framingNumber i = if i = i₀ then (n : ℝ) else 0) :
    (G.wordClass (twistSlabs n (decide ((deriv (X.arc i₀) t₀).2.2 < 0)) L R)
      (TangleB.isPath_twistSlabs n _ L R)).IsClassOf X := by
  have hb := hX.botWord_eq_of_isStrandWord i₀ ht₀ hL hR
  obtain ⟨ha, hc⟩ := hX.arcs_eq_of_nil
  subst hc
  obtain ⟨s, hs⟩ : ∃ s : Bool, s = decide ((deriv (X.arc i₀) t₀).2.2 < 0) := ⟨_, rfl⟩
  rw [← hs] at hb ⊢
  rw [hb] at ha
  clear hs
  subst ha
  refine G.isClassOf_wordClass_twistSlabs_of_endsMatch n s L R hX hb fun σ hσ i => ?_
  have h0 := hX.endsMatch_strands_apply hσ i₀ ht₀ hL
  rw [hn i]
  by_cases hi : i = i₀
  · rw [if_pos hi, if_pos (hi ▸ h0)]
  · rw [if_neg hi, if_neg fun e => hi (σ.injective (Fin.ext (e.trans h0.symm)))]

/-- **The class of vertical strands one of which is framed with turns.** A framed tangle all of
whose points lie in the plane `y = 0` with vertical directions, in which one arc has the framing
number `k` and passes through the point `(x₀, 0, z)` and the other arcs have the framing number
`0`, has the class of `|k|` curls on this strand between the strands on its left and on its
right. -/
theorem isClassOf_wordClass_twistSlabs_of_vertical {T : FramedTangleB a c}
    (hvert : ∀ q ∈ T.toTangleB.orientedCarrier, q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)
    (n₀ : Fin a) (k : ℤ) (hk : T.framingNumber n₀ = k)
    (h0 : ∀ n, n ≠ n₀ → T.framingNumber n = 0) {z x₀ t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hpt : T.arc n₀ t₀ = (x₀, 0, z)) {L R : List Bool}
    (hL : T.toTangleB.IsStrandWord 0 x₀ z L) (hR : T.toTangleB.IsStrandWord x₀ T.width z R) :
    (G.wordClass (twistSlabs k (decide ((deriv (T.arc n₀) t₀).2.2 < 0)) L R)
      (TangleB.isPath_twistSlabs k _ L R)).IsClassOf T := by
  have hjet : ∀ j ∈ T.toTangleB.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 ∧ j.2 ≠ 0 := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨m, t, rfl⟩)
    · have h1 := hvert (T.arc i t, (1 : ℝ) • deriv (T.arc i) t)
        (Or.inl ⟨i, t, ht, 1, one_pos, rfl⟩)
      rw [one_smul] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2, T.arc_deriv_ne_zero i t ht⟩
    · have h1 := hvert (T.circle m t, (1 : ℝ) • deriv (T.circle m) t)
        (Or.inr ⟨m, t, 1, one_pos, rfl⟩)
      rw [one_smul] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2, T.circle_deriv_ne_zero m t⟩
  have hX : T.toTangleB.IsMorseWord [] := by
    refine isMorseWord_nil_of_alone _ fun j hj => ⟨fun e => ?_, fun j' hj' e => ?_⟩
    · obtain ⟨-, h1, h2, h3⟩ := hjet j hj
      exact h3 (Prod.ext h1 (Prod.ext h2 e))
    · exact Prod.ext (congrArg Prod.fst e : (proj j'.1).1 = _)
        (Prod.ext ((hjet j' hj').1.trans (hjet j hj).1.symm)
          (congrArg Prod.snd e : (proj j'.1).2 = _))
  refine G.isClassOf_wordClass_twistSlabs_of_isMorseWord_nil hX n₀ ht₀ k ?_ ?_ fun i => ?_
  · rw [hpt]
    exact hL
  · rw [hpt]
    exact hR
  · by_cases hi : i = n₀
    · rw [if_pos hi, hi, hk]
    · rw [if_neg hi, h0 i hi]

end FramedHom.Stacking

end TangleB
