/-
The parallel cut: framed tangles with clean slabs between the same levels, which are the same
framed set outside a smaller slab, are middle insertions over one pair of outer tangles.
-/
import Canon.Lemmas.Skein.BigonInsertion
import Canon.Lemmas.Skein.BigonPicture
import Canon.Lemmas.Skein.BigonPictureStraight
import Canon.Lemmas.Tangle.LevelStraightenMarks
import Canon.Lemmas.Tangle.LevelStraightenWords
import Canon.Lemmas.Tangle.SlabOfFace

/-!
# The parallel cut

Let three framed tangles in boxes of one size have clean slabs between the same levels `p < q`
(`Skein.Bigon.IsCleanSlab`) and be the same framed set outside a smaller closed slab
(`Skein.Bigon.EqOff`).  Then they are fixed-end isotopic to framed tangles which are the
pictures of their words, inserted between ONE lower tangle and ONE upper tangle
(`Skein.Bigon.exists_isMidInsertion_of_isCleanSlab`).

The tangles are cut at two levels `p₀` and `q₀` strictly inside the clean slab, below and above
the smaller slab and all the nodes of the three words.  Near these levels the three tangles are
one framed set with horizontal framing vectors, so that the straightening of a band of regular
levels (`FramedTangleB.levelStraighten`), done with one band and one function of abscissas for
the three, makes them vertical there, keeps their framing vectors and the words of their
windows, and keeps them the same framed set outside the smaller slab
(`Skein.Bigon.exists_straighten_two`).  The straightened tangles are cut into their parts below
`p₀`, between `p₀` and `q₀`, and above `q₀` (`Skein.Bigon.exists_cut_of_isVerticalAt`).
-/

open Set Autonomous.WordCat

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-! ### Tangles which are the same framed set off a slab -/

/-- A framed tangle is the same framed set as itself off every set. -/
theorem EqOff.refl (T : FramedTangleB a c) (K : Set (ℝ × ℝ × ℝ)) : EqOff T T K :=
  ⟨rfl, rfl, fun _ _ => Iff.rfl⟩

/-- Two framed tangles which are the same framed set off a set of heights have the same points
at the heights of a band off this set. -/
theorem EqOff.mem_carrier_iff_of_abs_lt {T₀ : FramedTangleB a c} {T : FramedTangleB a' c'}
    {C : Set ℝ} (e : EqOff T₀ T {x | x.2.2 ∈ C}) {ζ δ : ℝ} (hC : ∀ z, |z - ζ| < δ → z ∉ C)
    {p : ℝ × ℝ × ℝ} (hp : |p.2.2 - ζ| < δ) : p ∈ T.carrier ↔ p ∈ T₀.carrier :=
  FramedTangleB.mem_carrier_iff_of_framing (s := {z | |z - ζ| < δ})
    (fun x hx => (e.2.2 x (hC _ hx)).symm) hp

/-- A band of regular levels of a framed tangle, at heights off a set, is a band of regular
levels of every framed tangle which is the same framed set off these heights. -/
theorem EqOff.isLevelBand {T₀ : FramedTangleB a c} {T : FramedTangleB a' c'} {C : Set ℝ}
    (e : EqOff T₀ T {x | x.2.2 ∈ C}) {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB₀ : T₀.toTangleB.IsLevelBand ζ δ ξ) (hC : ∀ z, |z - ζ| < δ → z ∉ C) :
    T.toTangleB.IsLevelBand ζ δ ξ :=
  hB₀.of_carrier e.1.symm e.2.1.symm fun _ hp => e.mem_carrier_iff_of_abs_lt hC hp

/-- The straightenings, over one band off a set of heights and with one function of abscissas,
of two framed tangles which are the same framed set off these heights are the same framed set
off these heights: both are the images under the straightening rule of the first. -/
theorem EqOff.levelStraighten {T₀ : FramedTangleB a c} {T : FramedTangleB a' c'} {C : Set ℝ}
    (e : EqOff T₀ T {x | x.2.2 ∈ C}) {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB₀ : T₀.toTangleB.IsLevelBand ζ δ ξ) (hB : T.toTangleB.IsLevelBand ζ δ ξ)
    (hC : ∀ z, |z - ζ| < δ → z ∉ C) :
    EqOff (T₀.levelStraighten hB₀ 1 ⟨zero_le_one, le_refl 1⟩)
      (T.levelStraighten hB 1 ⟨zero_le_one, le_refl 1⟩) {x | x.2.2 ∈ C} := by
  refine ⟨e.1, e.2.1, fun y hy => ?_⟩
  rw [FramedTangleB.framing_levelStraighten hB₀ hB₀ fun _ _ => Iff.rfl,
    FramedTangleB.framing_levelStraighten hB₀ hB fun _ hp => e.mem_carrier_iff_of_abs_lt hC hp]
  have key : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      TangleB.straightenRule T₀.toTangleB ζ δ ξ x = y → (x ∈ T₀.framing ↔ x ∈ T.framing) :=
    fun x hx => e.2.2 x (by
      show x.1.2.2 ∉ C
      rw [← TangleB.straightenRule_fst_snd_snd T₀.toTangleB ζ δ ξ x, hx]
      exact hy)
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, (key x hxy).1 hx, hxy⟩,
    fun ⟨x, hx, hxy⟩ => ⟨x, (key x hxy).2 hx, hxy⟩⟩

/-! ### Straightening at two levels -/

/-- **Straightening at two levels, by one rule.**  Let `T₀` have a band of regular levels round
`ζa`, and its straightening there a band round `ζb`, both at heights off the set `C`.
Every framed tangle `T` which is the same framed set as `T₀` off the heights of `C`, and whose
levels in the two bands are regular, is fixed-end isotopic to a framed tangle `T'` which is
vertical near `ζa` and near `ζb`, is the same framed set as the twice straightened `T₀` off the
heights of `C`, and has the horizontal framing vectors, the sign words of the levels and the
words of the windows of `T`. -/
theorem exists_straighten_two {T₀ : FramedTangleB a c} {T : FramedTangleB a' c'} {C : Set ℝ}
    (e : EqOff T₀ T {x | x.2.2 ∈ C}) {ζa δa ζb δb : ℝ} {ξa ξb : ℝ → ℝ}
    (hBa : T₀.toTangleB.IsLevelBand ζa δa ξa)
    (hBb : (T₀.levelStraighten hBa 1 ⟨zero_le_one, le_refl 1⟩).toTangleB.IsLevelBand ζb δb ξb)
    (hCa : ∀ z, |z - ζa| < δa → z ∉ C) (hCb : ∀ z, |z - ζb| < δb → z ∉ C)
    (hsep : δb < |ζa - ζb|)
    (hrega : ∀ z, |z - ζa| < δa → ∃ l, T.toTangleB.IsLevelWord 0 T.width z l)
    (hregb : ∀ z, |z - ζb| < δb → ∃ l, T.toTangleB.IsLevelWord 0 T.width z l) :
    ∃ T' : FramedTangleB a' c', T.FixedEndIsotopic T' ∧ T'.width = T.width ∧
      T'.height = T.height ∧
      EqOff ((T₀.levelStraighten hBa 1 ⟨zero_le_one, le_refl 1⟩).levelStraighten hBb 1
        ⟨zero_le_one, le_refl 1⟩) T' {x | x.2.2 ∈ C} ∧
      T'.toTangleB.IsVerticalAt ζa ∧ T'.toTangleB.IsVerticalAt ζb ∧
      (∀ x ∈ T'.framing, ∃ y ∈ T.framing, x.1.2.2 = y.1.2.2 ∧ (y.2.2.2 = 0 → x.2 = y.2)) ∧
      (∀ z l, T.toTangleB.IsLevelWord 0 T.width z l → T'.toTangleB.IsLevelWord 0 T.width z l) ∧
      ∀ (a₀ b₀ : ℝ) (W : List (Slab TangleB.RibbonCat.sig)),
        T.toTangleB.IsWordIn 0 T.width a₀ b₀ [] W → T'.toTangleB.IsWordIn 0 T.width a₀ b₀ [] W := by
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hBaT : T.toTangleB.IsLevelBand ζa δa ξa := e.isLevelBand hBa hCa
  have ea : EqOff (T₀.levelStraighten hBa 1 hI) (T.levelStraighten hBaT 1 hI) {x | x.2.2 ∈ C} :=
    e.levelStraighten hBa hBaT hCa
  have hBbT : (T.levelStraighten hBaT 1 hI).toTangleB.IsLevelBand ζb δb ξb :=
    ea.isLevelBand hBb hCb
  have hwa : ∀ z l, T.toTangleB.IsLevelWord 0 T.width z l →
      (T.levelStraighten hBaT 1 hI).toTangleB.IsLevelWord 0 T.width z l :=
    fun z l h => hBaT.isLevelWord_levelStraighten hI h
  have hregb' : ∀ z, |z - ζb| < δb →
      ∃ l, (T.levelStraighten hBaT 1 hI).toTangleB.IsLevelWord 0 T.width z l := fun z hz => by
    obtain ⟨l, hl⟩ := hregb z hz
    exact ⟨l, hwa z l hl⟩
  refine ⟨(T.levelStraighten hBaT 1 hI).levelStraighten hBbT 1 hI,
    (T.fixedEndIsotopic_levelStraighten hBaT).trans
      ((T.levelStraighten hBaT 1 hI).fixedEndIsotopic_levelStraighten hBbT), rfl, rfl,
    ea.levelStraighten hBb hBbT hCb, ?_, TangleB.isVerticalAt_levelStraighten hBbT, ?_, ?_, ?_⟩
  · exact (TangleB.isVerticalAt_levelStraighten hBaT).levelStraighten hBbT hI hsep
  · intro x hx
    obtain ⟨y, hy, e1, e2⟩ :=
      (T.levelStraighten hBaT 1 hI).exists_mem_framing_of_mem_framing_levelStraighten hBbT hI hx
    obtain ⟨y', hy', e1', e2'⟩ := T.exists_mem_framing_of_mem_framing_levelStraighten hBaT hI hy
    refine ⟨y', hy', e1.trans e1', fun h0 => ?_⟩
    have e3 := e2' h0
    rw [e2 (by rw [e3]; exact h0), e3]
  · exact fun z l h => hBbT.isLevelWord_levelStraighten hI (hwa z l h)
  · exact fun a₀ b₀ W h => hBbT.isWordIn_levelStraighten hI hregb'
      (hBaT.isWordIn_levelStraighten hI hrega h)

/-! ### Cutting at two levels -/

/-- The parts between the same two heights of two framed tangles which are the same framed set
at the heights from the one to the other are the same framed set. -/
theorem sameFraming_of_isSlabOf {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    {n m n' m' : ℕ} {X : FramedTangleB n m} {X' : FramedTangleB n' m'} {z₀ z₁ : ℝ}
    (hX : X.IsSlabOf T z₀ z₁) (hX' : X'.IsSlabOf T' z₀ z₁) (hw : T.width = T'.width)
    (h : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1.2.2 ∈ Icc z₀ z₁ →
      (x ∈ T.framing ↔ x ∈ T'.framing)) : SameFraming X X' := by
  refine ⟨hX.1.trans (hw.trans hX'.1.symm), hX.2.1.trans hX'.2.1.symm, Set.ext ?_⟩
  rintro ⟨p, ν⟩
  rw [hX.2.2.2, hX'.2.2.2]
  refine and_congr_left fun hz => h (p + (0, 0, z₀), ν) ?_
  show z₀ ≤ p.2.2 + z₀ ∧ p.2.2 + z₀ ≤ z₁
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- **Cutting at two levels.**  A framed tangle which is vertical near two heights `p₀ < q₀`
inside its box and has the framing `(0, -1, 0)` near them and between them is the product of its
part above `q₀` and of the product of its part between the two heights and its part below `p₀`;
the middle part is a picture of the word of the window between the heights. -/
theorem exists_cut_of_isVerticalAt (b : Bool) {T : FramedTangleB a c} {p₀ q₀ : ℝ}
    (hp₀ : 0 < p₀) (hpq : p₀ < q₀) (hq₀ : q₀ < T.height)
    (hvp : T.toTangleB.IsVerticalAt p₀) (hvq : T.toTangleB.IsVerticalAt q₀)
    (hfp : T.IsFlatAt p₀) (hfq : T.IsFlatAt q₀)
    (hflat : ∀ x ∈ T.framing, x.1.2.2 ∈ Icc p₀ q₀ → x.2 = (0, -1, 0))
    {W : List (Slab TangleB.RibbonCat.sig)} (hW : T.toTangleB.IsWordIn 0 T.width p₀ q₀ [] W) :
    ∃ (n₁ m₁ n₂ m₂ n₃ m₃ n₄ m₄ : ℕ) (U' : FramedTangleB n₁ m₁) (M : FramedTangleB n₂ m₂)
      (L' : FramedTangleB n₃ m₃) (Y : FramedTangleB n₄ m₄),
      U'.IsSlabOf T q₀ T.height ∧ L'.IsSlabOf T 0 p₀ ∧ M.IsProduct L' Y ∧ U'.IsProduct Y T ∧
        IsPictureOf b M (Biangle.ofSlabs b W) := by
  obtain ⟨n₃, m₃, L', hL⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T) le_rfl hp₀
    (hpq.trans hq₀).le (Or.inl rfl) (Or.inr ⟨hvp, hfp⟩)
  obtain ⟨n₄, m₄, Y, hY⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T) le_rfl
    (hp₀.trans hpq) hq₀.le (Or.inl rfl) (Or.inr ⟨hvq, hfq⟩)
  obtain ⟨n₁, m₁, U', hU⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T) (hp₀.trans hpq).le
    hq₀ le_rfl (Or.inr ⟨hvq, hfq⟩) (Or.inl rfl)
  obtain ⟨n₂, m₂, M, hM⟩ := FramedTangleB.exists_isSlabOf hp₀.le hpq hq₀.le hvp hvq hfp hfq
  have hsub : ∀ p v, (p, v) ∈ M.toTangleB.orientedCarrier →
      (p + (0, 0, p₀), v) ∈ T.toTangleB.orientedCarrier := fun p v hq => ((hM.2.2.1 p v).1 hq).1
  have hvert : M.toTangleB.HasVerticalEnds := by
    refine TangleB.hasVerticalEnds_of_isVerticalAt
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hsub ?_)
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hsub ?_)
    · rw [zero_add]
      exact hvp
    · rw [show M.toTangleB.height = q₀ - p₀ from hM.2.1, sub_add_cancel]
      exact hvq
  exact ⟨n₁, m₁, n₂, m₂, n₃, m₃, n₄, m₄, U', M, L', Y, hU, hL,
    hL.isProduct hM hY hp₀.le hpq.le, hY.isProduct hU T.isSlabOf_self (hp₀.trans hpq).le hq₀.le,
    hM.isBlackboard hflat, hvert, W, hM.isMorseWord hp₀.le hq₀.le hW, rfl⟩

/-! ### The levels of a clean slab -/

/-- A bound strictly above `p` and at most `q` below finitely many numbers above `p`. -/
theorem exists_lt_forall_le_of_forall_lt {p q : ℝ} (hpq : p < q) (zs : List ℝ)
    (h : ∀ z ∈ zs, p < z) : ∃ m, p < m ∧ m ≤ q ∧ ∀ z ∈ zs, m ≤ z := by
  induction zs with
  | nil => exact ⟨q, hpq, le_rfl, fun z hz => absurd hz List.not_mem_nil⟩
  | cons z zs ih =>
    obtain ⟨m, hm, hmq, hle⟩ := ih fun z' hz' => h z' (List.mem_cons_of_mem _ hz')
    refine ⟨min z m, lt_min (h z List.mem_cons_self) hm, (min_le_right _ _).trans hmq,
      fun z' hz' => ?_⟩
    rcases List.mem_cons.1 hz' with rfl | hz'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle z' hz')

/-- A bound strictly below `q` and at least `p` above finitely many numbers below `q`. -/
theorem exists_lt_forall_ge_of_forall_lt {p q : ℝ} (hpq : p < q) (zs : List ℝ)
    (h : ∀ z ∈ zs, z < q) : ∃ m, m < q ∧ p ≤ m ∧ ∀ z ∈ zs, z ≤ m := by
  induction zs with
  | nil => exact ⟨p, hpq, le_rfl, fun z hz => absurd hz List.not_mem_nil⟩
  | cons z zs ih =>
    obtain ⟨m, hm, hmp, hle⟩ := ih fun z' hz' => h z' (List.mem_cons_of_mem _ hz')
    refine ⟨max z m, max_lt (h z List.mem_cons_self) hm, hmp.trans (le_max_right _ _),
      fun z' hz' => ?_⟩
    rcases List.mem_cons.1 hz' with rfl | hz'
    · exact le_max_left _ _
    · exact (hle z' hz').trans (le_max_right _ _)

/-- The nodes of a clean slab lie between two heights strictly inside it: the levels of the slab
below the first and above the second are regular, the window below the first reads nothing, and
every window of the slab which contains the heights from the first to the second in its interior
reads the word of the slab. -/
theorem IsCleanSlab.exists_bounds {T : FramedTangleB a c} {p q : ℝ}
    {W : List (Slab TangleB.RibbonCat.sig)} (h : IsCleanSlab T p q W) :
    ∃ m₀ m₁ : ℝ, p < m₀ ∧ m₀ ≤ q ∧ p ≤ m₁ ∧ m₁ < q ∧
      (∀ z ∈ Icc p q, z < m₀ ∨ m₁ < z → ∃ l, T.toTangleB.IsLevelWord 0 T.width z l) ∧
      ∀ p₀ q₀ : ℝ, p ≤ p₀ → p₀ < m₀ → m₁ < q₀ → q₀ ≤ q →
        T.toTangleB.IsWordIn 0 T.width p₀ q₀ [] W ∧ T.toTangleB.IsWordIn 0 T.width p p₀ [] [] := by
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h.2.2.2.2.2.2
  have hpq : p < q := h.2.1
  obtain ⟨m₀, hm₀, hm₀q, hle₀⟩ := exists_lt_forall_le_of_forall_lt hpq zs fun z hz => (hr z hz).1
  obtain ⟨m₁, hm₁, hm₁p, hle₁⟩ := exists_lt_forall_ge_of_forall_lt hpq zs fun z hz => (hr z hz).2
  refine ⟨m₀, m₁, hm₀, hm₀q, hm₁p, hm₁, fun z hz hz' => ?_, fun p₀ q₀ hp₀ hp₀m hq₀m hq₀ => ⟨?_, ?_⟩⟩
  · refine (ho z hz fun hmem => ?_).1
    rcases hz' with hz' | hz'
    · exact absurd (hle₀ z hmem) (not_le.2 hz')
    · exact absurd (hle₁ z hmem) (not_le.2 hz')
  · exact ⟨zs, ws, hs, fun z hz => ⟨hp₀m.trans_le (hle₀ z hz), (hle₁ z hz).trans_lt hq₀m⟩, hf,
      rfl, fun z hz hn => ho z ⟨hp₀.trans hz.1, hz.2.trans hq₀⟩ hn⟩
  · refine ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil, List.Forall₂.nil,
      rfl, fun z hz _ => ho z ⟨hz.1, hz.2.trans (hp₀m.le.trans hm₀q)⟩ fun hmem => ?_⟩
    exact absurd (hle₀ z hmem) (not_le.2 (hz.2.trans_lt hp₀m))

/-! ### The parallel cut -/

/-- **The cut of one tangle of the family.**  Let `T₀` have a band of regular levels round
`p₀`, and its straightening there a band round `q₀`, both off the heights from `p'` to `q'`.  A
framed tangle `T` with a clean slab between `p < p₀` and `q > q₀`, which is the same framed set
as `T₀` off the heights from `p'` to `q'`, whose levels in the two bands are regular and whose
window between `p₀` and `q₀` reads the word of the slab, is fixed-end isotopic to a framed tangle
`T'` which is the same framed set as the twice straightened `T₀` off these heights and is cut at
`p₀` and `q₀`: the middle part is a picture of the word. -/
theorem exists_cut_of_isCleanSlab (b : Bool) {T₀ : FramedTangleB a c}
    {T : FramedTangleB a' c'} {p q p' q' p₀ q₀ : ℝ} {W : List (Slab TangleB.RibbonCat.sig)}
    (h : IsCleanSlab T p q W) (e : EqOff T₀ T {x | x.2.2 ∈ Icc p' q'}) {δa δb : ℝ}
    {ξa ξb : ℝ → ℝ} (hBa : T₀.toTangleB.IsLevelBand p₀ δa ξa)
    (hBb : (T₀.levelStraighten hBa 1 ⟨zero_le_one, le_refl 1⟩).toTangleB.IsLevelBand q₀ δb ξb)
    (hCa : ∀ z, |z - p₀| < δa → z ∉ Icc p' q') (hCb : ∀ z, |z - q₀| < δb → z ∉ Icc p' q')
    (hsep : δb < |p₀ - q₀|) (hpp₀ : p < p₀) (hpq₀ : p₀ < q₀) (hq₀q : q₀ < q)
    (hrega : ∀ z, |z - p₀| < δa → ∃ l, T.toTangleB.IsLevelWord 0 T.width z l)
    (hregb : ∀ z, |z - q₀| < δb → ∃ l, T.toTangleB.IsLevelWord 0 T.width z l)
    (hW : T.toTangleB.IsWordIn 0 T.width p₀ q₀ [] W) :
    ∃ (T' : FramedTangleB a' c') (n₁ m₁ n₂ m₂ n₃ m₃ n₄ m₄ : ℕ) (U' : FramedTangleB n₁ m₁)
      (M : FramedTangleB n₂ m₂) (L' : FramedTangleB n₃ m₃) (Y : FramedTangleB n₄ m₄),
      T.FixedEndIsotopic T' ∧ T'.width = T.width ∧ T'.height = T.height ∧
      EqOff ((T₀.levelStraighten hBa 1 ⟨zero_le_one, le_refl 1⟩).levelStraighten hBb 1
        ⟨zero_le_one, le_refl 1⟩) T' {x | x.2.2 ∈ Icc p' q'} ∧
      U'.IsSlabOf T' q₀ T'.height ∧ L'.IsSlabOf T' 0 p₀ ∧ M.IsProduct L' Y ∧
      U'.IsProduct Y T' ∧ IsPictureOf b M (Biangle.ofSlabs b W) ∧
      ∀ z l, T.toTangleB.IsLevelWord 0 T.width z l → T'.toTangleB.IsLevelWord 0 T.width z l := by
  obtain ⟨T', hiso, hw, hh, heq, hva, hvb, hfr, hlev, hwin⟩ :=
    exists_straighten_two e hBa hBb hCa hCb hsep hrega hregb
  have hflat : ∀ x ∈ T'.framing, x.1.2.2 ∈ Icc p q → x.2 = (0, -1, 0) := by
    intro x hx hz
    obtain ⟨y, hy, e1, e2⟩ := hfr x hx
    have ey := h.2.2.2.2.2.1 y hy (e1 ▸ hz)
    rw [e2 (by rw [ey]), ey]
  have hp0 : 0 < p := h.1
  have hqh : q < T'.height := hh ▸ h.2.2.1
  have hfp : T'.IsFlatAt p₀ := by
    refine ⟨min (p₀ - p) (q - p₀), lt_min (sub_pos.2 hpp₀) (sub_pos.2 (hpq₀.trans hq₀q)),
      fun x hx hlt => hflat x hx ?_⟩
    have h1 := abs_lt.1 (hlt.trans_le (min_le_left _ _))
    have h2 := abs_lt.1 (hlt.trans_le (min_le_right _ _))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hfq : T'.IsFlatAt q₀ := by
    refine ⟨min (q₀ - p) (q - q₀), lt_min (sub_pos.2 (hpp₀.trans hpq₀)) (sub_pos.2 hq₀q),
      fun x hx hlt => hflat x hx ?_⟩
    have h1 := abs_lt.1 (hlt.trans_le (min_le_left _ _))
    have h2 := abs_lt.1 (hlt.trans_le (min_le_right _ _))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  obtain ⟨n₁, m₁, n₂, m₂, n₃, m₃, n₄, m₄, U', M, L', Y, hU, hL, hML, hUY, hpic⟩ :=
    exists_cut_of_isVerticalAt b (T := T') (hp0.trans hpp₀) hpq₀ (hq₀q.trans hqh) hva hvb hfp
      hfq (fun x hx hz => hflat x hx ⟨hpp₀.le.trans hz.1, hz.2.trans hq₀q.le⟩)
      (hw ▸ hwin p₀ q₀ W hW)
  exact ⟨T', n₁, m₁, n₂, m₂, n₃, m₃, n₄, m₄, U', M, L', Y, hiso, hw, hh, heq, hU, hL, hML, hUY,
    hpic, hlev⟩

/-- **The parallel cut.**  Framed tangles with clean slabs between the same levels, which
are the same framed set outside a smaller closed slab, are fixed-end isotopic to middle
insertions of the pictures of their words over one pair `U`, `L`; the word on top of `L` has the
length of the level word at `p`. -/
theorem exists_isMidInsertion_of_isCleanSlab (b : Bool) {a₀ c₀ a₁ c₁ a₂ c₂ : ℕ}
    {T₀ : FramedTangleB a₀ c₀} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {p q p' q' : ℝ} {W₀ W₁ W₂ : List (Slab TangleB.RibbonCat.sig)} {l : List Bool}
    (h₀ : IsCleanSlab T₀ p q W₀) (h₁ : IsCleanSlab T₁ p q W₁) (h₂ : IsCleanSlab T₂ p q W₂)
    (hp : p < p') (hpq : p' < q') (hq : q' < q)
    (e₁ : EqOff T₀ T₁ {x | p' ≤ x.2.2 ∧ x.2.2 ≤ q'})
    (e₂ : EqOff T₀ T₂ {x | p' ≤ x.2.2 ∧ x.2.2 ≤ q'})
    (hl : T₀.toTangleB.IsLevelWord 0 T₀.width p l) :
    ∃ (aU cU aL cL : ℕ) (U : FramedTangleB aU cU) (L : FramedTangleB aL cL)
      (T₀' : FramedTangleB a₀ c₀) (T₁' : FramedTangleB a₁ c₁) (T₂' : FramedTangleB a₂ c₂),
      T₀.FixedEndIsotopic T₀' ∧ T₁.FixedEndIsotopic T₁' ∧ T₂.FixedEndIsotopic T₂' ∧
      L.topWord.length = l.length ∧
      IsMidInsertion b U L (Biangle.ofSlabs b W₀) T₀' ∧
      IsMidInsertion b U L (Biangle.ofSlabs b W₁) T₁' ∧
      IsMidInsertion b U L (Biangle.ofSlabs b W₂) T₂' := by
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hp0 : 0 < p := h₀.1
  have hqh : q < T₀.height := h₀.2.2.1
  obtain ⟨m₀, n₀, hm₀, -, -, hn₀, hreg₀, hwin₀⟩ := h₀.exists_bounds
  obtain ⟨m₁, n₁, hm₁, -, -, hn₁, hreg₁, hwin₁⟩ := h₁.exists_bounds
  obtain ⟨m₂, n₂, hm₂, -, -, hn₂, hreg₂, hwin₂⟩ := h₂.exists_bounds
  -- a level below the small slab and the nodes, a level above them
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = min (min m₀ m₁) (min m₂ p') := ⟨_, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ q₁, q₁ = max (max n₀ n₁) (max n₂ q') := ⟨_, rfl⟩
  have hpp₁ : p < p₁ := hp₁ ▸ lt_min (lt_min hm₀ hm₁) (lt_min hm₂ hp)
  have hp₁m₀ : p₁ ≤ m₀ := hp₁ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hp₁m₁ : p₁ ≤ m₁ := hp₁ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hp₁m₂ : p₁ ≤ m₂ := hp₁ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hp₁p' : p₁ ≤ p' := hp₁ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hq₁q : q₁ < q := hq₁ ▸ max_lt (max_lt hn₀ hn₁) (max_lt hn₂ hq)
  have hn₀q₁ : n₀ ≤ q₁ := hq₁ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hn₁q₁ : n₁ ≤ q₁ := hq₁ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hn₂q₁ : n₂ ≤ q₁ := hq₁ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hq'q₁ : q' ≤ q₁ := hq₁ ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = (p + p₁) / 2 := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = (q₁ + q) / 2 := ⟨_, rfl⟩
  have hpp₀ : p < p₀ := by rw [hp₀]; linarith
  have hp₀p₁ : p₀ < p₁ := by rw [hp₀]; linarith
  have hq₁q₀ : q₁ < q₀ := by rw [hq₀]; linarith
  have hq₀q : q₀ < q := by rw [hq₀]; linarith
  have hp₀q₀ : p₀ < q₀ := by linarith
  -- the band of `T₀` round the lower level
  obtain ⟨la, hla⟩ := hreg₀ p₀ ⟨hpp₀.le, by linarith⟩ (Or.inl (hp₀p₁.trans_le hp₁m₀))
  obtain ⟨δ₀, ξa, hB₀, -⟩ := hla.exists_isLevelBand ⟨hp0.trans hpp₀, by linarith⟩
  have hεa : 0 < p₁ - p₀ := sub_pos.2 hp₀p₁
  have hδa : min δ₀ (p₁ - p₀) ≤ p₁ - p₀ := min_le_right _ _
  have hBa := hB₀.mono (lt_min hB₀.pos hεa) (min_le_left _ _)
  -- the band of the straightened `T₀` round the upper level
  obtain ⟨lb, hlb⟩ := hreg₀ q₀ ⟨by linarith, hq₀q.le⟩ (Or.inr (hn₀q₁.trans_lt hq₁q₀))
  have hlb' := hBa.isLevelWord_levelStraighten hI hlb
  obtain ⟨δ₁, ξb, hB₁, -⟩ := TangleB.IsLevelWord.exists_isLevelBand
    (S := (T₀.levelStraighten hBa 1 hI).toTangleB) hlb' ⟨by linarith, hq₀q.trans hqh⟩
  have hεb : 0 < q₀ - q₁ := sub_pos.2 hq₁q₀
  have hδb : min δ₁ (q₀ - q₁) ≤ q₀ - q₁ := min_le_right _ _
  have hBb := hB₁.mono (lt_min hB₁.pos hεb) (min_le_left _ _)
  -- the two bands are off the small slab, and their levels are regular
  have hbanda : ∀ z, |z - p₀| < min δ₀ (p₁ - p₀) → p < z ∧ z < p₁ := fun z hz => by
    have h1 := abs_lt.1 (hz.trans_le hδa)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hbandb : ∀ z, |z - q₀| < min δ₁ (q₀ - q₁) → q₁ < z ∧ z < q := fun z hz => by
    have h1 := abs_lt.1 (hz.trans_le hδb)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hCa : ∀ z, |z - p₀| < min δ₀ (p₁ - p₀) → z ∉ Icc p' q' := fun z hz hmem =>
    absurd hmem.1 (not_le.2 ((hbanda z hz).2.trans_le hp₁p'))
  have hCb : ∀ z, |z - q₀| < min δ₁ (q₀ - q₁) → z ∉ Icc p' q' := fun z hz hmem =>
    absurd hmem.2 (not_le.2 (hq'q₁.trans_lt (hbandb z hz).1))
  have hsep : min δ₁ (q₀ - q₁) < |p₀ - q₀| := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hp₀q₀)]
    exact hδb.trans_lt (by linarith)
  have hina : ∀ z, |z - p₀| < min δ₀ (p₁ - p₀) → z ∈ Icc p q := fun z hz =>
    ⟨(hbanda z hz).1.le, by linarith [(hbanda z hz).2]⟩
  have hinb : ∀ z, |z - q₀| < min δ₁ (q₀ - q₁) → z ∈ Icc p q := fun z hz =>
    ⟨by linarith [(hbandb z hz).1], (hbandb z hz).2.le⟩
  -- the three tangles, straightened and cut
  obtain ⟨T₀', k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, U, M₀, L, Y₀, hiso₀, hw₀, hh₀, heq₀, hU₀, hL₀,
      hML₀, hUY₀, hpic₀, hlev₀⟩ :=
    exists_cut_of_isCleanSlab b h₀ (EqOff.refl T₀ _) hBa hBb hCa hCb hsep hpp₀ hp₀q₀ hq₀q
      (fun z hz => hreg₀ z (hina z hz) (Or.inl ((hbanda z hz).2.trans_le hp₁m₀)))
      (fun z hz => hreg₀ z (hinb z hz) (Or.inr (hn₀q₁.trans_lt (hbandb z hz).1)))
      (hwin₀ p₀ q₀ hpp₀.le (hp₀p₁.trans_le hp₁m₀) (hn₀q₁.trans_lt hq₁q₀) hq₀q.le).1
  obtain ⟨T₁', i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, U₁, M₁, L₁, Y₁, hiso₁, hw₁, hh₁, heq₁, hU₁, hL₁,
      hML₁, hUY₁, hpic₁, -⟩ :=
    exists_cut_of_isCleanSlab b h₁ e₁ hBa hBb hCa hCb hsep hpp₀ hp₀q₀ hq₀q
      (fun z hz => hreg₁ z (hina z hz) (Or.inl ((hbanda z hz).2.trans_le hp₁m₁)))
      (fun z hz => hreg₁ z (hinb z hz) (Or.inr (hn₁q₁.trans_lt (hbandb z hz).1)))
      (hwin₁ p₀ q₀ hpp₀.le (hp₀p₁.trans_le hp₁m₁) (hn₁q₁.trans_lt hq₁q₀) hq₀q.le).1
  obtain ⟨T₂', j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈, U₂, M₂, L₂, Y₂, hiso₂, hw₂, hh₂, heq₂, hU₂, hL₂,
      hML₂, hUY₂, hpic₂, -⟩ :=
    exists_cut_of_isCleanSlab b h₂ e₂ hBa hBb hCa hCb hsep hpp₀ hp₀q₀ hq₀q
      (fun z hz => hreg₂ z (hina z hz) (Or.inl ((hbanda z hz).2.trans_le hp₁m₂)))
      (fun z hz => hreg₂ z (hinb z hz) (Or.inr (hn₂q₁.trans_lt (hbandb z hz).1)))
      (hwin₂ p₀ q₀ hpp₀.le (hp₀p₁.trans_le hp₁m₂) (hn₂q₁.trans_lt hq₁q₀) hq₀q.le).1
  -- the parts below and above are the same framed sets
  have hlow : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1.2.2 ∈ Icc 0 p₀ →
      x.1 ∉ {x : ℝ × ℝ × ℝ | x.2.2 ∈ Icc p' q'} := fun x hx hmem =>
    absurd hmem.1 (not_le.2 (lt_of_le_of_lt hx.2 (hp₀p₁.trans_le hp₁p')))
  have hhigh : ∀ (z₁ : ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), x.1.2.2 ∈ Icc q₀ z₁ →
      x.1 ∉ {x : ℝ × ℝ × ℝ | x.2.2 ∈ Icc p' q'} := fun z₁ x hx hmem =>
    absurd hmem.2 (not_le.2 (lt_of_lt_of_le (hq'q₁.trans_lt hq₁q₀) hx.1))
  have hht₁ : T₁'.height = T₀'.height := by rw [hh₁, hh₀, e₁.2.1]
  have hht₂ : T₂'.height = T₀'.height := by rw [hh₂, hh₀, e₂.2.1]
  have hwt₁ : T₁'.width = T₀'.width := by rw [hw₁, hw₀, e₁.1]
  have hwt₂ : T₂'.width = T₀'.width := by rw [hw₂, hw₀, e₂.1]
  have sL₁ : SameFraming L₁ L := sameFraming_of_isSlabOf hL₁ hL₀ hwt₁ fun x hx =>
    ((heq₁.2.2 x (hlow x hx)).symm.trans (heq₀.2.2 x (hlow x hx)))
  have sL₂ : SameFraming L₂ L := sameFraming_of_isSlabOf hL₂ hL₀ hwt₂ fun x hx =>
    ((heq₂.2.2 x (hlow x hx)).symm.trans (heq₀.2.2 x (hlow x hx)))
  have sU₁ : SameFraming U₁ U := sameFraming_of_isSlabOf (hht₁ ▸ hU₁) hU₀ hwt₁ fun x hx =>
    ((heq₁.2.2 x (hhigh _ x hx)).symm.trans (heq₀.2.2 x (hhigh _ x hx)))
  have sU₂ : SameFraming U₂ U := sameFraming_of_isSlabOf (hht₂ ▸ hU₂) hU₀ hwt₂ fun x hx =>
    ((heq₂.2.2 x (hhigh _ x hx)).symm.trans (heq₀.2.2 x (hhigh _ x hx)))
  -- the word on top of the lower part
  have hlen : L.topWord.length = l.length := by
    obtain ⟨l', hl'⟩ := TangleB.IsWordIn.exists_levelWord hpp₀.le hp0.le (by linarith)
      (hwin₀ p₀ q₀ hpp₀.le (hp₀p₁.trans_le hp₁m₀) (hn₀q₁.trans_lt hq₁q₀) hq₀q.le).2
    have el : l' = l := (hl' p ⟨le_rfl, hpp₀.le⟩).unique hl
    have hlp₀ : T₀'.toTangleB.IsLevelWord 0 T₀.width p₀ l :=
      hlev₀ p₀ l (el ▸ hl' p₀ ⟨hpp₀.le, le_rfl⟩)
    have hst := hL₀.isStrandWord (z := p₀) ⟨(hp0.trans hpp₀).le, le_rfl⟩ hlp₀.2
    have hLw : L.width = T₀.width := hL₀.1.trans hw₀
    have hLh : L.height = p₀ - 0 := hL₀.2.1
    have hlev : L.toTangleB.IsLevelWord 0 L.width L.height l :=
      ⟨L.toTangleB.isClearLevel_zero_width _, by rw [hLw, hLh]; exact hst⟩
    rw [← hlev.eq_topWord]
  exact ⟨_, _, _, _, U, L, T₀', T₁', T₂', hiso₀, hiso₁, hiso₂, hlen,
    ⟨_, _, _, _, _, _, _, _, U, M₀, L, Y₀, hML₀, hUY₀, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, hpic₀⟩,
    ⟨_, _, _, _, _, _, _, _, U₁, M₁, L₁, Y₁, hML₁, hUY₁, sU₁, sL₁, hpic₁⟩,
    ⟨_, _, _, _, _, _, _, _, U₂, M₂, L₂, Y₂, hML₂, hUY₂, sU₂, sL₂, hpic₂⟩⟩

end Skein.Bigon
