/-
A move of a tangle inside a band of regular levels keeps the word of its diagram.
-/
import Canon.Lemmas.Tangle.LevelWords

/-!
# Moves inside a band of regular levels

Let `S` and `S'` be tangles in boxes of the same width and height, and let `S'` be the image
of `S`, parameter by parameter, under a map `Ψ` of points with velocities that keeps the
heights and the vertical velocities. Suppose that `Ψ` is the identity at the heights outside
the band of the heights within `δ` of `ζ`, that it keeps the order from left to right of the
points of `S` on every level of the band, and that all levels of the band are regular levels of
`S`.

* `TangleB.mem_jets_iff_of_forall_comp_eq`: the points of `S'` with their velocities are the
  images under `Ψ` of those of `S`.
* `TangleB.IsLevelWord.of_band`: a level of the band reads the same sign word in `S'` as in `S`.
* `TangleB.isLevelMap_id_of_not_band`, `TangleB.IsTurn.of_not_band`: a level outside the band is
  the same in `S'` as in `S`, with the same turning points.
* `TangleB.isWordIn_of_bandMove_of_marks`, `TangleB.isWordIn_of_bandMove`: every window of the
  full width reads the same word in `S'` as in `S`, also with marks that lie outside the band.
  The nodes of `S` lie outside the band, where nothing moves, and the levels of the band stay
  regular.
* `TangleB.isMorseWord_of_bandMove`: the levels of the band read the same sign words in `S'` as
  in `S`, and `S'` has the same word as `S`.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ} {S S' : TangleB a c} {ζ δ : ℝ}
  {Ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}

/-- If `S'` is the image of `S`, parameter by parameter, under a map `Ψ` of points with
velocities, then the points of `S'` with their velocities are the images under `Ψ` of those of
`S`. -/
theorem mem_jets_iff_of_forall_comp_eq
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} : j' ∈ S'.jets ↔ ∃ j ∈ S.jets, Ψ j = j' := by
  rw [mem_jets_iff_comp]
  constructor
  · rintro ⟨κ, t, ht, rfl⟩
    exact ⟨_, S.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩, (hjet κ t).symm⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨κ, t, ht, rfl⟩ := S.mem_jets_iff_comp.1 hj
    exact ⟨κ, t, ht, (hjet κ t).symm⟩

/-- If `S'` is the image of `S` under a map of points with velocities that keeps the heights
and is the identity at the heights outside a band, then a level outside the band has the same
points with the same velocities in `S'` as in `S`. -/
theorem mem_jets_and_height_iff_of_not_band
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, ¬ |j.1.2.2 - ζ| < δ → Ψ j = j) {z : ℝ} (hz : ¬ |z - ζ| < δ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ S'.jets ∧ j.1.2.2 = z ↔ j ∈ S.jets ∧ j.1.2.2 = z := by
  constructor
  · rintro ⟨hj, hjz⟩
    obtain ⟨j₀, hj₀, rfl⟩ := (mem_jets_iff_of_forall_comp_eq hjet).1 hj
    have hz₀ : j₀.1.2.2 = z := (hvert j₀).1.symm.trans hjz
    have e : Ψ j₀ = j₀ := hfix j₀ (by rwa [hz₀])
    rw [e]
    exact ⟨hj₀, hz₀⟩
  · rintro ⟨hj, hjz⟩
    have e : Ψ j = j := hfix j (by rwa [hjz])
    exact ⟨(mem_jets_iff_of_forall_comp_eq hjet).2 ⟨j, hj, e⟩, hjz⟩

/-- A level outside the band is carried to itself by the identity: it has the same points with
the same velocities in `S'` as in `S`. -/
theorem isLevelMap_id_of_not_band
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, ¬ |j.1.2.2 - ζ| < δ → Ψ j = j) {z : ℝ} (hz : ¬ |z - ζ| < δ) :
    S.IsLevelMap S' id id z z where
  strictMono := strictMono_id
  mem_jets_iff j' := by
    rw [mem_jets_and_height_iff_of_not_band hjet hvert hfix hz]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨j', h1, h2, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      exact ⟨h1, h2⟩
  fst_eq j _ hjz := by
    subst hjz
    rfl
  vert j _ _ := ⟨1, one_pos, (one_mul _).symm⟩
  slope _ := ⟨1, 0, one_pos, fun j _ _ _ => by rw [one_mul, add_zero]; rfl⟩

/-- A turning point of `S` at a height outside the band is a turning point of `S'` of the same
kind. -/
theorem IsTurn.of_not_band
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, ¬ |j.1.2.2 - ζ| < δ → Ψ j = j) {x z : ℝ} (hz : ¬ |z - ζ| < δ)
    {top s : Bool} (h : S.IsTurn (x, z) top s) : S'.IsTurn (x, z) top s := by
  obtain ⟨κ, t, ht, hq, hv, h2, hx, hs, huniq⟩ := h
  have hzt : (S.comp κ t).2.2 = z := congrArg Prod.snd hq
  have hΨ : Ψ (S.comp κ t, deriv (S.comp κ) t) = (S.comp κ t, deriv (S.comp κ) t) :=
    hfix _ (by rwa [hzt])
  have hc : S'.comp κ t = S.comp κ t := by
    have e := hjet κ t
    rw [hΨ] at e
    exact congrArg Prod.fst e
  have hd : deriv (S'.comp κ) t = deriv (S.comp κ) t := by
    have e := hjet κ t
    rw [hΨ] at e
    exact congrArg Prod.snd e
  have hheight : (fun τ => (S'.comp κ τ).2.2) = fun τ => (S.comp κ τ).2.2 := by
    funext τ
    have e : (S'.comp κ τ).2.2 = (Ψ (S.comp κ τ, deriv (S.comp κ) τ)).1.2.2 :=
      congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.2.2) (hjet κ τ)
    exact e.trans (hvert _).1
  refine ⟨κ, t, ht, ?_, ?_, ?_, ?_, ?_, fun j hj hpq => ?_⟩
  · rw [hc]
    exact hq
  · rw [hd]
    exact hv
  · rw [hheight]
    exact h2
  · rw [hd]
    exact hx
  · rw [hd]
    exact hs
  · rw [hc]
    have hjz : j.1.2.2 = z := congrArg Prod.snd hpq
    exact huniq j ((mem_jets_and_height_iff_of_not_band hjet hvert hfix hz).1 ⟨hj, hjz⟩).1 hpq

/-- A level of the band that is regular for `S` is regular for `S'` and reads the same sign
word: its points in `S'` are the images of its points in `S`, in the same order from left to
right and with the same vertical velocities. -/
theorem IsLevelWord.of_band
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, |j.1.2.2 - ζ| < δ → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    {z : ℝ} (hz : |z - ζ| < δ) {l : List Bool} (h : S.IsLevelWord 0 S.width z l) :
    S'.IsLevelWord 0 S'.width z l := by
  refine ⟨S'.isClearLevel_zero_width z, ?_⟩
  obtain ⟨js, hmem, hpw, hne, rfl⟩ := h.2
  have hlev : ∀ j ∈ js, j ∈ S.jets ∧ j.1.2.2 = z := fun j hj =>
    ⟨((hmem j).1 hj).1, ((hmem j).1 hj).2.1⟩
  refine ⟨js.map Ψ, fun j' => ⟨fun hj' => ?_, fun hj' => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    have hjS' : Ψ j ∈ S'.jets :=
      (mem_jets_iff_of_forall_comp_eq hjet).2 ⟨j, (hlev j hj).1, rfl⟩
    exact ⟨hjS', (hvert j).1.trans (hlev j hj).2, (S'.fst_mem_Ioo_of_mem_jets hjS').1,
      (S'.fst_mem_Ioo_of_mem_jets hjS').2⟩
  · obtain ⟨hjS', hz', -, -⟩ := hj'
    obtain ⟨j, hj, rfl⟩ := (mem_jets_iff_of_forall_comp_eq hjet).1 hjS'
    have hzj : j.1.2.2 = z := (hvert j).1.symm.trans hz'
    exact List.mem_map_of_mem ((hmem j).2 ⟨hj, hzj, (S.fst_mem_Ioo_of_mem_jets hj).1,
      (S.fst_mem_Ioo_of_mem_jets hj).2⟩)
  · rw [List.pairwise_map]
    refine hpw.imp_of_mem fun {j j'} hj hj' hlt => ?_
    exact hord j (hlev j hj).1 j' (hlev j' hj').1 (by rw [(hlev j hj).2]; exact hz)
      ((hlev j' hj').2.trans (hlev j hj).2.symm) hlt
  · intro j' hj'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    rw [(hvert j).2]
    exact hne j hj
  · unfold jetSigns
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    show decide (j.2.2.2 < 0) = decide ((Ψ j).2.2.2 < 0)
    rw [(hvert j).2]

/-- The marks keep their heights: the map `Ψ` keeps the heights. -/
theorem Mark.height_eq_of_bandMove
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2) (m : Mark a c) :
    m.height S' = m.height S := by
  have e : (S'.comp m.comp m.param).2.2 =
      (Ψ (S.comp m.comp m.param, deriv (S.comp m.comp) m.param)).1.2.2 :=
    congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.2.2) (hjet m.comp m.param)
  exact e.trans (hvert _).1

/-- A mark of `S` at a height outside the band is a mark of `S'`, at the same point and read as
the same slabs. -/
theorem IsMarkAt.of_not_band (hw : S'.width = S.width)
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, ¬ |j.1.2.2 - ζ| < δ → Ψ j = j) {z : ℝ} (hz : ¬ |z - ζ| < δ) {m : Mark a c}
    {ws : List (Slab RibbonCat.sig)} (h : S.IsMarkAt 0 S.width z m ws) :
    S'.IsMarkAt 0 S'.width z m ws := by
  obtain ⟨-, hdom, hheight, hx0, hx1, hv, huniq, L, R, hL, hR, rfl⟩ := h
  have hzt : (S.comp m.comp m.param).2.2 = z := hheight
  have hΨ : Ψ (S.comp m.comp m.param, deriv (S.comp m.comp) m.param) =
      (S.comp m.comp m.param, deriv (S.comp m.comp) m.param) := hfix _ (by rwa [hzt])
  have hc : S'.comp m.comp m.param = S.comp m.comp m.param := by
    have e := hjet m.comp m.param
    rw [hΨ] at e
    exact congrArg Prod.fst e
  have hd : deriv (S'.comp m.comp) m.param = deriv (S.comp m.comp) m.param := by
    have e := hjet m.comp m.param
    rw [hΨ] at e
    exact congrArg Prod.snd e
  have hlm := isLevelMap_id_of_not_band hjet hvert hfix hz
  refine ⟨S'.isClearLevel_zero_width z, hdom, ?_, ?_, ?_, ?_, fun j hj hpq => ?_, L, R, ?_, ?_,
    ?_⟩
  · show (S'.comp m.comp m.param).2.2 = z
    rw [hc]
    exact hzt
  · rw [hc]
    exact hx0
  · rw [hc, hw]
    exact hx1
  · rw [hd]
    exact hv
  · rw [hc] at hpq ⊢
    have hjz : j.1.2.2 = z := (congrArg Prod.snd hpq).trans hzt
    exact huniq j ((mem_jets_and_height_iff_of_not_band hjet hvert hfix hz).1 ⟨hj, hjz⟩).1 hpq
  · rw [hc]
    exact hlm.isStrandWord hL
  · rw [hc, hw]
    exact hlm.isStrandWord hR
  · rw [hd]

/-- **A move inside a band of regular levels keeps the words of the marked windows.** The tangle
`S'` is the image of `S`, parameter by parameter, under a map `Ψ` of points with velocities that
keeps the heights and the vertical velocities, is the identity outside the band of the heights
within `δ` of `ζ`, and keeps the order of the points from left to right on every level of the
band; all levels of the band are regular levels of `S`, and no mark of `M` lies at a height of
the band. Then every window of the full width reads the same word in `S'` as in `S`, with the
marks `M`: the nodes and the marks of `S` lie outside the band, where nothing moves, and the
levels of the band stay regular. -/
theorem isWordIn_of_bandMove_of_marks {S S' : TangleB a c} {ζ δ : ℝ}
    {Ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hw : S'.width = S.width)
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, ¬ |j.1.2.2 - ζ| < δ → Ψ j = j)
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, |j.1.2.2 - ζ| < δ → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    (hreg : ∀ z, |z - ζ| < δ → ∃ l, S.IsLevelWord 0 S.width z l) {a' b' : ℝ}
    {M : List (Mark a c)} (hM : ∀ m ∈ M, ¬ |m.height S - ζ| < δ)
    {w : List (Slab RibbonCat.sig)} (hw' : S.IsWordIn 0 S.width a' b' M w) :
    S'.IsWordIn 0 S'.width a' b' M w := by
  have hband : ∀ z l, |z - ζ| < δ → S.IsLevelWord 0 S.width z l →
      S'.IsLevelWord 0 S'.width z l :=
    fun z l hz h => IsLevelWord.of_band hjet hvert hord hz h
  have hout : ∀ z, ¬ |z - ζ| < δ → S.IsLevelMap S' id id z z :=
    fun z hz => isLevelMap_id_of_not_band hjet hvert hfix hz
  have hheight : ∀ m : Mark a c, m.height S' = m.height S :=
    fun m => Mark.height_eq_of_bandMove hjet hvert m
  obtain ⟨zs, ws, hpw, hmem, hitems, rfl, hreg'⟩ := hw'
  refine ⟨zs, ws, hpw, hmem, ?_, rfl, fun z hz hnot => ?_⟩
  · refine hitems.imp fun z ws hi => ?_
    rcases hi with ⟨hno, s, hs, rfl⟩ | ⟨m, hm, hmark, huniq⟩
    · have hz : ¬ |z - ζ| < δ := fun hz => by
        obtain ⟨l, hl⟩ := hreg z hz
        exact hl.not_isLayerAt s hs
      have hlay : S'.IsLayerAt 0 S.width z s :=
        (hout z hz).isLayerAt (fun x top s' ht => IsTurn.of_not_band hjet hvert hfix hz ht) hs
      rw [hw]
      exact Or.inl ⟨fun m hm => by rw [hheight m]; exact hno m hm, s, hlay, rfl⟩
    · have hz : ¬ |z - ζ| < δ := by
        have e : m.height S = z := hmark.2.2.1
        rw [← e]
        exact hM m hm
      exact Or.inr ⟨m, hm, IsMarkAt.of_not_band hw hjet hvert hfix hz hmark,
        fun m' hm' e => huniq m' hm' ((hheight m').symm.trans e)⟩
  · obtain ⟨⟨l, hl⟩, hno⟩ := hreg' z hz hnot
    refine ⟨⟨l, ?_⟩, fun m hm => by rw [hheight m]; exact hno m hm⟩
    by_cases hb : |z - ζ| < δ
    · exact hband z l hb hl
    · have hlev : S'.IsLevelWord 0 S.width z l := (hout z hb).isLevelWord hl
      rw [hw]
      exact hlev

/-- **A move inside a band of regular levels keeps the words of the windows.** The tangle `S'` is
the image of `S`, parameter by parameter, under a map `Ψ` of points with velocities that keeps
the heights and the vertical velocities, is the identity outside the band of the heights within
`δ` of `ζ`, and keeps the order of the points from left to right on every level of the band; all
levels of the band are regular levels of `S`. Then every window of the full width reads the same
word in `S'` as in `S`: the nodes of `S` lie outside the band, where nothing moves, and the
levels of the band stay regular. -/
theorem isWordIn_of_bandMove {S S' : TangleB a c} {ζ δ : ℝ}
    {Ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hw : S'.width = S.width)
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, ¬ |j.1.2.2 - ζ| < δ → Ψ j = j)
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, |j.1.2.2 - ζ| < δ → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    (hreg : ∀ z, |z - ζ| < δ → ∃ l, S.IsLevelWord 0 S.width z l) {a' b' : ℝ}
    {w : List (Slab RibbonCat.sig)} (hw' : S.IsWordIn 0 S.width a' b' [] w) :
    S'.IsWordIn 0 S'.width a' b' [] w :=
  isWordIn_of_bandMove_of_marks hw hjet hvert hfix hord hreg
    (fun _ hm => absurd hm List.not_mem_nil) hw'

/-- **A move inside a band of regular levels keeps the word.** The tangle `S'` is the image of
`S`, parameter by parameter, under a map `Ψ` of points with velocities that keeps the heights
and the vertical velocities, is the identity outside the band of the heights within `δ` of `ζ`,
and keeps the order of the points from left to right on every level of the band; all levels of
the band are regular levels of `S`. Then the levels of the band read the same sign words in
`S'` as in `S`, and `S'` has the same word as `S`. -/
theorem isMorseWord_of_bandMove {S S' : TangleB a c} {ζ δ : ℝ}
    {Ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hw : S'.width = S.width) (hh : S'.height = S.height)
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, ¬ |j.1.2.2 - ζ| < δ → Ψ j = j)
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, |j.1.2.2 - ζ| < δ → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    (hreg : ∀ z, |z - ζ| < δ → ∃ l, S.IsLevelWord 0 S.width z l) :
    (∀ z l, |z - ζ| < δ → S.IsLevelWord 0 S.width z l → S'.IsLevelWord 0 S'.width z l) ∧
      ∀ w, S.IsMorseWord w → S'.IsMorseWord w := by
  refine ⟨fun z l hz h => IsLevelWord.of_band hjet hvert hord hz h, fun w hw' => ?_⟩
  have h := isWordIn_of_bandMove hw hjet hvert hfix hord hreg hw'
  rw [← hh] at h
  exact h

end TangleB
