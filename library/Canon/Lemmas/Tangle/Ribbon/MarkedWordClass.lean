import Canon.Lemmas.Tangle.LevelStraightenMarks
import Canon.Lemmas.Tangle.MarkFrame
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.Ribbon.MarkWindow
import Canon.Lemmas.Tangle.Ribbon.SlabClass
import Canon.Lemmas.Tangle.Ribbon.WordClass

/-!
# The class of a framed tangle with a marked word

A framed tangle whose diagram reads a word with marks is cut into parts
(`FramedTangleB.IsSlabOf`) at levels near which it is vertical: one part around every mark, and
parts that carry at most one node of the diagram. If the framing is `(0, -1, 0)` away from the
marks, the parts without marks are blackboard framed and have the classes of their words, and if
the part around every mark carries the multiplicity of the mark as the framing number of the
marked strand, it has the class of the slabs of the mark. The classes of adjacent parts compose,
so that the whole tangle has the class of the word:

* `TangleB.FramedHom.Stacking.IsWindowClass`: every part of a framed tangle between two heights
  has the class of a given word;
* `TangleB.FramedHom.Stacking.isWindowClass_of_isItemAt`: the window of one item;
* `TangleB.FramedHom.Stacking.isWindowClass_of_forall₂`: the induction over the items;
* `TangleB.FramedHom.Stacking.isWindowClass_of_isMarkFlat`: the class of a framed tangle in this
  normal form.

The normal form is reached by two isotopies with fixed ends: the tangle is made vertical near the
levels of the marks and near a regular level between any two consecutive items
(`FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_marks`), and its framing is replaced by
the blackboard framing turned at the marks (`FramedTangleB.exists_fixedEndIsotopic_markFrame`).
Hence a framed tangle with vertical ends whose framing numbers and self-linking numbers are the
blackboard numbers plus the sums of the multiplicities of the marks is a member of the class of
its marked word (`TangleB.FramedHom.Stacking.isClassOf_wordClass`).
-/

open Set Autonomous.WordCat

namespace FramedTangleB

open TangleB

variable {a c a' c' : ℕ}

/-- `T.IsMarkFlat M η`: the framing of `T` is `(0, -1, 0)` at all points whose height differs
by at least `η` from the heights of all marks of `M`. -/
def IsMarkFlat (T : FramedTangleB a c) (M : List (Mark a c)) (η : ℝ) : Prop :=
  ∀ q ∈ T.framing, (∀ m ∈ M, η ≤ |q.1.2.2 - m.height T.toTangleB|) → q.2 = (0, -1, 0)

/-- `T.IsCutLevel M η ζ`: the height `ζ` is a level of the box of `T` near which `T` is
vertical, at distance at least `2 * η` from the heights of all marks of `M`. -/
def IsCutLevel (T : FramedTangleB a c) (M : List (Mark a c)) (η ζ : ℝ) : Prop :=
  (0 ≤ ζ ∧ ζ ≤ T.height) ∧ T.toTangleB.IsVerticalAt ζ ∧
    ∀ m ∈ M, 2 * η ≤ |ζ - m.height T.toTangleB|

/-- The framing is `(0, -1, 0)` near a cut level. -/
theorem IsCutLevel.isFlatAt {T : FramedTangleB a c} {M : List (Mark a c)} {η ζ : ℝ}
    (h : T.IsCutLevel M η ζ) (hη : 0 < η) (hT : T.IsMarkFlat M η) : T.IsFlatAt ζ :=
  ⟨η, hη, fun q hq hlt => hT q hq fun m hm => by
    have h1 := h.2.2 m hm
    have h2 : |ζ - m.height T.toTangleB| ≤
        |q.1.2.2 - ζ| + |q.1.2.2 - m.height T.toTangleB| := by
      have := abs_sub_le ζ q.1.2.2 (m.height T.toTangleB)
      rwa [abs_sub_comm ζ q.1.2.2] at this
    linarith⟩

/-- A framed tangle has a part between any two cut levels. -/
theorem exists_isSlabOf_of_isCutLevel {T : FramedTangleB a c} {M : List (Mark a c)} {η p q : ℝ}
    (hη : 0 < η) (hT : T.IsMarkFlat M η) (hp : T.IsCutLevel M η p) (hq : T.IsCutLevel M η q)
    (hpq : p < q) : ∃ (a' c' : ℕ) (X : FramedTangleB a' c'), X.IsSlabOf T p q :=
  exists_isSlabOf hp.1.1 hpq hq.1.2 hp.2.1 hq.2.1 (hp.isFlatAt hη hT) (hq.isFlatAt hη hT)

/-- `T.IsGapLevel M η ζ`: the height `ζ` is a level of the box of `T` near which `T` is
vertical, at distance at least `3 * η` from the heights of all marks of `M`. -/
def IsGapLevel (T : FramedTangleB a c) (M : List (Mark a c)) (η ζ : ℝ) : Prop :=
  (0 ≤ ζ ∧ ζ ≤ T.height) ∧ T.toTangleB.IsVerticalAt ζ ∧
    ∀ m ∈ M, 3 * η ≤ |ζ - m.height T.toTangleB|

/-- A gap level is a cut level. -/
theorem IsGapLevel.isCutLevel {T : FramedTangleB a c} {M : List (Mark a c)} {η ζ : ℝ}
    (h : T.IsGapLevel M η ζ) (hη : 0 < η) : T.IsCutLevel M η ζ :=
  ⟨h.1, h.2.1, fun m hm => by linarith [h.2.2 m hm]⟩

end FramedTangleB

namespace TangleB

variable {a c a' c' : ℕ}

/-- A height outside an interval is as far from every point of the interval as from its two
ends. -/
theorem le_abs_sub_of_notMem_Icc {p q y z r : ℝ} (hz : z ∉ Icc p q) (hp : r ≤ |p - z|)
    (hq : r ≤ |q - z|) (hy : y ∈ Icc p q) : r ≤ |y - z| := by
  by_cases h : z < p
  · rw [abs_of_pos (sub_pos.2 h)] at hp
    exact le_trans (by linarith [hy.1]) (le_abs_self _)
  · have h' : q < z := by
      by_contra hq'
      exact hz ⟨not_lt.1 h, not_lt.1 hq'⟩
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 h')] at hq
    rw [abs_sub_comm]
    exact le_trans (by linarith [hy.2]) (le_abs_self _)

/-- A tangle that is vertical near finitely many heights is vertical within one distance of all
of them. -/
theorem exists_pos_forall_jets_of_isVerticalAt {S : TangleB a c} (Z : List ℝ)
    (hZ : ∀ ζ ∈ Z, S.IsVerticalAt ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ζ ∈ Z, ∀ j ∈ S.jets, |j.1.2.2 - ζ| < δ →
      j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := by
  induction Z with
  | nil => exact ⟨1, one_pos, fun ζ hζ => absurd hζ List.not_mem_nil⟩
  | cons ζ Z ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun ζ' hζ' => hZ ζ' (List.mem_cons_of_mem _ hζ')
    obtain ⟨δ', hδ', h'⟩ := hZ ζ List.mem_cons_self
    refine ⟨min δ δ', lt_min hδ hδ', fun ζ'' hζ'' j hj hlt => ?_⟩
    rcases List.mem_cons.1 hζ'' with rfl | hmem
    · exact h' j hj (lt_of_lt_of_le hlt (min_le_right _ _))
    · exact h ζ'' hmem j hj (lt_of_lt_of_le hlt (min_le_left _ _))

/-- If the points of a tangle at the heights of a set lie in the plane `y = 0` with vertical
velocities, then its oriented points at these heights lie in this plane with vertical
directions. -/
theorem forall_mem_orientedCarrier_of_forall_mem_jets {T : TangleB a c} {s : Set ℝ}
    (h : ∀ j ∈ T.jets, j.1.2.2 ∈ s → j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) :
    ∀ q ∈ T.orientedCarrier, q.1.2.2 ∈ s → q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 := by
  have key : ∀ (p v : ℝ × ℝ × ℝ) (r : ℝ), (p, v) ∈ T.jets → p.2.2 ∈ s →
      p.2.1 = 0 ∧ (r • v).1 = 0 ∧ (r • v).2.1 = 0 := by
    intro p v r hj hz
    obtain ⟨h1, h2, h3⟩ := h (p, v) hj hz
    refine ⟨h1, ?_, ?_⟩
    · show r * v.1 = 0
      rw [show v.1 = 0 from h2, mul_zero]
    · show r * v.2.1 = 0
      rw [show v.2.1 = 0 from h3, mul_zero]
  rintro q (⟨i, t, ht, r, -, rfl⟩ | ⟨m, t, r, -, rfl⟩) hz
  · exact key _ _ r (Or.inl ⟨i, t, ht, rfl⟩) hz
  · exact key _ _ r (Or.inr ⟨m, t, rfl⟩) hz

/-- The height of a mark at a parameter of its component lies in the box. -/
theorem Mark.height_mem_Icc {S : TangleB a c} {m : Mark a c}
    (hd : m.param ∈ familyDomain (a := a) (c := c) m.comp) :
    m.height S ∈ Icc (0 : ℝ) S.height :=
  S.snd_snd_mem_Icc_of_mem_orientedCarrier
    (S.mem_orientedCarrier_iff_comp.2 ⟨m.comp, m.param, hd, 1, one_pos, rfl⟩)

/-- A mark of a window that is read sits on a level that carries it as its item, strictly
inside the window, and no other mark of the list has its height. -/
theorem IsWordIn.exists_isMarkAt {S : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {W : List (Slab RibbonCat.sig)} (hW : S.IsWordIn x₀ x₁ a' b' M W) {m : Mark a c}
    (hm : m ∈ M) (hz : m.height S ∈ Icc a' b') :
    ∃ ws, S.IsMarkAt x₀ x₁ (m.height S) m ws ∧ (a' < m.height S ∧ m.height S < b') ∧
      ∀ m' ∈ M, m'.height S = m.height S → m' = m := by
  obtain ⟨zs, ws, -, hin, hF, -, hreg⟩ := hW
  by_cases hzs : m.height S ∈ zs
  · obtain ⟨ws', -, hi⟩ := exists_of_forall₂_of_mem hF hzs
    rcases hi with ⟨hno, -⟩ | ⟨m', hm', hmk, huniq⟩
    · exact absurd rfl (hno m hm)
    · obtain rfl := huniq m hm rfl
      exact ⟨ws', hmk, hin _ hzs, huniq⟩
  · exact absurd rfl ((hreg _ hz hzs).2 m hm)

/-- A diagram that reads a word with pairwise different marks reads a word without marks. -/
theorem IsWordIn.exists_isMorseWord {S : TangleB a c} {M : List (Mark a c)} (hM : M.Nodup)
    {W : List (Slab RibbonCat.sig)} (hW : S.IsWordIn 0 S.width 0 S.height M W) :
    ∃ w, S.IsMorseWord w := by
  induction M generalizing W with
  | nil => exact ⟨W, hW⟩
  | cons m M ih =>
    obtain ⟨w₀, hw₀⟩ := hW.of_cons (List.nodup_cons.1 hM).1
    exact ih (List.nodup_cons.1 hM).2 hw₀

namespace FramedHom.Stacking

open RibbonCat

variable (G : FramedHom.Stacking)

/-- `G.IsWindowClass T p q w`: every part of the framed tangle `T` between the heights `p` and
`q` has the class of the word `w`. -/
def IsWindowClass (T : FramedTangleB a c) (p q : ℝ) (w : List (Slab sig)) : Prop :=
  ∀ ⦃a' c' : ℕ⦄ (X : FramedTangleB a' c'), X.IsSlabOf T p q →
    ∃ (u v : List Bool) (hp : IsPath u w v), (G.wordClass w hp).IsClassOf X

variable {G}

/-- The class of a window depends only on its word. -/
theorem IsWindowClass.congr {T : FramedTangleB a c} {p q : ℝ} {w w' : List (Slab sig)}
    (h : G.IsWindowClass T p q w) (e : w = w') : G.IsWindowClass T p q w' :=
  e ▸ h

variable (G)

/-- Two adjacent parts whose classes are classes of words form a window whose class is the class
of the concatenation of the words. -/
theorem isWindowClass_append {T : FramedTangleB a c} {p ζ q : ℝ} {w₁ w₂ : List (Slab sig)}
    {a₁ c₁ a₂ c₂ : ℕ} {X₁ : FramedTangleB a₁ c₁} {X₂ : FramedTangleB a₂ c₂}
    (hX₁ : X₁.IsSlabOf T p ζ) (hX₂ : X₂.IsSlabOf T ζ q) (hpζ : p ≤ ζ) (hζq : ζ ≤ q)
    {u₁ v₁ u₂ v₂ : List Bool} {hp₁ : IsPath u₁ w₁ v₁} {hp₂ : IsPath u₂ w₂ v₂}
    (h₁ : (G.wordClass w₁ hp₁).IsClassOf X₁) (h₂ : (G.wordClass w₂ hp₂).IsClassOf X₂) :
    G.IsWindowClass T p q (w₁ ++ w₂) :=
  fun _ _ _ hX => ⟨u₁, v₂, hX₁.exists_isClassOf_wordClass_append G hX₂ hX hpζ hζq h₁ h₂⟩

/-- Two adjacent windows between cut levels: the class of the union is the class of the
concatenation of the words. -/
theorem IsWindowClass.append {T : FramedTangleB a c} {M : List (Mark a c)} {η p ζ q : ℝ}
    {w₁ w₂ : List (Slab sig)} (h₁ : G.IsWindowClass T p ζ w₁) (h₂ : G.IsWindowClass T ζ q w₂)
    (hη : 0 < η) (hT : T.IsMarkFlat M η) (hp : T.IsCutLevel M η p) (hζ : T.IsCutLevel M η ζ)
    (hq : T.IsCutLevel M η q) (hpζ : p < ζ) (hζq : ζ < q) :
    G.IsWindowClass T p q (w₁ ++ w₂) := by
  obtain ⟨a₁, c₁, X₁, hX₁⟩ := FramedTangleB.exists_isSlabOf_of_isCutLevel hη hT hp hζ hpζ
  obtain ⟨a₂, c₂, X₂, hX₂⟩ := FramedTangleB.exists_isSlabOf_of_isCutLevel hη hT hζ hq hζq
  obtain ⟨u₁, v₁, hp₁, hc₁⟩ := h₁ X₁ hX₁
  obtain ⟨u₂, v₂, hp₂, hc₂⟩ := h₂ X₂ hX₂
  exact G.isWindowClass_append hX₁ hX₂ hpζ.le hζq.le hc₁ hc₂

/-- A window in which the framing is `(0, -1, 0)` and that reads a word of at most one slab has
the class of this word. -/
theorem isWindowClass_of_length_le_one {T : FramedTangleB a c} {M : List (Mark a c)}
    {η p q : ℝ} (hη : 0 < η) (hT : T.IsMarkFlat M η) (h0 : 0 ≤ p) (h1 : q ≤ T.height)
    (hM : ∀ m ∈ M, ∀ z ∈ Icc p q, η ≤ |z - m.height T.toTangleB|) {w : List (Slab sig)}
    (hw : T.toTangleB.IsWordIn 0 T.width p q M w) (hlen : w.length ≤ 1) :
    G.IsWindowClass T p q w := by
  intro a' c' X hX
  have hbb : X.IsBlackboard := hX.isBlackboard fun q hq hz => hT q hq fun m hm => hM m hm _ hz
  have hM' : ∀ m ∈ M, m.height T.toTangleB ∉ Icc p q := fun m hm hz => by
    have := hM m hm _ hz
    rw [sub_self, abs_zero] at this
    linarith
  have hmw : X.toTangleB.IsMorseWord w := hX.isMorseWord h0 h1 ((IsWordIn.congr_marks hM').1 hw)
  match w, hlen, hmw with
  | [], _, hmw =>
    exact ⟨X.botWord, X.botWord, rfl, isClassOf_strands_of_isMorseWord_nil hbb hmw⟩
  | [s], _, hmw =>
    exact ⟨s.src, s.tgt, ⟨rfl, rfl⟩,
      (G.wordClass_singleton s _).symm ▸ G.isClassOf_slabClass hbb hmw⟩

/-- A window between two gap levels that carries one item has the class of the slabs of the
item, if the parts around the marks have the classes of the slabs of the marks. -/
theorem isWindowClass_of_isItemAt {T : FramedTangleB a c} {M : List (Mark a c)} {η p q z : ℝ}
    (hη : 0 < η) (hT : T.IsMarkFlat M η)
    (hcut : ∀ m ∈ M, T.IsCutLevel M η (m.height T.toTangleB - 2 * η) ∧
      T.IsCutLevel M η (m.height T.toTangleB + 2 * η))
    (hmark : ∀ m ∈ M, ∀ ws, T.toTangleB.IsMarkAt 0 T.width (m.height T.toTangleB) m ws →
      ∃ (a' c' : ℕ) (X : FramedTangleB a' c'),
        X.IsSlabOf T (m.height T.toTangleB - 2 * η) (m.height T.toTangleB + 2 * η) ∧
        ∃ (u v : List Bool) (hp : IsPath u ws v), (G.wordClass ws hp).IsClassOf X)
    (hp : T.IsGapLevel M η p) (hq : T.IsGapLevel M η q) (hz : p < z ∧ z < q)
    {ws : List (Slab sig)} (hi : T.toTangleB.IsItemAt 0 T.width M z ws)
    (hreg : ∀ y ∈ Icc p q, y ≠ z →
      (∃ l, T.toTangleB.IsLevelWord 0 T.width y l) ∧ ∀ m ∈ M, m.height T.toTangleB ≠ y) :
    G.IsWindowClass T p q ws := by
  have hpq : p ≤ q := (hz.1.trans hz.2).le
  -- marks at other heights are far from the window
  have hfar : ∀ m ∈ M, m.height T.toTangleB ≠ z → ∀ y ∈ Icc p q,
      3 * η ≤ |y - m.height T.toTangleB| := fun m hm hne y hy =>
    le_abs_sub_of_notMem_Icc (fun hmem => (hreg _ hmem hne).2 m hm rfl) (hp.2.2 m hm)
      (hq.2.2 m hm) hy
  rcases hi with ⟨hno, s, hs, rfl⟩ | ⟨m, hm, hmk, huniq⟩
  · -- a node
    refine G.isWindowClass_of_length_le_one hη hT hp.1.1 hq.1.2
      (fun m hm y hy => by linarith [hfar m hm (hno m hm) y hy])
      (isWordIn_of_isItemAt hz (Or.inl ⟨hno, s, hs, rfl⟩) hreg) (by simp)
  · -- a mark
    obtain rfl : m.height T.toTangleB = z := hmk.2.2.1
    have h3p := hp.2.2 m hm
    have h3q := hq.2.2 m hm
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hz.1)] at h3p
    rw [abs_of_pos (sub_pos.2 hz.2)] at h3q
    obtain ⟨hc₁, hc₂⟩ := hcut m hm
    -- the window below the mark
    have hlow : G.IsWindowClass T p (m.height T.toTangleB - 2 * η) [] := by
      refine G.isWindowClass_of_length_le_one hη hT hp.1.1 hc₁.1.2 (fun m' hm' y hy => ?_)
        (isWordIn_nil fun y hy => hreg y ⟨hy.1, by linarith [hy.2]⟩ (by linarith [hy.2]))
        (by simp)
      by_cases hmm : m'.height T.toTangleB = m.height T.toTangleB
      · rw [hmm, abs_sub_comm, abs_of_pos (by linarith [hy.2])]
        linarith [hy.2]
      · linarith [hfar m' hm' hmm y ⟨hy.1, by linarith [hy.2]⟩]
    -- the window above the mark
    have hup : G.IsWindowClass T (m.height T.toTangleB + 2 * η) q [] := by
      refine G.isWindowClass_of_length_le_one hη hT hc₂.1.1 hq.1.2 (fun m' hm' y hy => ?_)
        (isWordIn_nil fun y hy => hreg y ⟨by linarith [hy.1], hy.2⟩ (by linarith [hy.1]))
        (by simp)
      by_cases hmm : m'.height T.toTangleB = m.height T.toTangleB
      · rw [hmm, abs_of_pos (by linarith [hy.1])]
        linarith [hy.1]
      · linarith [hfar m' hm' hmm y ⟨by linarith [hy.1], hy.2⟩]
    -- the window of the mark
    obtain ⟨a₀, c₀, X₀, hX₀, u₀, v₀, hp₀, hcl₀⟩ := hmark m hm ws hmk
    obtain ⟨a₁, c₁, X₁, hX₁⟩ := FramedTangleB.exists_isSlabOf_of_isCutLevel hη hT
      (hp.isCutLevel hη) hc₁ (by linarith)
    obtain ⟨u₁, v₁, hp₁, hcl₁⟩ := hlow X₁ hX₁
    have hmid : G.IsWindowClass T p (m.height T.toTangleB + 2 * η) ([] ++ ws) :=
      G.isWindowClass_append hX₁ hX₀ (by linarith) (by linarith) hcl₁ hcl₀
    exact (hmid.append G hup hη hT (hp.isCutLevel hη) hc₂ (hq.isCutLevel hη) (by linarith)
      (by linarith)).congr (by simp)

/-- A window between two gap levels whose items are separated by gap levels has the class of
its word, if the parts around the marks have the classes of the slabs of the marks. -/
theorem isWindowClass_of_forall₂ {T : FramedTangleB a c} {M : List (Mark a c)} {η : ℝ}
    (hη : 0 < η) (hT : T.IsMarkFlat M η)
    (hcut : ∀ m ∈ M, T.IsCutLevel M η (m.height T.toTangleB - 2 * η) ∧
      T.IsCutLevel M η (m.height T.toTangleB + 2 * η))
    (hmark : ∀ m ∈ M, ∀ ws, T.toTangleB.IsMarkAt 0 T.width (m.height T.toTangleB) m ws →
      ∃ (a' c' : ℕ) (X : FramedTangleB a' c'),
        X.IsSlabOf T (m.height T.toTangleB - 2 * η) (m.height T.toTangleB + 2 * η) ∧
        ∃ (u v : List Bool) (hp : IsPath u ws v), (G.wordClass ws hp).IsClassOf X)
    (hgap : ∀ z z' : ℝ, 0 ≤ z → z' ≤ T.height →
      (∃ ws, T.toTangleB.IsItemAt 0 T.width M z ws) →
      (∃ ws, T.toTangleB.IsItemAt 0 T.width M z' ws) → z < z' →
      (∀ y, z < y → y < z' → ∀ ws, ¬ T.toTangleB.IsItemAt 0 T.width M y ws) →
      T.IsGapLevel M η ((z + z') / 2)) :
    ∀ (zs : List ℝ) (ws : List (List (Slab sig))) (p q : ℝ), T.IsGapLevel M η p →
      T.IsGapLevel M η q → p < q → zs.Pairwise (· < ·) → (∀ z ∈ zs, p < z ∧ z < q) →
      List.Forall₂ (T.toTangleB.IsItemAt 0 T.width M) zs ws →
      (∀ y ∈ Icc p q, y ∉ zs →
        (∃ l, T.toTangleB.IsLevelWord 0 T.width y l) ∧ ∀ m ∈ M, m.height T.toTangleB ≠ y) →
      G.IsWindowClass T p q ws.flatten := by
  intro zs
  induction zs with
  | nil =>
    intro ws p q hp hq hpq _ _ hF hreg
    cases hF
    refine G.isWindowClass_of_length_le_one hη hT hp.1.1 hq.1.2 (fun m hm y hy => ?_)
      (isWordIn_nil fun y hy => hreg y hy List.not_mem_nil) (by simp)
    have := le_abs_sub_of_notMem_Icc (fun hmem => (hreg _ hmem List.not_mem_nil).2 m hm rfl)
      (hp.2.2 m hm) (hq.2.2 m hm) hy
    linarith
  | cons z₁ zs' ih =>
    intro ws p q hp hq hpq hsort hin hF hreg
    cases hF with
    | cons hi₁ hF' =>
    rename_i ws₁ ws'
    have hz₁ := hin z₁ List.mem_cons_self
    cases zs' with
    | nil =>
      cases hF'
      have := G.isWindowClass_of_isItemAt hη hT hcut hmark hp hq hz₁ hi₁
        (fun y hy hne => hreg y hy (by simpa using hne))
      simpa using this
    | cons z₂ zs'' =>
      have hz₂ := hin z₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h12 : z₁ < z₂ := (List.pairwise_cons.1 hsort).1 z₂ List.mem_cons_self
      have hsort' := (List.pairwise_cons.1 hsort).2
      have hrest : ∀ z ∈ zs'', z₂ < z := (List.pairwise_cons.1 hsort').1
      obtain ⟨ws₂, hi₂⟩ : ∃ ws₂, T.toTangleB.IsItemAt 0 T.width M z₂ ws₂ := by
        cases hF' with
        | cons h _ => exact ⟨_, h⟩
      have hg : T.IsGapLevel M η ((z₁ + z₂) / 2) := by
        refine hgap z₁ z₂ (hp.1.1.trans hz₁.1.le) (hz₂.2.le.trans hq.1.2) ⟨_, hi₁⟩ ⟨_, hi₂⟩ h12
          fun y hy₁ hy₂ ws'' => ?_
        have hy : y ∉ z₁ :: z₂ :: zs'' := by
          simp only [List.mem_cons, not_or]
          exact ⟨hy₁.ne', hy₂.ne, fun h => by linarith [hrest y h]⟩
        obtain ⟨⟨l, hl⟩, hm⟩ := hreg y ⟨by linarith [hz₁.1], by linarith [hz₂.2]⟩ hy
        exact hl.not_isItemAt hm ws''
      have hlow : G.IsWindowClass T p ((z₁ + z₂) / 2) ws₁ :=
        G.isWindowClass_of_isItemAt hη hT hcut hmark hp hg ⟨hz₁.1, by linarith⟩ hi₁
          fun y hy hne => hreg y ⟨hy.1, by linarith [hy.2, hz₂.2]⟩ (by
            simp only [List.mem_cons, not_or]
            exact ⟨hne, by linarith [hy.2], fun h => by linarith [hrest y h, hy.2]⟩)
      have hup : G.IsWindowClass T ((z₁ + z₂) / 2) q ws'.flatten :=
        ih ws' _ q hg hq (by linarith [hz₂.2]) hsort'
          (fun z hz => ⟨by
            rcases List.mem_cons.1 hz with rfl | hz'
            · linarith
            · linarith [hrest z hz'], (hin z (List.mem_cons_of_mem _ hz)).2⟩) hF'
          fun y hy hne => hreg y ⟨by linarith [hy.1, hz₁.1], hy.2⟩ (by
            rw [List.mem_cons, not_or]
            exact ⟨by linarith [hy.1], hne⟩)
      exact (hlow.append G hup hη hT (hp.isCutLevel hη) (hg.isCutLevel hη) (hq.isCutLevel hη)
        (by linarith [hz₁.1]) (by linarith [hz₂.2])).congr (by simp)

/-- **The class of a normalised framed tangle.** Let a framed tangle read a word with marks, let
its framing be `(0, -1, 0)` away from the marks, and let the tangle be vertical near the levels
of the marks and near a level between any two consecutive items. If between the levels just
below and just above every mark the tangle has a part in which the marked strand has the
multiplicity of the mark as its framing number and the other strands have the framing number
`0`, then every part of the tangle from the bottom to the top has the class of the word. -/
theorem isWindowClass_of_isMarkFlat {T : FramedTangleB a c} {M : List (Mark a c)} {η : ℝ}
    (hη : 0 < η) (hT : T.IsMarkFlat M η) (hv : T.toTangleB.HasVerticalEnds)
    (hd : ∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp) {zs : List ℝ}
    {ws : List (List (Slab sig))} (hsort : zs.Pairwise (· < ·))
    (hin : ∀ z ∈ zs, 0 < z ∧ z < T.height)
    (hF : List.Forall₂ (T.toTangleB.IsItemAt 0 T.width M) zs ws)
    (hreg : ∀ y ∈ Icc 0 T.height, y ∉ zs →
      (∃ l, T.toTangleB.IsLevelWord 0 T.width y l) ∧ ∀ m ∈ M, m.height T.toTangleB ≠ y)
    (hmid : ∀ z ∈ zs, ∀ z' ∈ zs, (z + z') / 2 ∉ zs → T.toTangleB.IsVerticalAt ((z + z') / 2) ∧
      ∀ m ∈ M, 5 * η ≤ |(z + z') / 2 - m.height T.toTangleB|)
    (hsep : ∀ m ∈ M, ∀ y ∈ zs, y ≠ m.height T.toTangleB → 5 * η ≤ |y - m.height T.toTangleB|)
    (hends : ∀ m ∈ M, 5 * η ≤ m.height T.toTangleB ∧ m.height T.toTangleB + 5 * η ≤ T.height)
    (hδ : ∀ m ∈ M, ∀ j ∈ T.toTangleB.jets, |j.1.2.2 - m.height T.toTangleB| < 5 * η →
      j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0)
    (hpiece : ∀ m ∈ M, ∀ p q : ℝ, 0 ≤ p → q ≤ T.height → T.toTangleB.IsVerticalAt p →
      T.toTangleB.IsVerticalAt q → p + η ≤ m.height T.toTangleB →
      m.height T.toTangleB + η ≤ q →
      (∀ m' ∈ M, m' ≠ m → m'.height T.toTangleB + η ≤ p ∨ q + η ≤ m'.height T.toTangleB) →
      (∀ z ∈ Icc p q, ∃ l, T.toTangleB.IsLevelWord 0 T.width z l) →
      ∃ (a' c' : ℕ) (X : FramedTangleB a' c'), X.IsSlabOf T p q ∧
        ∃ (n₀ : Fin a') (t₀ : ℝ), t₀ ∈ Icc (0 : ℝ) 1 ∧
          X.arc n₀ t₀ + (0, 0, p) = T.toTangleB.comp m.comp m.param ∧
          (∃ r : ℝ, 0 < r ∧
            deriv (X.arc n₀) t₀ = r • deriv (T.toTangleB.comp m.comp) m.param) ∧
          X.framingNumber n₀ = m.mult ∧ ∀ n, n ≠ n₀ → X.framingNumber n = 0) :
    G.IsWindowClass T 0 T.height ws.flatten := by
  have hW : T.toTangleB.IsWordIn 0 T.width 0 T.height M ws.flatten :=
    ⟨zs, ws, hsort, hin, hF, rfl, hreg⟩
  -- the marks
  have hmk : ∀ m ∈ M, ∃ ws', T.toTangleB.IsMarkAt 0 T.width (m.height T.toTangleB) m ws' ∧
      m.height T.toTangleB ∈ zs ∧ ∀ m' ∈ M, m'.height T.toTangleB = m.height T.toTangleB → m' = m := by
    intro m hm
    obtain ⟨ws', h1, -, h3⟩ := hW.exists_isMarkAt hm (Mark.height_mem_Icc (hd m hm))
    refine ⟨ws', h1, ?_, h3⟩
    by_contra hzs
    exact (hreg _ (Mark.height_mem_Icc (hd m hm)) hzs).2 m hm rfl
  -- the tangle is vertical near the levels close to a mark
  have hvm : ∀ m ∈ M, ∀ ζ, |ζ - m.height T.toTangleB| ≤ 2 * η → T.toTangleB.IsVerticalAt ζ :=
    fun m hm ζ hζ => ⟨3 * η, by positivity, fun j hj hlt => hδ m hm j hj (by
      have := abs_sub_le j.1.2.2 ζ (m.height T.toTangleB)
      linarith)⟩
  -- other marks are far from a mark
  have hsep' : ∀ m ∈ M, ∀ m' ∈ M, m'.height T.toTangleB ≠ m.height T.toTangleB →
      5 * η ≤ |m.height T.toTangleB - m'.height T.toTangleB| := fun m hm m' hm' hne =>
    hsep m' hm' _ (hmk m hm).choose_spec.2.1 (Ne.symm hne)
  have hcut : ∀ m ∈ M, T.IsCutLevel M η (m.height T.toTangleB - 2 * η) ∧
      T.IsCutLevel M η (m.height T.toTangleB + 2 * η) := by
    intro m hm
    obtain ⟨he1, he2⟩ := hends m hm
    refine ⟨⟨⟨by linarith, by linarith⟩, hvm m hm _ (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]), fun m' hm' => ?_⟩,
      ⟨⟨by linarith, by linarith⟩, hvm m hm _ (by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]), fun m' hm' => ?_⟩⟩
    · by_cases hmm : m'.height T.toTangleB = m.height T.toTangleB
      · rw [hmm, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      · have h5 := hsep' m hm m' hm' hmm
        have := abs_sub_le (m.height T.toTangleB) (m.height T.toTangleB - 2 * η)
          (m'.height T.toTangleB)
        rw [sub_sub_cancel, abs_of_pos (by positivity : (0 : ℝ) < 2 * η)] at this
        linarith
    · by_cases hmm : m'.height T.toTangleB = m.height T.toTangleB
      · rw [hmm, add_sub_cancel_left, abs_of_pos (by positivity)]
      · have h5 := hsep' m hm m' hm' hmm
        have := abs_sub_le (m.height T.toTangleB) (m.height T.toTangleB + 2 * η)
          (m'.height T.toTangleB)
        rw [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * η)] at this
        linarith
  have hmark : ∀ m ∈ M, ∀ ws', T.toTangleB.IsMarkAt 0 T.width (m.height T.toTangleB) m ws' →
      ∃ (a' c' : ℕ) (X : FramedTangleB a' c'),
        X.IsSlabOf T (m.height T.toTangleB - 2 * η) (m.height T.toTangleB + 2 * η) ∧
        ∃ (u v : List Bool) (hp : IsPath u ws' v), (G.wordClass ws' hp).IsClassOf X := by
    intro m hm ws' hmk'
    obtain ⟨he1, he2⟩ := hends m hm
    obtain ⟨-, -, hzs, huniq⟩ := hmk m hm
    obtain ⟨a', c', X, hX, n₀, t₀, ht₀, hpt, hr, hk, h0⟩ := hpiece m hm
      (m.height T.toTangleB - 2 * η) (m.height T.toTangleB + 2 * η) (by linarith) (by linarith)
      (hcut m hm).1.2.1 (hcut m hm).2.2.1 (by linarith) (by linarith)
      (fun m' hm' hne => by
        have hne' : m'.height T.toTangleB ≠ m.height T.toTangleB := fun e => hne (huniq m' hm' e)
        have h5 := hsep' m hm m' hm' hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · left
          rw [abs_of_pos (sub_pos.2 hlt)] at h5
          linarith
        · right
          rw [abs_sub_comm, abs_of_pos (sub_pos.2 hgt)] at h5
          linarith)
      (fun y hy => by
        by_cases hym : y = m.height T.toTangleB
        · obtain ⟨L, R, s, xa, xb, -, -, -, -, -, -, -, -, hl⟩ := hmk'.exists_windows
          exact hym ▸ ⟨_, hl⟩
        · refine (hreg y ⟨by linarith [hy.1], by linarith [hy.2]⟩ fun hyz => ?_).1
          have h5 := hsep m hm y hyz hym
          have : |y - m.height T.toTangleB| ≤ 2 * η :=
            abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
          linarith)
    exact ⟨a', c', X, hX, G.exists_isClassOf_wordClass_of_isMarkAt hmk' (by linarith)
      (by linarith)
      (forall_mem_orientedCarrier_of_forall_mem_jets
        (s := Icc (m.height T.toTangleB - 2 * η) (m.height T.toTangleB + 2 * η))
        fun j hj hP => hδ m hm j hj (abs_lt.2 ⟨by linarith [hP.1], by linarith [hP.2]⟩))
      hX ht₀ hpt hr hk h0⟩
  have hgap : ∀ z z' : ℝ, 0 ≤ z → z' ≤ T.height →
      (∃ ws, T.toTangleB.IsItemAt 0 T.width M z ws) →
      (∃ ws, T.toTangleB.IsItemAt 0 T.width M z' ws) → z < z' →
      (∀ y, z < y → y < z' → ∀ ws, ¬ T.toTangleB.IsItemAt 0 T.width M y ws) →
      T.IsGapLevel M η ((z + z') / 2) := by
    rintro z z' hz0 hz1 ⟨w₁, hi₁⟩ ⟨w₂, hi₂⟩ hlt hno
    have hmem : ∀ y ws', y ∈ Icc 0 T.height → T.toTangleB.IsItemAt 0 T.width M y ws' → y ∈ zs := by
      intro y ws' hy hi
      by_contra hyz
      obtain ⟨⟨l, hl⟩, hm⟩ := hreg y hy hyz
      exact hl.not_isItemAt hm ws' hi
    have hz : z ∈ zs := hmem z w₁ ⟨hz0, by linarith⟩ hi₁
    have hz' : z' ∈ zs := hmem z' w₂ ⟨by linarith, hz1⟩ hi₂
    have hmidn : (z + z') / 2 ∉ zs := fun h => by
      obtain ⟨ws', -, hi⟩ := exists_of_forall₂_of_mem hF h
      exact hno _ (by linarith) (by linarith) ws' hi
    obtain ⟨hv', h5⟩ := hmid z hz z' hz' hmidn
    exact ⟨⟨by linarith, by linarith⟩, hv', fun m hm => by linarith [h5 m hm]⟩
  have hg0 : T.IsGapLevel M η 0 :=
    ⟨⟨le_rfl, T.height_pos.le⟩, hv.isVerticalAt (Or.inl rfl), fun m hm => by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith [(hends m hm).1])]
      linarith [(hends m hm).1]⟩
  have hg1 : T.IsGapLevel M η T.height :=
    ⟨⟨T.height_pos.le, le_rfl⟩, hv.isVerticalAt (Or.inr rfl), fun m hm => by
      rw [abs_of_nonneg (by linarith [(hends m hm).2])]
      linarith [(hends m hm).2]⟩
  exact G.isWindowClass_of_forall₂ hη hT hcut hmark hgap zs ws 0 T.height hg0 hg1 T.height_pos
    hsort hin hF hreg

/-- **The class of a framed tangle is the class of its marked word.** Let `T` be a framed tangle
with vertical ends whose diagram reads the word `W` with the pairwise different marks `M`, such
that the framing numbers of the strands and the self-linking numbers of the closed components
are the blackboard numbers plus the sums of the multiplicities of the marks. Then `T` is a
member of the class of the word `W`. -/
theorem isClassOf_wordClass {T : FramedTangleB a c} (hv : T.toTangleB.HasVerticalEnds)
    {M : List (Mark a c)} {W : List (Slab sig)} (hM : M.Nodup)
    (hd : ∀ m ∈ M, m.param ∈ @familyDomain a c m.comp)
    (hW : T.toTangleB.IsWordIn 0 T.width 0 T.height M W)
    (hi : ∀ i, T.framingNumber i = boardNumber T.toTangleB (Sum.inl i) + markSum M (Sum.inl i))
    (hj : ∀ j, T.selfLinking j = boardNumber T.toTangleB (Sum.inr j) + markSum M (Sum.inr j))
    (hp : IsPath T.botWord W T.topWord) : (G.wordClass W hp).IsClassOf T := by
  classical
  -- the marks sit on levels inside the box, at pairwise different heights
  have hmk : ∀ m ∈ M, ∃ ws', T.toTangleB.IsMarkAt 0 T.width (m.height T.toTangleB) m ws' ∧
      (0 < m.height T.toTangleB ∧ m.height T.toTangleB < T.height) ∧
      ∀ m' ∈ M, m'.height T.toTangleB = m.height T.toTangleB → m' = m :=
    fun m hm => hW.exists_isMarkAt hm (Mark.height_mem_Icc (hd m hm))
  obtain ⟨zs, ws, hsort, hin, hF, rfl, hreg⟩ := hW
  have hmzs : ∀ m ∈ M, m.height T.toTangleB ∈ zs := fun m hm => by
    by_contra hzs
    exact (hreg _ (Mark.height_mem_Icc (hd m hm)) hzs).2 m hm rfl
  -- the levels near which the tangle is made vertical: the levels of the marks and the regular
  -- midpoints of the levels of the items
  let Z : Finset ℝ := (((zs.toFinset ×ˢ zs.toFinset).image fun p : ℝ × ℝ => (p.1 + p.2) / 2).filter
    (· ∉ zs)) ∪ (M.map fun m => m.height T.toTangleB).toFinset
  have hZ : ∀ ζ ∈ Z, (0 < ζ ∧ ζ < T.height) ∧ ∃ l, T.toTangleB.IsLevelWord 0 T.width ζ l := by
    intro ζ hζ
    rcases Finset.mem_union.1 hζ with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp'
      have h1' := hin _ (List.mem_toFinset.1 hp1)
      have h2' := hin _ (List.mem_toFinset.1 hp2)
      have hin' : 0 < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < T.height :=
        ⟨by linarith [h1'.1, h2'.1], by linarith [h1'.2, h2'.2]⟩
      exact ⟨hin', (hreg _ ⟨hin'.1.le, hin'.2.le⟩ h2).1⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      obtain ⟨ws', hmk', hin', -⟩ := hmk m hm
      obtain ⟨L, R, s, xa, xb, -, -, -, -, -, -, -, -, hl⟩ := hmk'.exists_windows
      exact ⟨hin', _, hl⟩
  -- the tangle is made vertical near these levels
  obtain ⟨T₁, hiso₁, hw₁, hh₁, hvert₁, hv₁, hlev₁, hitem₁, hheight₁, hfn₁, hsl₁, hbn₁⟩ :=
    FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_marks hv M Z hZ
  have hin₁ : ∀ z ∈ zs, 0 < z ∧ z < T₁.height := fun z hz => hh₁ ▸ hin z hz
  have hF₁ : List.Forall₂ (T₁.toTangleB.IsItemAt 0 T₁.width M) zs ws := by
    rw [hw₁]
    exact hF.imp fun z ws' h => hitem₁ z ws' h
  have hreg₁ : ∀ y ∈ Icc 0 T₁.height, y ∉ zs →
      (∃ l, T₁.toTangleB.IsLevelWord 0 T₁.width y l) ∧ ∀ m ∈ M, m.height T₁.toTangleB ≠ y := by
    rw [hw₁, hh₁]
    intro y hy hyz
    obtain ⟨⟨l, hl⟩, hne⟩ := hreg y hy hyz
    exact ⟨⟨l, hlev₁ y l hl⟩, fun m hm => by rw [hheight₁ m hm]; exact hne m hm⟩
  have hW₁ : T₁.toTangleB.IsWordIn 0 T₁.width 0 T₁.height M ws.flatten :=
    ⟨zs, ws, hsort, hin₁, hF₁, rfl, hreg₁⟩
  obtain ⟨w₀, hw₀⟩ := hW₁.exists_isMorseWord hM
  have himm₁ : T₁.toTangleB.IsProjImmersed := fun j hj => hw₀.proj_ne_zero hj
  have hM0 : ∀ m ∈ M, 0 < m.height T₁.toTangleB ∧ m.height T₁.toTangleB < T₁.height :=
    fun m hm => by
      rw [hheight₁ m hm, hh₁]
      exact (hmk m hm).choose_spec.2.1
  have hi₁ : ∀ i, T₁.framingNumber i =
      boardNumber T₁.toTangleB (Sum.inl i) + markSum M (Sum.inl i) := fun i => by
    rw [hfn₁, hbn₁, hi]
  have hj₁ : ∀ j, T₁.selfLinking j =
      boardNumber T₁.toTangleB (Sum.inr j) + markSum M (Sum.inr j) := fun j => by
    rw [hsl₁, hbn₁, hj]
  -- the distance `η` from the marks beyond which the framing is made `(0, -1, 0)`
  obtain ⟨r, hr, hsepr⟩ := exists_pos_forall_three_mul_le (Z.toList ++ zs ++ [0, T.height])
  have hAZ : ∀ ζ ∈ Z, ζ ∈ Z.toList ++ zs ++ [0, T.height] := fun ζ h =>
    List.mem_append_left _ (List.mem_append_left _ (Finset.mem_toList.2 h))
  have hAzs : ∀ z ∈ zs, z ∈ Z.toList ++ zs ++ [0, T.height] := fun z h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  have hA0 : (0 : ℝ) ∈ Z.toList ++ zs ++ [0, T.height] :=
    List.mem_append_right _ List.mem_cons_self
  have hAh : T.height ∈ Z.toList ++ zs ++ [0, T.height] :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨δ, hδ, hδj⟩ := exists_pos_forall_jets_of_isVerticalAt (S := T₁.toTangleB)
    (M.map fun m => m.height T.toTangleB) fun ζ hζ =>
      hvert₁ ζ (Finset.mem_union_right _ (List.mem_toFinset.2 hζ))
  obtain ⟨η, hη, hηr, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ 5 * η ≤ 3 * r ∧ 5 * η ≤ δ :=
    ⟨min (3 * r) δ / 5, by positivity, by linarith [min_le_left (3 * r) δ],
      by linarith [min_le_right (3 * r) δ]⟩
  have hmid₁ : ∀ z ∈ zs, ∀ z' ∈ zs, (z + z') / 2 ∉ zs →
      T₁.toTangleB.IsVerticalAt ((z + z') / 2) ∧
        ∀ m ∈ M, 5 * η ≤ |(z + z') / 2 - m.height T₁.toTangleB| := by
    intro z hz z' hz' hmidn
    have hmZ : (z + z') / 2 ∈ Z := Finset.mem_union_left _ (Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨(z, z'), Finset.mem_product.2
        ⟨List.mem_toFinset.2 hz, List.mem_toFinset.2 hz'⟩, rfl⟩, hmidn⟩)
    refine ⟨hvert₁ _ hmZ, fun m hm => ?_⟩
    rw [hheight₁ m hm]
    have := hsepr _ (hAZ _ hmZ) _ (hAzs _ (hmzs m hm)) fun e => hmidn (e ▸ hmzs m hm)
    linarith
  have hsep₁ : ∀ m ∈ M, ∀ y ∈ zs, y ≠ m.height T₁.toTangleB →
      5 * η ≤ |y - m.height T₁.toTangleB| := by
    intro m hm y hy hne
    rw [hheight₁ m hm] at hne ⊢
    have := hsepr y (hAzs y hy) _ (hAzs _ (hmzs m hm)) hne
    linarith
  have hends₁ : ∀ m ∈ M, 5 * η ≤ m.height T₁.toTangleB ∧
      m.height T₁.toTangleB + 5 * η ≤ T₁.height := by
    intro m hm
    rw [hheight₁ m hm, hh₁]
    obtain ⟨-, -, ⟨h0, h1⟩, -⟩ := hmk m hm
    have e0 := hsepr _ (hAzs _ (hmzs m hm)) 0 hA0 h0.ne'
    have e1 := hsepr _ hAh _ (hAzs _ (hmzs m hm)) h1.ne'
    rw [sub_zero, abs_of_pos h0] at e0
    rw [abs_of_pos (sub_pos.2 h1)] at e1
    exact ⟨by linarith, by linarith⟩
  have hδ₁ : ∀ m ∈ M, ∀ j ∈ T₁.toTangleB.jets, |j.1.2.2 - m.height T₁.toTangleB| < 5 * η →
      j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := by
    intro m hm j hj hlt
    rw [hheight₁ m hm] at hlt
    exact hδj _ (List.mem_map.2 ⟨m, hm, rfl⟩) j hj (lt_of_lt_of_le hlt hηδ)
  -- the framing is made `(0, -1, 0)` away from the marks
  obtain ⟨T₂, hT₂, hiso₂, hflat, hpiece⟩ :=
    T₁.exists_fixedEndIsotopic_markFrame himm₁ hM hd hM0 hi₁ hj₁ hη
  rw [← hT₂] at hflat hpiece hv₁ hin₁ hF₁ hreg₁ hmid₁ hsep₁ hends₁ hδ₁
  obtain ⟨u, v, hp', hc⟩ := G.isWindowClass_of_isMarkFlat hη hflat hv₁ hd hsort hin₁ hF₁ hreg₁
    hmid₁ hsep₁ hends₁ hδ₁ hpiece T₂ T₂.isSlabOf_self
  have hcT : (G.wordClass ws.flatten hp').IsClassOf T :=
    hc.of_freeEndIsotopic (hiso₁.trans hiso₂).isotopic.freeEndIsotopic.symm
  obtain ⟨rfl, rfl⟩ : T.botWord = u ∧ T.topWord = v := hcT.1
  exact hcT

end FramedHom.Stacking

end TangleB
