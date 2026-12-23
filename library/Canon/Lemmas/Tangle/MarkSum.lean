/-
Marks on a tangle diagram: the morphism of the ribbon category read from a diagram with marks
depends only on the sums of the multiplicities of the marks on the components.
-/
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Tangle.MorseMark
import Canon.Lemmas.Tangle.Ribbon.TwistBlock
import Canon.Lemmas.Tangle.MarkMove

/-!
# Marks on a diagram: only the sums of the multiplicities matter

A mark on a component of a tangle diagram is read as a block of curls on its strand
(`TangleB.twistSlabs`). The word of a diagram with a system of marks therefore depends on the
positions of the marks, but its morphism in the ribbon category does not:

* `TangleB.IsWordIn.ofWord_eq_of_markSum_eq`: two readable systems of pairwise different marks
  at parameters of their components, with the same sum of multiplicities on every component,
  give the same morphism.
* `TangleB.IsWordIn.exists_cons_mark`, `TangleB.IsMorseWord.exists_marks`: a readable system can be
  extended by a mark of any multiplicity on any component, and a diagram with a word carries a
  readable system with prescribed sums.

The two hypotheses on the systems are needed: a mark that occurs twice in a list is read once,
and a mark on an arc at a parameter outside `[0, 1]` whose point lies outside the box is not
read at all, while both are counted by `TangleB.markSum`.

The proof moves marks along their components. The levels of a readable diagram contain no
piece of a component, so the parameters at which a further mark can be read are dense; the
interior parameters of a component form a connected set, and nearby readable positions of a
mark give the same morphism, hence any two readable positions do. A mark that has been moved
beside another mark of its component is read on the same strand between the same passive
strands, and the two blocks of curls add up. An induction on the number of marks outside a
common part of the two systems finishes the proof.
-/

open Set Filter CategoryTheory Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-! ### Marks and windows -/

/-- The item of a level only depends on the marks at this level. -/
private theorem IsItemAt.congr_marks {T : TangleB a c} {x₀ x₁ z : ℝ} {M M' : List (Mark a c)}
    {ws : List (Slab RibbonCat.sig)} (hM : ∀ m : Mark a c, m.height T = z → (m ∈ M ↔ m ∈ M'))
    (h : T.IsItemAt x₀ x₁ M z ws) : T.IsItemAt x₀ x₁ M' z ws := by
  rcases h with ⟨h1, h2⟩ | ⟨m, hm, h1, h2⟩
  · exact Or.inl ⟨fun m hm hz => h1 m ((hM m hz).2 hm) hz, h2⟩
  · exact Or.inr ⟨m, (hM m h1.2.2.1).1 hm, h1,
      fun m' hm' hz => h2 m' ((hM m' hz).2 hm') hz⟩

/-- The word of a window only depends on the marks at the heights of the window. -/
private theorem IsWordIn.congr_of_mem {T : TangleB a c} {x₀ x₁ a' b' : ℝ}
    {M M' : List (Mark a c)} {w : List (Slab RibbonCat.sig)}
    (hM : ∀ m : Mark a c, m.height T ∈ Icc a' b' → (m ∈ M ↔ m ∈ M'))
    (h : T.IsWordIn x₀ x₁ a' b' M w) : T.IsWordIn x₀ x₁ a' b' M' w := by
  obtain ⟨zs, ws, hs, hb, hit, hw, hreg⟩ := h
  refine ⟨zs, ws, hs, hb, forall₂_imp_of_mem hit fun z hz y hy => ?_, hw, fun z hz hzs =>
    ⟨(hreg z hz hzs).1, fun m hm hmz => (hreg z hz hzs).2 m ((hM m (hmz ▸ hz)).2 hm) hmz⟩⟩
  exact hy.congr_marks fun m hm => hM m (hm ▸ ⟨(hb z hz).1.le, (hb z hz).2.le⟩)

/-- The level of a mark is a regular level of the window. -/
private theorem IsMarkAt.exists_isLevelWord {T : TangleB a c} {x₀ x₁ z : ℝ} {m : Mark a c}
    {ws : List (Slab RibbonCat.sig)} (h : T.IsMarkAt x₀ x₁ z m ws) :
    ∃ l, T.IsLevelWord x₀ x₁ z l := by
  obtain rfl : m.height T = z := h.2.2.1
  obtain ⟨L, R, s, xa, xb, -, -, -, -, -, -, -, -, hW⟩ := h.exists_windows
  exact ⟨_, hW⟩

/-- A point of a component on a regular level of a window can carry a mark; the curls of the
mark are read on one strand between the same passive strands for every multiplicity. -/
private theorem IsLevelWord.exists_twist_isMarkAt {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ z l) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (hz : (T.comp κ t).2.2 = z)
    (hx₀ : x₀ < (T.comp κ t).1) (hx₁ : (T.comp κ t).1 < x₁) :
    ∃ (s : Bool) (L R : List Bool), ∀ n : ℤ,
      T.IsMarkAt x₀ x₁ z ⟨κ, t, n⟩ (twistSlabs n s L R) := by
  obtain ⟨hclear, hstrand⟩ := h
  have hj : (T.comp κ t, deriv (T.comp κ) t) ∈ T.levelJets x₀ x₁ z :=
    ⟨T.comp_mem_jets κ ht, hz, hx₀, hx₁⟩
  obtain ⟨L, R, -, hL, hR⟩ := hstrand.split_of_mem hj
  obtain ⟨js, hjs, hpw, hreg, -⟩ := hstrand
  refine ⟨decide ((deriv (T.comp κ) t).2.2 < 0), L, R, fun n => ⟨hclear, ht, hz, hx₀, hx₁,
    hreg _ ((hjs _).2 hj), fun j' hj' hproj => ?_, L, R, hL, hR, rfl⟩⟩
  have h1 : (proj j'.1).1 = (proj (T.comp κ t)).1 := congrArg Prod.fst hproj
  have h2 : (proj j'.1).2 = (proj (T.comp κ t)).2 := congrArg Prod.snd hproj
  replace h1 : j'.1.1 = (T.comp κ t).1 := h1
  replace h2 : j'.1.2.2 = (T.comp κ t).2.2 := h2
  have hmem : j' ∈ js := (hjs j').2 ⟨hj', h2.trans hz, h1 ▸ hx₀, h1 ▸ hx₁⟩
  by_contra hne
  exact fst_ne_of_pairwise_fst_lt hpw hmem ((hjs _).2 hj)
    (fun e => hne (congrArg Prod.fst e)) h1

/-- The curls of a mark are read on one strand between two words of passive strands, and these
do not depend on the multiplicity. -/
private theorem IsMarkAt.exists_twist {T : TangleB a c} {x₀ x₁ z : ℝ} {κ : Fin a ⊕ Fin c}
    {t : ℝ} {n : ℤ} {ws : List (Slab RibbonCat.sig)} (h : T.IsMarkAt x₀ x₁ z ⟨κ, t, n⟩ ws) :
    ∃ (s : Bool) (L R : List Bool), ws = twistSlabs n s L R ∧
      ∀ n' : ℤ, T.IsMarkAt x₀ x₁ z ⟨κ, t, n'⟩ (twistSlabs n' s L R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, L, R, hL, hR, rfl⟩ := h
  exact ⟨_, L, R, rfl, fun n' => ⟨h1, h2, h3, h4, h5, h6, h7, L, R, hL, hR, rfl⟩⟩

/-! ### Parameters of a component -/

/-- The height of a point of a component lies between the two faces. -/
private theorem comp_height_mem_Icc (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) : (T.comp κ t).2.2 ∈ Icc 0 T.height := by
  rcases κ with i | j
  · have h := mem_closedBox.1 (T.arc_mem_closedBox i ht)
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · have h := mem_closedBox.1 (T.circle_mem_closedBox j t)
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Readable systems of marks -/

/-- In a readable system a mark at a parameter of its component sits strictly between the
faces and is the only mark at its height. -/
private theorem IsWordIn.mark_spec {T : TangleB a c} {x₀ x₁ : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ 0 T.height M w) {m : Mark a c}
    (hm : m ∈ M) (hd : m.param ∈ familyDomain (a := a) (c := c) m.comp) :
    0 < m.height T ∧ m.height T < T.height ∧ ∀ m' ∈ M, m'.height T = m.height T → m' = m := by
  obtain ⟨zs, ws, hs, hb, hit, hw, hreg⟩ := h
  have hz : m.height T ∈ zs := by
    by_contra h'
    exact (hreg _ (T.comp_height_mem_Icc m.comp hd) h').2 m hm rfl
  obtain ⟨y, -, hy⟩ := exists_of_forall₂_of_mem hit hz
  refine ⟨(hb _ hz).1, (hb _ hz).2, ?_⟩
  rcases hy with ⟨h1, -⟩ | ⟨m₀, -, -, h2⟩
  · exact absurd rfl (h1 m hm)
  · intro m' hm' hz'
    rw [h2 m' hm' hz', h2 m hm rfl]

/-- Removing a mark from a readable system leaves a readable system, with the same word when
the multiplicity of the mark is zero. -/
private theorem IsWordIn.exists_erase {T : TangleB a c} {M : List (Mark a c)} {m : Mark a c}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height (m :: M) w)
    (hm : m ∉ M) (hd : m.param ∈ familyDomain (a := a) (c := c) m.comp) :
    ∃ w', T.IsWordIn 0 T.width 0 T.height M w' ∧ (m.mult = 0 → w' = w) := by
  obtain ⟨w₁, w₂, ws, rfl, hw₁, hw₂, hmark, ⟨h0, h1⟩, -⟩ :=
    h.exists_of_cons hm (T.comp_height_mem_Icc m.comp hd)
  refine ⟨w₁ ++ w₂, hw₁.append h0.le h1.le hw₂, fun hmult => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, L, R, -, -, rfl⟩ := hmark
  simp [twistSlabs, hmult]

/-- A further mark at an interior parameter of a component, on a regular level without marks,
can be read: its curls are inserted into the word. -/
private theorem IsWordIn.exists_cons {T : TangleB a c} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M w)
    {κ : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    {l : List Bool} (hl : T.IsLevelWord 0 T.width (T.comp κ t).2.2 l)
    (hM : ∀ m ∈ M, m.height T ≠ (T.comp κ t).2.2) :
    ∃ (s : Bool) (L R : List Bool) (w₁ w₂ : List (Slab RibbonCat.sig)), w = w₁ ++ w₂ ∧
      ∀ n : ℤ, T.IsWordIn 0 T.width 0 T.height (⟨κ, t, n⟩ :: M)
        (w₁ ++ (twistSlabs n s L R ++ w₂)) := by
  have hbox := T.comp_mem_of_mem_interior κ ht
  obtain ⟨s, L, R, hmark⟩ := hl.exists_twist_isMarkAt (interior_subset ht) rfl hbox.1.1 hbox.1.2
  obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ :=
    h.exists_split hbox.2.1.le hbox.2.2.le hl hM
  exact ⟨s, L, R, w₁, w₂, rfl, fun n =>
    IsWordIn.insert_mark (m := ⟨κ, t, n⟩) hbox.2.1 hbox.2.2 hw₁ hw₂ (hmark n)⟩

/-! ### Good parameters -/

/-- The velocity of a component does not vanish at the parameters of the component. -/
private theorem comp_deriv_ne_zero_of_mem (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) : deriv (T.comp κ) t ≠ 0 := by
  rcases κ with i | j
  · exact T.arc_deriv_ne_zero i t ht
  · exact T.circle_deriv_ne_zero j t

/-- No piece of a component of a readable diagram lies in one level: the points of a level
are regular points of the height, except for the one or two points over a node. -/
private theorem IsWordIn.not_const_height {T : TangleB a c} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M w)
    {κ : Fin a ⊕ Fin c} {u v : ℝ} (huv : u < v)
    (hJ : Ioo u v ⊆ interior (familyDomain (a := a) (c := c) κ)) {z : ℝ}
    (hz : ∀ t ∈ Ioo u v, (T.comp κ t).2.2 = z) : False := by
  have hmid : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hjet : ∀ t ∈ Ioo u v, (T.comp κ t, deriv (T.comp κ) t) ∈ T.jets ∧
      (deriv (T.comp κ) t).2.2 = 0 ∧ 0 < (T.comp κ t).1 ∧ (T.comp κ t).1 < T.width := by
    intro t ht
    have hbox := T.comp_mem_of_mem_interior κ (hJ ht)
    refine ⟨T.comp_mem_jets κ (interior_subset (hJ ht)), ?_, hbox.1.1, hbox.1.2⟩
    rw [← T.deriv_comp_height κ t]
    have he : (fun τ => (T.comp κ τ).2.2) =ᶠ[𝓝 t] fun _ => z := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ using hz τ hτ
    rw [he.deriv_eq, deriv_const]
  have hzI : z ∈ Icc 0 T.height := by
    rw [← hz _ hmid]
    exact T.comp_height_mem_Icc κ (interior_subset (hJ hmid))
  have hregular : ∀ l, ¬ T.IsLevelWord 0 T.width z l := by
    rintro l ⟨-, js, hjs, -, hreg, -⟩
    obtain ⟨h1, h2, h3, h4⟩ := hjet _ hmid
    exact hreg _ ((hjs _).2 ⟨h1, hz _ hmid, h3, h4⟩) h2
  have hconst : ∀ p₁ p₂ : ℝ × ℝ × ℝ, (∀ t ∈ Ioo u v, T.comp κ t = p₁ ∨ T.comp κ t = p₂) →
      False := by
    intro p₁ p₂ hp
    have hmaps : MapsTo (T.comp κ) (Ioo u v) {p₁, p₂} := fun t ht => hp t ht
    have hc : ∀ t ∈ Ioo u v, T.comp κ t = T.comp κ ((u + v) / 2) := fun t ht =>
      isPreconnected_Ioo.constant_of_mapsTo (Set.toFinite {p₁, p₂}).isDiscrete
        (T.comp_contDiff κ).continuous.continuousOn hmaps ht hmid
    have he : T.comp κ =ᶠ[𝓝 ((u + v) / 2)] fun _ => T.comp κ ((u + v) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmid] with τ hτ using hc τ hτ
    exact T.comp_deriv_ne_zero_of_mem κ (interior_subset (hJ hmid))
      (by rw [he.deriv_eq, deriv_const])
  obtain ⟨zs, wss, hs, hb, hit, hw, hreg⟩ := h
  by_cases hzs : z ∈ zs
  · obtain ⟨ws, -, hitem⟩ := exists_of_forall₂_of_mem hit hzs
    rcases hitem with ⟨-, s, hlayer, -⟩ | ⟨m, -, hmark, -⟩
    · obtain ⟨-, x, hx₀, hx₁, hnode, ⟨jl, hjl, -, hrl, -⟩, ⟨jr, hjr, -, hrr, -⟩⟩ := hlayer
      have hx : ∀ t ∈ Ioo u v, proj (T.comp κ t) = (x, z) := by
        intro t ht
        obtain ⟨h1, h2, h3, h4⟩ := hjet t ht
        rcases lt_trichotomy (T.comp κ t).1 x with hlt | heq | hgt
        · exact absurd h2 (hrl _ ((hjl _).2 ⟨h1, hz t ht, h3, hlt⟩))
        · exact Prod.ext heq (hz t ht)
        · exact absurd h2 (hrr _ ((hjr _).2 ⟨h1, hz t ht, hgt, h4⟩))
      obtain ⟨L, g, R⟩ := s
      rcases g with g | s' | s'
      · obtain ⟨j, hj, j', hj', -, -, -, hall, -⟩ := hnode
        exact hconst j.1 j'.1 fun t ht => hall _ (hjet t ht).1 (hx t ht)
      · obtain ⟨κ', t', -, -, -, -, -, -, hall⟩ := hnode
        exact hconst (T.comp κ' t') (T.comp κ' t') fun t ht =>
          Or.inl (hall _ (hjet t ht).1 (hx t ht))
      · obtain ⟨κ', t', -, -, -, -, -, -, hall⟩ := hnode
        exact hconst (T.comp κ' t') (T.comp κ' t') fun t ht =>
          Or.inl (hall _ (hjet t ht).1 (hx t ht))
    · obtain ⟨l, hl⟩ := hmark.exists_isLevelWord
      exact hregular l hl
  · obtain ⟨l, hl⟩ := (hreg z hzI hzs).1
    exact hregular l hl

/-- The levels of a window that carry an item are finitely many: outside a finite set the
levels are regular and carry no mark. -/
private theorem IsWordIn.exists_finite_levels {T : TangleB a c} {x₀ x₁ a' b' : ℝ}
    {M : List (Mark a c)} {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' M w) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ z ∈ Icc a' b', z ∉ F →
      (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z := by
  obtain ⟨zs, ws, hs, hb, hit, hw, hreg⟩ := h
  exact ⟨{z | z ∈ zs}, zs.finite_toSet, fun z hz hzs => hreg z hz hzs⟩

/-- Near every interior parameter of a component of a readable diagram there is an interior
parameter whose level is regular, carries no mark, and avoids a given finite set of heights. -/
private theorem IsWordIn.exists_good {T : TangleB a c} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M w)
    (κ : Fin a ⊕ Fin c) {F : Set ℝ} (hF : F.Finite) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior (familyDomain (a := a) (c := c) κ)) {U : Set ℝ} (hU : U ∈ 𝓝 t₀) :
    ∃ t ∈ U, t ∈ interior (familyDomain (a := a) (c := c) κ) ∧ (T.comp κ t).2.2 ∉ F ∧
      (∃ l, T.IsLevelWord 0 T.width (T.comp κ t).2.2 l) ∧
      ∀ m ∈ M, m.height T ≠ (T.comp κ t).2.2 := by
  obtain ⟨F₀, hF₀, hlev⟩ := h.exists_finite_levels
  by_contra hcon
  have hbad : ∀ t ∈ U, t ∈ interior (familyDomain (a := a) (c := c) κ) →
      (T.comp κ t).2.2 ∈ F ∪ F₀ := by
    intro t htU htS
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hbox := T.comp_mem_of_mem_interior κ htS
    exact hcon ⟨t, htU, htS, hnot.1,
      hlev _ ⟨hbox.2.1.le, hbox.2.2.le⟩ hnot.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hU (isOpen_interior.mem_nhds ht₀))
  rw [Real.ball_eq_Ioo] at hball
  have hmaps : MapsTo (fun t => (T.comp κ t).2.2) (Ioo (t₀ - ε) (t₀ + ε)) (F ∪ F₀) :=
    fun t ht => hbad t (hball ht).1 (hball ht).2
  have hconst : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), (T.comp κ t).2.2 = (T.comp κ t₀).2.2 := fun t ht =>
    isPreconnected_Ioo.constant_of_mapsTo (hF.union hF₀).isDiscrete
      (T.comp_contDiff κ).continuous.snd.snd.continuousOn hmaps ht ⟨by linarith, by linarith⟩
  exact h.not_const_height (by linarith) (fun t ht => (hball ht).2) hconst

/-! ### Systems of marks with the same morphism -/

/-- The word of a readable system of marks on the whole diagram is a path from the bottom
word to the top word. -/
theorem IsWordIn.isPath_botWord_topWord {T : TangleB a c} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M w) :
    IsPath T.botWord w T.topWord := by
  have h' := h
  obtain ⟨zs, ws, hs, hb, hit, hw, hreg⟩ := h'
  obtain ⟨l₀, hl₀⟩ := (hreg 0 ⟨le_rfl, T.height_pos.le⟩
    fun hz => lt_irrefl _ (hb 0 hz).1).1
  obtain ⟨l₁, hl₁⟩ := (hreg T.height ⟨T.height_pos.le, le_rfl⟩
    fun hz => lt_irrefl _ (hb _ hz).2).1
  have hpath := h.isPath T.height_pos.le le_rfl le_rfl hl₀ hl₁
  rwa [hl₀.eq_botWord, hl₁.eq_topWord] at hpath

/-- Two systems of marks on a tangle can both be read, and their words give the same morphism
of the ribbon category. -/
private def SameClass (T : TangleB a c) (M M' : List (Mark a c)) : Prop :=
  ∃ (w w' : List (Slab RibbonCat.sig)) (hp : IsPath T.botWord w T.topWord)
    (hp' : IsPath T.botWord w' T.topWord), T.IsWordIn 0 T.width 0 T.height M w ∧
    T.IsWordIn 0 T.width 0 T.height M' w' ∧ RibbonCat.ofWord w hp = RibbonCat.ofWord w' hp'

/-- Two systems that are read as the same word have the same morphism. -/
private theorem sameClass_of_eq {T : TangleB a c} {M M' : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M w)
    (h' : T.IsWordIn 0 T.width 0 T.height M' w) : SameClass T M M' :=
  ⟨w, w, h.isPath_botWord_topWord, h.isPath_botWord_topWord, h, h', rfl⟩

/-- The relation of having the same morphism is symmetric. -/
private theorem SameClass.symm {T : TangleB a c} {M M' : List (Mark a c)}
    (h : SameClass T M M') : SameClass T M' M := by
  obtain ⟨w, w', hp, hp', hw, hw', he⟩ := h
  exact ⟨w', w, hp', hp, hw', hw, he.symm⟩

/-- The relation of having the same morphism is transitive. -/
private theorem SameClass.trans {T : TangleB a c} {M M' M'' : List (Mark a c)}
    (h : SameClass T M M') (h' : SameClass T M' M'') : SameClass T M M'' := by
  obtain ⟨w, w', hp, hp', hw, hw', he⟩ := h
  obtain ⟨v, v', hq, hq', hv, hv', he'⟩ := h'
  obtain rfl : w' = v := hw'.unique hv
  exact ⟨w, v', hp, hq', hw, hv', he.trans he'⟩

/-- The second system of two systems with the same morphism can be read. -/
private theorem SameClass.exists_right {T : TangleB a c} {M M' : List (Mark a c)}
    (h : SameClass T M M') : ∃ w, T.IsWordIn 0 T.width 0 T.height M' w := by
  obtain ⟨w, w', hp, hp', hw, hw', he⟩ := h
  exact ⟨w', hw'⟩

/-- The second of two systems with the same morphism may be replaced by a system with the
same members. -/
private theorem SameClass.congr_right {T : TangleB a c} {M M' N : List (Mark a c)}
    (h : SameClass T M M') (hN : ∀ m, m ∈ M' ↔ m ∈ N) : SameClass T M N := by
  obtain ⟨w, w', hp, hp', hw, hw', he⟩ := h
  exact ⟨w, w', hp, hp', hw, hw'.congr_of_mem fun m _ => hN m, he⟩

/-- The words of two systems with the same morphism give the same morphism. -/
private theorem SameClass.ofWord_eq {T : TangleB a c} {M M' : List (Mark a c)}
    (h : SameClass T M M') {w w' : List (Slab RibbonCat.sig)}
    (hw : T.IsWordIn 0 T.width 0 T.height M w) (hw' : T.IsWordIn 0 T.width 0 T.height M' w')
    (hp : IsPath T.botWord w T.topWord) (hp' : IsPath T.botWord w' T.topWord) :
    RibbonCat.ofWord w hp = RibbonCat.ofWord w' hp' := by
  obtain ⟨v, v', hq, hq', hv, hv', he⟩ := h
  obtain rfl : v = w := hv.unique hw
  obtain rfl : v' = w' := hv'.unique hw'
  exact he

/-- The interior parameters of a component form a connected set. -/
private theorem isPreconnected_interior_familyDomain (κ : Fin a ⊕ Fin c) :
    IsPreconnected (interior (familyDomain (a := a) (c := c) κ)) := by
  rcases κ with i | j
  · show IsPreconnected (interior (Icc (0 : ℝ) 1))
    rw [interior_Icc]
    exact isPreconnected_Ioo
  · show IsPreconnected (interior (univ : Set ℝ))
    rw [interior_univ]
    exact isPreconnected_univ

/-- MOVE, global form. Two readable positions of one mark on its component give the same
morphism: the positions near any parameter give the same morphism, readable positions are
dense, and the interior parameters of a component form a connected set. -/
private theorem sameClass_move {T : TangleB a c} {M : List (Mark a c)}
    {w₀ : List (Slab RibbonCat.sig)} (h₀ : T.IsWordIn 0 T.width 0 T.height M w₀)
    {κ : Fin a ⊕ Fin c} {n : ℤ} {t t' : ℝ} (ht : t ∈ familyDomain (a := a) (c := c) κ)
    (ht' : t' ∈ familyDomain (a := a) (c := c) κ) (hm : (⟨κ, t, n⟩ : Mark a c) ∉ M)
    (hm' : (⟨κ, t', n⟩ : Mark a c) ∉ M) {w w' : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn 0 T.width 0 T.height (⟨κ, t, n⟩ :: M) w)
    (h' : T.IsWordIn 0 T.width 0 T.height (⟨κ, t', n⟩ :: M) w') :
    SameClass T (⟨κ, t, n⟩ :: M) (⟨κ, t', n⟩ :: M) := by
  have htS : t ∈ interior (familyDomain (a := a) (c := c) κ) := by
    have h1 := h.mark_spec (m := ⟨κ, t, n⟩) List.mem_cons_self ht
    exact T.mem_interior_familyDomain ht ⟨h1.1, h1.2.1⟩
  have htS' : t' ∈ interior (familyDomain (a := a) (c := c) κ) := by
    have h1 := h'.mark_spec (m := ⟨κ, t', n⟩) List.mem_cons_self ht'
    exact T.mem_interior_familyDomain ht' ⟨h1.1, h1.2.1⟩
  have hind : ∃ U ∈ 𝓝 t, ∃ U' ∈ 𝓝 t', ∀ g ∈ U, ∀ g' ∈ U',
      g ∈ interior (familyDomain (a := a) (c := c) κ) →
      g' ∈ interior (familyDomain (a := a) (c := c) κ) → (⟨κ, g, n⟩ : Mark a c) ∉ M →
      (⟨κ, g', n⟩ : Mark a c) ∉ M →
      (∃ v, T.IsWordIn 0 T.width 0 T.height (⟨κ, g, n⟩ :: M) v) →
      (∃ v, T.IsWordIn 0 T.width 0 T.height (⟨κ, g', n⟩ :: M) v) →
      SameClass T (⟨κ, g, n⟩ :: M) (⟨κ, g', n⟩ :: M) := by
    refine (isPreconnected_interior_familyDomain (a := a) (c := c) κ).induction₂'
      (fun s s' : ℝ => ∃ U ∈ 𝓝 s, ∃ U' ∈ 𝓝 s', ∀ g ∈ U, ∀ g' ∈ U',
        g ∈ interior (familyDomain (a := a) (c := c) κ) →
        g' ∈ interior (familyDomain (a := a) (c := c) κ) → (⟨κ, g, n⟩ : Mark a c) ∉ M →
        (⟨κ, g', n⟩ : Mark a c) ∉ M →
        (∃ v, T.IsWordIn 0 T.width 0 T.height (⟨κ, g, n⟩ :: M) v) →
        (∃ v, T.IsWordIn 0 T.width 0 T.height (⟨κ, g', n⟩ :: M) v) →
        SameClass T (⟨κ, g, n⟩ :: M) (⟨κ, g', n⟩ :: M)) ?_ ?_ htS htS'
    · intro x hx
      obtain ⟨U, hU, hout⟩ := IsWordIn.exists_nhds_ofWord_eq (T := T) M κ n hx
      have hV : interior U ∈ 𝓝 x := interior_mem_nhds.2 hU
      have key : ∀ g ∈ interior U, ∀ g' ∈ interior U,
          g ∈ interior (familyDomain (a := a) (c := c) κ) →
          g' ∈ interior (familyDomain (a := a) (c := c) κ) → (⟨κ, g, n⟩ : Mark a c) ∉ M →
          (⟨κ, g', n⟩ : Mark a c) ∉ M →
          (∃ v, T.IsWordIn 0 T.width 0 T.height (⟨κ, g, n⟩ :: M) v) →
          (∃ v, T.IsWordIn 0 T.width 0 T.height (⟨κ, g', n⟩ :: M) v) →
          SameClass T (⟨κ, g, n⟩ :: M) (⟨κ, g', n⟩ :: M) := by
        rintro g hg g' hg' hgS hgS' hgm hgm' ⟨v, hv⟩ ⟨v', hv'⟩
        exact ⟨v, v', hv.isPath_botWord_topWord, hv'.isPath_botWord_topWord, hv, hv',
          hout g (interior_subset hg) g' (interior_subset hg') hgm hgm' v v' hv hv' _ _⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hV] with y hy
      exact ⟨⟨interior U, hV, interior U, isOpen_interior.mem_nhds hy, key⟩,
        ⟨interior U, isOpen_interior.mem_nhds hy, interior U, hV, key⟩⟩
    · rintro x y z - hy - ⟨U, hU, U', hU', hP⟩ ⟨V, hV, V', hV', hQ⟩
      obtain ⟨g₀, hg₀, hg₀S, -, ⟨l, hl⟩, hg₀M⟩ :=
        h₀.exists_good κ finite_empty hy (inter_mem hU' hV)
      obtain ⟨s, L, R, w₁, w₂, -, hcons⟩ := h₀.exists_cons hg₀S hl hg₀M
      have hg₀m : (⟨κ, g₀, n⟩ : Mark a c) ∉ M := fun hmem => hg₀M _ hmem rfl
      refine ⟨U, hU, V', hV', fun g hg g' hg' hgS hgS' hgm hgm' hv hv' => ?_⟩
      exact (hP g hg g₀ hg₀.1 hgS hg₀S hgm hg₀m hv ⟨_, hcons n⟩).trans
        (hQ g₀ hg₀.2 g' hg' hg₀S hgS' hg₀m hgm' ⟨_, hcons n⟩ hv')
  obtain ⟨U, hU, U', hU', hP⟩ := hind
  exact hP t (mem_of_mem_nhds hU) t' (mem_of_mem_nhds hU') htS htS' hm hm' ⟨w, h⟩ ⟨w', h'⟩

/-! ### Merging two marks of one component -/

/-- MERGE. Two marks on one component have the morphism of one mark with the sum of the
multiplicities: the first mark is moved to a parameter beside the second, where it is read on
the same strand between the same passive strands, and the two blocks of curls add up. -/
private theorem sameClass_merge {T : TangleB a c} {X : List (Mark a c)} {κ : Fin a ⊕ Fin c}
    {t t₁ : ℝ} {n n₁ : ℤ} {w : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn 0 T.width 0 T.height (⟨κ, t, n⟩ :: ⟨κ, t₁, n₁⟩ :: X) w)
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (ht₁ : t₁ ∈ familyDomain (a := a) (c := c) κ)
    (hm : (⟨κ, t, n⟩ : Mark a c) ∉ (⟨κ, t₁, n₁⟩ : Mark a c) :: X)
    (hm₁ : (⟨κ, t₁, n₁⟩ : Mark a c) ∉ X) :
    SameClass T (⟨κ, t, n⟩ :: ⟨κ, t₁, n₁⟩ :: X) (⟨κ, t₁, n + n₁⟩ :: X) := by
  obtain ⟨v₀, hv₀, -⟩ := h.exists_erase hm ht
  obtain ⟨w₁, w₂, ws, rfl, hw₁, hw₂, hmark, ⟨hz0, hz1⟩, hX₁⟩ :=
    hv₀.exists_of_cons hm₁ (T.comp_height_mem_Icc κ ht₁)
  obtain ⟨s, L, R, rfl, hmarkN⟩ := hmark.exists_twist
  have ht₁S : t₁ ∈ interior (familyDomain (a := a) (c := c) κ) :=
    T.mem_interior_familyDomain ht₁ ⟨hz0, hz1⟩
  have hN : ∀ N : ℤ, T.IsWordIn 0 T.width 0 T.height (⟨κ, t₁, N⟩ :: X)
      (w₁ ++ (twistSlabs N s L R ++ w₂)) := fun N =>
    IsWordIn.insert_mark (m := ⟨κ, t₁, N⟩) hz0 hz1 hw₁ hw₂ (hmarkN N)
  have hnX : (⟨κ, t₁, n⟩ : Mark a c) ∉ X := fun hmem => hX₁ ⟨κ, t₁, n⟩ hmem rfl
  have hmove := IsWordIn.eventually_move hnX (hN n)
  obtain ⟨g, hgU, hgS, -, -, hgM⟩ := hv₀.exists_good κ finite_empty ht₁S hmove
  have hg : T.IsWordIn 0 T.width 0 T.height (⟨κ, g, n⟩ :: X)
      (w₁ ++ (twistSlabs n s L R ++ w₂)) := hgU
  have hne : (T.comp κ t₁).2.2 ≠ (T.comp κ g).2.2 := hgM _ List.mem_cons_self
  obtain ⟨l₁, hl₁⟩ := (hmarkN 0).exists_isLevelWord
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := hg.exists_split hz0.le hz1.le hl₁ (by
    intro m' hm'
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exact fun h' => hne h'.symm
    · exact hX₁ m' hm')
  have hboth : T.IsWordIn 0 T.width 0 T.height (⟨κ, t₁, n₁⟩ :: ⟨κ, g, n⟩ :: X)
      (u₁ ++ (twistSlabs n₁ s L R ++ u₂)) :=
    IsWordIn.insert_mark (m := ⟨κ, t₁, n₁⟩) hz0 hz1 hu₁ hu₂ (hmarkN n₁)
  have hswap : ∀ m : Mark a c, m ∈ (⟨κ, t₁, n₁⟩ : Mark a c) :: ⟨κ, g, n⟩ :: X ↔
      m ∈ (⟨κ, g, n⟩ : Mark a c) :: ⟨κ, t₁, n₁⟩ :: X := fun m => by
    simp only [List.mem_cons]
    tauto
  have hboth' := hboth.congr_of_mem fun m _ => hswap m
  have hc1 : SameClass T (⟨κ, t, n⟩ :: ⟨κ, t₁, n₁⟩ :: X) (⟨κ, g, n⟩ :: ⟨κ, t₁, n₁⟩ :: X) :=
    sameClass_move hv₀ ht (interior_subset hgS) hm (fun hmem => hgM _ hmem rfl) h hboth'
  refine hc1.trans ?_
  have hdrop : ∀ {a' b' : ℝ} {u : List (Slab RibbonCat.sig)},
      (T.comp κ g).2.2 ∉ Icc a' b' → T.IsWordIn 0 T.width a' b' (⟨κ, g, n⟩ :: X) u →
      T.IsWordIn 0 T.width a' b' X u := fun hout hu' =>
    hu'.congr_of_mem fun m hmI => ⟨fun hmem => (List.mem_cons.1 hmem).resolve_left
      fun h' => hout (by rw [h'] at hmI; exact hmI), fun hmem => List.mem_cons_of_mem _ hmem⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain rfl : u₁ = w₁ := (hdrop (fun hI => absurd hI.2 (not_le.2 hlt)) hu₁).unique hw₁
    obtain rfl : u₂ = twistSlabs n s L R ++ w₂ := (List.append_cancel_left hu).symm
    rw [add_comm n n₁]
    refine ⟨_, _, hboth'.isPath_botWord_topWord, (hN (n₁ + n)).isPath_botWord_topWord, hboth',
      hN (n₁ + n), ?_⟩
    refine (RibbonCat.ofWord_congr (by simp) _ ?_).trans (RibbonCat.ofWord_eq_of_middle
      (x := twistSlabs n₁ s L R ++ twistSlabs n s L R) (x' := twistSlabs (n₁ + n) s L R)
      ?_ (hN (n₁ + n)).isPath_botWord_topWord fun l l' hq hq' =>
        RibbonCat.ofWord_twist_add n₁ n s L R hq hq')
    · have hq := hboth'.isPath_botWord_topWord
      rwa [show u₁ ++ (twistSlabs n₁ s L R ++ (twistSlabs n s L R ++ w₂)) =
        u₁ ++ ((twistSlabs n₁ s L R ++ twistSlabs n s L R) ++ w₂) by simp] at hq
    · have hq := hboth'.isPath_botWord_topWord
      rwa [show u₁ ++ (twistSlabs n₁ s L R ++ (twistSlabs n s L R ++ w₂)) =
        u₁ ++ ((twistSlabs n₁ s L R ++ twistSlabs n s L R) ++ w₂) by simp] at hq
  · obtain rfl : u₂ = w₂ := (hdrop (fun hI => absurd hI.1 (not_le.2 hgt)) hu₂).unique hw₂
    obtain rfl : u₁ = w₁ ++ twistSlabs n s L R := by
      rw [← List.append_assoc] at hu
      exact (List.append_cancel_right hu).symm
    refine ⟨_, _, hboth'.isPath_botWord_topWord, (hN (n + n₁)).isPath_botWord_topWord, hboth',
      hN (n + n₁), ?_⟩
    refine (RibbonCat.ofWord_congr (by simp) _ ?_).trans (RibbonCat.ofWord_eq_of_middle
      (x := twistSlabs n s L R ++ twistSlabs n₁ s L R) (x' := twistSlabs (n + n₁) s L R)
      ?_ (hN (n + n₁)).isPath_botWord_topWord fun l l' hq hq' =>
        RibbonCat.ofWord_twist_add n n₁ s L R hq hq')
    · have hq := hboth'.isPath_botWord_topWord
      rwa [show (w₁ ++ twistSlabs n s L R) ++ (twistSlabs n₁ s L R ++ u₂) =
        w₁ ++ ((twistSlabs n s L R ++ twistSlabs n₁ s L R) ++ u₂) by simp] at hq
    · have hq := hboth'.isPath_botWord_topWord
      rwa [show (w₁ ++ twistSlabs n s L R) ++ (twistSlabs n₁ s L R ++ u₂) =
        w₁ ++ ((twistSlabs n s L R ++ twistSlabs n₁ s L R) ++ u₂) by simp] at hq

/-! ### Sums of multiplicities -/

/-- The sum of the multiplicities on a component does not depend on the order of the marks. -/
private theorem markSum_perm {M M' : List (Mark a c)} (h : M.Perm M') (κ : Fin a ⊕ Fin c) :
    markSum M κ = markSum M' κ :=
  ((h.filter _).map _).sum_eq

/-- The sum of the multiplicities of a system with one more mark. -/
theorem markSum_cons (m : Mark a c) (M : List (Mark a c)) (κ : Fin a ⊕ Fin c) :
    markSum (m :: M) κ = (if m.comp = κ then m.mult else 0) + markSum M κ := by
  unfold markSum
  by_cases h : m.comp = κ <;> simp [h]

/-- The sum of the multiplicities on a component without marks is zero. -/
private theorem markSum_eq_zero {M : List (Mark a c)} {κ : Fin a ⊕ Fin c}
    (h : ∀ m ∈ M, m.comp ≠ κ) : markSum M κ = 0 := by
  unfold markSum
  rw [List.filter_eq_nil_iff.2 fun m hm => by simpa using h m hm]
  rfl

/-! ### The induction on the number of marks -/

/-- A system with a mark of multiplicity zero, or with two marks on one component, has the
morphism of a system with fewer marks and the same sums of multiplicities. The marks `Y` are
not touched. -/
private theorem exists_sameClass_shorter {T : TangleB a c} {M Y : List (Mark a c)}
    (hnd : (M ++ Y).Nodup)
    (hd : ∀ m ∈ M ++ Y, m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (hr : ∃ w, T.IsWordIn 0 T.width 0 T.height (M ++ Y) w)
    (hred : (∃ m ∈ M, m.mult = 0) ∨ ∃ m ∈ M, ∃ m₁ ∈ M, m ≠ m₁ ∧ m.comp = m₁.comp) :
    ∃ M₂ : List (Mark a c), M₂.length < M.length ∧ (M₂ ++ Y).Nodup ∧
      (∀ m ∈ M₂ ++ Y, m.param ∈ familyDomain (a := a) (c := c) m.comp) ∧
      SameClass T (M ++ Y) (M₂ ++ Y) ∧ ∀ κ, markSum M₂ κ = markSum M κ := by
  classical
  obtain ⟨w, hw⟩ := hr
  rcases hred with ⟨m, hm, hmult⟩ | ⟨m, hm, m₁, hm₁, hne, hcomp⟩
  · have hperm : M.Perm (m :: M.erase m) := List.perm_cons_erase hm
    have hperm' : (M ++ Y).Perm (m :: (M.erase m ++ Y)) := hperm.append_right Y
    have hnd' := hperm'.nodup_iff.1 hnd
    rw [List.nodup_cons] at hnd'
    have hw' := hw.congr_of_mem fun m' _ => hperm'.mem_iff
    obtain ⟨w', hw'', he⟩ := hw'.exists_erase hnd'.1 (hd m (List.mem_append_left _ hm))
    obtain rfl := he hmult
    refine ⟨M.erase m, ?_, hnd'.2,
      fun m' hm' => hd m' (hperm'.mem_iff.2 (List.mem_cons_of_mem _ hm')),
      sameClass_of_eq hw hw'', fun κ => ?_⟩
    · rw [List.length_erase_of_mem hm]
      exact Nat.sub_lt (List.length_pos_of_mem hm) Nat.one_pos
    · rw [markSum_perm hperm κ, markSum_cons, hmult]
      simp
  · have hm₁' : m₁ ∈ M.erase m := (List.mem_erase_of_ne (Ne.symm hne)).2 hm₁
    have hperm : M.Perm (m :: m₁ :: (M.erase m).erase m₁) :=
      (List.perm_cons_erase hm).trans ((List.perm_cons_erase hm₁').cons m)
    have hperm' : (M ++ Y).Perm (m :: m₁ :: ((M.erase m).erase m₁ ++ Y)) :=
      hperm.append_right Y
    have hnd' := hperm'.nodup_iff.1 hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd'
    have hw' := hw.congr_of_mem fun m' _ => hperm'.mem_iff
    have hdm := hd m (List.mem_append_left _ hm)
    have hdm₁ := hd m₁ (List.mem_append_left _ hm₁)
    obtain ⟨κ, t, n⟩ := m
    obtain ⟨κ₁, t₁, n₁⟩ := m₁
    obtain rfl : κ = κ₁ := hcomp
    have hmerge := sameClass_merge hw' hdm hdm₁ hnd'.1 hnd'.2.1
    refine ⟨⟨κ, t₁, n + n₁⟩ :: (M.erase ⟨κ, t, n⟩).erase ⟨κ, t₁, n₁⟩, ?_, ?_, ?_,
      (sameClass_of_eq hw hw').trans hmerge, fun κ' => ?_⟩
    · have hlen := hperm.length_eq
      simp only [List.length_cons] at hlen ⊢
      omega
    · refine List.nodup_cons.2 ⟨fun hmem => hnd'.2.1 ?_, hnd'.2.2⟩
      have h1 := hw'.mark_spec (m := ⟨κ, t₁, n₁⟩)
        (List.mem_cons_of_mem _ List.mem_cons_self) hdm₁
      have h2 := h1.2.2 ⟨κ, t₁, n + n₁⟩
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)) rfl
      rwa [h2] at hmem
    · intro m' hm'
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact hdm₁
      · exact hd m' (hperm'.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')))
    · rw [markSum_perm hperm κ', markSum_cons, markSum_cons, markSum_cons]
      split_ifs <;> ring

/-- MARKS, with a part `Y` of the two systems in common: two readable systems of pairwise
different marks at parameters of their components, which agree on `Y` and have the same sums of
multiplicities on every component outside `Y`, give the same morphism. The induction is on the
number of marks outside `Y`. -/
private theorem sameClass_of_markSum_eq {T : TangleB a c} : ∀ (N : ℕ) (M M' Y : List (Mark a c)),
    M.length + M'.length = N → (M ++ Y).Nodup → (M' ++ Y).Nodup →
    (∀ m ∈ M ++ Y, m.param ∈ familyDomain (a := a) (c := c) m.comp) →
    (∀ m ∈ M' ++ Y, m.param ∈ familyDomain (a := a) (c := c) m.comp) →
    (∃ w, T.IsWordIn 0 T.width 0 T.height (M ++ Y) w) →
    (∃ w, T.IsWordIn 0 T.width 0 T.height (M' ++ Y) w) →
    (∀ κ, markSum M κ = markSum M' κ) → SameClass T (M ++ Y) (M' ++ Y) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro M M' Y hN hnd hnd' hd hd' hr hr' hsum
    by_cases hred : (∃ m ∈ M, m.mult = 0) ∨ ∃ m ∈ M, ∃ m₁ ∈ M, m ≠ m₁ ∧ m.comp = m₁.comp
    · obtain ⟨M₂, hlen, hnd₂, hd₂, hcls, hsum₂⟩ := exists_sameClass_shorter hnd hd hr hred
      exact hcls.trans (ih (M₂.length + M'.length) (by omega) M₂ M' Y rfl hnd₂ hnd' hd₂ hd'
        hcls.exists_right hr' fun κ => (hsum₂ κ).trans (hsum κ))
    by_cases hred' : (∃ m ∈ M', m.mult = 0) ∨
        ∃ m ∈ M', ∃ m₁ ∈ M', m ≠ m₁ ∧ m.comp = m₁.comp
    · obtain ⟨M₂, hlen, hnd₂, hd₂, hcls, hsum₂⟩ := exists_sameClass_shorter hnd' hd' hr' hred'
      exact (ih (M.length + M₂.length) (by omega) M M₂ Y rfl hnd hnd₂ hd hd₂ hr
        hcls.exists_right fun κ => (hsum κ).trans (hsum₂ κ).symm).trans hcls.symm
    rw [not_or] at hred hred'
    obtain ⟨hz, hone⟩ := hred
    obtain ⟨hz', hone'⟩ := hred'
    rcases M with _ | ⟨m, X⟩
    · rcases M' with _ | ⟨m', X'⟩
      · obtain ⟨w, hw⟩ := hr
        exact sameClass_of_eq hw hw
      · exfalso
        have h1 : markSum (m' :: X') m'.comp = m'.mult := by
          rw [markSum_cons, if_pos rfl, markSum_eq_zero, add_zero]
          intro m₁ hm₁ hcomp
          have hne : m' ≠ m₁ := fun h' =>
            (List.nodup_cons.1 (List.nodup_append.1 hnd').1).1 (h' ▸ hm₁)
          exact hone' ⟨m', List.mem_cons_self, m₁, List.mem_cons_of_mem _ hm₁, hne, hcomp.symm⟩
        have h2 := hsum m'.comp
        rw [h1] at h2
        exact hz' ⟨m', List.mem_cons_self, h2.symm⟩
    · have hX : ∀ m₁ ∈ X, m₁.comp ≠ m.comp := fun m₁ hm₁ hcomp =>
        hone ⟨m, List.mem_cons_self, m₁, List.mem_cons_of_mem _ hm₁,
          fun h' => (List.nodup_cons.1 (List.nodup_append.1 hnd).1).1 (h' ▸ hm₁), hcomp.symm⟩
      have h1 : markSum (m :: X) m.comp = m.mult := by
        rw [markSum_cons, if_pos rfl, markSum_eq_zero hX, add_zero]
      obtain ⟨m', hm', hcomp'⟩ : ∃ m' ∈ M', m'.comp = m.comp := by
        by_contra hcon
        have h2 := hsum m.comp
        rw [h1, markSum_eq_zero fun m₁ hm₁ hc => hcon ⟨m₁, hm₁, hc⟩] at h2
        exact hz ⟨m, List.mem_cons_self, h2⟩
      have hperm : M'.Perm (m' :: M'.erase m') := List.perm_cons_erase hm'
      have hperm' : (M' ++ Y).Perm (m' :: (M'.erase m' ++ Y)) := hperm.append_right Y
      have hndp := hperm'.nodup_iff.1 hnd'
      rw [List.nodup_cons] at hndp
      have hX' : ∀ m₁ ∈ M'.erase m', m₁.comp ≠ m'.comp := fun m₁ hm₁ hcomp =>
        hone' ⟨m', hm', m₁, List.mem_of_mem_erase hm₁,
          fun h' => hndp.1 (List.mem_append_left _ (h' ▸ hm₁)), hcomp.symm⟩
      have h1' : markSum M' m.comp = m'.mult := by
        rw [markSum_perm hperm, markSum_cons, if_pos hcomp', ← hcomp', markSum_eq_zero hX',
          add_zero]
      have hmult : m'.mult = m.mult := by
        rw [← h1', ← hsum m.comp, h1]
      have hsumX : ∀ κ, markSum X κ = markSum (M'.erase m') κ := by
        intro κ
        have h2 := hsum κ
        rw [markSum_cons, markSum_perm hperm, markSum_cons, hcomp', hmult] at h2
        exact add_left_cancel h2
      obtain ⟨w, hw⟩ := hr
      obtain ⟨w', hw'⟩ := hr'
      have hw'p := hw'.congr_of_mem fun m₁ _ => hperm'.mem_iff
      have hndm := List.nodup_cons.1 hnd
      have hdm := hd m List.mem_cons_self
      have hdm' := hd' m' (List.mem_append_left _ hm')
      obtain ⟨v, hv, -⟩ := IsWordIn.exists_erase (M := X ++ Y) hw hndm.1 hdm
      obtain ⟨v', hv', -⟩ := hw'p.exists_erase hndp.1 hdm'
      obtain ⟨κ, t, n⟩ := m
      obtain ⟨κ', t', n'⟩ := m'
      obtain rfl : κ' = κ := hcomp'
      obtain rfl : n' = n := hmult
      have htS : t ∈ interior (familyDomain (a := a) (c := c) κ') := by
        have h3 := hw.mark_spec (m := ⟨κ', t, n'⟩) List.mem_cons_self hdm
        exact T.mem_interior_familyDomain hdm ⟨h3.1, h3.2.1⟩
      obtain ⟨F, hF, hlev⟩ := hv'.exists_finite_levels
      obtain ⟨g, -, hgS, hgF, ⟨l, hl⟩, hgM⟩ := hv.exists_good κ' hF htS univ_mem
      have hbox := T.comp_mem_of_mem_interior κ' hgS
      have hgM' := (hlev _ ⟨hbox.2.1.le, hbox.2.2.le⟩ hgF).2
      obtain ⟨s, L, R, w₁, w₂, -, hcons⟩ := hv.exists_cons hgS hl hgM
      obtain ⟨s', L', R', w₁', w₂', -, hcons'⟩ := hv'.exists_cons hgS hl hgM'
      have hgm : (⟨κ', g, n'⟩ : Mark a c) ∉ X ++ Y := fun hmem => hgM _ hmem rfl
      have hgm' : (⟨κ', g, n'⟩ : Mark a c) ∉ M'.erase ⟨κ', t', n'⟩ ++ Y :=
        fun hmem => hgM' _ hmem rfl
      have c1 : SameClass T (⟨κ', t, n'⟩ :: (X ++ Y)) (⟨κ', g, n'⟩ :: (X ++ Y)) :=
        sameClass_move hv hdm (interior_subset hgS) hndm.1 hgm hw (hcons n')
      have c2 : SameClass T (⟨κ', t', n'⟩ :: (M'.erase ⟨κ', t', n'⟩ ++ Y))
          (⟨κ', g, n'⟩ :: (M'.erase ⟨κ', t', n'⟩ ++ Y)) :=
        sameClass_move hv' hdm' (interior_subset hgS) hndp.1 hgm' hw'p (hcons' n')
      have hlen : X.length + (M'.erase ⟨κ', t', n'⟩).length < N := by
        have h4 := hperm.length_eq
        simp only [List.length_cons] at h4 hN
        omega
      have c3 := ih _ hlen X (M'.erase ⟨κ', t', n'⟩) (⟨κ', g, n'⟩ :: Y) rfl
        (List.nodup_middle.2 (List.nodup_cons.2 ⟨hgm, hndm.2⟩))
        (List.nodup_middle.2 (List.nodup_cons.2 ⟨hgm', hndp.2⟩))
        (fun m₁ hm₁ => by
          rcases List.mem_cons.1 (List.perm_middle.mem_iff.1 hm₁) with rfl | hm₁
          · exact interior_subset hgS
          · exact hd m₁ (List.mem_cons_of_mem _ hm₁))
        (fun m₁ hm₁ => by
          rcases List.mem_cons.1 (List.perm_middle.mem_iff.1 hm₁) with rfl | hm₁
          · exact interior_subset hgS
          · exact hd' m₁ (hperm'.mem_iff.2 (List.mem_cons_of_mem _ hm₁)))
        ⟨_, (hcons n').congr_of_mem fun m₁ _ => List.perm_middle.mem_iff.symm⟩
        ⟨_, (hcons' n').congr_of_mem fun m₁ _ => List.perm_middle.mem_iff.symm⟩ hsumX
      exact ((c1.congr_right fun m₁ => List.perm_middle.mem_iff.symm).trans c3).trans
        (((c2.congr_right fun m₁ => List.perm_middle.mem_iff.symm).symm).congr_right
          fun m₁ => hperm'.mem_iff.symm)

/-! ### The theorem -/

/-- MARKS. Two systems of pairwise different marks on one tangle, at parameters of their
components, with the same sum of multiplicities on every component give the same morphism of
the ribbon category. -/
theorem IsWordIn.ofWord_eq_of_markSum_eq {T : TangleB a c} {M M' : List (Mark a c)}
    {w w' : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M w)
    (h' : T.IsWordIn 0 T.width 0 T.height M' w') (hM : M.Nodup) (hM' : M'.Nodup)
    (hd : ∀ m ∈ M, m.param ∈ familyDomain m.comp)
    (hd' : ∀ m ∈ M', m.param ∈ familyDomain m.comp)
    (hsum : ∀ κ, markSum M κ = markSum M' κ)
    (hp : IsPath T.botWord w T.topWord) (hp' : IsPath T.botWord w' T.topWord) :
    RibbonCat.ofWord w hp = RibbonCat.ofWord w' hp' := by
  have key := sameClass_of_markSum_eq (T := T) (M.length + M'.length) M M' [] rfl
    (by rwa [List.append_nil]) (by rwa [List.append_nil]) (by rwa [List.append_nil])
    (by rwa [List.append_nil]) ⟨w, by rwa [List.append_nil]⟩ ⟨w', by rwa [List.append_nil]⟩ hsum
  rw [List.append_nil, List.append_nil] at key
  exact key.ofWord_eq h h' hp hp'

/-! ### Existence of marks -/

/-- A readable system of marks can be extended by a mark of any multiplicity on any component,
at a parameter of the component, different from the marks of the system. -/
theorem IsWordIn.exists_cons_mark {T : TangleB a c} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M w)
    (κ : Fin a ⊕ Fin c) (n : ℤ) :
    ∃ t ∈ familyDomain (a := a) (c := c) κ, (⟨κ, t, n⟩ : Mark a c) ∉ M ∧
      ∃ w', T.IsWordIn 0 T.width 0 T.height (⟨κ, t, n⟩ :: M) w' := by
  have h₀ : (1 / 2 : ℝ) ∈ interior (familyDomain (a := a) (c := c) κ) := by
    rcases κ with i | j
    · show (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1)
      rw [interior_Icc]
      constructor <;> norm_num
    · show (1 / 2 : ℝ) ∈ interior (univ : Set ℝ)
      rw [interior_univ]
      exact mem_univ _
  obtain ⟨t, -, htS, -, ⟨l, hl⟩, htM⟩ := h.exists_good κ finite_empty h₀ univ_mem
  obtain ⟨s, L, R, w₁, w₂, -, hcons⟩ := h.exists_cons htS hl htM
  exact ⟨t, interior_subset htS, fun hmem => htM _ hmem rfl, _, hcons n⟩

/-- A diagram with a word carries a readable system of pairwise different marks, at parameters
of the components, with prescribed sums of multiplicities on the components. -/
theorem IsMorseWord.exists_marks {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) (f : Fin a ⊕ Fin c → ℤ) :
    ∃ (M : List (Mark a c)) (w' : List (Slab RibbonCat.sig)), M.Nodup ∧
      (∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp) ∧
      (∀ κ, markSum M κ = f κ) ∧ T.IsWordIn 0 T.width 0 T.height M w' := by
  classical
  have key : ∀ ks : List (Fin a ⊕ Fin c), ks.Nodup →
      ∃ (M : List (Mark a c)) (w' : List (Slab RibbonCat.sig)), M.Nodup ∧
        (∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp) ∧
        (∀ κ, markSum M κ = if κ ∈ ks then f κ else 0) ∧
        T.IsWordIn 0 T.width 0 T.height M w' := by
    intro ks
    induction ks with
    | nil =>
      intro _
      exact ⟨[], w, List.nodup_nil, fun m hm => absurd hm List.not_mem_nil,
        fun κ => by simp [markSum], h⟩
    | cons κ ks ih =>
      intro hks
      rw [List.nodup_cons] at hks
      obtain ⟨M, w', hM, hd, hsum, hw'⟩ := ih hks.2
      obtain ⟨t, ht, htM, w'', hw''⟩ := hw'.exists_cons_mark κ (f κ)
      refine ⟨⟨κ, t, f κ⟩ :: M, w'', List.nodup_cons.2 ⟨htM, hM⟩, fun m hm => ?_, fun κ' => ?_,
        hw''⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact ht
        · exact hd m hm
      · rw [markSum_cons, hsum κ']
        by_cases hκ : κ = κ'
        · subst hκ
          simp [hks.1]
        · have hκ' : ¬ κ' = κ := fun e => hκ e.symm
          simp [hκ, hκ']
  obtain ⟨M, w', hM, hd, hsum, hw'⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨M, w', hM, hd, fun κ => by simp [hsum κ], hw'⟩

end TangleB
