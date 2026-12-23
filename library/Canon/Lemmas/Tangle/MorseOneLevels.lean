/-
The level structure of a tangle whose word is empty or one slab: the tangle has at most one
node, every point with a horizontal velocity and every double point of the diagram lies over
the node, and there are no closed components.
-/
import Canon.Lemmas.Tangle.MorseOne
import Canon.Lemmas.Tangle.MorseWordBasic
import Canon.Lemmas.Tangle.LevelWords

/-!
# The level structure of a tangle whose word has at most one slab

A tangle whose diagram reads as the empty word or as one slab has the level structure
`TangleB.IsOneNode` of a tangle with at most one node.

* `TangleB.IsMorseWord.isOneNode_nil`, `TangleB.IsMorseWord.exists_isLevelWord_zero`,
  `TangleB.IsMorseWord.exists_isOneNode`: the level structure is read off the word.
* `TangleB.IsOneNode.proj_eq_of_snd_snd_eq_zero`: a point with a horizontal velocity lies over
  the node, which is a cup or a cap.
* `TangleB.IsOneNode.eq_or_proj_eq`: two points over one point of the plane lie over the node,
  which is a crossing.
* `TangleB.IsOneNode.eq_zero`: there are no closed components.
* `TangleB.IsOneNode.proj_arc_eq_of_deriv_eq_zero`, `TangleB.IsOneNode.arc_eq_or_proj_eq`: the
  same two facts for the parameters of the arcs of a tangle without closed components.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- The height of a point of a tangle lies between `0` and the height of the box. -/
private theorem snd_snd_mem_Icc_of_mem_jets (T : TangleB a c)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) : j.1.2.2 ∈ Icc (0 : ℝ) T.height := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · exact T.arc_snd_snd_mem_Icc i ht
  · exact ⟨(T.circle_snd_snd_mem_Ioo k t).1.le, (T.circle_snd_snd_mem_Ioo k t).2.le⟩

/-- Without marks every item is one slab, so the word of a window has as many slabs as there
are levels with an item. -/
private theorem length_flatten_of_forall₂ {T : TangleB a c} {x₀ x₁ : ℝ} {zs : List ℝ}
    {ws : List (List (Slab RibbonCat.sig))} (h : List.Forall₂ (T.IsItemAt x₀ x₁ []) zs ws) :
    ws.flatten.length = zs.length := by
  induction h with
  | nil => rfl
  | cons hitem _ ih =>
    obtain ⟨s, -, rfl⟩ := isItemAt_nil_iff.1 hitem
    simp [ih]

/-- A tangle with the empty word has the level structure of a tangle without node: its bottom
level reads as strands, no point of the tangle lies over the right side of the box, and every
other level is regular. -/
theorem IsMorseWord.isOneNode_nil {T : TangleB a c} (h : T.IsMorseWord []) {l : List Bool}
    (hl : T.IsLevelWord 0 T.width 0 l) : T.IsOneNode 0 T.width l [] none := by
  obtain ⟨zs, ws, -, -, hitems, hw, hreg⟩ := h
  have hzs : zs = [] := by
    have hlen := length_flatten_of_forall₂ hitems
    rw [← hw] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  subst hzs
  refine ⟨⟨le_refl 0, T.height_pos.le⟩, fun hne => absurd rfl hne, hl.2, ?_, ?_, ?_⟩
  · refine ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, ?_⟩, List.Pairwise.nil,
      fun j hj => absurd hj List.not_mem_nil, rfl⟩
    rintro ⟨-, -, h1, h2⟩
    exact absurd h1 (lt_asymm h2)
  · intro j hj hq
    exact (T.fst_mem_Ioo_of_mem_jets hj).2.ne (congrArg Prod.fst hq)
  · intro z hz _
    exact (hreg z hz List.not_mem_nil).1

/-- A tangle with the empty word has a regular bottom level. -/
theorem IsMorseWord.exists_isLevelWord_zero {T : TangleB a c} (h : T.IsMorseWord []) :
    ∃ l, T.IsLevelWord 0 T.width 0 l := by
  obtain ⟨zs, ws, -, hz, -, -, hreg⟩ := h
  exact (hreg 0 ⟨le_refl 0, T.height_pos.le⟩ fun h0 => lt_irrefl 0 (hz 0 h0).1).1

/-- A tangle whose word is one slab has the level structure of a tangle with one node, of the
kind of the generator of the slab, between the strands on the left and on the right of the
slab. -/
theorem IsMorseWord.exists_isOneNode {T : TangleB a c} {s : Slab RibbonCat.sig}
    (h : T.IsMorseWord [s]) : ∃ z₀ x₀, T.IsOneNode z₀ x₀ s.left s.right (some s.gen) := by
  obtain ⟨zs, ws, -, hz, hitems, hw, hreg⟩ := h
  have hlen := length_flatten_of_forall₂ hitems
  rw [← hw] at hlen
  obtain ⟨z₀, rfl⟩ := List.length_eq_one_iff.1 hlen.symm
  cases hitems with
  | cons hitem htail =>
    cases htail
    obtain ⟨s', hlayer, rfl⟩ := isItemAt_nil_iff.1 hitem
    have hs : s = s' := by simpa using hw
    subst hs
    obtain ⟨-, x₀, -, -, hnode, hL, hR⟩ := hlayer
    have hz₀ := hz z₀ (List.mem_singleton_self z₀)
    exact ⟨z₀, x₀, ⟨hz₀.1.le, hz₀.2.le⟩, fun _ => hz₀, hL, hR, hnode,
      fun z hzI hne => (hreg z hzI (by simpa using hne)).1⟩

/-- In a tangle with at most one node, a point where the velocity is horizontal lies over the
node, and the node is a cup or a cap. -/
theorem IsOneNode.proj_eq_of_snd_snd_eq_zero {T : TangleB a c} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (h0 : j.2.2.2 = 0) :
    proj j.1 = (x₀, z₀) ∧ ∃ s, g = some (.cup s) ∨ g = some (.cap s) := by
  have hx := T.fst_mem_Ioo_of_mem_jets hj
  have hzI := T.snd_snd_mem_Icc_of_mem_jets hj
  have hz : j.1.2.2 = z₀ := by
    by_contra hne
    obtain ⟨l, -, js, hmem, -, hreg, -⟩ := h.regular _ hzI hne
    exact hreg j ((hmem j).2 ⟨hj, rfl, hx.1, hx.2⟩) h0
  have hx0 : j.1.1 = x₀ := by
    rcases lt_trichotomy j.1.1 x₀ with hlt | heq | hgt
    · obtain ⟨js, hmem, -, hreg, -⟩ := h.left
      exact absurd h0 (hreg j ((hmem j).2 ⟨hj, hz, hx.1, hlt⟩))
    · exact heq
    · obtain ⟨js, hmem, -, hreg, -⟩ := h.right
      exact absurd h0 (hreg j ((hmem j).2 ⟨hj, hz, hgt, hx.2⟩))
  have hq : proj j.1 = (x₀, z₀) := Prod.ext hx0 hz
  refine ⟨hq, ?_⟩
  have hnode := h.node
  match g, hnode with
  | none, hnode => exact absurd hq (hnode j hj)
  | some (.box b), hnode =>
    obtain ⟨j₁, hj₁, j₂, hj₂, -, -, -, hall, h1, h2, -⟩ := hnode
    rcases hall j hj hq with e | e
    · rw [T.jets_ext hj hj₁ e] at h0
      exact absurd h0 h1
    · rw [T.jets_ext hj hj₂ e] at h0
      exact absurd h0 h2
  | some (.cup s), _ => exact ⟨s, Or.inl rfl⟩
  | some (.cap s), _ => exact ⟨s, Or.inr rfl⟩

/-- In a tangle with at most one node, two distinct points over the same point of the plane lie
over the node, and the node is a crossing. -/
theorem IsOneNode.eq_or_proj_eq {T : TangleB a c} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g)
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hj' : j' ∈ T.jets)
    (hp : proj j.1 = proj j'.1) :
    j.1 = j'.1 ∨ (proj j.1 = (x₀, z₀) ∧ ∃ b, g = some (.box b)) := by
  have hp' : (j.1.1, j.1.2.2) = (j'.1.1, j'.1.2.2) := hp
  have hpx : j.1.1 = j'.1.1 := (Prod.mk.inj hp').1
  have hpz : j.1.2.2 = j'.1.2.2 := (Prod.mk.inj hp').2
  have hx := T.fst_mem_Ioo_of_mem_jets hj
  have hx' := T.fst_mem_Ioo_of_mem_jets hj'
  have hzI := T.snd_snd_mem_Icc_of_mem_jets hj
  have key : ∀ {js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))},
      js.Pairwise (fun j j' => j.1.1 < j'.1.1) → j ∈ js → j' ∈ js → j.1 = j'.1 := by
    intro js hpw hm hm'
    by_contra hne
    exact fst_ne_of_pairwise_fst_lt hpw hm hm' (fun e => hne (congrArg Prod.fst e)) hpx
  by_cases hz : j.1.2.2 = z₀
  · rcases lt_trichotomy j.1.1 x₀ with hlt | heq | hgt
    · obtain ⟨js, hmem, hpw, -, -⟩ := h.left
      exact Or.inl (key hpw ((hmem j).2 ⟨hj, hz, hx.1, hlt⟩)
        ((hmem j').2 ⟨hj', hpz ▸ hz, hx'.1, hpx ▸ hlt⟩))
    · have hq : proj j.1 = (x₀, z₀) := Prod.ext heq hz
      have hnode := h.node
      match g, hnode with
      | none, hnode => exact absurd hq (hnode j hj)
      | some (.box b), _ => exact Or.inr ⟨hq, b, rfl⟩
      | some (.cup s), hnode =>
        obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hnode
        exact Or.inl ((hall j hj hq).trans (hall j' hj' (hp ▸ hq)).symm)
      | some (.cap s), hnode =>
        obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hnode
        exact Or.inl ((hall j hj hq).trans (hall j' hj' (hp ▸ hq)).symm)
    · obtain ⟨js, hmem, hpw, -, -⟩ := h.right
      exact Or.inl (key hpw ((hmem j).2 ⟨hj, hz, hgt, hx.2⟩)
        ((hmem j').2 ⟨hj', hpz ▸ hz, hpx ▸ hgt, hx'.2⟩))
  · obtain ⟨l, -, js, hmem, hpw, -, -⟩ := h.regular _ hzI hz
    exact Or.inl (key hpw ((hmem j).2 ⟨hj, rfl, hx.1, hx.2⟩)
      ((hmem j').2 ⟨hj', hpz.symm, hx'.1, hx'.2⟩))

/-- A tangle with at most one node has no closed components. -/
theorem IsOneNode.eq_zero {T : TangleB a c} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g) : c = 0 := by
  by_contra hc
  let k : Fin c := ⟨0, Nat.pos_of_ne_zero hc⟩
  let f : ℝ → ℝ := fun t => (T.circle k t).2.2
  have hcont : Continuous f := (T.circle_contDiff k).continuous.snd.snd
  have hfract : ∀ t, f t = f (Int.fract t) := fun t => by
    change (T.circle k t).2.2 = (T.circle k (Int.fract t)).2.2
    rw [T.circle_fract]
  have hjet : ∀ t, (T.circle k t, deriv (T.circle k) t) ∈ T.jets := fun t => Or.inr ⟨k, t, rfl⟩
  have hderiv : ∀ t, (deriv (T.circle k) t).2.2 = deriv f t :=
    fun t => (T.deriv_comp_height (Sum.inr k) t).symm
  have hcrit : ∀ t, deriv f t = 0 → f t = z₀ := fun t ht =>
    congrArg Prod.snd (h.proj_eq_of_snd_snd_eq_zero (hjet t) ((hderiv t).trans ht)).1
  obtain ⟨tM, -, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    hcont.continuousOn
  obtain ⟨tm, -, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hcont.continuousOn
  have hMg : ∀ t, f t ≤ f tM := fun t => by
    rw [hfract t]
    exact hM ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hmg : ∀ t, f tm ≤ f t := fun t => by
    rw [hfract t]
    exact hm ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hdM : deriv f tM = 0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hMg)
  have hdm : deriv f tm = 0 := IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hmg)
  have hconst : ∀ t, f t = z₀ := fun t =>
    le_antisymm ((hMg t).trans (hcrit tM hdM).le) ((hcrit tm hdm).ge.trans (hmg t))
  have hd0 : ∀ t, deriv f t = 0 := fun t => by
    rw [show f = fun _ => z₀ from funext hconst, deriv_const]
  have hover := fun t => h.proj_eq_of_snd_snd_eq_zero (hjet t) ((hderiv t).trans (hd0 t))
  obtain ⟨s, hg⟩ := (hover 0).2
  have huniq : ∃ P, ∀ j ∈ T.jets, proj j.1 = (x₀, z₀) → j.1 = P := by
    have hnode := h.node
    rcases hg with rfl | rfl
    · obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hnode
      exact ⟨_, hall⟩
    · obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hnode
      exact ⟨_, hall⟩
  obtain ⟨P, hP⟩ := huniq
  have e : T.circle k 0 = T.circle k (1 / 2) :=
    (hP _ (hjet 0) (hover 0).1).trans (hP _ (hjet (1 / 2)) (hover (1 / 2)).1).symm
  have h2 := (T.circle_injective k k 0 ⟨le_refl 0, one_pos⟩ (1 / 2)
    ⟨by norm_num, by norm_num⟩ e).2
  norm_num at h2

/-- In a tangle with at most one node and no closed components, a parameter of an arc at which
the velocity is horizontal gives the point over the node, and the node is a cup or a cap. -/
theorem IsOneNode.proj_arc_eq_of_deriv_eq_zero {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g) {i : Fin a} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h0 : (deriv (T.arc i) t).2.2 = 0) :
    proj (T.arc i t) = (x₀, z₀) ∧ ∃ s, g = some (.cup s) ∨ g = some (.cap s) :=
  h.proj_eq_of_snd_snd_eq_zero (j := (T.arc i t, deriv (T.arc i) t))
    (Or.inl ⟨i, t, ht, rfl⟩) h0

/-- In a tangle with at most one node and no closed components, two parameters of arcs that
give points over the same point of the plane coincide, or the points lie over the node and the
node is a crossing. -/
theorem IsOneNode.arc_eq_or_proj_eq {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g) {i j : Fin a} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hp : proj (T.arc i t) = proj (T.arc j t')) :
    (i = j ∧ t = t') ∨ (proj (T.arc i t) = (x₀, z₀) ∧ ∃ b, g = some (.box b)) := by
  rcases h.eq_or_proj_eq (j := (T.arc i t, deriv (T.arc i) t))
    (j' := (T.arc j t', deriv (T.arc j) t')) (Or.inl ⟨i, t, ht, rfl⟩)
    (Or.inl ⟨j, t', ht', rfl⟩) hp with e | e
  · exact Or.inl (T.arc_injective i j t ht t' ht' e)
  · exact Or.inr e

end TangleB
