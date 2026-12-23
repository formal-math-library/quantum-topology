/-
The extension of homeomorphisms between Jordan curves to cells, in two systems of cells.
-/
import Canon.Lemmas.Jordan.Schoenflies
import Canon.Lemmas.PlanarSpace.CellSystem
import Canon.Lemmas.PlanarSpace.CurveTheorem

/-!
# Extension of homeomorphisms to cells

The proof of the Schoenflies theorem by back-and-forth subdivision works for two arbitrary systems
of cells (`Jordan.IsCellSystem`), in two metric spaces: if the cells of both systems can be cut into
small cells, a homeomorphism between a curve of the first system and a curve of the second extends
to a homeomorphism between their cells (`Jordan.IsCellSystem.exists_homeomorph`).

The homeomorphism is the limit of *pairings* (`Jordan.IsPairingOf`): decompositions of the two cells
whose curves correspond to each other under a homeomorphism of their unions.
-/

open Set Metric Filter Topology

namespace Jordan

/-! ### Unions of lists -/

/-- The union of the sets of a list. -/
def listUnion {E : Type*} (l : List (Set E)) : Set E := ⋃ K ∈ l, K

section ListUnion

variable {E : Type*}

/-- A point lies in the union of a list if and only if it lies in one of its members. -/
theorem mem_listUnion {l : List (Set E)} {x : E} : x ∈ listUnion l ↔ ∃ K ∈ l, x ∈ K := by
  simp only [listUnion, mem_iUnion, exists_prop]

/-- The members of a list lie in its union. -/
theorem subset_listUnion {l : List (Set E)} {K : Set E} (hK : K ∈ l) : K ⊆ listUnion l :=
  fun _ hx => mem_listUnion.2 ⟨K, hK, hx⟩

/-- The union of a list with one more member. -/
theorem listUnion_cons (K : Set E) (l : List (Set E)) :
    listUnion (K :: l) = K ∪ listUnion l := by
  ext x; simp [mem_listUnion]

/-- The union of two lists, one after the other. -/
theorem listUnion_append (l₁ l₂ : List (Set E)) :
    listUnion (l₁ ++ l₂) = listUnion l₁ ∪ listUnion l₂ := by
  ext x
  simp only [mem_listUnion, List.mem_append, mem_union]
  constructor
  · rintro ⟨K, hK | hK, hx⟩
    · exact Or.inl ⟨K, hK, hx⟩
    · exact Or.inr ⟨K, hK, hx⟩
  · rintro (⟨K, hK, hx⟩ | ⟨K, hK, hx⟩)
    · exact ⟨K, Or.inl hK, hx⟩
    · exact ⟨K, Or.inr hK, hx⟩

/-- The union of a list of compact sets is compact. -/
theorem isCompact_listUnion [TopologicalSpace E] {l : List (Set E)} (h : ∀ K ∈ l, IsCompact K) :
    IsCompact (listUnion l) :=
  (List.finite_toSet l).isCompact_biUnion h

end ListUnion

/-! ### Decompositions and their curves -/

section Decomposition

variable {E : Type*} [TopologicalSpace E] {𝒥 : Set E → Prop} {ins : Set E → Set E} {J : Set E}

omit [TopologicalSpace E] in
/-- In a decomposition, the inside of a cell does not meet the cell of another member. -/
theorem IsDecompositionOf.disjoint_ins_cell {l₁ l₂ : List (Set E)} {K K' : Set E}
    (h : IsDecompositionOf 𝒥 ins J (l₁ ++ K :: l₂)) (hK' : K' ∈ l₁ ++ l₂) :
    Disjoint (ins K) (ins K' ∪ K') := by
  obtain ⟨-, -, h3⟩ := h
  rw [List.pairwise_append, List.pairwise_cons] at h3
  rcases List.mem_append.1 hK' with hK' | hK'
  · exact (h3.2.2 K' hK' K (List.mem_cons_self ..)).2
  · exact (h3.2.1.1 K' hK').1

/-- In a decomposition, the inside of a cell does not meet any of the curves. -/
theorem IsDecompositionOf.disjoint_ins_listUnion (hS : IsCellSystem 𝒥 ins) {l₁ l₂ : List (Set E)}
    {K : Set E} (h : IsDecompositionOf 𝒥 ins J (l₁ ++ K :: l₂)) :
    Disjoint (ins K) (listUnion (l₁ ++ K :: l₂)) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨K', hK', hxK'⟩ := mem_listUnion.1 hx'
  rw [List.mem_append, List.mem_cons] at hK'
  rcases hK' with hK' | rfl | hK'
  · exact (h.disjoint_ins_cell (List.mem_append.2 (Or.inl hK'))).le_bot ⟨hx, Or.inr hxK'⟩
  · exact (hS.disjoint (h.1 K' (by simp))).le_bot ⟨hx, hxK'⟩
  · exact (h.disjoint_ins_cell (List.mem_append.2 (Or.inr hK'))).le_bot ⟨hx, Or.inr hxK'⟩

/-- The curve `J` lies on the curves of any decomposition of its cell. -/
theorem IsDecompositionOf.subset_listUnion (hS : IsCellSystem 𝒥 ins) {l : List (Set E)}
    (h : IsDecompositionOf 𝒥 ins J l) (hJ : 𝒥 J) : J ⊆ listUnion l := by
  intro x hx
  have hx' : x ∈ ⋃ K ∈ l, (ins K ∪ K) := by rw [h.2.1]; exact Or.inr hx
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨K, hK, hxK⟩ := hx'
  rcases hxK with hxK | hxK
  · exfalso
    have : ins K ⊆ ins J :=
      hS.subset_of_isOpen hJ (hS.isOpen (h.1 K hK)) (subset_union_left.trans (h.cell_subset hK))
    exact (hS.disjoint hJ).le_bot ⟨this hxK, hx⟩
  · exact mem_listUnion.2 ⟨K, hK, hxK⟩

end Decomposition

/-- A Jordan curve in a topological space is not empty. -/
theorem IsJordanCurve.nonempty_of_range {E : Type*} [TopologicalSpace E] {J : Set E}
    (hJ : IsJordanCurve J) : J.Nonempty := by
  obtain ⟨γ, -, -, rfl⟩ := hJ
  exact range_nonempty γ

/-! ### Pairings -/

/-- A list of pairs of curves is a *pairing* of the cells of `J` and `J'` along the map `h₀` if the
first members bound a decomposition of the cell of `J`, the second members bound a decomposition of
the cell of `J'`, and some map that is continuous and injective on the union of the first members
and agrees with `h₀` on `J` maps each first member onto the corresponding second member. -/
def IsPairingOf {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (𝒥 : Set E → Prop)
    (ins : Set E → Set E) (𝒥' : Set F → Prop) (ins' : Set F → Set F) (J : Set E) (J' : Set F)
    (h₀ : E → F) (l : List (Set E × Set F)) : Prop :=
  𝒥 J ∧ 𝒥' J' ∧ IsDecompositionOf 𝒥 ins J (l.map Prod.fst) ∧
    IsDecompositionOf 𝒥' ins' J' (l.map Prod.snd) ∧
    ∃ h : E → F, ContinuousOn h (listUnion (l.map Prod.fst)) ∧
      InjOn h (listUnion (l.map Prod.fst)) ∧ (∀ c ∈ l, h '' c.1 = c.2) ∧ EqOn h h₀ J

section Pairing

variable {E F : Type*} {𝒥 : Set E → Prop} {ins : Set E → Set E} {𝒥' : Set F → Prop}
  {ins' : Set F → Set F} {J : Set E} {J' : Set F} {h₀ : E → F}

/-- The map of a pairing sends the union of the first members onto the union of the second. -/
theorem image_listUnion_map {l : List (Set E × Set F)} {h : E → F}
    (himg : ∀ c ∈ l, h '' c.1 = c.2) :
    h '' listUnion (l.map Prod.fst) = listUnion (l.map Prod.snd) := by
  ext y
  simp only [mem_image, mem_listUnion, List.mem_map]
  constructor
  · rintro ⟨x, ⟨_, ⟨c, hc, rfl⟩, hx⟩, rfl⟩
    exact ⟨c.2, ⟨c, hc, rfl⟩, by rw [← himg c hc]; exact mem_image_of_mem h hx⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, hy⟩
    rw [← himg c hc] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨c.1, ⟨c, hc, rfl⟩, hx⟩, rfl⟩

section Topological

variable [TopologicalSpace E] [TopologicalSpace F]

/-- The pairing with one pair. -/
theorem isPairingOf_singleton (hJ : 𝒥 J) (hJ' : 𝒥' J') (hc : ContinuousOn h₀ J)
    (hinj : InjOn h₀ J) (himg : h₀ '' J = J') :
    IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ [(J, J')] := by
  have hU : listUnion ([(J, J')].map Prod.fst) = J := by
    ext x; simp [mem_listUnion]
  refine ⟨hJ, hJ', isDecompositionOf_singleton hJ, isDecompositionOf_singleton hJ', h₀, ?_, ?_, ?_,
    fun x _ => rfl⟩
  · rwa [hU]
  · rwa [hU]
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact himg

/-- **Answering a crosscut.** If a cell of a pairing is cut along a crosscut, the partner cell
has a crosscut such that the four new cells, paired in the obvious way, give a pairing again. -/
theorem IsPairingOf.cut [T2Space E] (hE : IsCellSystem 𝒥 ins) (hF : IsCellSystem 𝒥' ins')
    {l₁ l₂ : List (Set E × Set F)} {K K₁ K₂ L : Set E} {K' : Set F} {p q : E}
    (h : IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ (l₁ ++ (K, K') :: l₂)) (hc : IsCutOf ins K K₁ K₂ L p q) :
    ∃ (K₁' K₂' L' : Set F) (p' q' : F), IsCutOf ins' K' K₁' K₂' L' p' q' ∧
      IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ (l₁ ++ (K₁ ∪ L, K₁' ∪ L') :: (K₂ ∪ L, K₂' ∪ L') :: l₂) := by
  classical
  obtain ⟨hJ, hJ', hd, hd', h, hcont, hinj, himg, hh₀⟩ := h
  have himgΓ := image_listUnion_map himg
  simp only [List.map_append, List.map_cons] at hd hd' hcont hinj himgΓ
  set Γ := listUnion (l₁.map Prod.fst ++ K :: l₂.map Prod.fst) with hΓ
  set Γ' := listUnion (l₁.map Prod.snd ++ K' :: l₂.map Prod.snd) with hΓ'
  have hKΓ : K ⊆ Γ := subset_listUnion (by simp)
  have hK' : h '' K = K' := himg (K, K') (by simp)
  have hK'J : 𝒥' K' := hd'.1 K' (by simp)
  have hpK : p ∈ K := hc.left_mem
  have hqK : q ∈ K := hc.right_mem
  have hK₁Γ : K₁ ⊆ Γ := hc.left_subset.trans hKΓ
  have hK₂Γ : K₂ ⊆ Γ := hc.right_subset.trans hKΓ
  have hpq' : h p ≠ h q := fun heq => hc.arc.ne (hinj (hKΓ hpK) (hKΓ hqK) heq)
  have hp'K' : h p ∈ K' := hK' ▸ mem_image_of_mem h hpK
  have hq'K' : h q ∈ K' := hK' ▸ mem_image_of_mem h hqK
  obtain ⟨L', hL', hL'sub⟩ := hF.exists_crosscut hK'J hp'K' hq'K' hpq'
  have hc' : IsCutOf ins' K' (h '' K₁) (h '' K₂) L' (h p) (h q) := by
    refine ⟨hc.left.image (hcont.mono hK₁Γ) (hinj.mono hK₁Γ),
      hc.right.image (hcont.mono hK₂Γ) (hinj.mono hK₂Γ), ?_, ?_, hL', hL'sub⟩
    · rw [← image_union, hc.union_eq, hK']
    · rw [← hinj.image_inter hK₁Γ hK₂Γ, hc.inter_eq, image_pair]
  obtain ⟨g, hgc, hginj, hgimg, hgp, hgq⟩ := hc.arc.exists_map hL'
  -- the crosscut meets the old curves in its end points only
  have hLΓ : ∀ z ∈ L, z ∈ Γ → z = p ∨ z = q := by
    intro z hzL hzΓ
    by_contra hcon
    have hz : z ∈ ins K := hc.arc_sdiff_subset ⟨hzL, fun h' => hcon (by simpa using h')⟩
    exact (hd.disjoint_ins_listUnion hE).le_bot ⟨hz, hzΓ⟩
  have hnew : ∀ z ∈ Γ, (if z ∈ L then g z else h z) = h z := by
    intro z hz
    split_ifs with hzL
    · rcases hLΓ z hzL hz with rfl | rfl
      · exact hgp
      · exact hgq
    · rfl
  have hginside : ∀ y ∈ L, y ∉ Γ → g y ∈ ins' K' := by
    intro y hyL hyΓ
    refine hc'.arc_sdiff_subset ⟨hgimg ▸ mem_image_of_mem g hyL, ?_⟩
    rintro (h' | h')
    · rw [← hgp] at h'
      exact hyΓ (hginj hyL hc.arc.left_mem h' ▸ hKΓ hpK)
    · rw [mem_singleton_iff, ← hgq] at h'
      exact hyΓ (hginj hyL hc.arc.right_mem h' ▸ hKΓ hqK)
  have hhΓ' : ∀ x ∈ Γ, h x ∈ Γ' := fun x hx => himgΓ ▸ mem_image_of_mem h hx
  have hΓnew : listUnion (l₁.map Prod.fst ++ (K₁ ∪ L) :: (K₂ ∪ L) :: l₂.map Prod.fst) = Γ ∪ L := by
    rw [hΓ]
    simp only [listUnion_append, listUnion_cons]
    rw [← hc.union_eq]
    ext x
    simp only [mem_union]
    tauto
  have hΓclosed : IsClosed Γ := by
    refine (isCompact_listUnion fun K'' hK'' => ?_).isClosed
    exact isCompact_of_isJordanCurve (hE.isJordanCurve (hd.1 K'' hK''))
  refine ⟨h '' K₁, h '' K₂, L', h p, h q, hc', hJ, hJ', ?_, ?_,
    fun z => if z ∈ L then g z else h z, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons]
    exact hd.cut hE hc
  · simp only [List.map_append, List.map_cons]
    exact hd'.cut hF hc'
  · simp only [List.map_append, List.map_cons]
    rw [hΓnew]
    exact (hcont.congr hnew).union_of_isClosed (hgc.congr fun z hz => if_pos hz) hΓclosed
      hc.arc.isCompact.isClosed
  · simp only [List.map_append, List.map_cons]
    rw [hΓnew]
    have key : ∀ x ∈ Γ ∪ L, (x ∈ Γ ∧ (if x ∈ L then g x else h x) = h x) ∨
        (x ∈ L ∧ x ∉ Γ ∧ (if x ∈ L then g x else h x) = g x) := by
      intro x hx
      by_cases hxΓ : x ∈ Γ
      · exact Or.inl ⟨hxΓ, hnew x hxΓ⟩
      · have hxL : x ∈ L := hx.resolve_left hxΓ
        exact Or.inr ⟨hxL, hxΓ, if_pos hxL⟩
    intro x hx y hy hxy
    simp only at hxy
    rcases key x hx with ⟨hxΓ, ex⟩ | ⟨hxL, hxΓ, ex⟩ <;>
      rcases key y hy with ⟨hyΓ, ey⟩ | ⟨hyL, hyΓ, ey⟩
    · rw [ex, ey] at hxy
      exact hinj hxΓ hyΓ hxy
    · rw [ex, ey] at hxy
      exact absurd ((hd'.disjoint_ins_listUnion hF).le_bot
        ⟨hginside y hyL hyΓ, hxy ▸ hhΓ' x hxΓ⟩) id
    · rw [ex, ey] at hxy
      exact absurd ((hd'.disjoint_ins_listUnion hF).le_bot
        ⟨hginside x hxL hxΓ, hxy ▸ hhΓ' y hyΓ⟩) id
    · rw [ex, ey] at hxy
      exact hginj hxL hyL hxy
  · have hold : ∀ c ∈ l₁ ++ l₂, (fun z => if z ∈ L then g z else h z) '' c.1 = c.2 := by
      intro c hc
      have hcl : c ∈ l₁ ++ (K, K') :: l₂ := by
        rw [List.mem_append] at hc ⊢
        exact hc.imp_right (List.mem_cons_of_mem _)
      have hcΓ : c.1 ⊆ Γ := subset_listUnion (by
        rw [← List.map_cons (f := Prod.fst) (a := (K, K')), ← List.map_append]
        exact List.mem_map_of_mem hcl)
      rw [← himg c hcl]
      exact image_congr fun z hz => hnew z (hcΓ hz)
    have hL : (fun z => if z ∈ L then g z else h z) '' L = L' := by
      rw [← hgimg]
      exact image_congr fun z hz => if_pos hz
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | rfl | hc
    · exact hold c (List.mem_append.2 (Or.inl hc))
    · rw [image_union, hL]
      congr 1
      exact image_congr fun z hz => hnew z (hK₁Γ hz)
    · rw [image_union, hL]
      congr 1
      exact image_congr fun z hz => hnew z (hK₂Γ hz)
    · exact hold c (List.mem_append.2 (Or.inr hc))
  · intro z hz
    have hzΓ : z ∈ Γ := hd.subset_listUnion hE hJ hz
    simp only
    rw [hnew z hzΓ]
    exact hh₀ hz

/-- A subdivision of one cell on the first side extends to a pairing. -/
theorem IsPairingOf.exists_refine_cell [T2Space E] (hE : IsCellSystem 𝒥 ins)
    (hF : IsCellSystem 𝒥' ins') {Φ : Set E → Prop} {K : Set E} (hK : DivisibleOf ins Φ K) :
    ∀ {l₁ l₂ : List (Set E × Set F)} {K' : Set F},
      IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ (l₁ ++ (K, K') :: l₂) →
      ∃ m : List (Set E × Set F), IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ (l₁ ++ m ++ l₂) ∧
        ∀ c ∈ m, Φ c.1 ∧ ins c.1 ∪ c.1 ⊆ ins K ∪ K ∧ ins' c.2 ∪ c.2 ⊆ ins' K' ∪ K' := by
  induction hK with
  | leaf hΦ =>
    intro l₁ l₂ K' h
    refine ⟨[(_, K')], by simpa using h, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨hΦ, Subset.rfl, Subset.rfl⟩
  | @cut K _ _ _ _ _ hc _ _ ih₁ ih₂ =>
    intro l₁ l₂ K' h
    have hKJ : 𝒥 K := h.2.2.1.1 K (by simp)
    have hKJ' : 𝒥' K' := h.2.2.2.1.1 K' (by simp)
    obtain ⟨K₁', K₂', L', p', q', hc', hP⟩ := h.cut hE hF hc
    obtain ⟨m₁, hP₁, hm₁⟩ := ih₁ hP
    obtain ⟨m₂, hP₂, hm₂⟩ := ih₂ hP₁
    refine ⟨m₁ ++ m₂, by simpa [List.append_assoc] using hP₂, fun c hc'' => ?_⟩
    rcases List.mem_append.1 hc'' with hcm | hcm
    · exact ⟨(hm₁ c hcm).1, (hm₁ c hcm).2.1.trans (hE.cell_left_subset hKJ hc),
        (hm₁ c hcm).2.2.trans (hF.cell_left_subset hKJ' hc')⟩
    · exact ⟨(hm₂ c hcm).1, (hm₂ c hcm).2.1.trans (hE.cell_left_subset hKJ hc.symm),
        (hm₂ c hcm).2.2.trans (hF.cell_left_subset hKJ' hc'.symm)⟩

/-- If every cell on the first side can be subdivided into cells with the property `Φ`, every
pairing has a finer pairing all of whose first members have the property `Φ`. -/
theorem IsPairingOf.exists_refine [T2Space E] (hE : IsCellSystem 𝒥 ins)
    (hF : IsCellSystem 𝒥' ins') {Φ : Set E → Prop} (hΦ : ∀ K, 𝒥 K → DivisibleOf ins Φ K)
    {l : List (Set E × Set F)} (h : IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ l) :
    ∃ l' : List (Set E × Set F), IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ l' ∧ (∀ c ∈ l', Φ c.1) ∧
      ∀ c ∈ l', ∃ d ∈ l, ins c.1 ∪ c.1 ⊆ ins d.1 ∪ d.1 ∧ ins' c.2 ∪ c.2 ⊆ ins' d.2 ∪ d.2 := by
  have key : ∀ todo done : List (Set E × Set F),
      IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ (done ++ todo) →
      ∃ m : List (Set E × Set F), IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ (done ++ m) ∧
        ∀ c ∈ m, Φ c.1 ∧
          ∃ d ∈ todo, ins c.1 ∪ c.1 ⊆ ins d.1 ∪ d.1 ∧ ins' c.2 ∪ c.2 ⊆ ins' d.2 ∪ d.2 := by
    intro todo
    induction todo with
    | nil => exact fun done h => ⟨[], h, fun c hc => absurd hc (List.not_mem_nil)⟩
    | cons d t ih =>
      intro done h
      obtain ⟨K, K'⟩ := d
      have hKJ : 𝒥 K := h.2.2.1.1 K (by simp)
      obtain ⟨m₁, hP₁, hm₁⟩ := IsPairingOf.exists_refine_cell hE hF (hΦ K hKJ) h
      obtain ⟨m₂, hP₂, hm₂⟩ := ih (done ++ m₁) hP₁
      refine ⟨m₁ ++ m₂, by simpa [List.append_assoc] using hP₂, fun c hc => ?_⟩
      rcases List.mem_append.1 hc with hcm | hcm
      · exact ⟨(hm₁ c hcm).1, (K, K'), List.mem_cons_self .., (hm₁ c hcm).2⟩
      · obtain ⟨hΦc, d, hd, hsub⟩ := hm₂ c hcm
        exact ⟨hΦc, d, List.mem_cons_of_mem _ hd, hsub⟩
  obtain ⟨m, hP, hm⟩ := key l [] (by simpa using h)
  exact ⟨m, by simpa using hP, fun c hc => (hm c hc).1, fun c hc => (hm c hc).2⟩

/-- Exchanging the two sides of a pairing. -/
theorem IsPairingOf.swap [T2Space F] (hE : IsCellSystem 𝒥 ins) {l : List (Set E × Set F)}
    {k₀ : F → E} (h : IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ l) (hk₀ : ∀ x ∈ J, k₀ (h₀ x) = x)
    (himg₀ : h₀ '' J = J') : IsPairingOf 𝒥' ins' 𝒥 ins J' J k₀ (l.map Prod.swap) := by
  obtain ⟨hJ, hJ', hd, hd', h, hcont, hinj, himg, hh₀⟩ := h
  have : Nonempty E := (hE.isJordanCurve hJ).nonempty_of_range.to_type
  have himgΓ := image_listUnion_map himg
  have h1 : (l.map Prod.swap).map Prod.fst = l.map Prod.snd := by
    rw [List.map_map]; rfl
  have h2 : (l.map Prod.swap).map Prod.snd = l.map Prod.fst := by
    rw [List.map_map]; rfl
  have hΓc : IsCompact (listUnion (l.map Prod.fst)) :=
    isCompact_listUnion fun K hK => isCompact_of_isJordanCurve (hE.isJordanCurve (hd.1 K hK))
  have hleft : LeftInvOn (Function.invFunOn h (listUnion (l.map Prod.fst))) h
      (listUnion (l.map Prod.fst)) := hinj.leftInvOn_invFunOn
  refine ⟨hJ', hJ, by rwa [h1], by rwa [h2],
    Function.invFunOn h (listUnion (l.map Prod.fst)), ?_, ?_, ?_, ?_⟩
  · rw [h1, ← himgΓ]
    exact continuousOn_invFunOn hΓc hcont hinj
  · rw [h1, ← himgΓ]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hleft hx, hleft hy] at hxy
    rw [hxy]
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    change Function.invFunOn h (listUnion (l.map Prod.fst)) '' d.2 = d.1
    rw [← himg d hd]
    exact hinj.invFunOn_image (subset_listUnion (List.mem_map_of_mem hd))
  · intro y hy
    rw [← himg₀] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← hh₀ hx, hleft (hd.subset_listUnion hE hJ hx), hh₀ hx, hk₀ x hx]

/-- In a pairing, two cells on the first side meet if and only if their partners meet. -/
theorem IsPairingOf.inter_nonempty_iff (hE : IsCellSystem 𝒥 ins) (hF : IsCellSystem 𝒥' ins')
    {l : List (Set E × Set F)} (h : IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ l) {c d : Set E × Set F}
    (hc : c ∈ l) (hd : d ∈ l) :
    ((ins c.1 ∪ c.1) ∩ (ins d.1 ∪ d.1)).Nonempty ↔
      ((ins' c.2 ∪ c.2) ∩ (ins' d.2 ∪ d.2)).Nonempty := by
  obtain ⟨hJ, hJ', hdec, hdec', h, hcont, hinj, himg, hh₀⟩ := h
  have hP := (List.pairwise_map.1 hdec.2.2).and (List.pairwise_map.1 hdec'.2.2)
  have hsymm : Std.Symm fun c d : Set E × Set F =>
      (((ins c.1 ∪ c.1) ∩ (ins d.1 ∪ d.1)).Nonempty ↔
        ((ins' c.2 ∪ c.2) ∩ (ins' d.2 ∪ d.2)).Nonempty) :=
    ⟨fun c d hcd => by rw [inter_comm, hcd, inter_comm]⟩
  refine List.Pairwise.forall_of_forall (R := fun c d : Set E × Set F =>
      (((ins c.1 ∪ c.1) ∩ (ins d.1 ∪ d.1)).Nonempty ↔
        ((ins' c.2 ∪ c.2) ∩ (ins' d.2 ∪ d.2)).Nonempty)) (fun c hc => ?_)
    (hP.imp_of_mem fun {c d} hc hd hR => ?_) hc hd
  · have h1 : (c.1).Nonempty :=
      (hE.isJordanCurve (hdec.1 c.1 (List.mem_map_of_mem hc))).nonempty_of_range
    have h2 : (c.2).Nonempty :=
      (hF.isJordanCurve (hdec'.1 c.2 (List.mem_map_of_mem hc))).nonempty_of_range
    simp only [inter_self]
    exact ⟨fun _ => h2.mono subset_union_right, fun _ => h1.mono subset_union_right⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hR
    have hcΓ : c.1 ⊆ listUnion (l.map Prod.fst) := subset_listUnion (List.mem_map_of_mem hc)
    have hdΓ : d.1 ⊆ listUnion (l.map Prod.fst) := subset_listUnion (List.mem_map_of_mem hd)
    constructor
    · rintro ⟨x, hxc, hxd⟩
      have hxc' : x ∈ c.1 := hxc.resolve_left fun hx => h1.le_bot ⟨hx, hxd⟩
      have hxd' : x ∈ d.1 := hxd.resolve_left fun hx => h2.le_bot ⟨hx, hxc⟩
      exact ⟨h x, Or.inr (himg c hc ▸ mem_image_of_mem h hxc'),
        Or.inr (himg d hd ▸ mem_image_of_mem h hxd')⟩
    · rintro ⟨y, hyc, hyd⟩
      have hyc' : y ∈ c.2 := hyc.resolve_left fun hy => h3.le_bot ⟨hy, hyd⟩
      have hyd' : y ∈ d.2 := hyd.resolve_left fun hy => h4.le_bot ⟨hy, hyc⟩
      rw [← himg c hc] at hyc'
      rw [← himg d hd] at hyd'
      obtain ⟨x, hx, rfl⟩ := hyc'
      obtain ⟨x', hx', hxx'⟩ := hyd'
      have : x' = x := hinj (hdΓ hx') (hcΓ hx) hxx'
      exact ⟨x, Or.inr hx, Or.inr (this ▸ hx')⟩

/-- In a pairing, every point of the curve `J` and its image under `h₀` lie in partner cells. -/
theorem IsPairingOf.exists_mem_cell (hE : IsCellSystem 𝒥 ins) {l : List (Set E × Set F)}
    (h : IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ l) {x : E} (hx : x ∈ J) :
    ∃ c ∈ l, x ∈ ins c.1 ∪ c.1 ∧ h₀ x ∈ ins' c.2 ∪ c.2 := by
  obtain ⟨hJ, hJ', hdec, hdec', h, hcont, hinj, himg, hh₀⟩ := h
  obtain ⟨K, hK, hxK⟩ := mem_listUnion.1 (hdec.subset_listUnion hE hJ hx)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hK
  exact ⟨c, hc, Or.inr hxK, Or.inr (hh₀ hx ▸ himg c hc ▸ mem_image_of_mem h hxK)⟩

end Topological

/-! ### The extension -/

variable [MetricSpace E] [MetricSpace F]

/-- Every pairing has a finer pairing all of whose cells, on both sides, have diameter less than
`ε`, provided the cells on both sides can be subdivided into small cells. -/
theorem IsPairingOf.exists_refine_dist_lt (hE : IsCellSystem 𝒥 ins) (hF : IsCellSystem 𝒥' ins')
    (hmesh : ∀ K, 𝒥 K → ∀ ε > 0,
      DivisibleOf ins (fun K' => ∀ x ∈ ins K' ∪ K', ∀ y ∈ ins K' ∪ K', dist x y < ε) K)
    (hmesh' : ∀ K, 𝒥' K → ∀ ε > 0,
      DivisibleOf ins' (fun K' => ∀ x ∈ ins' K' ∪ K', ∀ y ∈ ins' K' ∪ K', dist x y < ε) K)
    {l : List (Set E × Set F)} (h : IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ l) (hinj : InjOn h₀ J)
    (himg : h₀ '' J = J') {ε : ℝ} (hε : 0 < ε) :
    ∃ l' : List (Set E × Set F), IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ l' ∧
      (∀ c ∈ l', (∀ x ∈ ins c.1 ∪ c.1, ∀ y ∈ ins c.1 ∪ c.1, dist x y < ε) ∧
        ∀ x ∈ ins' c.2 ∪ c.2, ∀ y ∈ ins' c.2 ∪ c.2, dist x y < ε) ∧
      ∀ c ∈ l', ∃ d ∈ l, ins c.1 ∪ c.1 ⊆ ins d.1 ∪ d.1 ∧ ins' c.2 ∪ c.2 ⊆ ins' d.2 ∪ d.2 := by
  have : Nonempty E := (hE.isJordanCurve h.1).nonempty_of_range.to_type
  obtain ⟨l₁, hP₁, hΦ₁, href₁⟩ := h.exists_refine hE hF fun K hK => hmesh K hK ε hε
  have hk₀ : ∀ x ∈ J, Function.invFunOn h₀ J (h₀ x) = x := hinj.leftInvOn_invFunOn
  have hP₁' := hP₁.swap hE hk₀ himg
  obtain ⟨l₂, hP₂, hΦ₂, href₂⟩ := hP₁'.exists_refine hF hE fun K hK => hmesh' K hK ε hε
  have hk₀' : ∀ y ∈ J', h₀ (Function.invFunOn h₀ J y) = y := by
    intro y hy
    rw [← himg] at hy
    exact Function.invFunOn_eq hy
  have himg' : Function.invFunOn h₀ J '' J' = J := by
    rw [← himg]
    exact hinj.invFunOn_image Subset.rfl
  have hP₃ := hP₂.swap hF hk₀' himg'
  refine ⟨l₂.map Prod.swap, hP₃, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨e, he, hsub1, hsub2⟩ := href₂ d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    refine ⟨fun x hx y hy => hΦ₁ f hf x (hsub2 hx) y (hsub2 hy), hΦ₂ d hd⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨e, he, hsub1, hsub2⟩ := href₂ d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨g, hg, hsub3, hsub4⟩ := href₁ f hf
    exact ⟨g, hg, hsub2.trans hsub3, hsub1.trans hsub4⟩

/-- **Extension of homeomorphisms to cells.** If the cells of two cell systems can be cut into small
cells, a homeomorphism between a curve of the first system and a curve of the second extends to a
homeomorphism between their cells. -/
theorem IsCellSystem.exists_homeomorph (hE : IsCellSystem 𝒥 ins) (hF : IsCellSystem 𝒥' ins')
    (hmesh : ∀ K, 𝒥 K → ∀ ε > 0,
      DivisibleOf ins (fun K' => ∀ x ∈ ins K' ∪ K', ∀ y ∈ ins K' ∪ K', dist x y < ε) K)
    (hmesh' : ∀ K, 𝒥' K → ∀ ε > 0,
      DivisibleOf ins' (fun K' => ∀ x ∈ ins' K' ∪ K', ∀ y ∈ ins' K' ∪ K', dist x y < ε) K)
    (hJ : 𝒥 J) (hJ' : 𝒥' J') (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J) (himg : h₀ '' J = J') :
    ∃ H : E → F, ContinuousOn H (ins J ∪ J) ∧ InjOn H (ins J ∪ J) ∧
      H '' (ins J ∪ J) = ins' J' ∪ J' ∧ EqOn H h₀ J := by
  have : Nonempty F := (hF.isJordanCurve hJ').nonempty_of_range.to_type
  obtain ⟨f, hfP, hfR⟩ := exists_seq_of_forall_exists_succ
    (P := fun (n : ℕ) (l : List (Set E × Set F)) => IsPairingOf 𝒥 ins 𝒥' ins' J J' h₀ l ∧
      ∀ c ∈ l, (∀ x ∈ ins c.1 ∪ c.1, ∀ y ∈ ins c.1 ∪ c.1, dist x y < 1 / ((n : ℝ) + 1)) ∧
        ∀ x ∈ ins' c.2 ∪ c.2, ∀ y ∈ ins' c.2 ∪ c.2, dist x y < 1 / ((n : ℝ) + 1))
    (R := fun _ l l' => ∀ c ∈ l', ∃ d ∈ l,
      ins c.1 ∪ c.1 ⊆ ins d.1 ∪ d.1 ∧ ins' c.2 ∪ c.2 ⊆ ins' d.2 ∪ d.2)
    (by
      obtain ⟨l, hP, hsmall, -⟩ := (isPairingOf_singleton (ins := ins) (ins' := ins') hJ hJ' hc hinj
        himg).exists_refine_dist_lt hE hF hmesh hmesh' hinj himg
        (ε := 1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)
      exact ⟨l, hP, hsmall⟩)
    (by
      rintro n l ⟨hP, -⟩
      obtain ⟨l', hP', hsmall, href⟩ := hP.exists_refine_dist_lt hE hF hmesh hmesh' hinj himg
        (ε := 1 / (((n + 1 : ℕ) : ℝ) + 1)) (by positivity)
      exact ⟨l', ⟨hP', hsmall⟩, href⟩)
  set C : ℕ → List (Set E × Set F) := fun n =>
    (f n).map fun c => (ins c.1 ∪ c.1, ins' c.2 ∪ c.2) with hC
  have hmemC : ∀ n (c : Set E × Set F),
      c ∈ C n ↔ ∃ d ∈ f n, (ins d.1 ∪ d.1, ins' d.2 ∪ d.2) = c := fun n c => List.mem_map
  have hcover : ∀ n, ⋃ c ∈ C n, c.1 = ins J ∪ J := by
    intro n
    rw [← (hfP n).1.2.2.1.2.1]
    ext x
    simp only [mem_iUnion, exists_prop, hmemC, List.mem_map]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨d.1, ⟨d, hd, rfl⟩, hx⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨_, ⟨d, hd, rfl⟩, hx⟩
  have hcover' : ∀ n, ⋃ c ∈ C n, c.2 = ins' J' ∪ J' := by
    intro n
    rw [← (hfP n).1.2.2.2.1.2.1]
    ext x
    simp only [mem_iUnion, exists_prop, hmemC, List.mem_map]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨d.2, ⟨d, hd, rfl⟩, hx⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨_, ⟨d, hd, rfl⟩, hx⟩
  obtain ⟨H, hHc, hHinj, hHimg, hHrel⟩ := exists_homeomorph_of_cells (C := C) (hE.isCompact hJ)
    (hF.isCompact hJ')
    (by
      intro n c hc
      obtain ⟨d, hd, rfl⟩ := (hmemC n c).1 hc
      exact ⟨(hE.isCompact ((hfP n).1.2.2.1.1 d.1 (List.mem_map_of_mem hd))).isClosed,
        (hF.isCompact ((hfP n).1.2.2.2.1.1 d.2 (List.mem_map_of_mem hd))).isClosed⟩)
    hcover hcover'
    (by
      intro n c hc d hd
      obtain ⟨c', hc', rfl⟩ := (hmemC n c).1 hc
      obtain ⟨d', hd', rfl⟩ := (hmemC n d).1 hd
      exact (hfP n).1.inter_nonempty_iff hE hF hc' hd')
    (by
      intro n c hc
      obtain ⟨c', hc', rfl⟩ := (hmemC (n + 1) c).1 hc
      obtain ⟨d, hd, h1, h2⟩ := hfR n c' hc'
      exact ⟨_, (hmemC n _).2 ⟨d, hd, rfl⟩, h1, h2⟩)
    (by
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun c hc x hx x' hx' => ?_⟩
      obtain ⟨c', hc', rfl⟩ := (hmemC n c).1 hc
      exact (((hfP n).2 c' hc').1 x hx x' hx').trans hn)
    (by
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun c hc x hx x' hx' => ?_⟩
      obtain ⟨c', hc', rfl⟩ := (hmemC n c).1 hc
      exact (((hfP n).2 c' hc').2 x hx x' hx').trans hn)
  refine ⟨H, hHc, hHinj, hHimg, fun x hx => hHrel x (Or.inr hx) (h₀ x) fun n => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := (hfP n).1.exists_mem_cell hE hx
  exact ⟨_, (hmemC n _).2 ⟨c, hc, rfl⟩, h1, h2⟩

end Pairing

end Jordan
