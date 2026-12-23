/-
A disc with two crossing bands is a torus with one boundary circle.
-/
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.TorusBands

/-!
# A disc with two crossing bands

* `Surface.IsMarked.union_crossed_bands_disc`: let `A` be a marked disc with chain
  `c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: P₄` and let two disjoint bands be glued to it, one
  along `c` and `c'`, the other along `d` and `d'`.  Then the union is a torus with one boundary
  circle, the chain through the four parts `P₁, P₄, P₃, P₂` and the four free sides.

The union is homeomorphic to the model in the torus (`Surface.exists_crossed_bands_torus`): the
three discs are matched with the three discs of the model chain by chain
(`Surface.IsMarked.exists_homeomorph_disc`), after subdividing the free sides of the model
(`Surface.isMarked_subdivideArc_iff`), and the three homeomorphisms agree on the common sides.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two lists related entry by entry, each split in two parts of equal lengths, are related part
by part. -/
private theorem forall₂_append_of_length_eq {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {l₁' l₂' : List β} (hlen : l₁.length = l₁'.length)
    (h : List.Forall₂ R (l₁ ++ l₂) (l₁' ++ l₂')) :
    List.Forall₂ R l₁ l₁' ∧ List.Forall₂ R l₂ l₂' := by
  have h1 := List.forall₂_take_append _ _ _ h
  have h2 := List.forall₂_drop_append _ _ _ h
  rw [List.take_left' hlen] at h1
  rw [List.drop_left' hlen] at h2
  exact ⟨h1, h2⟩

/-- A map which is injective on two sets is injective on their union, if the common part of the
two images is the image of the common part. -/
private theorem injOn_union_of_image_inter_subset {α β : Type*} {f : α → β} {s t : Set α}
    (hs : InjOn f s) (ht : InjOn f t) (h : f '' s ∩ f '' t ⊆ f '' (s ∩ t)) : InjOn f (s ∪ t) := by
  have key : ∀ x ∈ s, ∀ y ∈ t, f x = f y → x = y := by
    intro x hx y hy hxy
    obtain ⟨z, ⟨hzs, hzt⟩, hz⟩ := h ⟨mem_image_of_mem f hx, hxy ▸ mem_image_of_mem f hy⟩
    rw [hs hx hzs hz.symm, ht hy hzt (hxy ▸ hz.symm)]
  rintro x (hx | hx) y (hy | hy) hxy
  · exact hs hx hy hxy
  · exact key x hx y hy hxy
  · exact (key y hy x hx hxy.symm).symm
  · exact ht hx hy hxy

/-- A map which agrees on a set `D` with a homeomorphism of `D` onto a set `D'` is continuous
and injective on `D`, and `D'` is the image of `D`. -/
private theorem continuousOn_injOn_image_of_homeomorph {D : Set X} {D' : Set Y} (φ : ↥D ≃ₜ ↥D')
    {F : X → Y} (hF : ∀ (x : X) (hx : x ∈ D), F x = φ ⟨x, hx⟩) :
    ContinuousOn F D ∧ InjOn F D ∧ F '' D = D' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict F = Subtype.val ∘ φ := funext fun x => hF x x.2
    rw [this]
    exact continuous_subtype_val.comp φ.continuous
  · intro x hx y hy hxy
    rw [hF x hx, hF y hy] at hxy
    exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hF x hx]
      exact (φ ⟨x, hx⟩).2
    · intro hp
      refine ⟨(φ.symm ⟨p, hp⟩ : X), (φ.symm ⟨p, hp⟩).2, ?_⟩
      rw [hF _ (φ.symm ⟨p, hp⟩).2]
      simp

/-- In a closed chain an arc ends where the next arc of the list begins. -/
private theorem IsClosedChain.apply_one_eq_apply_zero {l₁ l₂ : List C(unitInterval, X)}
    {x y : C(unitInterval, X)} (h : IsClosedChain (l₁ ++ x :: y :: l₂)) : x 1 = y 0 := by
  have hmod : (l₁.length + 1) % (l₁.length + (l₂.length + 1 + 1)) = l₁.length + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have := h.next l₁.length (by simp)
  simpa [hmod] using this

/-- In a closed chain the last arc ends where the first arc begins. -/
private theorem IsClosedChain.getLast_apply_one_eq {l : List C(unitInterval, X)}
    {x y : C(unitInterval, X)} (h : IsClosedChain (y :: l ++ [x])) : x 1 = y 0 := by
  have hmod : (l.length + 1 + 1) % (y :: l ++ [x]).length = 0 := by simp
  have := h.next (l.length + 1) (by simp)
  simpa [hmod] using this

/-- In a marked piece with eight sides the second, fourth, sixth and eighth side can be cut into
any positive numbers of arcs. -/
private theorem IsMarked.subdivide_four {D : Set X} {a₁ a₂ a₃ a₄ e₁ e₂ e₃ e₄ : C(unitInterval, X)}
    {g n : ℕ} (h : IsMarked D [a₁, e₁, a₂, e₂, a₃, e₃, a₄, e₄] g n) {n₁ n₂ n₃ n₄ : ℕ}
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (h₃ : 0 < n₃) (h₄ : 0 < n₄) :
    IsMarked D (a₁ :: subdivideArc n₁ e₁ ++ a₂ :: subdivideArc n₂ e₂ ++ a₃ :: subdivideArc n₃ e₃ ++
      a₄ :: subdivideArc n₄ e₄) g n := by
  have s1 : IsMarked D ([a₁] ++ subdivideArc n₁ e₁ ++ [a₂, e₂, a₃, e₃, a₄, e₄]) g n :=
    (isMarked_subdivideArc_iff h₁ (by simp)).2 (by simpa using h)
  have s2 : IsMarked D (([a₁] ++ subdivideArc n₁ e₁ ++ [a₂]) ++ subdivideArc n₂ e₂ ++
      [a₃, e₃, a₄, e₄]) g n :=
    (isMarked_subdivideArc_iff h₂ (by simp)).2 (by simpa using s1)
  have s3 : IsMarked D (([a₁] ++ subdivideArc n₁ e₁ ++ [a₂] ++ subdivideArc n₂ e₂ ++ [a₃]) ++
      subdivideArc n₃ e₃ ++ [a₄, e₄]) g n :=
    (isMarked_subdivideArc_iff h₃ (by simp)).2 (by simpa using s2)
  have s4 : IsMarked D (([a₁] ++ subdivideArc n₁ e₁ ++ [a₂] ++ subdivideArc n₂ e₂ ++ [a₃] ++
      subdivideArc n₃ e₃ ++ [a₄]) ++ subdivideArc n₄ e₄ ++ []) g n :=
    (isMarked_subdivideArc_iff h₄ (by simp)).2 (by simpa using s3)
  simpa using s4

/-- Two marked discs whose chains have the same number of arcs are homeomorphic by a
homeomorphism which carries each arc of the first chain, parameter by parameter, to the arc of
the second chain in the same place. -/
private theorem IsMarked.exists_homeomorph_disc_forall₂ [T2Space X] [T2Space Y] {D : Set X}
    {D' : Set Y} {l : List C(unitInterval, X)} {l' : List C(unitInterval, Y)}
    (h : IsMarked D l 0 0) (h' : IsMarked D' l' 0 0) (hlen : l.length = l'.length) :
    ∃ e : ↥D ≃ₜ ↥D', List.Forall₂
      (fun c c' => ∀ s : unitInterval, ∃ hs : c s ∈ D, (e ⟨c s, hs⟩ : Y) = c' s) l l' := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_disc h' hlen
  refine ⟨e, List.forall₂_iff_get.2 ⟨hlen, fun i h₁ h₂ s => ?_⟩⟩
  have hs : l[i] s ∈ D := h.subset _ (List.getElem_mem h₁) (mem_range_self s)
  exact ⟨hs, he i h₁ s hs⟩

/-- **A disc with two crossing bands is a torus with one boundary circle.** -/
theorem IsMarked.union_crossed_bands_disc [T2Space X] {A B B' : Set X}
    {c d c' d' k₁ k₂ m₁ m₂ : C(unitInterval, X)} {P₁ P₂ P₃ P₄ : List C(unitInterval, X)}
    (hA : IsMarked A (c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: P₄) 0 0)
    (hB : IsMarked B [reverseArc c, k₁, reverseArc c', k₂] 0 0)
    (hB' : IsMarked B' [reverseArc d, m₁, reverseArc d', m₂] 0 0)
    (hAB : A ∩ B = range c ∪ range c') (hAB' : A ∩ B' = range d ∪ range d')
    (hBB' : Disjoint B B') :
    IsMarked (A ∪ B ∪ B') (P₁ ++ m₁ :: P₄ ++ k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂]) 1 0 := by
  classical
  -- the attaching arcs of the two bands do not meet
  have hcd : ∀ x ∈ range c ∪ range c', x ∉ range d ∪ range d' := fun x hx hx' =>
    disjoint_left.1 hBB' (hAB ▸ hx : x ∈ A ∩ B).2 (hAB' ▸ hx' : x ∈ A ∩ B').2
  -- so the four parts between them are not empty
  have hch := hA.isClosedChain
  have hP₁ : 0 < P₁.length := by
    rw [List.length_pos_iff]
    rintro rfl
    have h : c 1 = d 0 := IsClosedChain.apply_one_eq_apply_zero (l₁ := [])
      (l₂ := P₂ ++ c' :: P₃ ++ d' :: P₄) (by simpa using hch)
    exact hcd (c 1) (Or.inl (mem_range_self _)) (h ▸ Or.inl (mem_range_self _))
  have hP₂ : 0 < P₂.length := by
    rw [List.length_pos_iff]
    rintro rfl
    have h : d 1 = c' 0 := IsClosedChain.apply_one_eq_apply_zero (l₁ := c :: P₁)
      (l₂ := P₃ ++ d' :: P₄) (by simpa using hch)
    exact hcd (c' 0) (Or.inr (mem_range_self _)) (h ▸ Or.inl (mem_range_self _))
  have hP₃ : 0 < P₃.length := by
    rw [List.length_pos_iff]
    rintro rfl
    have h : c' 1 = d' 0 := IsClosedChain.apply_one_eq_apply_zero (l₁ := c :: P₁ ++ d :: P₂)
      (l₂ := P₄) (by simpa using hch)
    exact hcd (c' 1) (Or.inr (mem_range_self _)) (h ▸ Or.inr (mem_range_self _))
  have hP₄ : 0 < P₄.length := by
    rw [List.length_pos_iff]
    rintro rfl
    have h : d' 1 = c 0 := IsClosedChain.getLast_apply_one_eq
      (l := P₁ ++ d :: P₂ ++ c' :: P₃) (by simpa using hch)
    exact hcd (c 0) (Or.inl (mem_range_self _)) (h ▸ Or.inr (mem_range_self _))
  -- the model in the torus, its free sides cut into as many arcs as the four parts have
  obtain ⟨C, H, V, a₁, a₂, a₃, a₄, e₁, e₂, e₃, e₄, h₁, h₂, v₁, v₂, hC, hH, hV, hCH, hCV, hHV,
    hCHV⟩ := exists_crossed_bands_torus
  have hC' := hC.subdivide_four hP₁ hP₂ hP₃ hP₄
  have hCHV' : IsMarked (C ∪ H ∪ V) (subdivideArc P₁.length e₁ ++ v₁ :: subdivideArc P₄.length e₄ ++
      h₁ :: subdivideArc P₃.length e₃ ++ v₂ :: subdivideArc P₂.length e₂ ++ [h₂]) 1 0 := by
    have h7 : IsMarked (C ∪ H ∪ V) [h₂, e₁, v₁, e₄, h₁, e₃, v₂, e₂] 1 0 := hCHV.rotate 7
    simpa using (h7.subdivide_four hP₁ hP₄ hP₃ hP₂).rotate 1
  -- the three discs are matched with the three discs of the model
  obtain ⟨φA, hφA⟩ := hA.exists_homeomorph_disc_forall₂ hC' (by simp [length_subdivideArc])
  obtain ⟨φB, hφB⟩ := hB.exists_homeomorph_disc_forall₂ hH rfl
  obtain ⟨φB', hφB'⟩ := hB'.exists_homeomorph_disc_forall₂ hV rfl
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hφB hφB'
  obtain ⟨hBc, hBk₁, hBc', hBk₂⟩ := hφB
  obtain ⟨hB'd, hB'm₁, hB'd', hB'm₂⟩ := hφB'
  simp only [List.cons_append, List.append_assoc, List.forall₂_cons] at hφA
  obtain ⟨hAc, hφA⟩ := hφA
  obtain ⟨hAP₁, hφA⟩ := forall₂_append_of_length_eq (by simp [length_subdivideArc]) hφA
  rw [List.forall₂_cons] at hφA
  obtain ⟨hAd, hφA⟩ := hφA
  obtain ⟨hAP₂, hφA⟩ := forall₂_append_of_length_eq (by simp [length_subdivideArc]) hφA
  rw [List.forall₂_cons] at hφA
  obtain ⟨hAc', hφA⟩ := hφA
  obtain ⟨hAP₃, hφA⟩ := forall₂_append_of_length_eq (by simp [length_subdivideArc]) hφA
  rw [List.forall₂_cons] at hφA
  obtain ⟨hAd', hAP₄⟩ := hφA
  -- on the attaching arcs the homeomorphisms of the bands agree with that of the disc
  have hBc₀ : ∀ (s : unitInterval) (hs : c s ∈ B), (φB ⟨c s, hs⟩ : Circle × Circle) = a₁ s := by
    intro s hs
    obtain ⟨hs', h⟩ := hBc (unitInterval.symm s)
    simpa [reverseArc_apply] using h
  have hBc'₀ : ∀ (s : unitInterval) (hs : c' s ∈ B),
      (φB ⟨c' s, hs⟩ : Circle × Circle) = a₃ s := by
    intro s hs
    obtain ⟨hs', h⟩ := hBc' (unitInterval.symm s)
    simpa [reverseArc_apply] using h
  have hB'd₀ : ∀ (s : unitInterval) (hs : d s ∈ B'),
      (φB' ⟨d s, hs⟩ : Circle × Circle) = a₂ s := by
    intro s hs
    obtain ⟨hs', h⟩ := hB'd (unitInterval.symm s)
    simpa [reverseArc_apply] using h
  have hB'd'₀ : ∀ (s : unitInterval) (hs : d' s ∈ B'),
      (φB' ⟨d' s, hs⟩ : Circle × Circle) = a₄ s := by
    intro s hs
    obtain ⟨hs', h⟩ := hB'd' (unitInterval.symm s)
    simpa [reverseArc_apply] using h
  -- the three homeomorphisms as one map
  let F : X → Circle × Circle := fun x =>
    if hx : x ∈ A then (φA ⟨x, hx⟩ : Circle × Circle)
    else if hx : x ∈ B then (φB ⟨x, hx⟩ : Circle × Circle)
    else if hx : x ∈ B' then (φB' ⟨x, hx⟩ : Circle × Circle) else 1
  have hFA : ∀ (x : X) (hx : x ∈ A), F x = φA ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hFc : ∀ s, F (c s) = a₁ s := fun s => by obtain ⟨hs, h⟩ := hAc s; rw [hFA _ hs, h]
  have hFd : ∀ s, F (d s) = a₂ s := fun s => by obtain ⟨hs, h⟩ := hAd s; rw [hFA _ hs, h]
  have hFc' : ∀ s, F (c' s) = a₃ s := fun s => by obtain ⟨hs, h⟩ := hAc' s; rw [hFA _ hs, h]
  have hFd' : ∀ s, F (d' s) = a₄ s := fun s => by obtain ⟨hs, h⟩ := hAd' s; rw [hFA _ hs, h]
  have hFB : ∀ (x : X) (hx : x ∈ B), F x = φB ⟨x, hx⟩ := by
    intro x hx
    by_cases hxA : x ∈ A
    · rcases (hAB ▸ (⟨hxA, hx⟩ : x ∈ A ∩ B) : x ∈ range c ∪ range c') with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [hFc, hBc₀]
      · rw [hFc', hBc'₀]
    · simp only [F, dif_neg hxA, dif_pos hx]
  have hFB' : ∀ (x : X) (hx : x ∈ B'), F x = φB' ⟨x, hx⟩ := by
    intro x hx
    by_cases hxA : x ∈ A
    · rcases (hAB' ▸ (⟨hxA, hx⟩ : x ∈ A ∩ B') : x ∈ range d ∪ range d') with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [hFd, hB'd₀]
      · rw [hFd', hB'd'₀]
    · have hxB : x ∉ B := fun h => disjoint_left.1 hBB' h hx
      simp only [F, dif_neg hxA, dif_neg hxB, dif_pos hx]
  obtain ⟨hcA, hiA, himA⟩ := continuousOn_injOn_image_of_homeomorph φA hFA
  obtain ⟨hcB, hiB, himB⟩ := continuousOn_injOn_image_of_homeomorph φB hFB
  obtain ⟨hcB', hiB', himB'⟩ := continuousOn_injOn_image_of_homeomorph φB' hFB'
  have hrc : F '' range c = range a₁ := by
    rw [← range_comp]; exact congrArg range (funext hFc)
  have hrc' : F '' range c' = range a₃ := by
    rw [← range_comp]; exact congrArg range (funext hFc')
  have hrd : F '' range d = range a₂ := by
    rw [← range_comp]; exact congrArg range (funext hFd)
  have hrd' : F '' range d' = range a₄ := by
    rw [← range_comp]; exact congrArg range (funext hFd')
  -- it is continuous and injective on the union, with image the model
  have hclA := hA.isCompact.isClosed
  have hclB := hB.isCompact.isClosed
  have hclB' := hB'.isCompact.isClosed
  have hcU : ContinuousOn F (A ∪ B ∪ B') :=
    (hcA.union_of_isClosed hcB hclA hclB).union_of_isClosed hcB' (hclA.union hclB) hclB'
  have hiAB : InjOn F (A ∪ B) := by
    refine injOn_union_of_image_inter_subset hiA hiB ?_
    rw [himA, himB, hCH, hAB, image_union, hrc, hrc']
  have hiU : InjOn F (A ∪ B ∪ B') := by
    refine injOn_union_of_image_inter_subset hiAB hiB' ?_
    rw [image_union, himA, himB, himB', union_inter_distrib_right, hHV.inter_eq, union_empty, hCV,
      ← hrd, ← hrd', ← image_union, ← hAB']
    exact image_mono (inter_subset_inter_left _ subset_union_left)
  have himU : F '' (A ∪ B ∪ B') = C ∪ H ∪ V := by
    rw [image_union, image_union, himA, himB, himB']
  -- so it is a homeomorphism of the union onto the model
  have hcompact : CompactSpace ↥(A ∪ B ∪ B') :=
    isCompact_iff_compactSpace.1 ((hA.isCompact.union hB.isCompact).union hB'.isCompact)
  let g : ↥(A ∪ B ∪ B') → ↥(C ∪ H ∪ V) := fun x => ⟨F x, himU ▸ mem_image_of_mem F x.2⟩
  have hg : Continuous g := hcU.domRestrict.subtype_mk _
  have hgb : Bijective g := by
    refine ⟨fun x y hxy => Subtype.ext (hiU x.2 y.2 (congrArg Subtype.val hxy)), fun p => ?_⟩
    have hp : (p : Circle × Circle) ∈ F '' (A ∪ B ∪ B') := by rw [himU]; exact p.2
    obtain ⟨x, hx, hxp⟩ := hp
    exact ⟨⟨x, hx⟩, Subtype.ext hxp⟩
  let e : ↥(A ∪ B ∪ B') ≃ₜ ↥(C ∪ H ∪ V) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hg
  have he : ∀ x, (e x : Circle × Circle) = F x := fun x => rfl
  -- which carries the chain of the union to the chain of the model
  have hRF : ∀ {P : List C(unitInterval, X)} {S : List C(unitInterval, Circle × Circle)},
      List.Forall₂ (fun c c' => ∀ s : unitInterval,
        ∃ hs : c s ∈ A, (φA ⟨c s, hs⟩ : Circle × Circle) = c' s) P S →
      List.Forall₂ (fun c c' => ∀ s : unitInterval, F (c s) = c' s) P S := fun h =>
    h.imp fun c c' h s => by obtain ⟨hs, h⟩ := h s; rw [hFA _ hs, h]
  have hFk₁ : ∀ s, F (k₁ s) = h₁ s := fun s => by obtain ⟨hs, h⟩ := hBk₁ s; rw [hFB _ hs, h]
  have hFk₂ : ∀ s, F (k₂ s) = h₂ s := fun s => by obtain ⟨hs, h⟩ := hBk₂ s; rw [hFB _ hs, h]
  have hFm₁ : ∀ s, F (m₁ s) = v₁ s := fun s => by obtain ⟨hs, h⟩ := hB'm₁ s; rw [hFB' _ hs, h]
  have hFm₂ : ∀ s, F (m₂ s) = v₂ s := fun s => by obtain ⟨hs, h⟩ := hB'm₂ s; rw [hFB' _ hs, h]
  have hmatch : List.Forall₂ (fun c c' => ∀ s : unitInterval, F (c s) = c' s)
      (P₁ ++ m₁ :: P₄ ++ k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂])
      (subdivideArc P₁.length e₁ ++ v₁ :: subdivideArc P₄.length e₄ ++
        h₁ :: subdivideArc P₃.length e₃ ++ v₂ :: subdivideArc P₂.length e₂ ++ [h₂]) :=
    List.rel_append (List.rel_append (List.rel_append (List.rel_append (hRF hAP₁)
      (.cons hFm₁ (hRF hAP₄))) (.cons hFk₁ (hRF hAP₃))) (.cons hFm₂ (hRF hAP₂)))
      (.cons hFk₂ .nil)
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hmatch
  have hsub : ∀ c₀ ∈ P₁ ++ m₁ :: P₄ ++ k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂], range c₀ ⊆ A ∪ B ∪ B' := by
    intro c₀ hc₀
    have hPA : ∀ p ∈ P₁ ++ P₄ ++ P₃ ++ P₂, range p ⊆ A ∪ B ∪ B' := fun p hp =>
      (hA.subset p (by simp only [List.mem_append, List.mem_cons] at hp ⊢; tauto)).trans
        (subset_union_left.trans subset_union_left)
    have hkB : ∀ p, p = k₁ ∨ p = k₂ → range p ⊆ A ∪ B ∪ B' := fun p hp =>
      (hB.subset p (by simp only [List.mem_cons]; tauto)).trans
        (subset_union_right.trans subset_union_left)
    have hmB' : ∀ p, p = m₁ ∨ p = m₂ → range p ⊆ A ∪ B ∪ B' := fun p hp =>
      (hB'.subset p (by simp only [List.mem_cons]; tauto)).trans subset_union_right
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc₀ hPA
    rcases hc₀ with (((h | h | h) | h | h) | h | h) | h
    · exact hPA _ (by tauto)
    · exact hmB' _ (by tauto)
    · exact hPA _ (by tauto)
    · exact hkB _ (by tauto)
    · exact hPA _ (by tauto)
    · exact hmB' _ (by tauto)
    · exact hPA _ (by tauto)
    · exact hkB _ (by tauto)
  refine ⟨hCHV'.isOfType.of_homeomorph e.symm, ?_, hsub, ?_⟩
  · exact IsClosedChain.of_map hCHV'.isClosedChain hlen F (hiU.mono (iUnion₂_subset hsub))
      fun i hi s => hget i hi (hlen ▸ hi) s
  · intro a ha hpl
    simp only [mem_iUnion, mem_range, exists_prop] at ha
    obtain ⟨c₀, hc₀, s, hs⟩ := ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₀
    refine hCHV'.not_isPlanarAt (e a) ?_ ((isPlanarAt_homeomorph_iff e).2 hpl)
    have hFi := hget i hi (hlen ▸ hi) s
    simp only [List.get_eq_getElem] at hFi
    rw [he, ← hs, hFi]
    exact mem_biUnion (List.getElem_mem _) (mem_range_self s)

end Surface
