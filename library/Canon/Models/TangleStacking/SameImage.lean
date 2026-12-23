import Canon.Models.TangleStacking.StraightZone

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The component of a point of the parameter domain. -/
def compOf {n m : ℕ} (x : (Fin n × I × I) ⊕ (Fin m × Circle × I)) : Fin n ⊕ Fin m :=
  Sum.map Prod.fst Prod.fst x

/-- A constant path is forward on its component. -/
theorem const_mem_forwardPaths {n m : ℕ} (x : (Fin n × I × I) ⊕ (Fin m × Circle × I)) :
    (fun _ : I => x) ∈ forwardPaths (compOf x) := by
  rcases x with ⟨b, t, s⟩ | ⟨j, z, s⟩
  · exact ⟨.const _ t, .const _ s, monotone_const, monotone_const, rfl⟩
  · exact ⟨.const _ (Complex.arg z), .const _ s, monotone_const, monotone_const, by
      simp only [ContinuousMap.const_apply, Circle.exp_arg]⟩

/-- A forward path stays on its component. -/
theorem compOf_of_mem_forwardPaths {n m : ℕ} {c : Fin n ⊕ Fin m}
    {γ : I → (Fin n × I × I) ⊕ (Fin m × Circle × I)} (h : γ ∈ forwardPaths c) (u : I) :
    compOf (γ u) = c := by
  rcases c with b | j
  · obtain ⟨t, s, -, -, rfl⟩ := h
    rfl
  · obtain ⟨θ, s, -, -, rfl⟩ := h
    rfl

/-- Each labelled point of a tangle assembled from `F` is a constant flag in `F`. -/
theorem const_mem_of_isAssembledFrom {T : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    ((fun _ : I => T.toFun x), T.label (compOf x)) ∈ F := by
  obtain ⟨n, u, -, -, -, hu⟩ := h.2 _ (mem_iUnion.2 ⟨_, _, const_mem_forwardPaths x, rfl⟩)
  exact hu 0

/-- A labelled point of one tangle assembled from `F` is a labelled point of every other tangle
assembled from `F`. -/
theorem exists_eq_of_isAssembledFrom {T T' : RibbonTangle Lab}
    {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} (h : T.IsAssembledFrom F) (h' : T'.IsAssembledFrom F)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    ∃ x', T'.toFun x' = T.toFun x ∧ T'.label (compOf x') = T.label (compOf x) := by
  obtain ⟨c, hc⟩ := mem_iUnion.1 (h'.1 (const_mem_of_isAssembledFrom h x))
  obtain ⟨γ, hγ, hq⟩ := hc
  refine ⟨γ 0, (congrFun (congrArg Prod.fst hq) 0).symm, ?_⟩
  rw [compOf_of_mem_forwardPaths hγ 0]
  exact (congrArg Prod.snd hq).symm

/-- Two tangles assembled from the same flags have the same points. -/
theorem range_eq_of_isAssembledFrom {T T' : RibbonTangle Lab}
    {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} (h : T.IsAssembledFrom F) (h' : T'.IsAssembledFrom F) :
    range T.toFun = range T'.toFun := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx', -⟩ := exists_eq_of_isAssembledFrom h h' x
    exact ⟨x', hx'⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx', -⟩ := exists_eq_of_isAssembledFrom h' h x
    exact ⟨x', hx'⟩

/-- The image of the component `c` of a tangle. -/
def compImage (T : RibbonTangle Lab) : Fin T.bands ⊕ Fin T.annuli → Set (ℝ × ℝ × ℝ)
  | .inl b => range fun p : I × I => T.toFun (.inl (b, p))
  | .inr j => range fun q : Circle × I => T.toFun (.inr (j, q))

/-- The image of a component is compact. -/
theorem isCompact_compImage (T : RibbonTangle Lab) (c : Fin T.bands ⊕ Fin T.annuli) :
    IsCompact (compImage T c) := by
  rcases c with b | j
  · exact isCompact_range (T.toFun.continuous.comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  · exact isCompact_range (T.toFun.continuous.comp
      (continuous_inr.comp (continuous_const.prodMk continuous_id)))

/-- The image of a component is connected. -/
theorem isPreconnected_compImage (T : RibbonTangle Lab) (c : Fin T.bands ⊕ Fin T.annuli) :
    IsPreconnected (compImage T c) := by
  rcases c with b | j
  · exact isPreconnected_range (T.toFun.continuous.comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  · exact isPreconnected_range (T.toFun.continuous.comp
      (continuous_inr.comp (continuous_const.prodMk continuous_id)))

/-- A point lies in the image of its component. -/
theorem mem_compImage_compOf (T : RibbonTangle Lab)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    T.toFun x ∈ compImage T (compOf x) := by
  rcases x with ⟨b, p⟩ | ⟨j, q⟩
  · exact ⟨p, rfl⟩
  · exact ⟨q, rfl⟩

/-- A point of the image of a component is the image of a point of that component. -/
theorem exists_of_mem_compImage {T : RibbonTangle Lab} {c : Fin T.bands ⊕ Fin T.annuli}
    {y : ℝ × ℝ × ℝ} (hy : y ∈ compImage T c) : ∃ x, compOf x = c ∧ T.toFun x = y := by
  rcases c with b | j
  · obtain ⟨p, rfl⟩ := hy
    exact ⟨.inl (b, p), rfl, rfl⟩
  · obtain ⟨q, rfl⟩ := hy
    exact ⟨.inr (j, q), rfl, rfl⟩

/-- The image of a component is not empty. -/
theorem compImage_nonempty (T : RibbonTangle Lab) (c : Fin T.bands ⊕ Fin T.annuli) :
    (compImage T c).Nonempty := by
  rcases c with b | j
  · exact ⟨_, (0, 0), rfl⟩
  · exact ⟨_, (1, 0), rfl⟩

/-- The images of two distinct components are disjoint. -/
theorem disjoint_compImage (T : RibbonTangle Lab) {c d : Fin T.bands ⊕ Fin T.annuli}
    (hcd : c ≠ d) : Disjoint (compImage T c) (compImage T d) := by
  rw [Set.disjoint_left]
  intro y hc hd
  obtain ⟨x, rfl, rfl⟩ := exists_of_mem_compImage hc
  obtain ⟨x', hx', hxx'⟩ := exists_of_mem_compImage hd
  exact hcd (hx' ▸ (congrArg compOf (T.isEmbedding.injective hxx')).symm)

/-- A component whose image is the same as, or lies in, that of another is that component. -/
theorem eq_of_compImage_subset (T : RibbonTangle Lab) {c d : Fin T.bands ⊕ Fin T.annuli}
    (h : compImage T c ⊆ compImage T d) : c = d := by
  by_contra hcd
  obtain ⟨y, hy⟩ := compImage_nonempty T c
  exact Set.disjoint_left.1 (disjoint_compImage T hcd) hy (h hy)

/-- The points of a tangle are the union of the images of its components. -/
theorem mem_range_iff (T : RibbonTangle Lab) (y : ℝ × ℝ × ℝ) :
    y ∈ range T.toFun ↔ ∃ c, y ∈ compImage T c := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, mem_compImage_compOf T x⟩
  · rintro ⟨c, hc⟩
    obtain ⟨x, -, rfl⟩ := exists_of_mem_compImage hc
    exact ⟨x, rfl⟩

/-- If the points of `T` lie on `T'`, the image of each component of `T` lies in the image of one
component of `T'` (a connected set in a finite disjoint union of closed sets lies in one). -/
theorem exists_compImage_subset {T T' : RibbonTangle Lab}
    (hK : range T.toFun ⊆ range T'.toFun) (c : Fin T.bands ⊕ Fin T.annuli) :
    ∃ c', compImage T c ⊆ compImage T' c' := by
  obtain ⟨y₀, hy₀⟩ := compImage_nonempty T c
  obtain ⟨c', hc'⟩ := (mem_range_iff T' y₀).1
    (hK ((mem_range_iff T y₀).2 ⟨c, hy₀⟩))
  refine ⟨c', ?_⟩
  set u := compImage T' c'
  set v := ⋃ (d : Fin T'.bands ⊕ Fin T'.annuli) (_ : d ≠ c'), compImage T' d
  have hu : IsClosed u := (isCompact_compImage T' c').isClosed
  have hv : IsClosed v :=
    isClosed_iUnion_of_finite fun d => isClosed_iUnion_of_finite fun _ =>
      (isCompact_compImage T' d).isClosed
  have hcov : compImage T c ⊆ u ∪ v := by
    intro y hy
    obtain ⟨d, hd⟩ := (mem_range_iff T' y).1 (hK ((mem_range_iff T y).2 ⟨c, hy⟩))
    by_cases hdc : d = c'
    · subst hdc
      exact Or.inl hd
    · exact Or.inr (mem_iUnion₂.2 ⟨d, hdc, hd⟩)
  have huv : compImage T c ∩ (u ∩ v) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hyu hyv
    obtain ⟨d, hdc, hd⟩ := mem_iUnion₂.1 hyv
    exact Set.disjoint_left.1 (disjoint_compImage T' hdc) hd hyu
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_compImage T c) u v hu hv
    hcov huv with h | h
  · exact h
  · exfalso
    obtain ⟨d, hdc, hd⟩ := mem_iUnion₂.1 (h hy₀)
    exact Set.disjoint_left.1 (disjoint_compImage T' hdc) hd hc'

/-- If two tangles have the same points, the image of each component of the one is the image of
a component of the other. -/
theorem exists_compImage_eq {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (c : Fin T.bands ⊕ Fin T.annuli) : ∃ c', compImage T c = compImage T' c' := by
  obtain ⟨c', hc'⟩ := exists_compImage_subset hK.le c
  obtain ⟨c'', hc''⟩ := exists_compImage_subset hK.ge c'
  have : c = c'' := eq_of_compImage_subset T (hc'.trans hc'')
  subst this
  exact ⟨c', Subset.antisymm hc' hc''⟩

/-- Two continuous injective maps of compact spaces into a Hausdorff space with the same image
differ by a homeomorphism of their domains. -/
theorem exists_homeomorph_of_range_eq {X X' Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace X'] [CompactSpace X'] [TopologicalSpace Y] [T2Space Y] {f₁ : X → Y}
    {f₂ : X' → Y} (h₁ : Continuous f₁) (i₁ : Function.Injective f₁) (h₂ : Continuous f₂)
    (i₂ : Function.Injective f₂) (h : range f₁ = range f₂) :
    ∃ ρ : X ≃ₜ X', ∀ x, f₁ x = f₂ (ρ x) := by
  have e₁ := (h₁.isClosedEmbedding i₁).isEmbedding
  have e₂ := (h₂.isClosedEmbedding i₂).isEmbedding
  have key : ∀ z : range f₂, f₂ (e₂.toHomeomorph.symm z) = z := fun z => by
    have := congrArg Subtype.val (e₂.toHomeomorph.apply_symm_apply z)
    rwa [Topology.IsEmbedding.toHomeomorph_apply_coe] at this
  refine ⟨(e₁.toHomeomorph.trans (Homeomorph.setCongr h)).trans e₂.toHomeomorph.symm,
    fun x => ?_⟩
  simp only [Homeomorph.trans_apply]
  rw [key]
  rfl

/-- A band of a tangle has a point on one of the two planes (its end `t = 0`). -/
theorem exists_end_mem_compImage (T : RibbonTangle Lab) (b : Fin T.bands) :
    ∃ y ∈ compImage T (.inl b), y.2.2 = 0 ∨ y.2.2 = 1 := by
  have hsp := T.slot_spec b false
  refine ⟨T.toFun (.inl (b, (if false then 1 else 0), 0)), ⟨_, rfl⟩, ?_⟩
  rcases hs : T.slot (b, false) with k | k
  · simp only [hs] at hsp
    left
    rw [hsp.2 0]
    rfl
  · simp only [hs] at hsp
    right
    rw [hsp.2 0]
    rfl

/-- An annulus of a tangle lies strictly between the two planes. -/
theorem height_mem_Ioo_of_mem_compImage (T : RibbonTangle Lab) (j : Fin T.annuli)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ compImage T (.inr j)) : y.2.2 ∈ Ioo 0 1 := by
  obtain ⟨q, rfl⟩ := hy
  rcases T.mem_Ioo (.inr (j, q)) with h | ⟨b, e, s, h⟩
  · exact h
  · cases h

/-- If two tangles have the same points, the image of each band of the one is the image of a
band of the other (a band reaches the planes, an annulus does not). -/
theorem exists_band_compImage_eq {T T' : RibbonTangle Lab}
    (hK : range T.toFun = range T'.toFun) (b : Fin T.bands) :
    ∃ b', compImage T (.inl b) = compImage T' (.inl b') := by
  obtain ⟨c', hc'⟩ := exists_compImage_eq hK (.inl b)
  rcases c' with b' | j'
  · exact ⟨b', hc'⟩
  · exfalso
    obtain ⟨y, hy, hy'⟩ := exists_end_mem_compImage T b
    have := height_mem_Ioo_of_mem_compImage T' j' (hc' ▸ hy)
    rcases hy' with h | h <;> rw [h] at this <;> simp at this

/-- If two tangles have the same points, the image of each annulus of the one is the image of an
annulus of the other. -/
theorem exists_annulus_compImage_eq {T T' : RibbonTangle Lab}
    (hK : range T.toFun = range T'.toFun) (j : Fin T.annuli) :
    ∃ j', compImage T (.inr j) = compImage T' (.inr j') := by
  obtain ⟨c', hc'⟩ := exists_compImage_eq hK (.inr j)
  rcases c' with b' | j'
  · exfalso
    obtain ⟨y, hy, hy'⟩ := exists_end_mem_compImage T' b'
    have := height_mem_Ioo_of_mem_compImage T j (hc' ▸ hy)
    rcases hy' with h | h <;> rw [h] at this <;> simp at this
  · exact ⟨j', hc'⟩

/-- If two tangles have the same points, each band of the one is a reparametrised band of the
other: `T (b, p) = T' (b', ρ p)` for a homeomorphism `ρ` of the square. -/
theorem exists_band_reparam {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (b : Fin T.bands) :
    ∃ (b' : Fin T'.bands) (ρ : I × I ≃ₜ I × I),
      ∀ p, T.toFun (.inl (b, p)) = T'.toFun (.inl (b', ρ p)) := by
  obtain ⟨b', hb'⟩ := exists_band_compImage_eq hK b
  have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
      Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
    S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
  have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
      Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' h => by
    have := S.isEmbedding.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
    exact this
  obtain ⟨ρ, hρ⟩ := exists_homeomorph_of_range_eq (hc T b) (hi T b) (hc T' b') (hi T' b') hb'
  exact ⟨b', ρ, hρ⟩

/-- If two tangles have the same points, each annulus of the one is a reparametrised annulus of
the other: `T (j, q) = T' (j', ρ q)` for a homeomorphism `ρ` of the annulus. -/
theorem exists_annulus_reparam {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (j : Fin T.annuli) :
    ∃ (j' : Fin T'.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (j', ρ q)) := by
  obtain ⟨j', hj'⟩ := exists_annulus_compImage_eq hK j
  have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
      Continuous fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c =>
    S.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
  have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
      Function.Injective fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c q q' h => by
    have := S.isEmbedding.injective h
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
    exact this
  obtain ⟨ρ, hρ⟩ := exists_homeomorph_of_range_eq (hc T j) (hi T j) (hc T' j') (hi T' j') hj'
  exact ⟨j', ρ, hρ⟩

/-- If two tangles have the same points, their bands correspond: the band of `T'` with the same
image. -/
def bandEquiv {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun) :
    Fin T.bands ≃ Fin T'.bands :=
  Equiv.ofBijective (fun b => (exists_band_compImage_eq hK b).choose) (by
    constructor
    · intro b₁ b₂ h
      have h₁ := (exists_band_compImage_eq hK b₁).choose_spec
      have h₂ := (exists_band_compImage_eq hK b₂).choose_spec
      simp only at h
      rw [h] at h₁
      have := eq_of_compImage_subset T (h₁.trans h₂.symm).le
      exact Sum.inl_injective this
    · intro b'
      obtain ⟨b, hb⟩ := exists_band_compImage_eq hK.symm b'
      refine ⟨b, ?_⟩
      have h₁ := (exists_band_compImage_eq hK b).choose_spec
      have := eq_of_compImage_subset T' (h₁.symm.trans hb.symm).le
      exact Sum.inl_injective this)

/-- Corresponding bands have the same image. -/
theorem compImage_bandEquiv {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (b : Fin T.bands) : compImage T (.inl b) = compImage T' (.inl (bandEquiv hK b)) :=
  (exists_band_compImage_eq hK b).choose_spec

/-- If two tangles have the same points, their annuli correspond: the annulus of `T'` with the
same image. -/
def annulusEquiv {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun) :
    Fin T.annuli ≃ Fin T'.annuli :=
  Equiv.ofBijective (fun j => (exists_annulus_compImage_eq hK j).choose) (by
    constructor
    · intro j₁ j₂ h
      have h₁ := (exists_annulus_compImage_eq hK j₁).choose_spec
      have h₂ := (exists_annulus_compImage_eq hK j₂).choose_spec
      simp only at h
      rw [h] at h₁
      have := eq_of_compImage_subset T (h₁.trans h₂.symm).le
      exact Sum.inr_injective this
    · intro j'
      obtain ⟨j, hj⟩ := exists_annulus_compImage_eq hK.symm j'
      refine ⟨j, ?_⟩
      have h₁ := (exists_annulus_compImage_eq hK j).choose_spec
      have := eq_of_compImage_subset T' (h₁.symm.trans hj.symm).le
      exact Sum.inr_injective this)

/-- Corresponding annuli have the same image. -/
theorem compImage_annulusEquiv {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (j : Fin T.annuli) : compImage T (.inr j) = compImage T' (.inr (annulusEquiv hK j)) :=
  (exists_annulus_compImage_eq hK j).choose_spec

/-- The corresponding components of two tangles with the same points. -/
theorem compImage_sumMap {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (c : Fin T.bands ⊕ Fin T.annuli) :
    compImage T c = compImage T' (Sum.map (bandEquiv hK) (annulusEquiv hK) c) := by
  rcases c with b | j
  · exact compImage_bandEquiv hK b
  · exact compImage_annulusEquiv hK j

/-- Two tangles assembled from the same flags give corresponding components the same label. -/
theorem label_sumMap {T T' : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) (h' : T'.IsAssembledFrom F) (c : Fin T.bands ⊕ Fin T.annuli) :
    T'.label (Sum.map (bandEquiv (range_eq_of_isAssembledFrom h h'))
      (annulusEquiv (range_eq_of_isAssembledFrom h h')) c) = T.label c := by
  set hK := range_eq_of_isAssembledFrom h h'
  obtain ⟨y, hy⟩ := compImage_nonempty T c
  obtain ⟨x, hxc, rfl⟩ := exists_of_mem_compImage hy
  obtain ⟨x', hx', hl⟩ := exists_eq_of_isAssembledFrom h h' x
  have h1 : T'.toFun x' ∈ compImage T' (compOf x') := mem_compImage_compOf T' x'
  have h2 : T'.toFun x' ∈ compImage T' (Sum.map (bandEquiv hK) (annulusEquiv hK) c) := by
    rw [← compImage_sumMap hK c, hx']
    exact hy
  have hcc : compOf x' = Sum.map (bandEquiv hK) (annulusEquiv hK) c := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_compImage T' hne) h1 h2
  rw [← hcc, hl, hxc]

/-- Two tangles with the same ends assembled from the same flags and without annuli are
isotopic: by the constant isotopy, the bands corresponding by their images and reparametrised by
homeomorphisms of the square. -/
theorem isotopic_of_isAssembledFrom_of_annuli_eq_zero {T T' : RibbonTangle Lab}
    {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} (h : T.IsAssembledFrom F) (h' : T'.IsAssembledFrom F)
    (hs : T.source = T'.source) (ht : T.target = T'.target) (ha : T.annuli = 0) :
    T.Isotopic T' := by
  set hK := range_eq_of_isAssembledFrom h h'
  have hρ : ∀ b : Fin T.bands, ∃ ρ : I × I ≃ₜ I × I,
      ∀ p, T.toFun (.inl (b, p)) = T'.toFun (.inl (bandEquiv hK b, ρ p)) := fun b => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
      S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' hpp => by
      have := S.isEmbedding.injective hpp
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T b) (hi T b) (hc T' _) (hi T' _)
      (compImage_bandEquiv hK b)
  choose ρb hρb using hρ
  refine ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb,
    fun _ => Homeomorph.refl _, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, label_sumMap h h', fun b p => (hρb b p).symm ▸ rfl,
    fun j p => ?_, fun j => ?_⟩
  · exact (Fin.elim0 (ha ▸ j))
  · exact (Fin.elim0 (ha ▸ j))

/-- Two stackings of the same pair of tangles, with the same ends and without annuli, are
isotopic. -/
theorem isotopic_of_isStacking_of_annuli_eq_zero {T₁ T₂ T T' : RibbonTangle Lab}
    (h : T₁.IsStacking T₂ T) (h' : T₁.IsStacking T₂ T') (hs : T.source = T'.source)
    (ht : T.target = T'.target) (ha : T.annuli = 0) : T.Isotopic T' :=
  isotopic_of_isAssembledFrom_of_annuli_eq_zero h h' hs ht ha

end TangleStacking
