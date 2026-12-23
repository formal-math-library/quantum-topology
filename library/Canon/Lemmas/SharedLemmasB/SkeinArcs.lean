import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# Pieces of the annuli of a framed link

The skein relation of `Kauffman.skeinRelations` asks that the two strips of each picture are the
parts of the annuli of the framed link over two arcs of circles, with the four ends of the pictures
at the ends of the arcs.  This follows from the position of the ends alone: a strip which is open
in the annuli up to its two ends, and connected without them, is such a part as soon as its ends are
cross-sections of annuli.

## Main statements

* `SharedLemmasB.exists_arc`: a connected open part of a disjoint union of annuli between two
  cross-sections lies over an arc.
* `SharedLemmasB.exists_bandOnto`: a strip of a picture is the part of an annulus over an arc.
* `SharedLemmasB.fibreClause_of_bandOnto`: the condition on the two strips of a picture.
-/

open Set Topology unitInterval

noncomputable section

namespace SharedLemmasB

variable {ι : Type*}

/-- **Arcs of annuli.**  In a disjoint union of annuli let `U` be a connected open set which is
bounded by two cross-sections.  Then the closure of `U` is the part of one of the annuli over an
arc of the circle, with the two cross-sections at its ends. -/
theorem exists_arc [TopologicalSpace ι] [DiscreteTopology ι] {U F F' : Set (ι × Circle × I)}
    {k k' : ι} {α α' : ℝ} (hF : F = {x | x.1 = k ∧ x.2.1 = Circle.exp α})
    (hF' : F' = {x | x.1 = k' ∧ x.2.1 = Circle.exp α'}) (hFF' : Disjoint F F') (hU : IsOpen U)
    (hUc : IsPreconnected U) (hcl : IsClosed (U ∪ (F ∪ F'))) (hUF : Disjoint U (F ∪ F'))
    (hk : ∃ x ∈ U, x.1 = k) (hk' : ∃ x ∈ U, x.1 = k') :
    ∃ a ℓ : ℝ, 0 < ℓ ∧ ℓ < 2 * Real.pi ∧
      U ∪ (F ∪ F') = {x | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Icc a (a + ℓ)} ∧
      ((F = {x | x.1 = k ∧ x.2.1 = Circle.exp a} ∧
          F' = {x | x.1 = k ∧ x.2.1 = Circle.exp (a + ℓ)}) ∨
        (F' = {x | x.1 = k ∧ x.2.1 = Circle.exp a} ∧
          F = {x | x.1 = k ∧ x.2.1 = Circle.exp (a + ℓ)})) := by
  have hpi := Real.two_pi_pos
  -- the two cross-sections lie on one annulus
  have hUk : ∀ x ∈ U, x.1 = k := by
    obtain ⟨x₀, hx₀, rfl⟩ := hk
    intro x hx
    exact (hUc.image Prod.fst continuous_fst.continuousOn).subsingleton ⟨x, hx, rfl⟩
      ⟨x₀, hx₀, rfl⟩
  obtain rfl : k = k' := by
    obtain ⟨x₀, hx₀, rfl⟩ := hk'
    exact (hUk x₀ hx₀).symm
  -- the second one at an angle after the first
  obtain ⟨γ, ⟨hγ1, hγ2⟩, hγ⟩ := Circle.periodic_exp.exists_mem_Ico hpi α' α
  have hγα : α < γ := by
    refine lt_of_le_of_ne hγ1 fun h => ?_
    have hx : ((k, Circle.exp α, 0) : ι × Circle × I) ∈ F ∩ F' := by
      rw [hF, hF', hγ, ← h]
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    exact hFF'.le_bot hx
  rw [hγ] at hF'
  have hV : ∀ a b, IsOpen {x : ι × Circle × I | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo a b} :=
    fun a b => ((isOpen_discrete {k}).preimage continuous_fst).inter
      ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).preimage
        (continuous_fst.comp continuous_snd))
  have hVc : ∀ a b,
      IsPreconnected {x : ι × Circle × I | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo a b} := fun a b => by
    have h := (isPreconnected_singleton (x := k)).prod
      ((isPreconnected_Ioo.image Circle.exp Circle.exp.continuous.continuousOn).prod
        (isPreconnected_univ (α := I)) (s := Circle.exp '' Ioo a b))
    convert! h using 1
    ext x
    simp
  -- an open arc off the cross-sections which contains `U` is `U`
  have hVU : ∀ a b, Disjoint {x : ι × Circle × I | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo a b}
      (F ∪ F') → U ⊆ {x | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo a b} →
      U = {x | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo a b} := fun a b hd hsub => by
    refine hsub.antisymm (IsPreconnected.subset_left_of_subset_union hU hcl.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 subset_union_left) (fun x hx => ?_) ?_ (hVc a b))
    · by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr fun h => h.elim hxU fun h => hd.le_bot ⟨hx, h⟩
    · obtain ⟨x₀, hx₀, -⟩ := hk
      exact ⟨x₀, hsub hx₀, hx₀⟩
  have hclosed : ∀ a b : ℝ, a ≤ b →
      ({x : ι × Circle × I | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo a b} ∪
        ({x | x.1 = k ∧ x.2.1 = Circle.exp a} ∪ {x | x.1 = k ∧ x.2.1 = Circle.exp b})) =
      {x | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Icc a b} := fun a b hab => by
    ext x
    constructor
    · rintro (⟨h1, t, ht, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, t, ⟨ht.1.le, ht.2.le⟩, h2⟩
      · exact ⟨h1, a, ⟨le_rfl, hab⟩, h2.symm⟩
      · exact ⟨h1, b, ⟨hab, le_rfl⟩, h2.symm⟩
    · rintro ⟨h1, t, ⟨ht1, ht2⟩, h2⟩
      rcases ht1.eq_or_lt with rfl | ht1
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      rcases ht2.eq_or_lt with rfl | ht2
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
      · exact Or.inl ⟨h1, t, ⟨ht1, ht2⟩, h2⟩
  have hfull : Circle.exp (α + 2 * Real.pi) = Circle.exp α := Circle.periodic_exp α
  have hinj : InjOn Circle.exp (Ico α (α + 2 * Real.pi)) := Circle.exp_injOn_Ico (by simp)
  have hV₁ : Disjoint {x : ι × Circle × I | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo α γ} (F ∪ F') := by
    rw [Set.disjoint_left, hF, hF']
    rintro x ⟨-, t, ht, hx⟩ (⟨-, h⟩ | ⟨-, h⟩)
    · have := hinj ⟨ht.1.le, ht.2.trans hγ2⟩ ⟨le_rfl, by linarith⟩ (hx.trans h)
      linarith [ht.1]
    · have := hinj ⟨ht.1.le, ht.2.trans hγ2⟩ ⟨hγ1, hγ2⟩ (hx.trans h)
      linarith [ht.2]
  have hV₂ : Disjoint {x : ι × Circle × I | x.1 = k ∧ x.2.1 ∈
      Circle.exp '' Ioo γ (α + 2 * Real.pi)} (F ∪ F') := by
    rw [Set.disjoint_left, hF, hF']
    rintro x ⟨-, t, ht, hx⟩ (⟨-, h⟩ | ⟨-, h⟩)
    · have := hinj ⟨hγ1.trans ht.1.le, ht.2⟩ ⟨le_rfl, by linarith⟩ (hx.trans h)
      linarith [ht.1]
    · have := hinj ⟨hγ1.trans ht.1.le, ht.2⟩ ⟨hγ1, hγ2⟩ (hx.trans h)
      linarith [ht.1]
  have hsub : U ⊆ {x : ι × Circle × I | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo α γ} ∪
      {x | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo γ (α + 2 * Real.pi)} := by
    rintro ⟨i, θ, t⟩ hx
    have hi := hUk _ hx
    have hθ : ∃ s, Circle.exp s = θ := ⟨Complex.arg θ, Circle.exp_arg θ⟩
    obtain ⟨s₀, rfl⟩ := hθ
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := Circle.periodic_exp.exists_mem_Ico hpi s₀ α
    rcases hs1.eq_or_lt with rfl | hs1
    · exact absurd (hF ▸ ⟨hi, hs⟩ : (i, Circle.exp s₀, t) ∈ F) fun h => hUF.le_bot ⟨hx, Or.inl h⟩
    rcases lt_trichotomy s γ with h | rfl | h
    · exact Or.inl ⟨hi, s, ⟨hs1, h⟩, hs.symm⟩
    · exact absurd (hF' ▸ ⟨hi, hs⟩ : (i, Circle.exp s₀, t) ∈ F') fun h => hUF.le_bot ⟨hx, Or.inr h⟩
    · exact Or.inr ⟨hi, s, ⟨h, hs2⟩, hs.symm⟩
  have hdisj : Disjoint {x : ι × Circle × I | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo α γ}
      {x | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Ioo γ (α + 2 * Real.pi)} := by
    rw [Set.disjoint_left]
    rintro x ⟨-, t, ht, hx⟩ ⟨-, t', ht', hx'⟩
    have := hinj ⟨ht.1.le, ht.2.trans hγ2⟩ ⟨hγ1.trans ht'.1.le, ht'.2⟩ (hx.trans hx'.symm)
    linarith [ht.2, ht'.1]
  rcases hUc.subset_or_subset (hV _ _) (hV _ _) hdisj hsub with h | h
  · refine ⟨α, γ - α, by linarith, by linarith, ?_, Or.inl ⟨hF, ?_⟩⟩
    · rw [hVU _ _ hV₁ h, hF, hF', hclosed _ _ hγ1, add_sub_cancel]
    · rw [hF', add_sub_cancel]
  · refine ⟨γ, α + 2 * Real.pi - γ, by linarith, by linarith, ?_, Or.inr ⟨hF', ?_⟩⟩
    · rw [hVU _ _ hV₂ h, union_comm F F', hF, hF', ← hfull, hclosed _ _ hγ2.le, add_sub_cancel]
    · rw [hF, add_sub_cancel, hfull]

variable {M : Type*} [TopologicalSpace M]

/-- The annuli of a framed link are the image of its annulus map. -/
theorem ribbon_eq_range (L : FramedLink M) : L.ribbon = range L.ribbonMap := by
  ext x
  exact ⟨fun ⟨k, θ, s, h⟩ => ⟨(k, θ, s), h⟩, fun ⟨⟨k, θ, s⟩, h⟩ => ⟨k, θ, s, h⟩⟩

/-- The annulus map of a framed link is injective. -/
theorem ribbonMap_injective (L : FramedLink M) : Function.Injective L.ribbonMap := by
  rintro ⟨k, θ, s⟩ ⟨k', θ', s'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj (@L.injective (k, _) (k', _) h)
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  have h' := congrArg Subtype.val (Prod.mk.inj h).1
  simp only [FramedLink.band] at h'
  obtain rfl : s = s' := Subtype.ext (by linarith)
  rfl

/-- The annulus map of a framed link is continuous. -/
theorem continuous_ribbonMap (L : FramedLink M) [TopologicalSpace L.ι] [DiscreteTopology L.ι] :
    Continuous L.ribbonMap := by
  refine continuous_prod_of_discrete_left.2 fun k => (L.toFun k).continuous.comp ?_
  have hb : Continuous FramedLink.band := Continuous.subtype_mk (by fun_prop) _
  exact continuous_fst.prodMk ((hb.comp continuous_snd).prodMk continuous_const)

/-- **Strips of a picture.**  Let `S` be a closed part of the cube whose image under the chart `β`
lies in the annuli of the framed link `L`, is open there up to two parts `E` and `E'` which are
cross-sections of annuli, and is connected without them.  Then the image of `S` is the part of an
annulus over an arc of the circle, with the images of `E` and `E'` at the ends. -/
theorem exists_bandOnto [T2Space M] (L : FramedLink M) {β : C(SkeinCube, M)}
    (hβ : Function.Injective β) {S E E' : Set SkeinCube} (hS : IsClosed S) (hES : E ∪ E' ⊆ S)
    (hd : Disjoint E E') (hSL : β '' S ⊆ L.ribbon) (hconn : IsPreconnected (S \ (E ∪ E')))
    {O : Set M} (hO : IsOpen O) (hOL : O ∩ L.ribbon = β '' (S \ (E ∪ E')))
    (hE : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' E)
    (hE' : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' E')
    (hcl : ∃ p ∈ E, p ∈ closure (S \ (E ∪ E'))) (hcl' : ∃ p ∈ E', p ∈ closure (S \ (E ∪ E'))) :
    ∃ b ∈ L.bands, Kauffman.BandOnto L.ribbonMap β b S E E' := by
  let _ : TopologicalSpace L.ι := ⊥
  have : DiscreteTopology L.ι := ⟨rfl⟩
  have hρc := continuous_ribbonMap L
  have hρi := ribbonMap_injective L
  have hρcl : IsClosedMap L.ribbonMap := hρc.isClosedMap
  obtain ⟨k, α, hE⟩ := hE
  obtain ⟨k', α', hE'⟩ := hE'
  rw [ribbon_eq_range] at hSL hOL
  have hU : L.ribbonMap ⁻¹' O = L.ribbonMap ⁻¹' (β '' (S \ (E ∪ E'))) := by
    rw [← hOL, preimage_inter, preimage_range, inter_univ]
  have hF : L.arcFibre k α = L.ribbonMap ⁻¹' (β '' E) := by rw [← hE, hρi.preimage_image]
  have hF' : L.arcFibre k' α' = L.ribbonMap ⁻¹' (β '' E') := by rw [← hE', hρi.preimage_image]
  have hUFF : L.ribbonMap ⁻¹' O ∪ (L.arcFibre k α ∪ L.arcFibre k' α') =
      L.ribbonMap ⁻¹' (β '' S) := by
    rw [hU, hF, hF', ← preimage_union, ← preimage_union, ← image_union, ← image_union,
      sdiff_union_of_subset hES]
  -- an annulus with a cross-section at the end of the strip meets the strip
  have hmeet : ∀ (k : L.ι) (α : ℝ) (E₀ : Set SkeinCube),
      L.arcFibre k α = L.ribbonMap ⁻¹' (β '' E₀) → E₀ ⊆ S →
      (∃ p ∈ E₀, p ∈ closure (S \ (E ∪ E'))) → ∃ x ∈ L.ribbonMap ⁻¹' O, x.1 = k := by
    intro k α E₀ hE₀ hE₀S ⟨p, hp, hpcl⟩
    by_contra hcon
    push Not at hcon
    have hsub : β '' (S \ (E ∪ E')) ⊆ L.ribbonMap '' {x | x.1 ≠ k} := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨y, hy⟩ := hSL ⟨q, hq.1, rfl⟩
      exact ⟨y, hcon y (hU ▸ ⟨q, hq, hy.symm⟩), hy⟩
    have hclosed : IsClosed (L.ribbonMap '' {x | x.1 ≠ k}) :=
      hρcl _ ((isClosed_discrete {i | i ≠ k}).preimage continuous_fst)
    obtain ⟨y, hy, hyp⟩ := closure_minimal hsub hclosed
      (image_closure_subset_closure_image β.continuous ⟨p, hpcl, rfl⟩)
    have hy' : y ∈ L.arcFibre k α := hE₀ ▸ ⟨p, hp, hyp.symm⟩
    exact hy hy'.1
  have hdisj : Disjoint (L.arcFibre k α) (L.arcFibre k' α') := by
    rw [hF, hF']
    exact ((Set.disjoint_image_iff hβ).2 hd).preimage _
  have hUc : IsPreconnected (L.ribbonMap ⁻¹' O) := by
    rw [hU]
    exact (hconn.image β β.continuous.continuousOn).preimage_of_isClosedMap hρi hρcl
      ((image_mono sdiff_subset).trans hSL)
  have hclosed : IsClosed (L.ribbonMap ⁻¹' O ∪ (L.arcFibre k α ∪ L.arcFibre k' α')) := by
    rw [hUFF]
    exact (hS.isCompact.image β.continuous).isClosed.preimage hρc
  have hUF : Disjoint (L.ribbonMap ⁻¹' O) (L.arcFibre k α ∪ L.arcFibre k' α') := by
    rw [hU, hF, hF', ← preimage_union, ← image_union]
    exact ((Set.disjoint_image_iff hβ).2 disjoint_sdiff_left).preimage _
  obtain ⟨a, ℓ, hℓ0, hℓ1, hset, hends⟩ := exists_arc (U := L.ribbonMap ⁻¹' O) (F := L.arcFibre k α)
    (F' := L.arcFibre k' α') rfl rfl hdisj (hO.preimage hρc) hUc hclosed hUF
    (hmeet k α E hF (subset_union_left.trans hES) hcl)
    (hmeet k' α' E' hF' (subset_union_right.trans hES) hcl')
  refine ⟨(L.arcBand k a ℓ, L.arcFibre k a, L.arcFibre k (a + ℓ)), ⟨k, a, ℓ, hℓ0, hℓ1, rfl⟩, ?_, ?_⟩
  · show L.ribbonMap '' L.arcBand k a ℓ = β '' S
    rw [show L.arcBand k a ℓ = L.ribbonMap ⁻¹' (β '' S) from hset.symm.trans hUFF,
      image_preimage_eq_of_subset hSL]
  · rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [← hE, h1]; rfl, by rw [← hE', h2]; rfl⟩
    · exact Or.inr ⟨by rw [← hE', h1]; rfl, by rw [← hE, h2]; rfl⟩

/-- Two disjoint strips which make up the part of a framed link in the chart `β`, each of them
the part of an annulus over an arc, satisfy the condition on fibres of the skein relation. -/
theorem fibreClause_of_bandOnto (L : FramedLink M) {β : C(SkeinCube, M)}
    (hβ : Function.Injective β) {S₁ E₁ E₁' S₂ E₂ E₂' : Set SkeinCube}
    (hL : β ⁻¹' L.ribbon = S₁ ∪ S₂) (hd : Disjoint S₁ S₂)
    (h₁ : ∃ b ∈ L.bands, Kauffman.BandOnto L.ribbonMap β b S₁ E₁ E₁')
    (h₂ : ∃ b ∈ L.bands, Kauffman.BandOnto L.ribbonMap β b S₂ E₂ E₂') :
    Kauffman.FibreClause L.ribbonMap L.bands β S₁ E₁ E₁' S₂ E₂ E₂' := by
  obtain ⟨b₁, hb₁, h₁⟩ := h₁
  obtain ⟨b₂, hb₂, h₂⟩ := h₂
  have hρi := ribbonMap_injective L
  refine ⟨b₁, hb₁, b₂, hb₂, ?_, ?_, h₁, h₂⟩
  · rw [← Set.disjoint_image_iff hρi, h₁.1, h₂.1, Set.disjoint_image_iff hβ]
    exact hd
  · rw [← hρi.preimage_image b₁.1, ← hρi.preimage_image b₂.1, h₁.1, h₂.1, ← preimage_union,
      ← image_union, ← hL, image_preimage_eq_inter_range, preimage_inter, ribbon_eq_range,
      preimage_range, univ_inter]

end SharedLemmasB
