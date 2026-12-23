/-
Products above embeddings of half-open cylinders, one component at a time.
-/
import Canon.Lemmas.Topology.EndProduct.Remainder
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components

An embedding of half-open cylinders takes components into components.  So product structures can be
found for one component at a time.

## Main results

* `EndProduct.IsProductAbove.exists_image`, `EndProduct.IsProductAbove.exists_preimage`: product
  structures on subspaces.
* `EndProduct.exists_isProductAbove_of_components`: product structures on the components give one on
  the whole space.
-/

open Set Topology Filter
open scoped unitInterval

namespace EndProduct

section Subspace

variable {P Q C D : Type*} [TopologicalSpace P] [TopologicalSpace C] {i : C → P} {A : Set C}
  {j : Q × Ioc (0 : ℝ) 1 → P × Ioc (0 : ℝ) 1} {κ : D × Ioc (0 : ℝ) 1 → C × Ioc (0 : ℝ) 1}

/-- A product structure on a subspace is one in the whole space. -/
theorem IsProductAbove.exists_image (hi : IsEmbedding i)
    (hlt : κ '' {q | (q.2 : ℝ) < 1} = Prod.map i id ⁻¹' (j '' {q | (q.2 : ℝ) < 1}))
    (heq : κ '' {q | (q.2 : ℝ) = 1} = Prod.map i id ⁻¹' (j '' {q | (q.2 : ℝ) = 1}))
    {Ψ : C × I → C × Ioc (0 : ℝ) 1} (h : IsProductAbove κ A Ψ) :
    ∃ Φ, IsProductAbove j (i '' A) Φ ∧ ∀ q, Φ (Prod.map i id q) = Prod.map i id (Ψ q) := by
  classical
  let Φ (q : P × I) : P × Ioc (0 : ℝ) 1 :=
    if h : ∃ c, i c = q.1 then Prod.map i id (Ψ (h.choose, q.2)) else (q.1, ⟨1, one_pos, le_rfl⟩)
  have hΦ (q) : Φ (Prod.map i id q) = Prod.map i id (Ψ q) := by
    have h : ∃ c, i c = (Prod.map i id q).1 := ⟨q.1, rfl⟩
    have h' : (h.choose, q.2) = q := Prod.ext (hi.injective h.choose_spec) rfl
    simp only [Φ, dif_pos h]
    exact congrArg (fun q => Prod.map i id (Ψ q)) h'
  have hi₁ : IsEmbedding (Prod.map i (id : I → I)) := hi.prodMap .id
  have hi₂ : Function.Injective (Prod.map i (id : Ioc (0 : ℝ) 1 → _)) :=
    hi.injective.prodMap Function.injective_id
  have hprod {Z : Type} (T : Set Z) : (i '' A) ×ˢ T = Prod.map i id '' (A ×ˢ T) := by
    simp [prodMap_image_prod]
  have himg (T : Set I) : Φ '' ((i '' A) ×ˢ T) = Prod.map i id '' (Ψ '' (A ×ˢ T)) := by
    rw [hprod, image_image, image_image]
    exact image_congr fun q _ => hΦ q
  refine ⟨Φ, ⟨?_, ?_, ?_, ?_, ?_⟩, hΦ⟩
  · rw [hprod]
    rintro _ ⟨q, hq, rfl⟩
    rw [ContinuousWithinAt, ← hi₁.map_nhdsWithin_eq, tendsto_map'_iff, hΦ]
    have hc : Continuous (Prod.map i (id : Ioc (0 : ℝ) 1 → _)) :=
      hi.continuous.prodMap continuous_id
    exact ((hc.tendsto _).comp (h.continuousOn q hq)).congr fun q => (hΦ q).symm
  · rw [hprod]
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
    rw [hΦ, hΦ] at e
    exact congrArg _ (h.injOn hq hq' (hi₂ e))
  · rw [himg, h.image_eq, hlt, image_sdiff hi₂, image_preimage_eq_inter_range, hprod, range_prodMap]
    ext ⟨x, t⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 => h2 ⟨h3, ?_⟩⟩
      obtain ⟨q, -, e⟩ := h1
      exact ⟨⟨q.1, congrArg Prod.fst e⟩, by simp⟩
    · exact fun h' => ⟨h'.1, fun h'' => h'.2 h''.1⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (hΦ (c, 1)).trans (by rw [h.apply_one c hc]; rfl)
  · rw [himg, h.image_zero, heq, image_inter_preimage, hprod]

/-- A product structure that keeps a subspace is one on the subspace. -/
theorem IsProductAbove.exists_preimage (hi : IsEmbedding i)
    (hlt : κ '' {q | (q.2 : ℝ) < 1} = Prod.map i id ⁻¹' (j '' {q | (q.2 : ℝ) < 1}))
    (heq : κ '' {q | (q.2 : ℝ) = 1} = Prod.map i id ⁻¹' (j '' {q | (q.2 : ℝ) = 1}))
    {B : Set P} {Φ : P × I → P × Ioc (0 : ℝ) 1} (h : IsProductAbove j B Φ)
    (hB : ∀ x ∈ B, ∀ t, (Φ (x, t)).1 ∈ range i ↔ x ∈ range i) :
    ∃ Ψ, IsProductAbove κ (i ⁻¹' B) Ψ ∧
      ∀ q, i q.1 ∈ B → Prod.map i id (Ψ q) = Φ (Prod.map i id q) := by
  classical
  let Ψ (q : C × I) : C × Ioc (0 : ℝ) 1 :=
    if h : ∃ c, i c = (Φ (Prod.map i id q)).1 then (h.choose, (Φ (Prod.map i id q)).2)
    else (q.1, ⟨1, one_pos, le_rfl⟩)
  have hΨ (q : C × I) (hq : i q.1 ∈ B) : Prod.map i id (Ψ q) = Φ (Prod.map i id q) := by
    have h : ∃ c, i c = (Φ (Prod.map i id q)).1 := (hB _ hq q.2).2 ⟨q.1, rfl⟩
    simp only [Ψ, dif_pos h]
    exact Prod.ext h.choose_spec rfl
  have hi₁ : Function.Injective (Prod.map i (id : I → _)) :=
    hi.injective.prodMap Function.injective_id
  have hi₂ : IsEmbedding (Prod.map i (id : Ioc (0 : ℝ) 1 → _)) := hi.prodMap .id
  have himg (T : Set I) : Ψ '' ((i ⁻¹' B) ×ˢ T) = Prod.map i id ⁻¹' (Φ '' (B ×ˢ T)) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨Prod.map i id q, hq, (hΨ q hq.1).symm⟩
    · rintro q ⟨⟨x, t⟩, hx, e⟩
      obtain ⟨c, rfl⟩ := (hB x hx.1 t).1 ⟨q.1, (congrArg Prod.fst e).symm⟩
      exact ⟨(c, t), hx, hi₂.injective ((hΨ (c, t) hx.1).trans e)⟩
  refine ⟨Ψ, ⟨?_, fun q hq q' hq' e => ?_, ?_, fun c hc => ?_, ?_⟩, hΨ⟩
  · refine hi₂.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ fun q hq => hΨ q hq.1)
    exact h.continuousOn.comp (hi.continuous.prodMap continuous_id).continuousOn fun q hq => hq
  · refine hi₁ (h.injOn (x₁ := Prod.map i id q) (x₂ := Prod.map i id q') hq hq' ?_)
    rw [← hΨ q hq.1, e, hΨ q' hq'.1]
  · rw [himg, h.image_eq, hlt]
    rfl
  · refine hi₂.injective ((hΨ (c, 1) hc).trans ?_)
    exact h.apply_one _ hc
  · rw [himg, h.image_zero, heq]
    rfl

/-- Product structures can be found on homeomorphic spaces. -/
theorem exists_isProductAbove_of_homeomorph [TopologicalSpace Q] [TopologicalSpace D]
    (hj : IsEndEmbedding j) (a : C ≃ₜ P) (b : D ≃ₜ Q) {B : Set P} {Φ₀ : P × I → P × Ioc (0 : ℝ) 1}
    (h₀ : IsProductAbove j B Φ₀)
    (H : ∀ (κ : D × Ioc (0 : ℝ) 1 → C × Ioc (0 : ℝ) 1) (Ψ₀ : C × I → C × Ioc (0 : ℝ) 1),
      (∀ q, κ q = (a.symm (j (b q.1, q.2)).1, (j (b q.1, q.2)).2)) → IsEndEmbedding κ →
      IsProductAbove κ (a ⁻¹' B) Ψ₀ →
      ∃ Ψ, IsProductAbove κ univ Ψ ∧ EqOn Ψ Ψ₀ ((a ⁻¹' B) ×ˢ univ)) :
    ∃ Φ, IsProductAbove j univ Φ ∧ EqOn Φ Φ₀ (B ×ˢ univ) := by
  let κ (q : D × Ioc (0 : ℝ) 1) : C × Ioc (0 : ℝ) 1 :=
    (a.symm (j (b q.1, q.2)).1, (j (b q.1, q.2)).2)
  have hκ (q) : Prod.map a id (κ q) = j (b q.1, q.2) := Prod.ext (a.apply_symm_apply _) rfl
  have hT (T : Set ℝ) :
      κ '' {q | (q.2 : ℝ) ∈ T} = Prod.map a id ⁻¹' (j '' {q | (q.2 : ℝ) ∈ T}) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(b q.1, q.2), hq, (hκ q).symm⟩
    · rintro p ⟨q, hq, e⟩
      refine ⟨(b.symm q.1, q.2), hq, (a.injective.prodMap Function.injective_id) ?_⟩
      rw [hκ, b.apply_symm_apply, ← e]
  have hκj : IsEndEmbedding κ := by
    have h1 : κ = a.symm.prodCongr (.refl _) ∘ j ∘ b.prodCongr (.refl _) := rfl
    refine ⟨?_, ?_, fun q => hj.lt_one (b q.1, q.2), ?_⟩
    · rw [h1]
      exact (Homeomorph.isClosedEmbedding _).comp (hj.isClosedEmbedding.comp
        (Homeomorph.isClosedEmbedding _))
    · exact (hT (Iio 1)) ▸ hj.isOpen_image.preimage (a.continuous.prodMap continuous_id)
    · obtain ⟨ε, hε, h⟩ := hj.exists_mem_range
      refine ⟨ε, hε, fun p hp => ?_⟩
      obtain ⟨q, hq⟩ := h (a p.1, p.2) hp
      obtain ⟨q', -, hq'⟩ := (hT univ).ge (show p ∈ _ from ⟨q, trivial, hq⟩)
      exact ⟨q', hq'⟩
  obtain ⟨Ψ₀, hΨ₀, hΨ₀'⟩ := h₀.exists_preimage a.isEmbedding (hT (Iio 1)) (hT {1}) (by simp)
  obtain ⟨Ψ, hΨ, hΨe⟩ := H κ Ψ₀ (fun _ => rfl) hκj hΨ₀
  obtain ⟨Φ, hΦ, hΦe⟩ := hΨ.exists_image a.isEmbedding (hT (Iio 1)) (hT {1})
  refine ⟨Φ, by simpa using hΦ, fun q hq => ?_⟩
  obtain ⟨c, hc⟩ := a.surjective q.1
  have h1 : q = Prod.map a id (c, q.2) := Prod.ext hc.symm rfl
  have h2 : a c ∈ B := hc ▸ hq.1
  rw [h1, hΦe, hΨe (show (c, q.2) ∈ _ from ⟨h2, trivial⟩), hΨ₀' _ h2]

end Subspace

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  {k : Q × Ioo (0 : ℝ) 2 → P × Ioc (0 : ℝ) 1}

/-- An embedding of half-open cylinders takes a component into each component. -/
theorem exists_component [CompactSpace P] (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) {C : Set P} (hC : IsClopen C) (hC' : IsConnected C) :
    ∃ (D : Set Q) (κ : D × Ioo (0 : ℝ) 2 → C × Ioc (0 : ℝ) 1), IsClopen D ∧ IsConnected D ∧
      IsOpenEmbedding κ ∧ IsEndEmbedding (κ ∘ inclusion) ∧
      (∀ q, Prod.map (↑) id (κ q) = k (Prod.map (↑) id q)) ∧
      ∀ T : Set ℝ, (κ ∘ inclusion) '' {q | (q.2 : ℝ) ∈ T} =
        Prod.map (↑) id ⁻¹' ((k ∘ inclusion) '' {q | (q.2 : ℝ) ∈ T}) := by
  let a : Ioo (0 : ℝ) 2 := ⟨1, one_pos, one_lt_two⟩
  let D : Set Q := {q | (k (q, a)).1 ∈ C}
  have hkc := hk.continuous
  have hD : IsClopen D := hC.preimage (by fun_prop)
  have hkD (q : Q × Ioo (0 : ℝ) 2) : (k q).1 ∈ C ↔ q.1 ∈ D := by
    have : PreconnectedSpace (Ioo (0 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Ioo
    have h : IsClopen {t | (k (q.1, t)).1 ∈ C} := hC.preimage (by fun_prop)
    rcases isClopen_iff.1 h with h | h
    · exact iff_of_false (fun h' => h.le (show q.2 ∈ _ from h')) fun h' =>
        h.le (show a ∈ _ from h')
    · exact iff_of_true (h.ge (mem_univ q.2)) (h.ge (mem_univ a))
  let κ (q : D × Ioo (0 : ℝ) 2) : C × Ioc (0 : ℝ) 1 :=
    (⟨(k (q.1, q.2)).1, (hkD (q.1, q.2)).2 q.1.2⟩, (k (q.1, q.2)).2)
  have hT (T : Set ℝ) : (κ ∘ inclusion) '' {q | (q.2 : ℝ) ∈ T} =
      Prod.map (↑) id ⁻¹' ((k ∘ inclusion) '' {q | (q.2 : ℝ) ∈ T}) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(q.1, q.2), hq, rfl⟩
    · rintro ⟨c, u⟩ ⟨q, hq, e⟩
      have h : (k (inclusion q)).1 = c := congrArg Prod.fst e
      exact ⟨(⟨q.1, (hkD (inclusion q)).1 (h ▸ c.2)⟩, q.2), hq, Prod.ext (Subtype.ext h)
        (congrArg (fun q : P × Ioc (0 : ℝ) 1 => q.2) e)⟩
  have hjc := hj.isClosedEmbedding.continuous
  have hDc : IsConnected D := by
    obtain ⟨ε, hε, hε'⟩ := hj.exists_mem_range
    obtain ⟨δ, hδ⟩ := hj.exists_forall_apply_lt hε
    let W : Set (P × Ioc (0 : ℝ) 1) := C ×ˢ {t : Ioc (0 : ℝ) 1 | (t : ℝ) < ε}
    have hW : IsConnected W := by
      refine hC'.prod ⟨⟨⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _⟩,
        (min_le_left _ _).trans_lt (half_lt_self hε)⟩,
          IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      convert ((ordConnected_Ioc : (Ioc (0 : ℝ) 1).OrdConnected).inter
        (ordConnected_Iio (a := ε))).isPreconnected using 1
      ext t
      exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩, fun ht => ⟨⟨t, ht.1⟩, ht.2, rfl⟩⟩
    have hW' : (k ∘ inclusion) '' ((k ∘ inclusion) ⁻¹' W) = W :=
      image_preimage_eq_of_subset fun p hp => hε' p hp.2
    have h1 : IsConnected ((k ∘ inclusion) ⁻¹' W) := by
      refine ⟨.of_image (f := k ∘ inclusion) ?_,
        hj.isClosedEmbedding.isInducing.isPreconnected_image.1 ?_⟩ <;> rw [hW']
      exacts [hW.nonempty, hW.isPreconnected]
    convert h1.image Prod.fst continuous_fst.continuousOn using 1
    ext q
    constructor
    · exact fun hq => ⟨(q, δ), ⟨(hkD _).2 hq, hδ (q, δ) le_rfl⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hkD (inclusion q)).1 hq.1
  have hιC : IsOpenEmbedding (Prod.map (↑) id : C × Ioc (0 : ℝ) 1 → P × Ioc (0 : ℝ) 1) :=
    hC.isOpen.isOpenEmbedding_subtypeVal.prodMap .id
  have hιC' : IsClosedEmbedding (Prod.map (↑) id : C × Ioc (0 : ℝ) 1 → P × Ioc (0 : ℝ) 1) :=
    hC.isClosed.isClosedEmbedding_subtypeVal.prodMap .id
  have hκ : IsOpenEmbedding (Prod.map Subtype.val id ∘ κ) :=
    hk.comp (hD.isOpen.isOpenEmbedding_subtypeVal.prodMap .id)
  have hκ' : IsClosedEmbedding (Prod.map Subtype.val id ∘ κ ∘ inclusion) :=
    hj.isClosedEmbedding.comp (hD.isClosed.isClosedEmbedding_subtypeVal.prodMap .id)
  refine ⟨D, κ, hD, hDc, .of_comp _ hιC hκ, ⟨(IsClosedEmbedding.of_comp_iff hιC').1 hκ', ?_,
    fun q => ?_, ?_⟩, fun _ => rfl, hT⟩
  · exact (hT (Iio 1)) ▸ hj.isOpen_image.preimage hιC.continuous
  · exact hj.lt_one (q.1, q.2)
  · obtain ⟨ε, hε, h⟩ := hj.exists_mem_range
    refine ⟨ε, hε, fun p hp => ?_⟩
    obtain ⟨q, hq⟩ := h (p.1, p.2) hp
    obtain ⟨q', -, hq'⟩ := (hT univ).ge (show p ∈ _ from ⟨q, trivial, hq⟩)
    exact ⟨q', hq'⟩

/-- **Product structures can be found for one component at a time**, with given values over a set
`B` and near the points of `M`. -/
theorem exists_isProductAbove_of_components [CompactSpace P] [LocallyConnectedSpace P]
    (hk : IsOpenEmbedding k) (hj : IsEndEmbedding (k ∘ inclusion)) {B M : Set P}
    {Φ₀ Ω : P × I → P × Ioc (0 : ℝ) 1} (h₀ : IsProductAbove (k ∘ inclusion) B Φ₀)
    (H : ∀ (C : Set P) (D : Set Q) (κ : D × Ioo (0 : ℝ) 2 → C × Ioc (0 : ℝ) 1)
      (Ψ₀ : C × I → C × Ioc (0 : ℝ) 1), IsClopen C → IsConnected C → IsClopen D → IsConnected D →
      IsOpenEmbedding κ → IsEndEmbedding (κ ∘ inclusion) →
      (∀ q, Prod.map (↑) id (κ q) = k (Prod.map (↑) id q)) →
      (∀ T : Set ℝ, (κ ∘ inclusion) '' {q | (q.2 : ℝ) ∈ T} =
        Prod.map (↑) id ⁻¹' ((k ∘ inclusion) '' {q | (q.2 : ℝ) ∈ T})) →
      IsProductAbove (κ ∘ inclusion) ((↑) ⁻¹' B) Ψ₀ →
      ∃ Ψ, IsProductAbove (κ ∘ inclusion) univ Ψ ∧ EqOn Ψ Ψ₀ (((↑) ⁻¹' B) ×ˢ univ) ∧
        ∀ x : C, ↑x ∈ M → ∀ᶠ y in 𝓝 x, ∀ t, Prod.map (↑) id (Ψ (y, t)) = Ω (y, t)) :
    ∃ Φ, IsProductAbove (k ∘ inclusion) univ Φ ∧ EqOn Φ Φ₀ (B ×ˢ univ) ∧
      ∀ x ∈ M, ∀ᶠ y in 𝓝 x, ∀ t, Φ (y, t) = Ω (y, t) := by
  have h₀c (x : P) (hx : x ∈ B) (t : I) : (Φ₀ (x, t)).1 ∈ connectedComponent x := by
    have hc : Continuous fun t => (Φ₀ (x, t)).1 :=
      continuous_fst.comp (h₀.continuousOn.comp_continuous (by fun_prop) fun t => ⟨hx, trivial⟩)
    exact (isPreconnected_range hc).subset_connectedComponent
      ⟨1, congrArg Prod.fst (h₀.apply_one x hx)⟩ ⟨t, rfl⟩
  have key (x : P) : ∃ Φ, IsProductAbove (k ∘ inclusion) (connectedComponent x) Φ ∧
      EqOn Φ Φ₀ ((B ∩ connectedComponent x) ×ˢ univ) ∧
      ∀ y ∈ M, y ∈ connectedComponent x → ∀ᶠ z in 𝓝 y, ∀ t, Φ (z, t) = Ω (z, t) := by
    have hC : IsClopen (connectedComponent x) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    obtain ⟨D, κ, hD, hDc, hκ, hκj, hcomm, hT⟩ :=
      exists_component hk hj hC isConnected_connectedComponent
    obtain ⟨Ψ₀, hΨ₀, hΨ₀'⟩ := h₀.exists_preimage .subtypeVal (hT (Iio 1)) (hT {1}) fun y hy t => by
      rw [Subtype.range_val]
      constructor
      · intro h
        rw [connectedComponent_eq h, ← connectedComponent_eq (h₀c y hy t)]
        exact mem_connectedComponent
      · intro h
        rw [connectedComponent_eq h]
        exact h₀c y hy t
    obtain ⟨Ψ, hΨ, hΨe, hΨM⟩ :=
      H _ D κ Ψ₀ hC isConnected_connectedComponent hD hDc hκ hκj hcomm hT hΨ₀
    obtain ⟨Φ, hΦ, hΦe⟩ := hΨ.exists_image .subtypeVal (hT (Iio 1)) (hT {1})
    refine ⟨Φ, by simpa using hΦ, fun q hq => ?_, fun y hy hyx => ?_⟩
    · have h : Φ q = Prod.map (↑) id (Ψ (⟨q.1, hq.1.2⟩, q.2)) := hΦe (⟨q.1, hq.1.2⟩, q.2)
      rw [h, hΨe (show (⟨q.1, hq.1.2⟩, q.2) ∈ _ from ⟨hq.1.1, trivial⟩), hΨ₀' _ hq.1.1]
      rfl
    · rw [← hC.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hyx⟩, eventually_map]
      exact (hΨM ⟨y, hyx⟩ hy).mono fun z hz t => (hΦe (z, t)).trans (hz t)
  choose Φ hΦ hΦe hΦM using key
  let r (x : P) : P :=
    Function.surjInv ConnectedComponents.surjective_coe (x : ConnectedComponents P)
  have hr (x : P) : connectedComponent (r x) = connectedComponent x :=
    ConnectedComponents.coe_eq_coe.1 (Function.surjInv_eq ConnectedComponents.surjective_coe _)
  have hr' {x y : P} (h : y ∈ connectedComponent x) : r y = r x :=
    congrArg (Function.surjInv ConnectedComponents.surjective_coe)
      (ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq h).symm)
  have hm (x : P) : x ∈ connectedComponent (r x) := hr x ▸ mem_connectedComponent
  have hr'' {x y : P} (h : y ∈ connectedComponent (r x)) : r y = r x := hr' (hr x ▸ h)
  have hnear (x : P) : ∀ᶠ y in 𝓝 x, r y = r x := by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
      using hr' hy
  refine ⟨fun q => Φ (r q.1) q, ⟨?_, ?_, ?_, fun x _ => (hΦ _).apply_one x (hm x), ?_⟩,
    fun q hq => hΦe _ ⟨⟨hq.1, hm _⟩, trivial⟩, fun x hx => ?_⟩
  · refine continuousOn_of_forall_continuousAt fun q _ => ?_
    have h : ContinuousAt (Φ (r q.1)) q := (hΦ _).continuousOn.continuousAt
      ((isOpen_connectedComponent.prod isOpen_univ).mem_nhds ⟨hm q.1, trivial⟩)
    exact h.congr ((continuous_fst.continuousAt.eventually (hnear q.1)).mono fun q' h' => by
      simp only [h'])
  · rintro ⟨x, t⟩ - ⟨y, s⟩ - e
    have e : Φ (r x) (x, t) = Φ (r y) (y, s) := e
    have h1 := ((hΦ (r x)).image_eq.le ⟨(x, t), ⟨hm x, trivial⟩, rfl⟩).1.1
    have h2 := ((hΦ (r y)).image_eq.le ⟨(y, s), ⟨hm y, trivial⟩, rfl⟩).1.1
    rw [e] at h1
    have h : r y = r x := hr'' (by
      rw [connectedComponent_eq h1, ← connectedComponent_eq h2]
      exact hm y)
    exact (hΦ (r x)).injOn ⟨hm x, trivial⟩ ⟨h ▸ hm y, trivial⟩ (h ▸ e)
  · refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨⟨x, t⟩, -, rfl⟩
      exact ⟨⟨trivial, trivial⟩, ((hΦ (r x)).image_eq.le ⟨(x, t), ⟨hm x, trivial⟩, rfl⟩).2⟩
    · obtain ⟨q, hq, e⟩ := (hΦ (r p.1)).image_eq.ge ⟨⟨hm p.1, trivial⟩, hp.2⟩
      exact ⟨q, ⟨trivial, trivial⟩, (congrArg (fun x => Φ x q) (hr'' hq.1)).trans e⟩
  · refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨⟨trivial, trivial⟩, ((hΦ (r x)).image_zero.le ⟨(x, t), ⟨hm x, ht⟩, rfl⟩).2⟩
    · obtain ⟨q, hq, e⟩ := (hΦ (r p.1)).image_zero.ge ⟨⟨hm p.1, trivial⟩, hp.2⟩
      exact ⟨q, ⟨trivial, hq.2⟩, (congrArg (fun x => Φ x q) (hr'' hq.1)).trans e⟩
  · filter_upwards [hΦM _ x hx (hm x), hnear x] with y hy h t
    simp only [h, hy]

end EndProduct
