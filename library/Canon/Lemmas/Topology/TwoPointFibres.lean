import Mathlib.Topology.Covering.Basic
import Mathlib.Data.Set.Card

/-!
# Covering maps with two-point fibres

For a map all of whose fibres have exactly two points, every point has exactly one other point in
its fibre. When the map is a covering map, any self-map of the total space that sends each point
to the other point of its fibre is continuous. The file also records three sources of covering
maps: the identity map, the projection of a product with a discrete space, and the product of a
covering map with an identity map.
-/

open Set Topology

variable {P B : Type*}

/-- If every fibre of `p` has exactly two points, each point `y` has exactly one other point in
its fibre. -/
theorem Set.existsUnique_ne_of_ncard_preimage_eq_two {p : P → B}
    (h : ∀ b, (p ⁻¹' {b}).ncard = 2) (y : P) : ∃! y', y' ≠ y ∧ p y' = p y := by
  obtain ⟨a, b, hab, hfib⟩ := Set.ncard_eq_two.1 (h (p y))
  have mem (z : P) : p z = p y ↔ z = a ∨ z = b := by
    have : z ∈ p ⁻¹' {p y} ↔ z ∈ ({a, b} : Set P) := by rw [hfib]
    simpa using this
  rcases (mem y).1 rfl with rfl | rfl
  · exact ⟨b, ⟨hab.symm, (mem b).2 (Or.inr rfl)⟩, fun z hz =>
      ((mem z).1 hz.2).resolve_left hz.1⟩
  · exact ⟨a, ⟨hab, (mem a).2 (Or.inl rfl)⟩, fun z hz =>
      ((mem z).1 hz.2).resolve_right hz.1⟩

/-- If every fibre of `p` has exactly two points, a point of the fibre of `y` other than `y` and
`y'` does not exist: two points of a fibre that both differ from `y` are equal. -/
theorem Set.eq_of_ne_of_ncard_preimage_eq_two {p : P → B} (h : ∀ b, (p ⁻¹' {b}).ncard = 2)
    {y y' y'' : P} (h' : y' ≠ y) (hp' : p y' = p y) (h'' : y'' ≠ y) (hp'' : p y'' = p y) :
    y' = y'' :=
  (Set.existsUnique_ne_of_ncard_preimage_eq_two h y).unique ⟨h', hp'⟩ ⟨h'', hp''⟩

variable [TopologicalSpace P] [TopologicalSpace B]

/-- For a covering map with two-point fibres, a self-map of the total space that moves every
point inside its fibre is continuous. -/
theorem IsCoveringMap.continuous_of_ne_of_comp_eq {p : P → B} (hp : IsCoveringMap p)
    (h : ∀ b, (p ⁻¹' {b}).ncard = 2) {s : P → P} (hne : ∀ y, s y ≠ y)
    (hs : ∀ y, p (s y) = p y) : Continuous s := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨V₁, V₀, hV₁, hV₀, h₁, h₀, hdisj⟩ := hp.isSeparatedMap (s y₀) y₀ (hs y₀) (hne y₀)
  obtain ⟨e, he, hpe⟩ := hp.isLocalHomeomorph (s y₀)
  set e' := e.restrOpen V₁ hV₁ with he'
  have hsrc : e'.source = e.source ∩ V₁ := rfl
  have hmem : s y₀ ∈ e'.source := ⟨he, h₁⟩
  have hN : V₀ ∩ p ⁻¹' e'.target ∈ 𝓝 y₀ := by
    refine Filter.inter_mem (hV₀.mem_nhds h₀) (hp.continuous.continuousAt.preimage_mem_nhds ?_)
    rw [← hs y₀, hpe]
    exact e'.open_target.mem_nhds (e'.map_source hmem)
  have heq : ∀ y ∈ V₀ ∩ p ⁻¹' e'.target, s y = e'.symm (p y) := by
    rintro y ⟨hy₀, hy⟩
    have hz : e'.symm (p y) ∈ e.source ∩ V₁ := e'.map_target hy
    refine Set.eq_of_ne_of_ncard_preimage_eq_two h (hne y) (hs y) ?_ ?_
    · rintro heq
      exact Set.disjoint_left.1 hdisj (heq ▸ hz.2) hy₀
    · exact (congrFun hpe _).trans (e'.right_inv hy)
  have hcont : ContinuousAt (fun y => e'.symm (p y)) y₀ := by
    refine ContinuousAt.comp ?_ hp.continuous.continuousAt
    exact e'.symm.continuousAt (mem_of_mem_nhds hN).2
  exact hcont.congr (Filter.eventuallyEq_of_mem hN fun y hy => (heq y hy).symm)

/-- The identity map is a covering map. -/
theorem isCoveringMap_id : IsCoveringMap (id : B → B) := fun b =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage (I := PUnit.{1})
    ⟨inferInstance, univ, mem_univ b, isOpen_univ, isOpen_univ,
      (Homeomorph.prodPUnit (univ : Set B)).symm, fun _ => rfl⟩

/-- The projection of a product with a discrete space onto the first factor is a covering
map. -/
theorem isCoveringMap_fst_of_discreteTopology (F : Type*) [TopologicalSpace F]
    [DiscreteTopology F] : IsCoveringMap (Prod.fst : B × F → B) := fun b =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, univ, mem_univ b, isOpen_univ, isOpen_univ,
      (Homeomorph.Set.univ (B × F)).trans
        ((Homeomorph.Set.univ B).symm.prodCongr (Homeomorph.refl F)), fun _ => rfl⟩

omit [TopologicalSpace B] in
/-- Every fibre of the projection `B × Bool → B` has exactly two points. -/
theorem Set.ncard_preimage_fst_bool (b : B) :
    ((Prod.fst : B × Bool → B) ⁻¹' {b}).ncard = 2 := by
  have : (Prod.fst : B × Bool → B) ⁻¹' {b} = {(b, false), (b, true)} := by
    ext ⟨c, i⟩
    cases i <;> simp
  rw [this]
  exact Set.ncard_pair (by simp)

/-- The product of an identity map with a covering map is a covering map. -/
theorem IsCoveringMap.prodMap_id {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] {f : E → X} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : A → A) f) := by
  rintro ⟨a, x⟩
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := hf x
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := f ⁻¹' {x})
    ⟨hI, Prod.snd ⁻¹' U, hxU, hU.preimage continuous_snd,
      hfU.preimage continuous_snd, ?_, ?_⟩
  · exact
      { toFun := fun z => (⟨(z.1.1, ((H ⟨z.1.2, z.2⟩).1 : X)), (H ⟨z.1.2, z.2⟩).1.2⟩,
          (H ⟨z.1.2, z.2⟩).2)
        invFun := fun w => ⟨(w.1.1.1, (H.symm (⟨w.1.1.2, w.1.2⟩, w.2)).1),
          (H.symm (⟨w.1.1.2, w.1.2⟩, w.2)).2⟩
        left_inv := by
          rintro ⟨⟨a', e⟩, he⟩
          simp
        right_inv := by
          rintro ⟨⟨⟨a', u⟩, hu⟩, i⟩
          simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · rintro ⟨⟨a', e⟩, he⟩
    exact Prod.ext rfl (hH ⟨e, he⟩)
