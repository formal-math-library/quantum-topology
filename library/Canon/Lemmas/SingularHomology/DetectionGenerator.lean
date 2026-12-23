import Canon.Lemmas.SingularHomology.DetectionInterior

/-!
# Local homology in the dimension is free of rank one

For a finite-dimensional real normed space `E` of dimension `n` and a point `a` of `E`, the
homology `H_n(E | a; R) = H_n(E, E ∖ a; R)` is a free `R`-module of rank one: a linear chart makes
a neighbourhood of `a` a cell, whose local homology at the centre is free on the class of a
singular simplex, and the rest of the space is excised.  Open embeddings carry this to the points
of a space which have a chart in `E`.

## Main results

* `AlgebraicTopology.homologyAlong.exists_bijective_smul_singleton`: `H_n(E | a; R)` has a class
  `μ` such that `r ↦ r • μ` is bijective.
* `AlgebraicTopology.homologyAlong.bijective_map_singleton_of_isOpenEmbedding`: an open embedding
  `g` induces a bijection `H_i(W | w; R) → H_i(X | g w; R)`.
* `AlgebraicTopology.homologyAlong.exists_bijective_smul_singleton_of_isOpenEmbedding`,
  `AlgebraicTopology.homologyAlong.exists_bijective_smul_singleton_of_mem_source`: the same free
  generator at a point of a space with a chart in `E`.
* `AlgebraicTopology.span_singleton_eq_top_iff_exists_units_smul`,
  `AlgebraicTopology.span_singleton_eq_top_iff_bijective_smul`: in a module with a free
  generator, the generators are its multiples by units, and they are the free generators.
-/

open CategoryTheory Limits Set Metric

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Normed

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local homology of a finite-dimensional normed space in its dimension.**  For a point `a`
of a finite-dimensional real normed space `E` of dimension `n`, the module `H_n(E | a; R)` is
free of rank one: it has a class `μ` such that `r ↦ r • μ` is a bijection from `R`. -/
theorem homologyAlong.exists_bijective_smul_singleton (a : E) :
    ∃ μ : homologyAlong R ({a} : Set E) (Module.finrank ℝ E),
      Function.Bijective fun r : R => r • μ := by
  -- a linear chart of `E`
  let L : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let Ψ : C(closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) 1, E) :=
    ⟨fun x => a + L x, continuous_const.add (L.continuous.comp continuous_subtype_val)⟩
  have hΨinj : ∀ x y : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) 1,
      ‖(x : Fin (Module.finrank ℝ E) → ℝ)‖ < 1 → ‖(y : Fin (Module.finrank ℝ E) → ℝ)‖ < 1 →
      Ψ x = Ψ y → x = y := by
    intro x y _ _ hxy
    exact Subtype.ext (L.injective (add_left_cancel hxy))
  have hΨopen : ∀ U : Set (closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) 1), IsOpen U →
      (∀ x ∈ U, ‖(x : Fin (Module.finrank ℝ E) → ℝ)‖ < 1) → IsOpen (Ψ '' U) := by
    intro U hU hUb
    have h1 : Ψ '' U = (fun y : Fin (Module.finrank ℝ E) → ℝ => a + L y) ''
        (Subtype.val '' U) := by
      rw [image_image]
      rfl
    rw [h1]
    exact (L.toHomeomorph.trans (Homeomorph.addLeft a)).isOpenMap _
      (isOpen_image_val_of_subset_ball U hU hUb)
  have hΨ0 : Ψ ⟨0, mem_closedBall_self zero_le_one⟩ = a := by
    change a + L 0 = a
    rw [map_zero, add_zero]
  have hPo : IsOpen (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
      ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1}) :=
    hΨopen _ (isOpen_ball.preimage continuous_subtype_val) fun x hx => mem_ball_zero_iff.1 hx
  have haP : a ∈ Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
      ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1} :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos, hΨ0⟩
  have h' : Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1} := image_mono fun x hx => hx.1
  -- the cell modulo its half-open annulus
  obtain ⟨η, hη⟩ := exists_continuousMap_closedBall_half (Module.finrank ℝ E)
  have h : Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        {y : Fin (Module.finrank ℝ E) → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}} ⊆
      Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1} :=
    image_mono fun x hx => mem_ball_zero_iff.2 hx.2
  have hB₁ : Set.MapsTo (ContinuousMap.id E)
      (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        {y : Fin (Module.finrank ℝ E) → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}})
      (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1 \ {0}}) :=
    image_mono fun x hx => ⟨mem_ball_zero_iff.2 hx.2,
      norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.1)⟩
  have hcell := (relativeHomology.cell R Ψ hΨinj hΨopen η hη h).2
  have iso₁ := relativeHomology.isIso_map_cell_diff_zero R Ψ hΨinj hΨopen
    (Module.finrank ℝ E) h h' (mapsTo_id _) hB₁
  -- excision of the complement of the cell
  have hAeq : Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1} =
      univ \ (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1})ᶜ := by
    ext y
    simp
  have hBeq : Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1 \ {0}} =
      ({a}ᶜ : Set E) \ (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1})ᶜ := by
    rw [image_ball_diff_zero Ψ hΨinj, hΨ0]
    ext y
    constructor
    · rintro ⟨hy, hya⟩
      exact ⟨hya, fun h => h hy⟩
    · rintro ⟨hya, hy⟩
      exact ⟨not_not.1 hy, hya⟩
  have hB₂ : Set.MapsTo (ContinuousMap.id E)
      (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1 \ {0}}) ({a}ᶜ : Set E) := by
    intro y hy
    rw [hBeq] at hy
    exact hy.1
  have iso₂ := relativeHomology.isIso_map_excision' R (subset_univ ({a}ᶜ : Set E)) h' hAeq hBeq
    isOpen_compl_singleton
    (by
      rintro y ⟨hy, -⟩ hya
      rw [hPo.isClosed_compl.closure_eq] at hy
      exact hy ((mem_singleton_iff.1 hya) ▸ haP))
    (by rw [inter_univ]) (mapsTo_univ _ _) hB₂ (Module.finrank ℝ E)
  -- the generator and its multiples
  have hb₁ : Function.Bijective (relativeHomology.map R (ContinuousMap.id E) h h' (mapsTo_id _)
      hB₁ (Module.finrank ℝ E)).hom := ConcreteCategory.bijective_of_isIso _
  have hb₂ : Function.Bijective (relativeHomology.map R (ContinuousMap.id E) h'
      (subset_univ ({a}ᶜ : Set E)) (mapsTo_univ _ _) hB₂ (Module.finrank ℝ E)).hom :=
    ConcreteCategory.bijective_of_isIso _
  obtain ⟨s, hs⟩ : ∃ s : relativeHomology R
      (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1})
      (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        {y : Fin (Module.finrank ℝ E) → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}}) h (Module.finrank ℝ E),
      Function.Bijective fun r : R => r • s := ⟨_, hcell⟩
  refine ⟨(relativeHomology.map R (ContinuousMap.id E) h' (subset_univ ({a}ᶜ : Set E))
    (mapsTo_univ _ _) hB₂ (Module.finrank ℝ E)).hom
      ((relativeHomology.map R (ContinuousMap.id E) h h' (mapsTo_id _) hB₁
        (Module.finrank ℝ E)).hom s), ?_⟩
  convert hb₂.comp (hb₁.comp hs) using 1
  funext r
  rw [Function.comp_apply, Function.comp_apply, LinearMap.map_smul, LinearMap.map_smul]

end Normed

section Transport

variable {X W : Type u} [TopologicalSpace X] [TopologicalSpace W]

/-- **Local homology is carried by open embeddings.**  An open embedding `g : W → X` induces a
bijection `H_i(W | w; R) → H_i(X | g w; R)` at every point `w` whose image is a closed point. -/
theorem homologyAlong.bijective_map_singleton_of_isOpenEmbedding (g : C(W, X))
    (hg : Topology.IsOpenEmbedding g) (w : W) (hw : IsClosed ({g w} : Set X))
    (hm : Set.MapsTo g ({w}ᶜ : Set W) ({g w}ᶜ : Set X)) (i : ℕ) :
    Function.Bijective (relativeHomology.map R g (subset_univ ({w}ᶜ : Set W))
      (subset_univ ({g w}ᶜ : Set X)) (mapsTo_univ g univ) hm i).hom := by
  have hB : ({w}ᶜ : Set W) = (g ⁻¹' {g w})ᶜ := by
    ext v
    simp [hg.injective.eq_iff]
  have := relativeHomology.isIso_map_of_isOpenEmbedding R g hg hw
    (singleton_subset_iff.2 (mem_range_self w)) hB hm i
  exact ConcreteCategory.bijective_of_isIso _

/-- **A free generator at a point with a chart.**  Let `g₁ : W → X` and `g₂ : W → E` be open
embeddings of one space into a space `X` and into a finite-dimensional real normed space `E` of
dimension `n`, and `w` a point of `W` whose image in `X` is a closed point.  Then
`H_n(X | g₁ w; R)` is free of rank one. -/
theorem homologyAlong.exists_bijective_smul_singleton_of_isOpenEmbedding
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (g₁ : C(W, X)) (hg₁ : Topology.IsOpenEmbedding g₁) (g₂ : C(W, E))
    (hg₂ : Topology.IsOpenEmbedding g₂) (w : W) (hw : IsClosed ({g₁ w} : Set X)) :
    ∃ μ : homologyAlong R ({g₁ w} : Set X) (Module.finrank ℝ E),
      Function.Bijective fun r : R => r • μ := by
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton R (g₂ w)
  have hm₁ : Set.MapsTo g₁ ({w}ᶜ : Set W) ({g₁ w}ᶜ : Set X) := fun v hv hv' =>
    hv (hg₁.injective hv')
  have hm₂ : Set.MapsTo g₂ ({w}ᶜ : Set W) ({g₂ w}ᶜ : Set E) := fun v hv hv' =>
    hv (hg₂.injective hv')
  have hb₁ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding R g₁ hg₁ w hw hm₁
    (Module.finrank ℝ E)
  have hb₂ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding R g₂ hg₂ w
    isClosed_singleton hm₂ (Module.finrank ℝ E)
  obtain ⟨ν, hν⟩ := hb₂.2 μ
  refine ⟨(relativeHomology.map R g₁ (subset_univ ({w}ᶜ : Set W))
    (subset_univ ({g₁ w}ᶜ : Set X)) (mapsTo_univ g₁ univ) hm₁ (Module.finrank ℝ E)).hom ν, ?_⟩
  have hνb : Function.Bijective fun r : R => r • ν := by
    constructor
    · intro r s hrs
      apply hμ.1
      change r • μ = s • μ
      rw [← hν, ← LinearMap.map_smul, ← LinearMap.map_smul]
      exact congrArg _ hrs
    · intro α
      obtain ⟨r, hr⟩ := hμ.2 ((relativeHomology.map R g₂ (subset_univ ({w}ᶜ : Set W))
        (subset_univ ({g₂ w}ᶜ : Set E)) (mapsTo_univ g₂ univ) hm₂ (Module.finrank ℝ E)).hom α)
      refine ⟨r, hb₂.1 ?_⟩
      change _ = _ at hr
      rw [LinearMap.map_smul, hν]
      exact hr
  convert hb₁.comp hνb using 1
  funext r
  rw [Function.comp_apply, LinearMap.map_smul]

/-- **A free generator at a point of a chart domain.**  If a point `x` of a space `M` with
closed points lies in the source of a chart with values in a finite-dimensional real normed
space `E` of dimension `n`, then `H_n(M | x; R)` is free of rank one. -/
theorem homologyAlong.exists_bijective_smul_singleton_of_mem_source
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [T1Space M] (e : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ e.source) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ∃ μ : homologyAlong R ({x} : Set M) n, Function.Bijective fun r : R => r • μ :=
  hn ▸ homologyAlong.exists_bijective_smul_singleton_of_isOpenEmbedding R
    (⟨Subtype.val, continuous_subtype_val⟩ : C(e.source, M)) e.open_source.isOpenEmbedding_subtypeVal
    (⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩ : C(e.source, E))
    e.isOpenEmbedding_restrict ⟨x, hx⟩ isClosed_singleton

end Transport

section Generators

variable {R} {H : Type*} [AddCommGroup H] [Module R H]

/-- In a module with a free generator `μ₀`, the generators are the multiples of `μ₀` by the
units of the ring. -/
theorem span_singleton_eq_top_iff_exists_units_smul {μ₀ : H}
    (h₀ : Function.Bijective fun r : R => r • μ₀) (μ : H) :
    Submodule.span R {μ} = ⊤ ↔ ∃ u : Rˣ, μ = (u : R) • μ₀ := by
  constructor
  · intro hμ
    obtain ⟨a, ha⟩ := h₀.2 μ
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hμ ▸ Submodule.mem_top : μ₀ ∈ _)
    change a • μ₀ = μ at ha
    have hba : b * a = 1 := by
      apply h₀.1
      change (b * a) • μ₀ = (1 : R) • μ₀
      rw [mul_smul, one_smul, ha, hb]
    exact ⟨⟨a, b, (mul_comm a b).trans hba, hba⟩, ha.symm⟩
  · rintro ⟨u, rfl⟩
    rw [eq_top_iff]
    intro ν _
    obtain ⟨c, hc⟩ := h₀.2 ν
    change c • μ₀ = ν at hc
    refine Submodule.mem_span_singleton.2 ⟨c * ((u⁻¹ : Rˣ) : R), ?_⟩
    rw [smul_smul, mul_assoc, Units.inv_mul, mul_one, hc]

/-- In a module with a free generator `μ₀`, an element generates the module exactly when it is
itself a free generator. -/
theorem span_singleton_eq_top_iff_bijective_smul {μ₀ : H}
    (h₀ : Function.Bijective fun r : R => r • μ₀) (μ : H) :
    Submodule.span R {μ} = ⊤ ↔ Function.Bijective fun r : R => r • μ := by
  constructor
  · intro hμ
    obtain ⟨u, rfl⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ μ).1 hμ
    constructor
    · intro r s hrs
      change r • (u : R) • μ₀ = s • (u : R) • μ₀ at hrs
      rw [smul_smul, smul_smul] at hrs
      exact u.isUnit.mul_left_injective (h₀.1 hrs)
    · intro ν
      obtain ⟨c, hc⟩ := h₀.2 ν
      change c • μ₀ = ν at hc
      refine ⟨c * ((u⁻¹ : Rˣ) : R), ?_⟩
      change (c * ((u⁻¹ : Rˣ) : R)) • (u : R) • μ₀ = ν
      rw [smul_smul, mul_assoc, Units.inv_mul, mul_one, hc]
  · intro hμ
    rw [eq_top_iff]
    intro ν _
    obtain ⟨r, hr⟩ := hμ.2 ν
    exact Submodule.mem_span_singleton.2 ⟨r, hr⟩

end Generators

end AlgebraicTopology
