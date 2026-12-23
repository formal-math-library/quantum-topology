import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport
import Canon.Lemmas.SatakeTheory.Unique.Linear.RelativeTriangles

/-!
# Transports that keep a section

In a coCartesian fibration over the nerve of a category let a section take all arrows to
coCartesian ones.  Then transports along natural transformations can be chosen so that on the
section they are the transformations themselves, and this choice is compatible with composition.

See more: Lurie, *Higher topos theory*, Proposition 3.1.2.3.

## Main definitions and results

* `SatakeTheory.IsUnitalTransport p o α h`: transports along `α` that keep the section `o`.
* `SatakeTheory.exists_isUnitalTransport`: they exist.
* `SatakeTheory.IsUnitalTransport.exists_comp`, `SatakeTheory.IsUnitalTransport.exists_factor`: they
  compose, and one factors through another.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {T : SSet.{w}} {p : T ⟶ nerve O} {o : nerve O ⟶ T}
  {F G H : O ⥤ O} {α : F ⟶ G} {β : G ⟶ H} {a : T ⟶ T} {h h' : T ⊗ Δ[1] ⟶ T}

variable (p o α h) in
/-- A homotopy consists of transports along a transformation, and on a section it is this
transformation. -/
structure IsUnitalTransport : Prop where
  comp_proj : h ≫ p = p ▷ Δ[1] ≫ nerveHomotopy α
  section_comp : o ▷ Δ[1] ≫ h = nerveHomotopy α ≫ o
  isCoCartesianEdge : ∀ t, IsCoCartesianEdge p
    (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ h))

/-- **Transports that keep a section exist.** -/
theorem exists_isUnitalTransport (hp : IsCoCartesianFibration p) (ho : o ≫ p = 𝟙 _)
    (hoc : ∀ e, IsCoCartesianEdge p (o.app _ e)) (ha : a ≫ p = p ≫ nerveMap F)
    (hoa : o ≫ a = nerveMap F ≫ o) (α : F ⟶ G) : ∃ h, ι₀ ≫ h = a ∧ IsUnitalTransport p o α h := by
  have := mono_of_mono_fac ho
  obtain ⟨h, hh, hoh, h₀, hc⟩ := hp.exists_coCartesian_homotopy_of_mono o a
    (p ▷ Δ[1] ≫ nerveHomotopy α) (nerveHomotopy α ≫ o)
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, ha])
    (by rw [Category.assoc, ho, Category.comp_id, ← comp_whiskerRight_assoc, ho,
      MonoidalCategory.id_whiskerRight, Category.id_comp])
    (by rw [ι₀_nerveHomotopy_assoc, hoa])
    fun k => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hoc _
  exact ⟨h, h₀, hh, hoh, hc⟩

/-- A side of a family of triangles, at a point. -/
theorem yonedaEquiv_side (σ : T ⊗ Δ[2] ⟶ T) (i : Fin 3) (t : T _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ T ◁ stdSimplex.δ i ≫ σ) =
      T.δ i (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[2]) ≫ σ)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
    comp_const, Category.comp_id]

section Range

variable [Mono o]

theorem inv_toRange_comp : inv (Subcomplex.toRange o) ≫ o = (Subcomplex.range o).ι :=
  (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι o).symm

/-- A side of a family of triangles on the values of the section. -/
theorem range_side (ν : nerve O ⊗ Δ[2] ⟶ T) {i : Fin 3} {k : T ⊗ Δ[1] ⟶ T}
    (hk : o ▷ Δ[1] ≫ k = nerve O ◁ stdSimplex.δ i ≫ ν) :
    (Subcomplex.range o : SSet.{w}) ◁ stdSimplex.δ i ≫ inv (Subcomplex.toRange o) ▷ Δ[2] ≫ ν =
      (Subcomplex.range o).ι ▷ Δ[1] ≫ k := by
  rw [whisker_exchange_assoc, ← hk, ← comp_whiskerRight_assoc, inv_toRange_comp]

/-- A family of triangles on the values of the section lies over the base. -/
theorem range_comp_proj (ho : o ≫ p = 𝟙 _) (ν : nerve O ⊗ Δ[2] ⟶ nerve O) :
    (inv (Subcomplex.toRange o) ▷ Δ[2] ≫ ν ≫ o) ≫ p =
      (Subcomplex.range o).ι ▷ Δ[2] ≫ p ▷ Δ[2] ≫ ν := by
  rw [Category.assoc, Category.assoc, ho, Category.comp_id, ← inv_toRange_comp,
    comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (f := o), ho,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- A family of triangles given on the values of the section, at the section. -/
theorem whiskerRight_comp_of_range {σ : T ⊗ Δ[2] ⟶ T} {ν : nerve O ⊗ Δ[2] ⟶ T}
    (h : (Subcomplex.range o).ι ▷ Δ[2] ≫ σ = inv (Subcomplex.toRange o) ▷ Δ[2] ≫ ν) :
    o ▷ Δ[2] ≫ σ = ν := by
  rw [← cancel_epi (inv (Subcomplex.toRange o) ▷ Δ[2]), ← comp_whiskerRight_assoc,
    inv_toRange_comp, h]

end Range

namespace IsUnitalTransport

/-- The ends of transports lie over the values of the second functor. -/
theorem ι₁_comp_proj (hh : IsUnitalTransport p o α h) : (ι₁ ≫ h) ≫ p = p ≫ nerveMap G := by
  rw [Category.assoc, hh.comp_proj, ι₁_comp_assoc, ι₁_nerveHomotopy]

/-- The ends of transports keep the section. -/
theorem section_comp_ι₁ (hh : IsUnitalTransport p o α h) : o ≫ ι₁ ≫ h = nerveMap G ≫ o := by
  rw [← ι₁_comp_assoc, hh.section_comp, ι₁_nerveHomotopy_assoc]

/-- The side of a family of triangles over two transformations and their composite. -/
theorem of_side {σ : T ⊗ Δ[2] ⟶ T} {ν : nerve O ⊗ Δ[2] ⟶ nerve O} (hσ : σ ≫ p = p ▷ Δ[2] ≫ ν)
    (hσo : o ▷ Δ[2] ≫ σ = ν ≫ o) {i : Fin 3} (hi : nerve O ◁ stdSimplex.δ i ≫ ν = nerveHomotopy α)
    (hc : ∀ t, IsCoCartesianEdge p
      (T.δ i (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[2]) ≫ σ)))) :
    IsUnitalTransport p o α (T ◁ stdSimplex.δ i ≫ σ) where
  comp_proj := by rw [Category.assoc, hσ, whisker_exchange_assoc, hi]
  section_comp := by rw [← whisker_exchange_assoc, hσo, reassoc_of% hi]
  isCoCartesianEdge t := (yonedaEquiv_side σ i t).symm ▸ hc t

/-- **Transports compose.** -/
theorem exists_comp (hp : IsCoCartesianFibration p) (ho : o ≫ p = 𝟙 _)
    (h₁ : IsUnitalTransport p o α h) (h₂ : IsUnitalTransport p o β h') (hh : ι₁ ≫ h = ι₀ ≫ h') :
    ∃ k, ι₀ ≫ k = ι₀ ≫ h ∧ ι₁ ≫ k = ι₁ ≫ h' ∧ IsUnitalTransport p o (α ≫ β) k := by
  have := hp.1
  have := mono_of_mono_fac ho
  obtain ⟨σ, hσo, hσ₂, hσ₀, hσp⟩ := exists_triangle_family (p := p) (Subcomplex.range o) h h' hh
    (p ▷ Δ[2] ≫ nervePrism α β)
    (by rw [h₁.comp_proj, whisker_exchange_assoc, δ_two_nervePrism])
    (by rw [h₂.comp_proj, whisker_exchange_assoc, δ_zero_nervePrism]) _ (range_comp_proj ho _)
    (range_side _ (by rw [h₁.section_comp, ← δ_two_nervePrism α β, Category.assoc]))
    (range_side _ (by rw [h₂.section_comp, ← δ_zero_nervePrism α β, Category.assoc]))
  refine ⟨T ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_,
    of_side hσp (whiskerRight_comp_of_range hσo) (δ_one_nervePrism α β) fun t =>
      .long_of_triangle hp.1 _ ?_ ?_⟩
  · rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, hσ₂]
  · rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, hσ₀]
  · rw [← yonedaEquiv_side, hσ₂]
    exact h₁.isCoCartesianEdge t
  · rw [← yonedaEquiv_side, hσ₀]
    exact h₂.isCoCartesianEdge t

/-- **A transport along a composite factors** through one along the first factor. -/
theorem exists_factor (hp : IsCoCartesianFibration p) (ho : o ≫ p = 𝟙 _)
    (h₁ : IsUnitalTransport p o α h) (h₂ : IsUnitalTransport p o (α ≫ β) h')
    (hh : ι₀ ≫ h = ι₀ ≫ h') :
    ∃ k, ι₀ ≫ k = ι₁ ≫ h ∧ ι₁ ≫ k = ι₁ ≫ h' ∧ IsUnitalTransport p o β k := by
  have := mono_of_mono_fac ho
  obtain ⟨σ, hσo, hσ₂, hσ₁, hσp⟩ := exists_factor_triangle hp (Subcomplex.range o) h h' hh
    (p ▷ Δ[2] ≫ nervePrism α β)
    (by rw [h₁.comp_proj, whisker_exchange_assoc, δ_two_nervePrism])
    (by rw [h₂.comp_proj, whisker_exchange_assoc, δ_one_nervePrism]) _ (range_comp_proj ho _)
    (range_side _ (by rw [h₁.section_comp, ← δ_two_nervePrism α β, Category.assoc]))
    (range_side _ (by rw [h₂.section_comp, ← δ_one_nervePrism α β, Category.assoc]))
    h₁.isCoCartesianEdge
  refine ⟨T ◁ stdSimplex.δ 0 ≫ σ, ?_, ?_,
    of_side hσp (whiskerRight_comp_of_range hσo) (δ_zero_nervePrism α β) fun t =>
      .second_of_triangle hp.1 _ ?_ ?_⟩
  · rw [← Category.assoc, ι₀_whiskerLeft_δ_zero, Category.assoc, hσ₂]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ_zero, Category.assoc, hσ₁]
  · rw [← yonedaEquiv_side, hσ₂]
    exact h₁.isCoCartesianEdge t
  · rw [← yonedaEquiv_side, hσ₁]
    exact h₂.isCoCartesianEdge t

/-- The section itself along a transformation. -/
theorem of_section (ho : o ≫ p = 𝟙 _) (hoc : ∀ e, IsCoCartesianEdge p (o.app _ e)) (α : F ⟶ G) :
    IsUnitalTransport p o α (p ▷ Δ[1] ≫ nerveHomotopy α ≫ o) where
  comp_proj := by rw [Category.assoc, Category.assoc, ho, Category.comp_id]
  section_comp := by
    rw [← comp_whiskerRight_assoc, ho, MonoidalCategory.id_whiskerRight, Category.id_comp]
  isCoCartesianEdge t := by
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact hoc _

/-- A map that keeps the section, as a constant transport. -/
theorem of_fst [InnerFibration p] (ha : a ≫ p = p ≫ nerveMap F) (hoa : o ≫ a = nerveMap F ≫ o) :
    IsUnitalTransport p o (𝟙 F) (fst T Δ[1] ≫ a) where
  comp_proj := by
    rw [Category.assoc, ha, nerveHomotopy_id, whiskerRight_fst_assoc]
  section_comp := by
    rw [whiskerRight_fst_assoc, hoa, nerveHomotopy_id, Category.assoc]
  isCoCartesianEdge t := by
    rw [lift_fst_assoc, const_comp]
    exact (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => IsCoCartesianEdge p (T.map r.op (a.app _ t)))
      (Subsingleton.elim _ _)).mpr (isCoCartesianEdge_σ inferInstance (a.app _ t))

/-- **Transports in a base change**: a transport lifts along a map that is a base change. -/
theorem exists_lift {K : O ⥤ O} {b e : T ⟶ T} (sq : IsPullback b p p (nerveMap K))
    (hob : o ≫ b = nerveMap K ≫ o) (ho : o ≫ p = 𝟙 _)
    (hh : IsUnitalTransport p o (Functor.whiskerRight α K) h) (h₀ : ι₀ ≫ h = a ≫ b)
    (h₁ : ι₁ ≫ h = e ≫ b) (ha : a ≫ p = p ≫ nerveMap F) (he : e ≫ p = p ≫ nerveMap G) :
    ∃ k, ι₀ ≫ k = a ∧ ι₁ ≫ k = e ∧ IsUnitalTransport p o α k := by
  have hw : h ≫ p = (p ▷ Δ[1] ≫ nerveHomotopy α) ≫ nerveMap K := by
    rw [hh.comp_proj, Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
  refine ⟨sq.lift h _ hw, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _,
    sq.hom_ext ?_ ?_, fun t => .of_isPullback sq ?_⟩
  · rw [Category.assoc, sq.lift_fst, h₀]
  · rw [Category.assoc, sq.lift_snd, ι₀_comp_assoc, ι₀_nerveHomotopy, ha]
  · rw [Category.assoc, sq.lift_fst, h₁]
  · rw [Category.assoc, sq.lift_snd, ι₁_comp_assoc, ι₁_nerveHomotopy, he]
  · rw [Category.assoc, sq.lift_fst, hh.section_comp, Category.assoc, hob,
      ← nerveHomotopy_comp_nerveMap_eq_whiskerRight, Category.assoc]
  · rw [Category.assoc, sq.lift_snd, ← comp_whiskerRight_assoc, ho, Category.assoc, ho,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
    exact hh.isCoCartesianEdge t

end IsUnitalTransport

end SatakeTheory
