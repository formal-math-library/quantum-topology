import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# The interchange argument for completeness

A simplicial object in Segal spaces with essentially constant spaces of objects, a complete row
of degree zero and a complete column of degree one has a complete row of degree one: by
interchange an edge of that row with horizontal inverses has vertical ones, so it is degenerate up
to homotopy.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra MonoidalCategory
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}}

/-- An invertible edge of a complete Segal space is homotopic to a degenerate one. -/
theorem IsCompleteSegalSpace.exists_isHomotopic_deg₀ (h : X.IsCompleteSegalSpace)
    {e : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌} (he : X.IsInvertibleEdge (SSet.yonedaEquiv e)) :
    ∃ w, IsHomotopic e (w ≫ X.deg₀) := by
  have := h.isKan
  let u : (Δ[0] : SSet.{u}) ⟶ (X.invertibleEdges : SSet.{u}) := componentsLift _ e fun x ↦ by
    refine ⟨_, congrArg SSet.π₀.mk ?_, he⟩
    exact congrArg _ (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨e ≫ X.vertex ⦋1⦌ 0, ?_⟩
  have := (h.isHomotopic_invertibleEdges 0).precomp u
  have hu : u ≫ X.invertibleEdges.ι = e := componentsLift_ι _ _ _
  rw [hu, reassoc_of% hu] at this
  refine this.trans (.of_eq ((Category.assoc _ _ _).trans (congrArg (fun d ↦ e ≫ _ ≫ d) ?_)).symm)
  exact congrArg (fun d : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map d.op) (Subsingleton.elim _ _)

namespace IsDiscretelyFibrant

variable (hF : X.IsDiscretelyFibrant) (hS : X.IsSegalSpace)
include hF hS

/-- A triangle whose second edge is degenerate up to homotopy has homotopic first and long
edges. -/
theorem isHomotopic_long_first {τ : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌}
    {w : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌} (h : IsHomotopic (τ ≫ X.face₂ 0) (w ≫ X.deg₀)) :
    IsHomotopic (τ ≫ X.face₂ 1) (τ ≫ X.face₂ 2) := by
  have := hS.isKan
  have : Fibration (X.face₂ 0) := hF.fibration_map (SimplexCategory.δ (0 : Fin 3))
  obtain ⟨τ', hτ', hττ'⟩ := exists_lift_of_isHomotopic (X.face₂ 0) τ h
  have hh : IsHomotopic τ' (τ' ≫ X.face₂ 2 ≫ X.deg₁ 1) := by
    refine isHomotopic_of_rlp (hF.isStrictSegal hS).triangle (pullback.hom_ext ?_ ?_) <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [show X.deg₁ 1 ≫ X.face₂ 2 = 𝟙 _ from X.δ_comp_σ_succ (i := (1 : Fin 2)),
        Category.comp_id]
    · rw [show X.deg₁ 1 ≫ X.face₂ 0 = X.face₁ 0 ≫ X.deg₀ from
        X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl, reassoc_of% δ_two_δ_zero,
        reassoc_of% hτ', reassoc_of% σ_δ_one, hτ']
  have h' := hh.postcomp (X.face₂ 1)
  simp only [Category.assoc] at h'
  rw [show X.deg₁ 1 ≫ X.face₂ 1 = 𝟙 _ from X.δ_comp_σ_self (i := (1 : Fin 2)),
    Category.comp_id] at h'
  exact ((hττ'.postcomp _).trans h').trans (hττ'.symm.postcomp _)

/-- A triangle whose first edge is degenerate up to homotopy has homotopic second and long
edges. -/
theorem isHomotopic_long_second {τ : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌}
    {w : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌} (h : IsHomotopic (τ ≫ X.face₂ 2) (w ≫ X.deg₀)) :
    IsHomotopic (τ ≫ X.face₂ 1) (τ ≫ X.face₂ 0) := by
  have := hS.isKan
  have : Fibration (X.face₂ 2) := hF.fibration_map (SimplexCategory.δ (2 : Fin 3))
  obtain ⟨τ', hτ', hττ'⟩ := exists_lift_of_isHomotopic (X.face₂ 2) τ h
  have hh : IsHomotopic τ' (τ' ≫ X.face₂ 0 ≫ X.deg₁ 0) := by
    refine isHomotopic_of_rlp (hF.isStrictSegal hS).triangle (pullback.hom_ext ?_ ?_) <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [show X.deg₁ 0 ≫ X.face₂ 2 = X.face₁ 1 ≫ X.deg₀ from
        X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide),
        ← reassoc_of% δ_two_δ_zero, reassoc_of% hτ', reassoc_of% σ_δ_zero, hτ']
    · rw [show X.deg₁ 0 ≫ X.face₂ 0 = 𝟙 _ from X.δ_comp_σ_self (i := (0 : Fin 2)),
        Category.comp_id]
  have h' := hh.postcomp (X.face₂ 1)
  simp only [Category.assoc] at h'
  rw [show X.deg₁ 0 ≫ X.face₂ 1 = 𝟙 _ from X.δ_comp_σ_succ (i := (0 : Fin 2)),
    Category.comp_id] at h'
  exact ((hττ'.postcomp _).trans h').trans (hττ'.symm.postcomp _)

end IsDiscretelyFibrant

/-- A column of a simplicial object in simplicial spaces whose values are its rows. -/
abbrev column (R : SimplexCategoryᵒᵖ ⥤ SimplicialSpace.{u}) (a : SimplexCategoryᵒᵖ) :
    SimplicialSpace.{u} :=
  R.flip.obj a

/-- The hypotheses of the interchange argument on a simplicial object in simplicial spaces,
indexed vertically, each value being a row. -/
structure IsInterchangeable (R : SimplexCategoryᵒᵖ ⥤ SimplicialSpace.{u}) : Prop where
  /-- The rows are discretely fibrant. -/
  fibrant : ∀ b, (R.obj b).IsDiscretelyFibrant
  /-- The rows are Segal spaces. -/
  segal : ∀ b, (R.obj b).IsSegalSpace
  /-- The spaces of objects are constant up to weak equivalence. -/
  constant : IsWeakEquivalence (column R (op ⦋0⦌)).deg₀
  /-- The row of degree zero is complete. -/
  completeRow : (R.obj (op ⦋0⦌)).IsCompleteSegalSpace
  /-- The column of degree one is complete. -/
  completeColumn : (column R (op ⦋1⦌)).IsCompleteSegalSpace

namespace IsInterchangeable

variable {R : SimplexCategoryᵒᵖ ⥤ SimplicialSpace.{u}} (h : IsInterchangeable R)
include h

/-- A horizontal triangle gives a vertical one with the same long edge up to homotopy, and with
the same side as the triangle at either end where the other side is degenerate up to homotopy. -/
theorem exists_vertical_triangle (t : (Δ[0] : SSet.{u}) ⟶ (R.obj (op ⦋1⦌)).obj (op ⦋2⦌)) :
    ∃ r : (Δ[0] : SSet.{u}) ⟶ (column R (op ⦋1⦌)).obj (op ⦋2⦌),
      IsHomotopic (r ≫ (column R (op ⦋1⦌)).face₂ 1) (t ≫ (R.obj (op ⦋1⦌)).face₂ 1) ∧
      ((∃ w, IsHomotopic ((t ≫ (R.obj (op ⦋1⦌)).face₂ 0) ≫ (column R (op ⦋1⦌)).face₁ 1)
          (w ≫ (R.obj (op ⦋0⦌)).deg₀)) →
        IsHomotopic (r ≫ (column R (op ⦋1⦌)).face₂ 2) (t ≫ (R.obj (op ⦋1⦌)).face₂ 2)) ∧
      ((∃ w, IsHomotopic ((t ≫ (R.obj (op ⦋1⦌)).face₂ 2) ≫ (column R (op ⦋1⦌)).face₁ 0)
          (w ≫ (R.obj (op ⦋0⦌)).deg₀)) →
        IsHomotopic (r ≫ (column R (op ⦋1⦌)).face₂ 0) (t ≫ (R.obj (op ⦋1⦌)).face₂ 0)) := by
  let R₁ := R.obj (op ⦋1⦌)
  let R₂ := R.obj (op ⦋2⦌)
  let C₀ := column R (op ⦋0⦌)
  let C₁ := column R (op ⦋1⦌)
  let C₂ := column R (op ⦋2⦌)
  have := fun b a ↦ (h.segal b).isKan a
  have : SSet.KanComplex (C₀ _⦋0⦌) := (h.segal _).isKan _
  have : SSet.KanComplex (C₀ _⦋1⦌) := (h.segal _).isKan _
  -- make the middle vertex degenerate
  have hm : Fibration (R₁.face₂ 2 ≫ R₁.face₁ 0) :=
    have := (h.fibrant (op ⦋1⦌)).fibration_map (SimplexCategory.δ (2 : Fin 3))
    have := (h.fibrant (op ⦋1⦌)).fibration_map (SimplexCategory.δ (0 : Fin 2))
    (HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.comp_mem (fibrations SSet) _ _
      (mem_fibrations (R₁.map (SimplexCategory.δ (2 : Fin 3)).op))
      (mem_fibrations (R₁.map (SimplexCategory.δ (0 : Fin 2)).op)))
  obtain ⟨c, hc⟩ := h.constant.bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (t ≫ R₁.face₂ 2 ≫ R₁.face₁ 0)))
  obtain ⟨y₀, rfl⟩ := c.mk_surjective
  obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.surjective y₀
  rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp] at hc
  obtain ⟨t', ht', htt'⟩ := exists_lift_of_isHomotopic (R₁.face₂ 2 ≫ R₁.face₁ 0) t
    (b := y ≫ C₀.deg₀) (isHomotopic_iff_π₀.2 hc.symm)
  let q₂ : (Δ[0] : SSet.{u}) ⟶ R₂.obj (op ⦋1⦌) := (t' ≫ R₁.face₂ 2) ≫ C₁.deg₁ 1
  let q₀ : (Δ[0] : SSet.{u}) ⟶ R₂.obj (op ⦋1⦌) := (t' ≫ R₁.face₂ 0) ≫ C₁.deg₁ 0
  have nd : ∀ (v : Fin 2) (i : Fin 2), C₁.deg₁ v ≫ R₂.face₁ i = R₁.face₁ i ≫ C₀.deg₁ v :=
    fun v i ↦ ((R.map (SimplexCategory.σ v).op).naturality (SimplexCategory.δ i).op).symm
  have hyy : C₀.deg₀ ≫ C₀.deg₁ 1 = C₀.deg₀ ≫ C₀.deg₁ 0 := by
    change C₀.map _ ≫ C₀.map _ = C₀.map _ ≫ C₀.map _
    rw [← C₀.map_comp, ← C₀.map_comp, ← op_comp, ← op_comp,
      Subsingleton.elim (SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1))
        (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1))]
  have hmatch : q₂ ≫ R₂.face₁ 0 = q₀ ≫ R₂.face₁ 1 := by
    simp only [q₂, q₀, Category.assoc, nd]
    rw [← reassoc_of% (δ_two_δ_zero (X := R₁)), reassoc_of% ht', reassoc_of% ht', hyy]
  obtain ⟨Q, -, hQ₂, hQ₀⟩ := exists_lift_pullback
    ((h.fibrant (op ⦋2⦌)).isStrictSegal (h.segal _)).triangle
    (i := (⊥ : SSet.Subcomplex Δ[0]).ι) (inferInstanceAs (Mono _))
    (u := SSet.Subcomplex.isInitialBot.to _) hmatch
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  -- vertical faces commute with horizontal ones
  have nf : ∀ (v : Fin 3) (i : Fin 3), C₂.face₂ v ≫ R₁.face₂ i = R₂.face₂ i ≫ C₁.face₂ v :=
    fun v i ↦ ((R.map (SimplexCategory.δ v).op).naturality (SimplexCategory.δ i).op).symm
  refine ⟨Q ≫ R₂.face₂ 1, ?_, ?_, ?_⟩
  · have hh : IsHomotopic (Q ≫ C₂.face₂ 1) t' := by
      refine isHomotopic_of_rlp ((h.fibrant (op ⦋1⦌)).isStrictSegal (h.segal _)).triangle
        (pullback.hom_ext ?_ ?_) <;>
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
      · rw [nf, reassoc_of% hQ₂, Category.assoc, Category.assoc,
          show C₁.deg₁ 1 ≫ C₁.face₂ 1 = 𝟙 _ from C₁.δ_comp_σ_self (i := (1 : Fin 2))]
        exact congrArg (t' ≫ ·) (Category.comp_id _)
      · rw [nf, reassoc_of% hQ₀, Category.assoc, Category.assoc,
          show C₁.deg₁ 0 ≫ C₁.face₂ 1 = 𝟙 _ from C₁.δ_comp_σ_succ (i := (0 : Fin 2))]
        exact congrArg (t' ≫ ·) (Category.comp_id _)
    rw [Category.assoc, ← nf, ← Category.assoc]
    exact (hh.postcomp _).trans (htt'.symm.postcomp _)
  · rintro ⟨w, hw⟩
    rw [Category.assoc, ← nf, ← Category.assoc]
    have e₂ : (Q ≫ C₂.face₂ 2) ≫ R₁.face₂ 2 = t' ≫ R₁.face₂ 2 := by
      rw [Category.assoc, nf, reassoc_of% hQ₂, Category.assoc, Category.assoc,
        show C₁.deg₁ 1 ≫ C₁.face₂ 2 = 𝟙 _ from C₁.δ_comp_σ_succ (i := (1 : Fin 2))]
      exact congrArg (t' ≫ ·) (Category.comp_id _)
    have e₀ : (Q ≫ C₂.face₂ 2) ≫ R₁.face₂ 0 =
        ((t' ≫ R₁.face₂ 0) ≫ C₁.face₁ 1) ≫ C₁.deg₀ := by
      rw [Category.assoc, nf, reassoc_of% hQ₀]
      simp only [q₀, Category.assoc]
      rw [show C₁.deg₁ 0 ≫ C₁.face₂ 2 = C₁.face₁ 1 ≫ C₁.deg₀ from
        C₁.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)]
    have hd : IsHomotopic ((Q ≫ C₂.face₂ 2) ≫ R₁.face₂ 0) ((w ≫ C₀.deg₀) ≫ R₁.deg₀) := by
      refine (IsHomotopic.of_eq e₀).trans ((((htt'.symm.postcomp _).postcomp _).trans hw
        |>.postcomp _).trans (.of_eq ?_))
      simp only [Category.assoc]
      exact congrArg (w ≫ ·)
        ((R.map (SimplexCategory.σ (0 : Fin 1)).op).naturality (SimplexCategory.σ (0 : Fin 1)).op)
    exact ((h.fibrant _).isHomotopic_long_first (h.segal _) hd).trans
      ((IsHomotopic.of_eq e₂).trans (htt'.symm.postcomp _))
  · rintro ⟨w, hw⟩
    rw [Category.assoc, ← nf, ← Category.assoc]
    have e₀ : (Q ≫ C₂.face₂ 0) ≫ R₁.face₂ 0 = t' ≫ R₁.face₂ 0 := by
      rw [Category.assoc, nf, reassoc_of% hQ₀, Category.assoc, Category.assoc,
        show C₁.deg₁ 0 ≫ C₁.face₂ 0 = 𝟙 _ from C₁.δ_comp_σ_self (i := (0 : Fin 2))]
      exact congrArg (t' ≫ ·) (Category.comp_id _)
    have e₂ : (Q ≫ C₂.face₂ 0) ≫ R₁.face₂ 2 =
        ((t' ≫ R₁.face₂ 2) ≫ C₁.face₁ 0) ≫ C₁.deg₀ := by
      rw [Category.assoc, nf, reassoc_of% hQ₂]
      simp only [q₂, Category.assoc]
      rw [show C₁.deg₁ 1 ≫ C₁.face₂ 0 = C₁.face₁ 0 ≫ C₁.deg₀ from
        C₁.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl]
    have hd : IsHomotopic ((Q ≫ C₂.face₂ 0) ≫ R₁.face₂ 2) ((w ≫ C₀.deg₀) ≫ R₁.deg₀) := by
      refine (IsHomotopic.of_eq e₂).trans ((((htt'.symm.postcomp _).postcomp _).trans hw
        |>.postcomp _).trans (.of_eq ?_))
      simp only [Category.assoc]
      exact congrArg (w ≫ ·)
        ((R.map (SimplexCategory.σ (0 : Fin 1)).op).naturality (SimplexCategory.σ (0 : Fin 1)).op)
    exact ((h.fibrant _).isHomotopic_long_second (h.segal _) hd).trans
      ((IsHomotopic.of_eq e₀).trans (htt'.symm.postcomp _))

/-- A degenerate edge of the row of degree one is vertically degenerate up to homotopy. -/
theorem exists_isHomotopic_vertical (z : (Δ[0] : SSet.{u}) ⟶ (R.obj (op ⦋1⦌)).obj (op ⦋0⦌)) :
    ∃ w, IsHomotopic (z ≫ (R.obj (op ⦋1⦌)).deg₀) (w ≫ (column R (op ⦋1⦌)).deg₀) := by
  have := fun b a ↦ (h.segal b).isKan a
  have : SSet.KanComplex (column R (op ⦋0⦌) _⦋1⦌) := (h.segal _).isKan _
  obtain ⟨c, hc⟩ := h.constant.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv z))
  obtain ⟨y₀, rfl⟩ := c.mk_surjective
  obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.surjective y₀
  rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp] at hc
  refine ⟨y ≫ (R.obj (op ⦋0⦌)).deg₀, ((isHomotopic_iff_π₀.2 hc.symm).postcomp _).trans (.of_eq ?_)⟩
  simp only [Category.assoc]
  exact congrArg (y ≫ ·)
    ((R.map (SimplexCategory.σ (0 : Fin 1)).op).naturality (SimplexCategory.σ (0 : Fin 1)).op).symm

/-- The invertible edges of the row of degree one are invertible in the column. -/
theorem isInvertibleEdge_column {α : (Δ[0] : SSet.{u}) ⟶ (R.obj (op ⦋1⦌)).obj (op ⦋1⦌)}
    (hα : (R.obj (op ⦋1⦌)).IsInvertibleEdge (SSet.yonedaEquiv α)) :
    (column R (op ⦋1⦌)).IsInvertibleEdge (SSet.yonedaEquiv α) := by
  let R₀ := R.obj (op ⦋0⦌)
  let R₁ := R.obj (op ⦋1⦌)
  let C₁ := column R (op ⦋1⦌)
  have := fun b a ↦ (h.segal b).isKan a
  obtain ⟨⟨s, z, hs, hz⟩, ⟨t, x, ht, hx⟩⟩ :=
    ((h.fibrant _).isStrictSegal (h.segal _)).isInvertibleEdge_iff α |>.1 hα
  -- the vertical faces of an invertible edge and of the degenerate ones are degenerate
  have hface : ∀ v : Fin 2, ∃ w, IsHomotopic (α ≫ C₁.face₁ v) (w ≫ R₀.deg₀) := fun v ↦ by
    refine h.completeRow.exists_isHomotopic_deg₀ ?_
    have := hα.map (R.map (SimplexCategory.δ v).op)
    rwa [SSet.yonedaEquiv_comp]
  have hd : ∀ (v : Fin 2) (τ : (Δ[0] : SSet.{u}) ⟶ R₁.obj (op ⦋2⦌)) (i : Fin 3),
      (τ ≫ R₁.face₂ i) ≫ C₁.face₁ v =
        (τ ≫ (R.map (SimplexCategory.δ v).op).app (op ⦋2⦌)) ≫ R₀.face₂ i := fun v τ i ↦ by
    rw [Category.assoc, Category.assoc]
    exact congrArg (τ ≫ ·)
      ((R.map (SimplexCategory.δ v).op).naturality (SimplexCategory.δ i).op)
  have hlong : ∀ (v : Fin 2) (τ : (Δ[0] : SSet.{u}) ⟶ R₁.obj (op ⦋2⦌))
      (u : (Δ[0] : SSet.{u}) ⟶ R₁.obj (op ⦋0⦌)), τ ≫ R₁.face₂ 1 = u ≫ R₁.deg₀ →
      (τ ≫ (R.map (SimplexCategory.δ v).op).app (op ⦋2⦌)) ≫ R₀.face₂ 1 =
        (u ≫ (R.map (SimplexCategory.δ v).op).app (op ⦋0⦌)) ≫ R₀.deg₀ := fun v τ u e ↦ by
    rw [← hd, e, Category.assoc, Category.assoc]
    exact congrArg (u ≫ ·)
      ((R.map (SimplexCategory.δ v).op).naturality (SimplexCategory.σ (0 : Fin 1)).op)
  have e : ∀ {i : Fin 3} {r : (Δ[0] : SSet.{u}) ⟶ C₁.obj (op ⦋2⦌)}
      {b : (Δ[0] : SSet.{u}) ⟶ C₁.obj (op ⦋1⦌)}, IsHomotopic (r ≫ C₁.face₂ i) b →
      SSet.π₀.mk ((C₁.δ i).app _ (SSet.yonedaEquiv r)) = SSet.π₀.mk (SSet.yonedaEquiv b) :=
    fun {i r b} hh ↦ by
      have := h.completeColumn.isKan (op ⦋1⦌)
      exact (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp r (C₁.face₂ i)).symm).trans
        (isHomotopic_iff_π₀.1 hh)
  constructor
  · -- a left inverse
    obtain ⟨r, h₁, h₂, -⟩ := h.exists_vertical_triangle s
    obtain ⟨w, hw⟩ := h.exists_isHomotopic_vertical z
    refine ⟨SSet.yonedaEquiv r, SSet.yonedaEquiv w, (e (h₂ ?_)).trans (congrArg (fun a ↦
      SSet.π₀.mk (SSet.yonedaEquiv a)) hs), (e (h₁.trans ((IsHomotopic.of_eq hz).trans hw))).trans
        (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp w C₁.deg₀))⟩
    obtain ⟨a, ha⟩ := hface 1
    rw [← hs, hd] at ha
    rw [hd]
    exact ⟨_, ((h.fibrant _).isHomotopic_long_second (h.segal _) ha).symm.trans
      (.of_eq (hlong 1 s z hz))⟩
  · -- a right inverse
    obtain ⟨r, h₁, -, h₀⟩ := h.exists_vertical_triangle t
    obtain ⟨w, hw⟩ := h.exists_isHomotopic_vertical x
    refine ⟨SSet.yonedaEquiv r, SSet.yonedaEquiv w, (e (h₀ ?_)).trans (congrArg (fun a ↦
      SSet.π₀.mk (SSet.yonedaEquiv a)) ht), (e (h₁.trans ((IsHomotopic.of_eq hx).trans hw))).trans
        (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp w C₁.deg₀))⟩
    obtain ⟨a, ha⟩ := hface 0
    rw [← ht, hd] at ha
    rw [hd]
    exact ⟨_, ((h.fibrant _).isHomotopic_long_first (h.segal _) ha).symm.trans
      (.of_eq (hlong 0 t x hx))⟩

/-- The row of degree one is complete. -/
theorem isWeakEquivalence_toInvertibleEdges :
    IsWeakEquivalence (R.obj (op ⦋1⦌)).toInvertibleEdges := by
  let R₀ := R.obj (op ⦋0⦌)
  let R₁ := R.obj (op ⦋1⦌)
  let C₁ := column R (op ⦋1⦌)
  have := fun b a ↦ (h.segal b).isKan a
  let s := (R.map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋1⦌)
  let d := (R.map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋1⦌)
  have hsd : s ≫ d = 𝟙 _ := C₁.δ_comp_σ_succ (i := (0 : Fin 1))
  have : SSet.KanComplex (C₁ _⦋1⦌) := h.completeColumn.isKan _
  have : SSet.KanComplex (C₁ _⦋0⦌) := h.completeColumn.isKan _
  have hle : R₁.invertibleEdges ≤ C₁.invertibleEdges := fun l x hx v ↦ by
    obtain ⟨f, hf, hf'⟩ := hx v
    obtain ⟨α, rfl⟩ := SSet.yonedaEquiv.surjective f
    exact ⟨_, hf, h.isInvertibleEdge_column hf'⟩
  let m : (R₀.invertibleEdges : SSet.{u}) ⟶ (R₁.invertibleEdges : SSet.{u}) :=
    componentsLift _ (R₀.invertibleEdges.ι ≫ s) fun x ↦ by
      obtain ⟨f, hf, hf'⟩ := π₀_mk_mem_of_componentsSubcomplex _ x
      refine ⟨s.app _ f, ?_, hf'.map (R.map (SimplexCategory.σ (0 : Fin 1)).op)⟩
      have := congrArg (SSet.mapπ₀ s) hf
      rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  have hm : m ≫ R₁.invertibleEdges.ι = R₀.invertibleEdges.ι ≫ s := componentsLift_ι _ _ _
  let g : C₁ _⦋0⦌ ⟶ (C₁.invertibleEdges : SSet.{u}) := C₁.toInvertibleEdges
  have hg : g ≫ C₁.invertibleEdges.ι = s := SSet.Subcomplex.lift_ι _ _
  let j := SSet.Subcomplex.homOfLE hle
  have hj : j ≫ C₁.invertibleEdges.ι = R₁.invertibleEdges.ι := SSet.Subcomplex.homOfLE_ι hle
  have hjfib : Fibration j := by
    have := fibration_componentsSubcomplex_ι (R₁ _⦋1⦌)
      {c | ∃ f, SSet.π₀.mk f = c ∧ R₁.IsInvertibleEdge f}
    have hR : Fibration R₁.invertibleEdges.ι := this
    rw [SSet.modelCategoryQuillen.fibration_iff] at hR ⊢
    intro A B i hi
    have := hR i hi
    refine ⟨fun {u v} w ↦ ?_⟩
    have sq : CommSq u i R₁.invertibleEdges.ι (v ≫ C₁.invertibleEdges.ι) :=
      ⟨by rw [← hj, reassoc_of% w.w]⟩
    exact CommSq.HasLift.mk' ⟨sq.lift, sq.fac_left, by
      rw [← cancel_mono C₁.invertibleEdges.ι, Category.assoc, hj, sq.fac_right]⟩
  have : SSet.KanComplex (C₁.invertibleEdges : SSet.{u}) :=
    have := fibration_componentsSubcomplex_ι (C₁ _⦋1⦌)
      {c | ∃ f, SSet.π₀.mk f = c ∧ C₁.IsInvertibleEdge f}
    have hC : Fibration C₁.invertibleEdges.ι := this
    isFibrant_of_fibration C₁.invertibleEdges.ι
  have w : m ≫ j = R₀.invertibleEdges.ι ≫ g := by
    rw [← cancel_mono C₁.invertibleEdges.ι, Category.assoc, Category.assoc, hj, hg, hm]
  have hmem : ∀ (c : PullbackCone j g) (x : c.pt _⦋0⦌),
      SSet.π₀.mk (c.snd.app _ x) ∈ {e | ∃ f, SSet.π₀.mk f = e ∧ R₀.IsInvertibleEdge f} := by
    intro c x
    obtain ⟨f, hf, hf'⟩ := π₀_mk_mem_of_componentsSubcomplex _ (c.fst.app _ x)
    refine ⟨d.app _ f, ?_, hf'.map (R.map (SimplexCategory.δ (1 : Fin 2)).op)⟩
    have e : c.fst ≫ R₁.invertibleEdges.ι ≫ d = c.snd := by
      rw [← hj, Category.assoc, reassoc_of% c.condition, reassoc_of% hg, hsd]
      exact Category.comp_id _
    have := congrArg (SSet.mapπ₀ d) hf
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    exact this.trans (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app e _) x))
  have sq : IsPullback m R₀.invertibleEdges.ι j g := by
    refine .of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w
      (fun c ↦ componentsLift _ c.snd (hmem c)) (fun c ↦ ?_) (fun c ↦ componentsLift_ι _ _ _)
      fun c u _ hu ↦ ?_)
    · refine (cancel_mono R₁.invertibleEdges.ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ s) (componentsLift_ι _ c.snd (hmem c))).trans ?_))))
      rw [← hj, reassoc_of% c.condition, hg]
    · exact (cancel_mono R₀.invertibleEdges.ι).1 (hu.trans (componentsLift_ι _ _ _).symm)
  have hmw : IsWeakEquivalence m := IsWeakEquivalence.of_isPullback h.completeColumn.complete sq
  let s₀ := (R.map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌)
  have e : s₀ ≫ R₁.toInvertibleEdges = R₀.toInvertibleEdges ≫ m := by
    rw [← cancel_mono R₁.invertibleEdges.ι, Category.assoc, Category.assoc, hm,
      show R₁.toInvertibleEdges ≫ R₁.invertibleEdges.ι = R₁.deg₀ from SSet.Subcomplex.lift_ι _ _,
      reassoc_of% (show R₀.toInvertibleEdges ≫ R₀.invertibleEdges.ι = R₀.deg₀ from
        SSet.Subcomplex.lift_ι _ _)]
    exact ((R.map (SimplexCategory.σ (0 : Fin 1)).op).naturality
      (SimplexCategory.σ (0 : Fin 1)).op).symm
  refine (IsWeakEquivalence.comp_iff_right (f := s₀) h.constant).1 ?_
  rw [e]
  exact h.completeRow.complete.comp hmw

end IsInterchangeable

end Canon.SimplicialSpace
