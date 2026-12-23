import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Homotopies of maps into a Kan complex

Homotopy of maps `X ⟶ Y` of simplicial sets into a Kan complex `Y` is symmetric and transitive:
a homotopy is an edge of the function complex, and edges of a Kan complex can be reversed and
composed by filling horns. As a consequence a map with a one-sided inverse that is a weak
equivalence is a weak equivalence. The precomposition maps `Map(−, Z)` of simplicial presheaves are
functorial.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u

namespace SSet.KanHomotopy

open SSet CartesianMonoidalCategory MonoidalClosed

/-- `Map(−, Z)` turns composites into composites. -/
theorem mappingSpacePrecomp_comp {J : Type u} [SmallCategory J] {A B C : J ⥤ SSet.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (Z : J ⥤ SSet.{u}) :
    SimplicialPresheaf.mappingSpacePrecomp (f ≫ g) Z =
      SimplicialPresheaf.mappingSpacePrecomp g Z ≫ SimplicialPresheaf.mappingSpacePrecomp f Z :=
  @eHomWhiskerRight_comp SSet.{u} _ _ (J ⥤ SSet.{u}) _
    (Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} (J := J) (C := SSet.{u}))
    _ _ _ f g Z

/-- `Map(𝟙, Z) = 𝟙`. -/
theorem mappingSpacePrecomp_id {J : Type u} [SmallCategory J] (A Z : J ⥤ SSet.{u}) :
    SimplicialPresheaf.mappingSpacePrecomp (𝟙 A) Z = 𝟙 _ :=
  @eHomWhiskerRight_id SSet.{u} _ _ (J ⥤ SSet.{u}) _
    (Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} (J := J) (C := SSet.{u})) A Z

/-- Two composites of faces agree on a simplex once they agree in `SimplexCategory`. -/
theorem δδ_comp {E : SSet.{u}} {n : ℕ} {i k : Fin (n + 2)} {j l : Fin (n + 3)}
    (h : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.δ k ≫ SimplexCategory.δ l)
    (σ : Δ[n + 2] ⟶ E) :
    stdSimplex.δ i ≫ stdSimplex.δ j ≫ σ = stdSimplex.δ k ≫ stdSimplex.δ l ≫ σ := by
  simp only [← Category.assoc]
  congr 1
  have e := congrArg (fun f => SSet.stdSimplex.{u}.map f) h
  exact (SSet.stdSimplex.map_comp _ _).symm.trans (e.trans (SSet.stdSimplex.map_comp _ _))

/-- A double face of a simplex, through Yoneda. -/
theorem δδ_yoneda {E : SSet.{u}} {n : ℕ} (σ : Δ[n + 2] ⟶ E) (j : Fin (n + 3)) (k : Fin (n + 2)) :
    E.δ k (E.δ j (yonedaEquiv σ)) = yonedaEquiv (stdSimplex.δ k ≫ stdSimplex.δ j ≫ σ) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]

/-- Composition of edges in a Kan complex (`Λ[2, 1]`-filling). -/
theorem exists_edge_trans {E : SSet.{u}} [KanComplex E] {x₀ x₁ x₂ : E _⦋0⦌}
    (e₀₁ : SSet.Edge x₀ x₁) (e₁₂ : SSet.Edge x₁ x₂) : Nonempty (SSet.Edge x₀ x₂) := by
  have w : stdSimplex.δ 0 ≫ yonedaEquiv.symm e₀₁.edge =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm e₁₂.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e₀₁.tgt_eq,
      e₁₂.src_eq]
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (n := 1) (i := 1)
    (horn₂₁.isPushout.desc _ _ w)
  have h₂ : stdSimplex.δ 2 ≫ σ = yonedaEquiv.symm e₀₁.edge := by
    rw [← horn.ι_ι 1 2 (by decide), Category.assoc, ← hσ]
    exact horn₂₁.isPushout.inl_desc _ _ w
  have h₀ : stdSimplex.δ 0 ≫ σ = yonedaEquiv.symm e₁₂.edge := by
    rw [← horn.ι_ι 1 0 (by decide), Category.assoc, ← hσ]
    exact horn₂₁.isPushout.inr_desc _ _ w
  have d₂ : E.δ 2 (yonedaEquiv σ) = e₀₁.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  have d₀ : E.δ 0 (yonedaEquiv σ) = e₁₂.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  refine ⟨SSet.Edge.mk (E.δ 1 (yonedaEquiv σ)) ?_ ?_⟩
  · rw [δδ_yoneda, δδ_comp (k := 1) (l := 2) (by decide), ← δδ_yoneda, d₂, e₀₁.src_eq]
  · rw [δδ_yoneda, δδ_comp (k := 0) (l := 0) (by decide), ← δδ_yoneda, d₀, e₁₂.tgt_eq]

/-- Reversing an edge in a Kan complex (`Λ[2, 0]`-filling against the degenerate edge). -/
theorem exists_edge_symm {E : SSet.{u}} [KanComplex E] {x₀ x₁ : E _⦋0⦌} (e : SSet.Edge x₀ x₁) :
    Nonempty (SSet.Edge x₁ x₀) := by
  have w : stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (SSet.Edge.id x₀).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      (SSet.Edge.id x₀).src_eq]
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (n := 1) (i := 0)
    (horn₂₀.isPushout.desc _ _ w)
  have h₂ : stdSimplex.δ 2 ≫ σ = yonedaEquiv.symm e.edge := by
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, ← hσ]
    exact horn₂₀.isPushout.inl_desc _ _ w
  have h₁ : stdSimplex.δ 1 ≫ σ = yonedaEquiv.symm (SSet.Edge.id x₀).edge := by
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, ← hσ]
    exact horn₂₀.isPushout.inr_desc _ _ w
  have d₂ : E.δ 2 (yonedaEquiv σ) = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  have d₁ : E.δ 1 (yonedaEquiv σ) = (SSet.Edge.id x₀).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  refine ⟨SSet.Edge.mk (E.δ 0 (yonedaEquiv σ)) ?_ ?_⟩
  · rw [δδ_yoneda, δδ_comp (k := 0) (l := 2) (by decide), ← δδ_yoneda, d₂, e.tgt_eq]
  · rw [δδ_yoneda, δδ_comp (k := 0) (l := 1) (by decide), ← δδ_yoneda, d₁,
      (SSet.Edge.id x₀).tgt_eq]

/-- The vertex `0` of `Δ[1]` is the face `δ¹`. -/
theorem const_zero_eq_δ_one :
    (const (stdSimplex.obj₀Equiv.{u}.symm 0) : Δ[0] ⟶ Δ[1]) = stdSimplex.{u}.δ 1 := by
  apply yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- The vertex `1` of `Δ[1]` is the face `δ⁰`. -/
theorem const_one_eq_δ_zero :
    (const (stdSimplex.obj₀Equiv.{u}.symm 1) : Δ[0] ⟶ Δ[1]) = stdSimplex.{u}.δ 0 := by
  apply yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- The vertex of `Fun(X, Y)` of a map `f : X ⟶ Y`. -/
noncomputable def funVertex {X Y : SSet.{u}} (f : X ⟶ Y) : ((ihom X).obj Y) _⦋0⦌ :=
  yonedaEquiv (curry (fst X Δ[0] ≫ f))

/-- `X ◁ δ¹ = ι₀ ∘ pr` on `X ⊗ Δ[0]`. -/
theorem whiskerLeft_δ_one {X : SSet.{u}} :
    X ◁ stdSimplex.δ (n := 0) 1 = fst X Δ[0] ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Nat.reduceAdd, Fin.isValue, whiskerLeft_fst, Category.assoc, ι₀_fst,
      Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const, ← const_zero_eq_δ_one, comp_const]

/-- `X ◁ δ⁰ = ι₁ ∘ pr` on `X ⊗ Δ[0]`. -/
theorem whiskerLeft_δ_zero {X : SSet.{u}} :
    X ◁ stdSimplex.δ (n := 0) 0 = fst X Δ[0] ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Nat.reduceAdd, Fin.isValue, whiskerLeft_fst, Category.assoc, ι₁_fst,
      Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const, ← const_one_eq_δ_zero, comp_const]

/-- The edge of `Fun(X, Y)` of a homotopy. -/
noncomputable def homotopyEdge {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Edge (funVertex f) (funVertex g) :=
  SSet.Edge.mk (yonedaEquiv (curry H.h))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, whiskerLeft_δ_one,
      Category.assoc, H.h₀]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, whiskerLeft_δ_zero,
      Category.assoc, H.h₁]; rfl)

/-- `ι₀ = (X ◁ δ¹) ∘ (id, pt)`. -/
theorem ι₀_eq {X : SSet.{u}} : (ι₀ : X ⟶ X ⊗ Δ[1]) =
    lift (𝟙 X) (const (yonedaEquiv (𝟙 Δ[0]))) ≫ X ◁ stdSimplex.δ (n := 0) 1 := by
  rw [whiskerLeft_δ_one, lift_fst_assoc, Category.id_comp]

/-- `ι₁ = (X ◁ δ⁰) ∘ (id, pt)`. -/
theorem ι₁_eq {X : SSet.{u}} : (ι₁ : X ⟶ X ⊗ Δ[1]) =
    lift (𝟙 X) (const (yonedaEquiv (𝟙 Δ[0]))) ≫ X ◁ stdSimplex.δ (n := 0) 0 := by
  rw [whiskerLeft_δ_zero, lift_fst_assoc, Category.id_comp]

/-- The homotopy of an edge of `Fun(X, Y)`. -/
noncomputable def homotopyOfFunEdge {X Y : SSet.{u}} {f g : X ⟶ Y}
    (e : SSet.Edge (funVertex f) (funVertex g)) : SSet.Homotopy f g where
  h := uncurry (yonedaEquiv.symm e.edge)
  h₀ := by
    change ι₀ ≫ _ = f
    rw [ι₀_eq, Category.assoc, ← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.src_eq, funVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
      Category.id_comp]
  h₁ := by
    change ι₁ ≫ _ = g
    rw [ι₁_eq, Category.assoc, ← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.tgt_eq, funVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
      Category.id_comp]
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- Homotopy of maps into a Kan complex is symmetric. -/
theorem homotopy_symm {X Y : SSet.{u}} [KanComplex Y] {f g : X ⟶ Y}
    (H : Nonempty (SSet.Homotopy f g)) : Nonempty (SSet.Homotopy g f) :=
  let ⟨e⟩ := exists_edge_symm (homotopyEdge H.some)
  ⟨homotopyOfFunEdge e⟩

/-- Homotopy of maps into a Kan complex is transitive. -/
theorem homotopy_trans {X Y : SSet.{u}} [KanComplex Y] {f g h : X ⟶ Y}
    (H : Nonempty (SSet.Homotopy f g)) (H' : Nonempty (SSet.Homotopy g h)) :
    Nonempty (SSet.Homotopy f h) :=
  let ⟨e⟩ := exists_edge_trans (homotopyEdge H.some) (homotopyEdge H'.some)
  ⟨homotopyOfFunEdge e⟩

/-- A homotopy precomposed with a map. -/
def homotopyPrecomp {X X' Y : SSet.{u}} (e : X' ⟶ X) {a b : X ⟶ Y} (H : SSet.Homotopy a b) :
    SSet.Homotopy (e ≫ a) (e ≫ b) where
  h := e ▷ Δ[1] ≫ H.h
  h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
  h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

/-- If `a ≫ b = 𝟙` and `a` is a weak equivalence, so is `b` (two-out-of-three). -/
theorem weakEquivalences_of_retraction {P M : SSet.{u}} (a : P ⟶ M) (b : M ⟶ P)
    (hab : a ≫ b = 𝟙 P) (ha : SSet.weakEquivalences a) : SSet.weakEquivalences b := by
  intro Z hZ
  refine ⟨fun g => ⟨a ≫ g, (ha Z hZ).2 _ _ ?_⟩, fun k k' ⟨H⟩ => ?_⟩
  · rw [reassoc_of% hab]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · have H' := homotopyPrecomp a H
    rw [reassoc_of% hab, reassoc_of% hab] at H'
    exact ⟨H'⟩

/-- If `a ≫ b = 𝟙` and `b` is a weak equivalence, so is `a` (two-out-of-three). -/
theorem weakEquivalences_of_section {P M : SSet.{u}} (a : P ⟶ M) (b : M ⟶ P)
    (hab : a ≫ b = 𝟙 P) (hb : SSet.weakEquivalences b) : SSet.weakEquivalences a := by
  intro Z hZ
  refine ⟨fun g => ⟨b ≫ g, ?_⟩, fun h h' H => ?_⟩
  · rw [reassoc_of% hab]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · obtain ⟨k, ⟨Hk⟩⟩ := (hb Z hZ).1 h
    obtain ⟨k', ⟨Hk'⟩⟩ := (hb Z hZ).1 h'
    have A := homotopyPrecomp a Hk
    have A' := homotopyPrecomp a Hk'
    rw [reassoc_of% hab] at A A'
    have kk : Nonempty (SSet.Homotopy k k') :=
      homotopy_trans (homotopy_trans ⟨A⟩ H) (homotopy_symm ⟨A'⟩)
    exact homotopy_trans (homotopy_trans (homotopy_symm ⟨Hk⟩) ⟨homotopyPrecomp b kk.some⟩)
      ⟨Hk'⟩

/-- An isomorphism is a weak equivalence. -/
theorem weakEquivalences_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := fun Z _ =>
  ⟨fun g => ⟨inv f ≫ g, ⟨by
    rw [IsIso.hom_inv_id_assoc]
    exact SSet.RelativeMorphism.Homotopy.refl _⟩⟩, fun h h' ⟨H⟩ => ⟨by
    have H' := homotopyPrecomp (inv f) H
    rwa [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at H'⟩⟩

/-- Weak equivalences are closed under composition. -/
theorem weakEquivalences_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SSet.weakEquivalences f) (hg : SSet.weakEquivalences g) :
    SSet.weakEquivalences (f ≫ g) := by
  intro W hW
  have : KanComplex W := hW
  refine ⟨fun u => ?_, fun k k' H => ?_⟩
  · obtain ⟨h, Hh⟩ := (hf W hW).1 u
    obtain ⟨k, ⟨Hk⟩⟩ := (hg W hW).1 h
    refine ⟨k, ?_⟩
    rw [Category.assoc]
    exact homotopy_trans ⟨homotopyPrecomp f Hk⟩ Hh
  · rw [Category.assoc, Category.assoc] at H
    exact (hg W hW).2 _ _ ((hf W hW).2 _ _ H)

end SSet.KanHomotopy
