import Canon.InfinityCat.CompositeAlgebra
import Canon.InfinityCat.CutPullback
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ValueCones
import Canon.Lemmas.InfinityCat.ActCellSections
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.SpacesTimesPoints
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Points of composites of bimodules in spaces

The relative tensor product of two bimodules in spaces is a colimit of products, so each of its
points is, up to a path, that of a pair of points.  For an algebra over a shape with pointed values
this says that a pointing of a composite comes from a pointing of the algebra.

## Main results

* `InfinityCat.DeltaAlg.IsComposite.liftsToTarget`
* `InfinityCat.DeltaAlg.IsComposite.liftsToTarget_of_isActive`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- The edge, from a morphism to the shape `I` to a second one, of a morphism over `I`. -/
def NDelta.overEdge {J K : DeltaN.{u} n} {f : J ⟶ DeltaN.of I} {g : K ⟶ DeltaN.of I} (s : K ⟶ J)
    (hs : s ≫ f = g) : (NDelta.over.{u} I) _⦋1⦌ :=
  ComposableArrows.mk₁ (Over.homMk s hs : Over.mk g ⟶ Over.mk f).op

/-- The values of a composite algebra at a morphism from the corolla and at its factorisations. -/
theorem DeltaAlg.IsComposite.exists_isColimitCocone {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {M : NDelta.over.{u} I ⟶ C} (hM : DeltaAlg.IsComposite p I M)
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    ∃ (k : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})) (x : _)
      (hx : IsColimitCocone k x),
      x.1 = M.app _ ((NDelta.over.{u} I).δ 0 (NDelta.overEdge ξ (Category.comp_id ξ))) ∧
      ∀ a : DeltaN.ActCell ξ, ∃ σ : C _⦋2⦌, IsCoCartesianEdge p (C.δ 2 σ) ∧
        NDelta.IsActiveEdge (p.app _ (C.δ 2 σ)) ∧
          C.δ 1 σ = M.app _ (NDelta.overEdge a.act a.fac) ∧
            C.δ 0 σ = (cylinderLeg k hx.1 (nerveEquiv.symm (op a))).edge.1 := by
  obtain ⟨G, k, x, h₁, h₂, h₀, hx⟩ := hM.2.2.2 ξ
  have hσ (v : (nerve (DeltaN.ActCell ξ)ᵒᵖ) _⦋0⦌) (i : Fin 3) :
      C.δ i (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ G)) =
        SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ (_ ◁ stdSimplex.δ i) ≫ G) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      lift_whiskerLeft_assoc, Category.id_comp]
  have key₀ (v : (nerve (DeltaN.ActCell ξ)ᵒᵖ) _⦋0⦌) : ∃ σ : C _⦋2⦌, IsCoCartesianEdge p (C.δ 2 σ) ∧
      NDelta.IsActiveEdge (p.app _ (C.δ 2 σ)) ∧
        C.δ 1 σ = M.app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫
          nerveCocone (DeltaN.ActCell.cocone ξ))) ∧
          C.δ 0 σ = (cylinderLeg k hx.1 v).edge.1 := by
    refine ⟨SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ G), ?_, ?_, ?_, ?_⟩
    · rw [hσ]
      exact (h₂ v).1
    · rw [hσ]
      exact (h₂ v).2
    · rw [hσ, h₁, ← Category.assoc, SSet.yonedaEquiv_comp]
    · rw [hσ, h₀, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
  have key (a : DeltaN.ActCell ξ) : ∃ σ : C _⦋2⦌, IsCoCartesianEdge p (C.δ 2 σ) ∧
      NDelta.IsActiveEdge (p.app _ (C.δ 2 σ)) ∧
        C.δ 1 σ = M.app _ (NDelta.overEdge a.act a.fac) ∧
          C.δ 0 σ = (cylinderLeg k hx.1 (nerveEquiv.symm (op a))).edge.1 := by
    obtain ⟨σ, h₂, h₂', h₁, h₀⟩ := key₀ (nerveEquiv.symm (op a))
    exact ⟨σ, h₂, h₂', h₁.trans (congrArg (fun e => M.app (op ⦋1⦌) e)
      (component_nerveHomotopy (DeltaN.ActCell.cocone ξ).ι (op a))), h₀⟩
  refine ⟨k, x, hx, ?_, key⟩
  obtain ⟨a, -⟩ := ComparisonTheorems.CompositeAlgebra.exists_isTerminal_actCell ξ
  obtain ⟨σ, -, -, hσ₁, hσ₀⟩ := key a
  have h := δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ
  refine (congrArg Subtype.val (cylinderLeg k hx.1 _).tgt_eq).symm.trans
    ((congrArg (C.δ 0) hσ₀).symm.trans (h.symm.trans ((congrArg (C.δ 0) hσ₁).trans ?_)))
  exact (δ_naturality_apply M 0 _).symm.trans (congrArg (M.app _) (ComposableArrows.ext₀ rfl))

variable {V' C : SSet.{u + 1}} {q' : V' ⟶ NFin.{u + 1}} {U : V' ⟶ SpacesTimes.{u}}
  {p : C ⟶ NDelta.{u + 1} n} {t : C ⟶ SpacesTimes.{u}}

/-- Let `ξ` be a morphism from the corolla to a shape such that the factorisation of `ξ` through the
shape maps to every factorisation of `ξ` into an active and a cellular morphism.  Then the pointed
objects over the value of a composite algebra at `ξ` come from its value at the identity. -/
theorem DeltaAlg.IsComposite.liftsToTarget {M : NDelta.over.{u + 1} I ⟶ C}
    (hM : DeltaAlg.IsComposite p I M) (ht : IsCutPullback SpacesTimes.proj p t)
    (h : IsPointedObjects SpacesTimes.proj q' U)
    {ξ : DeltaN.corolla.{u + 1} n ⟶ DeltaN.of I} (hξ : ∀ a : DeltaN.ActCell ξ,
      ∃ s : DeltaN.of I ⟶ a.mid, s ≫ a.cell = 𝟙 _ ∧ ξ ≫ s = a.act) :
    LiftsToTarget U ((M ≫ t).app _ (NDelta.overEdge ξ (Category.comp_id ξ))) := by
  intro o ho
  obtain ⟨k, x, hx, hxM, H⟩ := hM.exists_isColimitCocone ξ
  obtain ⟨ε, hε⟩ := exists_deltaUnderlying_iso_of_isPullback_cut ht
  have hε' (m : ℕ) (y : (deltaUnderlying n p : SSet.{u + 1}) _⦋m⦌) :
      (ε.hom.app _ y).1 = t.app _ y.1 :=
    congrArg (fun φ : (deltaUnderlying n p : SSet.{u + 1}) ⟶ SpacesTimes.{u} => φ.app _ y) hε
  have ho' : U.app _ o = (ε.hom.app _ x).1 := by
    rw [ho, hε', hxM, ← δ_naturality_apply]
    rfl
  obtain ⟨v, e, he, rfl⟩ := SpacesTimes.exists_lift_leg h (hx.comp_iso ε) ho'
  obtain ⟨a, rfl⟩ := (nerveEquiv.trans Opposite.equivToOpposite.symm).symm.surjective v
  obtain ⟨σ, hσ₂, hσ₂', hσ₁, hσ₀⟩ := H a
  have he' : U.app _ e = SpacesTimes.{u}.δ 0 (t.app _ σ) := by
    rw [he, ← δ_naturality_apply, hσ₀]
    exact hε' 1 (cylinderLeg k hx.1 _).edge
  have hT : LiftsToTarget U (SpacesTimes.{u}.δ 2 (t.app _ σ)) := by
    rw [← δ_naturality_apply]
    refine SpacesTimes.liftsToTarget_of_active h
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
        SpacesTimes.isCoCartesianFibration_proj ht _).2 hσ₂) ?_ ?_
    · have hd : C.δ 0 (C.δ 2 σ) = ((deltaUnderlying n p : SSet.{u + 1}).δ 1
          (cylinderLeg k hx.1 (nerveEquiv.symm (op a))).edge).1 :=
        (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).trans (congrArg (C.δ 1) hσ₀)
      rw [← δ_naturality_apply, hd, ← hε' 0]
      exact (vertex_mem_fibre_iff _ _ _).1 (ε.hom.app _ _).2
    · have key : ∀ y : NFin.{u + 1} _⦋1⦌, y = (NDelta.cut.{u + 1} n).app _ (p.app _ (C.δ 2 σ)) →
          ∀ i, ComposableArrows.hom (show ComposableArrows FinPtd.{u + 1} 1 from y) i ≠ none := by
        rintro _ rfl i
        exact DeltaN.cut_map_ne_none_of_isActive hσ₂' i
      exact key _ (congrArg (fun φ : C ⟶ NFin.{u + 1} => φ.app _ (C.δ 2 σ)) ht.w)
  obtain ⟨e₁, he₁, he₁'⟩ := hT.exists_lift_comp h.2.2.1.1 he'
  obtain ⟨s, hs, hs'⟩ := hξ a
  let τ : (NDelta.over.{u + 1} I) _⦋2⦌ := ComposableArrows.mk₂
    (Over.homMk s hs : Over.mk (𝟙 (DeltaN.of.{u + 1} I)) ⟶ Over.mk a.cell).op
    (Over.homMk ξ (Category.comp_id ξ) : Over.mk ξ ⟶ Over.mk (𝟙 (DeltaN.of.{u + 1} I))).op
  have hτ₁ : (NDelta.over.{u + 1} I).δ 1 τ = NDelta.overEdge a.act a.fac := by
    refine (nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj ?_))
    exact Over.OverMorphism.ext hs'
  have hτ₀ : (NDelta.over.{u + 1} I).δ 0 τ = NDelta.overEdge ξ (Category.comp_id ξ) :=
    nerve.δ₀_mk₂_eq _ _
  obtain ⟨e₂, he₂, he₂'⟩ := h.2.2.1.exists_lift_of_comp (τ := (M ≫ t).app _ τ) (e' := e₁) (by
    rw [he₁, ← δ_naturality_apply, ← δ_naturality_apply, hσ₁, hτ₁]
    rfl)
  refine ⟨e₂, ?_, he₂'.trans he₁'⟩
  rw [he₂, ← δ_naturality_apply, hτ₀]

/-- **A point of a composite of bimodules in spaces comes from the bimodules**: the pointed objects
over the value of a composite algebra at an active morphism from the corolla to a shape with sides
of positive length come from its value at the identity. -/
theorem DeltaAlg.IsComposite.liftsToTarget_of_isActive {M : NDelta.over.{u + 1} I ⟶ C}
    (hM : DeltaAlg.IsComposite p I M) (ht : IsCutPullback SpacesTimes.proj p t)
    (h : IsPointedObjects SpacesTimes.proj q' U) (hI : ∀ k, 0 < (I k).len)
    {ξ : DeltaN.corolla.{u + 1} n ⟶ DeltaN.of I} (hξ : DeltaN.IsActive ξ) :
    LiftsToTarget U ((M ≫ t).app _ (NDelta.overEdge ξ (Category.comp_id ξ))) :=
  hM.liftsToTarget ht h (DeltaN.ActCell.exists_section hI hξ)

end InfinityCat
