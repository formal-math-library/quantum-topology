import Canon.InfinityFoundations.AdjointFunctor.Proofs.Adjoints
import Canon.InfinityFoundations.PresentableLocalisation.Proofs.Conditions
import Canon.Lemmas.InfinityCat.CocontinuousYoneda
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.Proofs.GenerationDetects
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Copower

/-!
# The objects that generate a copower

Let `τ : A ⊗ L ⟶ T` exhibit `T` as the copower of a presentable infinity-category `L` by `A`.  Then
the functors `τ (a, -)` preserve small colimits and their values generate `T`: the part of `T` that
they generate has the universal property too.  So the right adjoints of these functors detect
invertible edges.

## Main results

* `Supplements.IsCopower.preservesSmallColimits_column`: the functors preserve colimits.
* `Supplements.IsCopower.mem_of_column_mem`: their values generate.
* `Supplements.IsCopower.isInvertibleEdge`: their right adjoints detect invertible edges.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat Opposite

namespace Supplements

variable {A L T : SSet.{u}} {τ : A ⊗ L ⟶ T}

/-- The functors `τ (a, -)` of a copower preserve small colimits. -/
theorem IsCopower.preservesSmallColimits_column [Quasicategory T]
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    (hτ : IsCopower.{w} τ) (a : A _⦋0⦌) : PreservesSmallColimits.{w} (column τ a) := by
  obtain ⟨R, hR, -⟩ := hτ T hT
  have hv : diagramVertex (𝟙 T) ∈
      (InfinityCat.fullSubcomplex ((ihom T).obj T) (cocontinuousMaps.{w} T T)).obj (op ⦋0⦌) := by
    refine (vertex_mem_fullSubcomplex_iff _).2 ?_
    change PreservesSmallColimits.{w} (homOfVertex (diagramVertex (𝟙 T)))
    rw [homOfVertex_diagramVertex_eq]
    exact PresentableObj.preservesSmallColimits_id T
  have h : homOfVertex (R.app _ ⟨_, hv⟩).1 = τ := by
    refine (congrArg homOfVertex
      (ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) ⟨_, hv⟩ :)).trans ?_
    refine (homOfVertex_pre τ _).trans ?_
    rw [homOfVertex_diagramVertex_eq, Category.comp_id]
  have := (vertex_mem_fullSubcomplex_iff _).1 (R.app _ ⟨_, hv⟩).2 a
  rwa [h] at this

/-- The values of the functors `τ (a, -)` of a copower generate it under small colimits. -/
theorem IsCopower.mem_of_column_mem [Quasicategory L] [Quasicategory T]
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    (hτ : IsCopower.{w} τ) {U : Set (T _⦋0⦌)} (hU : ∀ (a : A _⦋0⦌) (l : L _⦋0⦌),
      (column τ a).app _ l ∈ U)
    (hcl : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ T) (x : T _⦋0⦌),
      IsColimitCocone h x → (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ U) → x ∈ U) (t : T _⦋0⦌) :
    t ∈ U := by
  have hτU : ∀ k : (A ⊗ L : SSet.{u}) _⦋0⦌, τ.app _ k ∈ U := by
    rintro ⟨a, l⟩
    have := hU a l
    rwa [show (column τ a).app (op ⦋0⦌) l = τ.app _ (a, l) from
      congrArg (τ.app _) (Prod.ext (SSet.const_app_vertex a l) rfl)] at this
  have := InfinityCat.quasicategory_fullSubcomplex U
  let W : T.Subcomplex := InfinityCat.fullSubcomplex T U
  let τ' : A ⊗ L ⟶ (W : SSet.{u}) := Subcomplex.lift τ (range_le_fullSubcomplex τ hτU)
  have hτ' : ∀ a, PreservesSmallColimits.{w} (column τ' a) := by
    intro a
    refine (preservesSmallColimits_fullSubcomplex_lift_iff hT _ hcl _).2 ?_
    rw [Category.assoc, Subcomplex.lift_ι]
    exact hτ.preservesSmallColimits_column hT a
  obtain ⟨R, hR, he⟩ := hτ (W : SSet.{u}) fun K hK =>
    hasColimitsOfShape_fullSubcomplex (hT K hK) (hcl K hK)
  obtain ⟨φ, hφ, e⟩ := CocontinuousRestriction.exists_factor hR he (G := τ')
    ((vertex_mem_fullSubcomplex_iff _).2 (by
      change ∀ a, PreservesSmallColimits.{w} (column (homOfVertex (diagramVertex τ')) a)
      rwa [homOfVertex_diagramVertex_eq]))
  obtain ⟨R', hR', he'⟩ := hτ T hT
  have key : AreNaturallyEquivalent (φ ≫ W.ι) (𝟙 T) := by
    refine CocontinuousRestriction.areNaturallyEquivalent hR' he'
      ((preservesSmallColimits_fullSubcomplex_lift_iff hT _ hcl φ).1 hφ)
      (PresentableObj.preservesSmallColimits_id T) ?_
    have := e.comp_right W.ι
    rwa [Category.assoc, Subcomplex.lift_ι, ← Category.comp_id τ] at this
  obtain ⟨h, h₀, h₁, hh⟩ := key
  -- a set of objects that is closed under small colimits is closed under invertible edges
  obtain ⟨c, hc₀, hc⟩ := (isColimitCocone_const_stdSimplex_zero _).exists_of_invertible_edge
    (MapEdge.component h h₀ h₁ t) (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hh t))
  refine hcl Δ[0] (fun n => ?_) c t hc fun k => ?_
  · obtain ⟨⟨m⟩⟩ := n
    exact Countable.toSmall _
  · rw [hc₀, comp_const, SSet.const_app_vertex]
    exact (vertex_mem_fullSubcomplex_iff _).1 (φ.app _ t).2

/-- The right adjoints of the functors `τ (a, -)` of a copower detect invertible edges. -/
theorem IsCopower.isInvertibleEdge [Quasicategory L] [Quasicategory T]
    (hL : SSet.IsPresentable.{w} L) (hT : SSet.IsPresentable.{w} T) (hτ : IsCopower.{w} τ)
    {t t' : T _⦋0⦌} (e : SSet.Edge t t')
    (h : ∀ (a : A _⦋0⦌) (R : T ⟶ L), IsLeftAdjoint (column τ a) R → IsInvertibleEdge (e.map R)) :
    IsInvertibleEdge e := by
  have hL' := InfinityFoundations.isPresentable_iff_generators.2 hL
  have hT' := InfinityFoundations.isPresentable_iff_generators.2 hT
  have hTc : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T :=
    fun K hK => hT'.hasColimitsOfShape hK
  choose G hG using fun a : A _⦋0⦌ =>
    (InfinityFoundations.exists_rightAdjoint_iff hL' hT' _).2
      (hτ.preservesSmallColimits_column hTc a)
  exact Adjunction.isInvertibleEdge_of_map_of_generated_family (ι := A _⦋0⦌)
    (C := fun _ => (⟨L, inferInstance⟩ : SSet.QCat)) (D := ⟨T, inferInstance⟩)
    (F := fun a => ObjectProperty.homMk (column τ a)) (G := fun a => ObjectProperty.homMk (G a))
    (fun a => (IsLeftAdjoint.nonempty_adjunction (hG a)).some) {K | ∀ n, Small.{w} (K.obj n)}
    (fun U hU hcol => hτ.mem_of_column_mem hTc hU hcol) e fun a => h a (G a) (hG a)

end Supplements
