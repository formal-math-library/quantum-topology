import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamiliesSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section

/-!
# Restricting extensions to one manifold

A section over discs and families which agrees with an algebra on discs and has colimit values at
the members of the open subsets of a framed manifold in `ℝ^N × ℝ^n` restricts to that manifold as
the topological chiral homology of the algebra on all open subsets.

## Main definitions

* `Canon.DiscsAndOpens.restrictSection`: the restricted section.

## Main results

* `Canon.DiscAlgebra.IsChiralHomologyExtension.of_restrictSection`

See more: Lurie, *On the classification of topological field theories*, Section 4.1; Lurie,
*Higher algebra*, Section 3.1.2.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {n N : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
  {F : SegalGamma ⥤ SSet.{u}}

namespace DiscsAndOpens

/-- A section over discs and families, restricted to the discs and open subsets of a manifold. -/
noncomputable def restrictSection
    (H : NerveSection (DiscsAndFamilies.toGamma n).toNerve F)
    (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))) :
    NerveSection (toGamma M).toNerve F :=
  toFamilies_toGamma M ▸ H.pullback (toFamilies M)

theorem right_toFamilies {m : SimplexCategoryᵒᵖ} (x : (nerve M).obj m) :
    (NerveSection.chain (DiscsAndFamilies.toGamma n).toNerve ((toFamilies M).app m x)).right =
      (NerveSection.chain (toGamma M).toNerve x).right :=
  congrArg (fun c : ComposableArrows SegalGamma m.unop.len ↦ c.right)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toFamilies_toGamma M) m) x)

/-- The values of the restricted section are those of the section. -/
theorem restrictSection_app (H : NerveSection (DiscsAndFamilies.toGamma n).toNerve F)
    {m : SimplexCategoryᵒᵖ} (x : (nerve M).obj m) :
    (restrictSection H M).app x =
      (F.map (eqToHom (right_toFamilies x))).app m (H.app ((toFamilies M).app m x)) := by
  have key : ∀ {p : nerve M ⟶ CategoryTheory.nerve SegalGamma}
      (e : toFamilies M ≫ (DiscsAndFamilies.toGamma n).toNerve = p)
      (he : (NerveSection.chain (DiscsAndFamilies.toGamma n).toNerve
        ((toFamilies M).app m x)).right = (NerveSection.chain p x).right),
      (e ▸ H.pullback (toFamilies M) : NerveSection p F).app x =
        (F.map (eqToHom he)).app m (H.app ((toFamilies M).app m x)) := by
    rintro p rfl he
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) m) _).symm
  exact key (toFamilies_toGamma M) _

/-- The pushed values of the restricted section are the tensored values of the section. -/
theorem pushedValue_restrictSection {S : SymmetricMonoidalQuasicategory.{u}}
    (H : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram)
    {m : SimplexCategoryᵒᵖ} (x : (nerve M).obj m) :
    pushedValue (restrictSection H M) x =
      (S.diagram.map (SegalGamma.sumMap _)).app m (H.app ((toFamilies M).app m x)) := by
  have key : ∀ {X Y : SegalGamma} (e : X = Y) (s : (S.diagram.obj X).obj m),
      (S.diagram.map (SegalGamma.sumMap Y.card)).app m ((S.diagram.map (eqToHom e)).app m s) =
        (S.diagram.map (SegalGamma.sumMap X.card)).app m s := by
    rintro X _ rfl s
    rw [eqToHom_refl, S.diagram.map_id]
    rfl
  rw [pushedValue, restrictSection_app]
  exact key _ _

/-- The edges of the restricted section at maps of tuples of open subsets are those of the
section. -/
theorem restrictSection_app_ofOpens (H : NerveSection (DiscsAndFamilies.toGamma n).toNerve F)
    (e : ComposableArrows (OpenTuple M.carrier) 1) :
    (restrictSection H M).app (m := op ⦋1⦌) ((ofOpens M).ofNerve.app _ e) =
      H.app (m := op ⦋1⦌)
        ((DiscsAndFamilies.ofFamilies n).ofNerve.app _
          ((nerveMap (OpenTuple.toFamilyTuple M)).app _ e)) :=
  (restrictSection_app H _).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) _) _)

end DiscsAndOpens

namespace DiscAlgebra

open DiscsAndOpens

variable {S : SymmetricMonoidalQuasicategory.{u}} {A : DiscAlgebra n S}
  {H : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram}

/-- A restricted section agrees with the algebra on discs when the section does. -/
theorem restrictSection_inclDiscs
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((DiscsAndFamilies.inclDiscs n).app m σ) = A.toSection.app σ)
    {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m) :
    (restrictSection H M).app ((DiscsAndOpens.inclDiscs M).app m σ) = A.toSection.app σ :=
  (restrictSection_app H _).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_id _) _) _).trans (hr σ))

/-- A section over discs and families which agrees with the algebra on discs, sends inert maps of
the tuples of a manifold to coCartesian edges and has as values at its open subsets the colimits
over the discs in their members, restricts to the topological chiral homology on all open
subsets. -/
theorem IsChiralHomologyExtension.of_restrictSection [SSet.Quasicategory S.underlying]
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((DiscsAndFamilies.inclDiscs n).app m σ) = A.toSection.app σ)
    (hi : ∀ e : ComposableArrows (OpenTuple M.carrier) 1, SegalGamma.IsInert e.hom.1 →
      (∀ i j, e.hom.1.toFun i = some j → e.left.member i = e.right.member j) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
          ((DiscsAndFamilies.ofFamilies n).ofNerve.app _
            ((nerveMap (OpenTuple.toFamilyTuple M)).app _ e)))))
    (hc : ∀ (U : TopologicalSpace.Opens M.carrier)
      (k : SSet.uliftFunctor.{u, 0}.obj (SSet.Subcomplex.range (discsToMember M U) : SSet.{0}) ⊗
        Δ[1] ⟶ S.underlying),
      (∀ (m : SimplexCategoryᵒᵖ) (y : (SSet.Subcomplex.range (discsToMember M U) : SSet.{0}).obj m)
          (t : (Δ[1] : SSet.{u}).obj m),
        k.app m (⟨y⟩, t) = S.underlying.map
          (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv t)).op
            ((S.diagram.map (SegalGamma.sumMap _)).app _
              (H.app (m := op ⦋m.unop.len + 1⦌) y.1.1))) →
        SSet.IsColimitCylinder k
          (H.app (m := op ⦋0⦌) (memberVertex M U))) :
    A.IsChiralHomologyExtension M (restrictSection H M) := by
  refine IsChiralHomologyExtension.of_openCocone (restrictSection_inclDiscs hr)
    (fun e he he' ↦ (restrictSection_app_ofOpens H e).symm ▸ hi e he he') fun U ↦ ?_
  let z : S.underlying _⦋0⦌ := (restrictSection H M).app (m := op ⦋0⦌) (openVertex M U)
  have hz : z = H.app (m := op ⦋0⦌) (memberVertex M U) :=
    (restrictSection_app H _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_id _) _) _)
  let K : SSet.{u} := SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U))
  let k₀ : K ⊗ Δ[1] ⟶ S.underlying :=
    { app := fun m ↦ ↾fun p ↦ pushedValue (restrictSection H M) (coneSimplex M U p.1.down
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2)))
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        pushedValue_coneSimplex_map g p.1.down
          (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2)) }
  let G : SSet.Homotopy (A.discsDiagram (M.restrictOpen U)) (SSet.const z) :=
    { h := k₀
      h₀ := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        pushedValue_coneSimplex_zero (restrictSection_inclDiscs hr) σ.down _ fun _ ↦ rfl)
      h₁ := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        pushedValue_coneSimplex_one σ.down _ fun _ ↦ one_ne_zero)
      rel := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.1.2.elim) }
  have hη : SSet.coconeSpace_o.ofHomotopy G =
      A.openCocone (restrictSection H M) (restrictSection_inclDiscs hr) U :=
    SSet.CoconeSimplex.ext rfl rfl
  rw [← hη, ← SSet.isColimitCylinder_iff G]
  let j := SSet.uliftFunctor.{u, 0}.map (SSet.Subcomplex.toRange (discsToMember M U))
  have : IsIso (SSet.Subcomplex.toRange (discsToMember M U)) := isIso_of_mono_of_epi _
  have h := hc U (inv j ▷ Δ[1] ≫ k₀) fun m y t ↦ by
    obtain ⟨_, σ, rfl⟩ := y
    have hj : (inv j).app m ⟨⟨_, σ, rfl⟩⟩ = ⟨σ⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id j) m) ⟨σ⟩
    show k₀.app m ((inv j).app m ⟨⟨_, σ, rfl⟩⟩, t) = _
    rw [hj]
    have hσ : (discsToSlice M U).app m σ ∈ (activeDiscs M U).obj m :=
      range_discsToSlice.le _ ⟨σ, rfl⟩
    refine (pushedValue_map (restrictSection H M)
      (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv t)).op
      ((discsToSlice M U).app m σ).1 fun h a ↦ hσ.2 h a).trans ?_
    exact congrArg _ (pushedValue_restrictSection H _)
  rw [← hz] at h
  exact (SSet.IsColimitCylinder.precomp_iff_rightAnodyne G.h₁ (inv j)
    (SSet.rightAnodyne.of_isIso _)).1 h

end DiscAlgebra

end Canon
