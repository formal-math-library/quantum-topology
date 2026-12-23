import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ExtensionPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.UniversalDiagram

/-!
# Total extensions as chiral homology of each manifold

A total section over discs and families which extends an algebra on discs and has colimit cocones
on the discs over every tuple gives a section which agrees with the algebra on discs and whose
restriction to every framed manifold in `ℝ^N × ℝ^n` has as values at open subsets the colimits
over the discs in them.

## Main results

* `Canon.DiscsAndFamilies.toNerveSection_inclDiscs`
* `Canon.DiscsAndFamilies.isChiralHomologyExtension_toNerveSection`

See more: Lurie, *On the classification of topological field theories*, Section 4.1.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.DiscsAndFamilies

open coherentNerve RelativeExtension

variable {n N : ℕ} {S : SymmetricMonoidalQuasicategory.{u + 1}} {D : DiscAlgebra n S}
  {Φ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {_} _ ↦ True}

/-- The section of an extension of the algebra agrees with it on discs. -/
theorem toNerveSection_inclDiscs
    (hr : ∀ c {m : SimplexCategoryᵒᵖ}
      (y : (over (upMap.{u + 1} (toGamma n).toNerve) c : SSet.{u + 1}).obj m)
      (hy : under y ∈
        ((SSet.uliftFunctor.{u + 1, 0}.obj (nerve n)).fullSubcomplex_o IsDiscVertex).obj m),
      Φ.val c y trivial = (discPartialSection D).val c y hy)
    {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m) :
    Φ.toNerveSection.app ((inclDiscs n).app m σ) = D.toSection.app σ := by
  let y : (over (upMap.{u + 1} (toGamma n).toNerve) _ : SSet.{u + 1}).obj m :=
    RelativeExtension.mk (upMap.{u + 1} (toGamma n).toNerve) (m := m)
      ⟨(inclDiscs n).app m σ⟩ (𝟙 _)
  have hy : under y ∈
      ((SSet.uliftFunctor.{u + 1, 0}.obj (nerve n)).fullSubcomplex_o IsDiscVertex).obj m :=
    fun _ ↦ rfl
  refine (hr _ y hy).trans
    ((PartialSection.ofNerveSection_val (p₀ := (toGamma n).toNerve) (j := inclDiscs n)
      D.toSection inclDiscs_injective exists_inclDiscs_of_mem y hy σ rfl).trans ?_)
  show (S.diagram.map (eqToHom rfl ≫ lastHom y)).app m _ = _
  refine ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg S.diagram.map ?_).trans (S.diagram.map_id _)) m) _
  exact (Category.id_comp _).trans (lastHom_mk _ _)

/-- The active discs over the member of an open subset are the discs in it. -/
theorem range_discsToMember {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
    (U : TopologicalSpace.Opens M.carrier) :
    SSet.Subcomplex.range (DiscsAndOpens.discsToMember M U) =
      activeSlice (OpenTuple.one U).familyTuple := by
  ext m τ
  refine (DiscsAndOpens.mem_range_discsToMember τ).trans ?_
  refine Iff.trans ?_ (SliceRetraction.mem_fixedSlice_iff _ τ).symm
  refine forall_congr' fun i ↦ and_congr Iff.rfl (forall_congr' fun a ↦ ?_)
  have key : ∀ {X Y Z : SegalGamma} (f : X ⟶ Y) (e : Y = Z) (a : Fin X.card),
      f.toFun a ≠ none ↔ (f ≫ eqToHom e).toFun a ≠ none := by
    rintro X Y _ f rfl a
    rw [eqToHom_refl, Category.comp_id]
  exact key _ _ a

/-- The section of an extension with colimit cocones on the discs over every tuple restricts to
each manifold as the chiral homology on all open subsets, given that it sends inert maps of
tuples of open subsets to coCartesian edges. -/
theorem isChiralHomologyExtension_toNerveSection
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      Φ.toNerveSection.app ((inclDiscs n).app m σ) = D.toSection.app σ)
    (hc : ∀ (T : FamilyTuple n) (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T) h)
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (tuplePoint T) h))
    (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))
    (hi : ∀ e : ComposableArrows (OpenTuple M.carrier) 1, SegalGamma.IsInert e.hom.1 →
      (∀ i j, e.hom.1.toFun i = some j → e.left.member i = e.right.member j) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌)
          ((ofFamilies n).ofNerve.app _ ((nerveMap (OpenTuple.toFamilyTuple M)).app _ e))))) :
    D.IsChiralHomologyExtension M (DiscsAndOpens.restrictSection Φ.toNerveSection M) := by
  have : SSet.Quasicategory S.underlying := S.isQuasicategory _
  refine DiscAlgebra.IsChiralHomologyExtension.of_restrictSection
    hr hi fun U ↦ ?_
  rw [range_discsToMember U]
  intro k hk
  let T : FamilyTuple n := (OpenTuple.one U).familyTuple
  have : Mono (activeIncl.{u + 1} T) := by
    have := rightAnodyne_activeIncl.{u + 1} T
    exact SSet.rightAnodyne_le_monomorphisms _ this
  obtain ⟨F, G, hG, -⟩ := hc T (SegalGamma.mk 1) (𝟙 _)
  have h := (SSet.IsColimitCylinder.precomp_iff_rightAnodyne (hG ▸ G.h₁) (activeIncl T)
    (rightAnodyne_activeIncl T)).2 (hc T (SegalGamma.mk 1) (𝟙 _))
  have e : activeIncl.{u + 1} T ▷ Δ[1] ≫
      sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T)
        (c := SegalGamma.mk 1) (𝟙 _) = k := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    obtain ⟨⟨y⟩, t⟩ := p
    refine Eq.trans ?_ (hk m y t).symm
    refine (Φ.val_map _ _ trivial trivial).trans (congrArg _ ?_)
    refine (Φ.val_eq_toNerveSection _).trans ?_
    refine congrArg (fun f ↦ (S.diagram.map f).app _ (Φ.toNerveSection.app _))
      ((lastHom_mk _ _).trans ((Category.comp_id _).trans ?_))
    have key : ∀ {X Y : SegalGamma} (e : X = Y), Y = SegalGamma.mk 1 →
        eqToHom e ≍ SegalGamma.sumMap X.card := by
      rintro X _ rfl rfl
      exact heq_of_eq (SegalGamma.hom_ext fun i ↦
        congrArg some (Subsingleton.elim (α := Fin 1) i 0))
    exact eq_of_heq (key _ rfl)
  exact e ▸ h

end Canon.DiscsAndFamilies
