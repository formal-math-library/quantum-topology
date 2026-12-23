import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence

/-!
# Restriction to the Grassmannian as a functor

The restriction of the sheaves over one colour of the local Hecke spaces to the Grassmannian is a
functor, up to isomorphism of its values: sections over a tuple restrict along any space of points
over its parts, and the fibre over the tuple consists of these sections.

## Main results

* `SatakeTheory.exists_restrict_tupleFibre`: restriction of the objects over a tuple.
* `SatakeTheory.exists_grassmannianFunctor`: restriction to the Grassmannian.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityCat.MarkedPair DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

section

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}

/-- Placing points along the one triple of a tuple changes nothing. -/
theorem insertParts_const_zero :
    insertParts ω σ₀ (OrderHom.const (Fin 1) (mkTriple (n := 0) 0 0 0)) = fst _ Δ[0] :=
  hom_ext_of_partAt (fun _ y k => (partAt_insertParts ω σ₀ _ y k).trans (part_ext
    (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
    HEq.rfl)) (insertParts_snd ω σ₀ _)

/-- The values of the section of a value are those of the section. -/
theorem lift_valueVertex {s : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s) :
    lift (𝟙 _) (SSet.const (valueVertex hs (mkTriple 0 0 0))) ≫ vertexFamily ω β p σ₀ = s := by
  have h : valueVertex hs (mkTriple 0 0 0) = (valueSimplex ω β p σ₀ hs
      (OrderHom.const (Fin 1) (mkTriple (n := 0) 0 0 0))).app _ (SSet.yonedaEquiv (𝟙 _)) :=
    (congrArg SSet.yonedaEquiv (Category.id_comp _).symm).trans (SSet.yonedaEquiv_comp _ _)
  rw [h, ← SSet.const_comp, ← Category.id_comp (𝟙 (partPoints ω (constantChain σ₀ 0))),
    ← lift_whiskerLeft_assoc, whiskerLeft_valueSimplex,
    insertParts_const_zero, lift_fst_assoc, Category.id_comp, Category.id_comp]

/-- **Sections over a tuple restrict** along points over its parts, with the same values. -/
theorem exists_restrict_valueVertex {K T : SSet.{w}} (r : K ⟶ partPoints ω (constantChain σ₀ 0))
    {g : K ⊗ T ⟶ B ⊗ NFin.{w}} {t : T _⦋0⦌} (h : r ≫ vertexBase ω β σ₀ = baseAt g t) :
    ∃ F : vertexSections ω β p σ₀ ⟶ (sectionsAt p g t : SSet.{w}),
      ∀ {s} (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s),
        lift (𝟙 K) (SSet.const (F.app _ (valueVertex hs (mkTriple 0 0 0)))) ≫
          sectionFamily p g t = r ≫ s := by
  obtain ⟨F, hF⟩ := exists_restrict (q := p) (g := fst _ (Δ[0] : SSet.{w}) ≫ vertexBase ω β σ₀)
    (t := stdSimplex.obj₀Equiv.symm 0) (g' := g) (t' := t) r (by rw [baseAt_fst, h])
  refine ⟨F, fun {s} hs => ?_⟩
  rw [← SSet.const_comp, ← Category.comp_id (𝟙 K), ← lift_whiskerLeft_assoc, Category.comp_id, hF,
    lift_whiskerRight_assoc, Category.id_comp]
  conv_rhs => rw [← lift_valueVertex hs, comp_lift_assoc, Category.comp_id, SSet.comp_const]

/-- **Objects over a tuple restrict** along points over its parts, with the same values. -/
theorem exists_restrict_tupleFibre [Quasicategory (B ⊗ NFin.{w})]
    [Quasicategory (tupleFibre ω β p σ₀)] (hp : IsCoCartesianFibration p) {K T : SSet.{w}}
    (r : K ⟶ partPoints ω (constantChain σ₀ 0)) {g : K ⊗ T ⟶ B ⊗ NFin.{w}} {t : T _⦋0⦌}
    (h : r ≫ vertexBase ω β σ₀ = baseAt g t) [Quasicategory (sectionsAt p g t : SSet.{w})] :
    ∃ R : (tupleFibre ω β p σ₀ : SSet.{w}) ⟶ (sectionsAt p g t : SSet.{w}),
      ∀ {s} (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s), ∃ y,
        lift (𝟙 K) (SSet.const y) ≫ sectionFamily p g t = r ≫ s ∧
          Nonempty (hoObj (R.app _ (sectionSimplex hs)) ≅ hoObj y) := by
  obtain ⟨F, hF⟩ := exists_restrict_valueVertex (p := p) r h
  obtain ⟨-, -, δ, hδ, -⟩ := LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β p σ₀ hp
  refine ⟨δ ≫ F, fun hs => ⟨_, hF hs, ?_⟩⟩
  obtain ⟨e⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hδ.comp_right F)
    (valueVertex hs (mkTriple 0 0 0))
  rw [← toFibre_valueVertex hs]
  exact ⟨e.symm⟩

end

section Grassmannian

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (n : ℕ)

omit [CharZero k] in
/-- The points of the Grassmannian lie over the dg algebras and the pointed set with one point. -/
theorem grassmannianParts_base : grassmannianParts k H X n ≫ partPoints.base _
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) _ =
      lift (Prestack.dgPoints.algebra (ClassicalPrestack.deRham (grassmannianGerbe k H X n)))
        (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, partPoints.base, lift_fst, lift_fst, grassmannianParts,
      pullback.lift_snd_assoc, pullback.lift_snd]
  · rw [Category.assoc, partPoints.base, lift_snd, lift_snd, grassmannianParts]
    erw [pullback.lift_fst_assoc]
    refine (SSet.const_comp _ _).trans ?_
    exact congrArg SSet.const (ComposableArrows.ext₀ (congrArg FinPtd.of (leaves_singlePart _)))

/-- **Restriction to the Grassmannian is a functor** on the sheaves over the colour. -/
theorem exists_grassmannianFunctor [InnerFibration (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))] :
    ∃ R : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))
            (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)) : (nerve _) _⦋0⦌) :
              SSet.{u + 1}) ⟶
        (Prestack.QCoh (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) : SSet.{u + 1}),
      ∀ x hx, Nonempty (hoObj (R.app _ x) ≅ hoObj (grassmannianRestriction x.1 hx)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (tupleFibre (pullback.fst (automorphicPoints.toAlgebras k H X)
      (toAnimated k) ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
          (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))) :=
    quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) _
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (Prestack.dgPoints.algebra
      (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) ▷ NFin.{u + 1})
        (NFin.pt 1) : SSet.{u + 1}) := Prestack.quasicategory_qcoh _
  obtain ⟨R, hR⟩ := exists_restrict_tupleFibre (isCoCartesianFibration_moduleFamilyProj k)
    (σ₀ := ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (g := Prestack.dgPoints.algebra (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) ▷
      NFin.{u + 1}) (t := NFin.pt 1) (grassmannianParts k H X n) (by
        rw [baseAt, lift_whiskerRight, Category.id_comp]
        exact grassmannianParts_base n)
  refine ⟨R, fun x hx => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_sectionSimplex_eq x
  obtain ⟨y, hy, hxy⟩ := hR hs
  let M : (localHeckeSheaves k H X) _⦋0⦌ := ⟨_, s, hs⟩
  obtain rfl : y = grassmannianRestriction M rfl := by
    refine Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv _ _).symm.injective ?_) ?_))
    · exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry ((Prestack.QCoh _).ι ≫
        (Prestack.QCohTensor _).ι ≫ fst _ _) y).trans (hy.trans (Equiv.symm_apply_apply _ _).symm)
    · exact ((vertex_mem_fibre_iff (Prestack.qcohProj _) _ _).1 y.2).trans
        ((vertex_mem_fibre_iff (Prestack.qcohProj _) _ _).1 (grassmannianRestriction M rfl).2).symm
  exact hxy

end Grassmannian

end SatakeTheory

end
