import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.GluedReductions

/-!
# Loops of a subgroup
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (TorsorMapAlong)
open scoped MonObj

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H'] [QuasiCompact X.hom]
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R E)}
  {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme R)} {z : TorsorMapAlong π Z E}

/-- A covector that vanishes on the deformations of a reduction vanishes on the loops of the
subgroup. -/
theorem DiscCover.loopValue_along
    (h : ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual R))}
      {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual R))} (w : TorsorMapAlong π W N)
      (m : MapOver (X ◁ testHom (dualπ R)) Z W) (n : MapOver (X ◁ testHom (dualπ R)) E N),
      z.hom ≫ n.hom = m.hom ≫ w.hom → deformationValue ξ n = 0)
    {C : DiscCover (X ⊗ testScheme R)} {ρ : C.disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = C.discι)
    {σ : C.disc ⟶ E.tot} (hσ : σ ≫ E.proj = C.discι) (hσρ : σ = ρ ≫ z.hom)
    {δ : C.thick.punctured ⟶ hopfGroup k H'} (hδ : C.closed.punctured ≫ δ = 1)
    (hδ' : C.closed.punctured ≫ δ ≫ algHomEquivSpec (π : H →ₐ[k] H') = 1) :
    loopValue (.ofFrame C E hσ) (C.puncturedFrame_proj E hσ) ξ hδ' = 0 := by
  obtain ⟨W, m, hm⟩ : ∃ (W : C.thick.Glued ((Z.pullback C.offι).pullback C.thickFst.off)
      (lift (constantFrame (C.puncturedFrame_proj Z hρ)) δ ≫
        ((Z.pullback C.offι).pullback C.thickFst.off).act))
      (m : MapOver (X ◁ testHom (dualπ R)) Z W.torsor),
      Z.pullbackFst C.offι ≫ m.hom = (constantMap (Z.pullback C.offι)).hom ≫ W.off.hom :=
    exists_reglued_constant (.ofFrame C Z hρ) (C.puncturedFrame_proj Z hρ) hδ
  let e := exists_reglued_constant (.ofFrame C E hσ) (C.puncturedFrame_proj E hσ) hδ'
  let T := e.choose
  let n : MapOver (X ◁ testHom (dualπ R)) E T.torsor := e.choose_spec.choose
  have hn : E.pullbackFst C.offι ≫ n.hom = (constantMap (E.pullback C.offι)).hom ≫ T.off.hom :=
    e.choose_spec.choose_spec
  obtain ⟨z₁, hz₁⟩ := exists_torsorMapAlong_comp z (MapOver.ofPullback Z C.offι)
    (MapOver.ofPullback E C.offι)
  obtain ⟨z₂, hz₂⟩ := exists_torsorMapAlong_comp z₁ (MapOver.ofPullback _ C.thickFst.off)
    (MapOver.ofPullback _ C.thickFst.off)
  replace hz₁ : z₁.hom ≫ E.pullbackFst C.offι = Z.pullbackFst C.offι ≫ z.hom := hz₁
  replace hz₂ : z₂.hom ≫ (E.pullback C.offι).pullbackFst C.thickFst.off =
    (Z.pullback C.offι).pullbackFst C.thickFst.off ≫ z₁.hom := hz₂
  have h₁ : C.puncturedFrame Z hρ ≫ z₁.hom = C.puncturedFrame E hσ := by
    have h₂ : C.puncturedFrame Z hρ ≫ Z.pullbackFst C.offι = C.toDisc ≫ ρ :=
      IsPullback.lift_fst _ _ _ _
    refine (E.isPullback_pullbackFst C.offι).hom_ext ?_ ?_
    · rw [Category.assoc, hz₁, reassoc_of% h₂, ← hσρ]
      exact (IsPullback.lift_fst _ _ _ _).symm
    · rw [Category.assoc, z₁.hom_proj, puncturedFrame_proj, puncturedFrame_proj]
  have h₃ : constantFrame (C.puncturedFrame_proj Z hρ) ≫ z₂.hom =
      constantFrame (C.puncturedFrame_proj E hσ) := by
    refine ((E.pullback C.offι).isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · rw [Category.assoc, hz₂, ← Category.assoc, constantFrame_fst, constantFrame_fst,
        Category.assoc, h₁]
    · rw [Category.assoc, z₂.hom_proj, constantFrame_proj, constantFrame_proj]
  have h₄ : z₁.hom ≫ (constantMap (E.pullback C.offι)).hom =
      (constantMap (Z.pullback C.offι)).hom ≫ z₂.hom := by
    refine ((E.pullback C.offι).isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · rw [Category.assoc, constantMap_fst, Category.comp_id, Category.assoc, hz₂,
        ← Category.assoc, constantMap_fst, Category.id_comp]
    · rw [Category.assoc, (constantMap _).isPullback.w, ← Category.assoc, z₁.hom_proj,
        Category.assoc, z₂.hom_proj, (constantMap _).isPullback.w]
  obtain ⟨w, hw, -⟩ := W.exists_torsorMapAlong (by rw [act_lift_proj, constantFrame_proj]) T z₂ 1
    (by rw [act_lift_along, h₃, MonObj.comp_one, GrpObj.RightAction.act_one_point])
  refine h w m n ((Glued.ofFrame C Z hρ).along_comp_ext z n m w ?_)
  change Z.pullbackFst C.offι ≫ z.hom ≫ n.hom = Z.pullbackFst C.offι ≫ m.hom ≫ w.hom
  rw [← reassoc_of% hz₁, hn, reassoc_of% h₄, reassoc_of% hm, hw]

/-- Such a covector has a residue form that vanishes on the tangent vectors of the subgroup. -/
theorem DiscCover.residueForm_along
    (h : ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual R))}
      {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual R))} (w : TorsorMapAlong π W N)
      (m : MapOver (X ◁ testHom (dualπ R)) Z W) (n : MapOver (X ◁ testHom (dualπ R)) E N),
      z.hom ≫ n.hom = m.hom ≫ w.hom → deformationValue ξ n = 0)
    {C : DiscCover (X ⊗ testScheme R)} {Q : CommAlgCat.{u} k} (r : R ⟶ Q)
    (u : C.punctured ⟶ testScheme Q) (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
    {ρ : C.disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = C.discι) {σ : C.disc ⟶ E.tot}
    (hσ : σ ≫ E.proj = C.discι) (hσρ : σ = ρ ≫ z.hom) {t : tangentSpace k H Q}
    {v : tangentSpace k H' Q} (ht : ∀ a, t.1 a = v.1 (π a)) :
    residueForm r u hu (.ofFrame C E hσ) (C.puncturedFrame_proj E hσ) ξ t = 0 := by
  obtain ⟨t', ht', htv⟩ := exists_tangent_along π v
  obtain rfl : t' = t := Subtype.ext (LinearMap.ext fun a => (ht' a).trans (ht a).symm)
  have h₁ : loop r u hu t' = loop r u hu v ≫ algHomEquivSpec (π : H →ₐ[k] H') :=
    (congrArg (_ ≫ ·) htv).trans (Category.assoc _ _ _).symm
  have h₂ := h₁ ▸ closed_loop r u hu t'
  exact (loopValue_congr (.ofFrame C E hσ) (C.puncturedFrame_proj E hσ) ξ h₁
    (closed_loop r u hu t') h₂).trans (loopValue_along h hρ hσ hσρ (closed_loop r u hu v) h₂)

end SatakeTheory.CoarseFunctor

end
