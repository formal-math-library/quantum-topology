import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveFields
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleLifts

/-!
# Chains on the curve with a lift of their last bundle to a product are seen at fields

Let a bundle of a second group on the curve depend on a point of affine space.  The chains of one
colour whose last bundle comes from a bundle of the first group and such a point come from algebras
of finite type, and a crystal on them that vanishes over extensions of all points over fields is
zero.

## Main results

* `MainEquivalence.exists_descended_curvePoint`: chains with a point of affine space descend.
* `MainEquivalence.isSeenAtFields_bundleLifts`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement ModuleOperation

noncomputable section

namespace MainEquivalence

/-- **Chains with a point of affine space descend** to reduced algebras of finite type with the
chains. -/
theorem exists_descended_curvePoint {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [GrpObj G] {L : StackLine (bunStack X G)} {n : ℕ}
    {ρ : ModuleOperation.{u + 1}} (x : (coordinateCurveFibre L n ρ).obj)
    (hx : IsReduced ((coordinateCurveFibre L n ρ).p.obj x)) {v : (rootedCurveFibre L ρ).obj}
    (m : v ⟶ ⟨x.1.1, x.2⟩) (hv : Algebra.FiniteType k ((rootedCurveFibre L ρ).p.obj v)) :
    ∃ d : (coordinateCurveFibre L n ρ).obj, Nonempty (d ⟶ x) ∧
      Algebra.FiniteType k ((coordinateCurveFibre L n ρ).p.obj d) ∧
        IsReduced ((coordinateCurveFibre L n ρ).p.obj d) := by
  let F := rootedCurveFibre L ρ
  let a : F.obj := ⟨x.1.1, x.2⟩
  let f : F.p.obj v ⟶ F.p.obj a := F.p.map m
  let z : Fin n → F.p.obj a := x.1.2.down
  -- the algebra of the chain and the coordinates of the point
  let S : Subalgebra k (F.p.obj a) := f.hom.range ⊔ Algebra.adjoin k (Set.range z)
  have hS : Algebra.FiniteType k S := by
    refine ⟨(Subalgebra.fg_top S).2 (Subalgebra.FG.sup ?_ ?_)⟩
    · exact Algebra.map_top f.hom ▸ hv.out.map f.hom
    · exact Subalgebra.fg_def.2 ⟨_, Set.finite_range z, rfl⟩
  have : IsReduced (F.p.obj a) := hx
  have hS' : IsReduced S := isReduced_of_injective S.val Subtype.val_injective
  let g : F.p.obj v ⟶ CommAlgCat.of k S := CommAlgCat.ofHom
    (f.hom.codRestrict S fun r => le_sup_left (a := f.hom.range) ⟨r, rfl⟩)
  obtain ⟨w, l, hl⟩ := F.exists_lift v g
  have hw : F.p.obj w = CommAlgCat.of k S := IsHomLift.codomain_eq F.p g l
  have hl' : F.p.map l ≫ eqToHom hw = g :=
    (congrArg (· ≫ eqToHom hw) (IsHomLift.fac' F.p g l)).trans
      ((eqToHom_conj_comp_eqToHom _ _ rfl _ _).trans (Category.id_comp _))
  obtain ⟨q, ⟨hq, -⟩, -⟩ := F.existsUnique_factor l m (eqToHom hw ≫ CommAlgCat.ofHom S.val)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ CommAlgCat.ofHom S.val) hl'))
  have key : ∀ {T : CommAlgCat.{u} k} (h : T = CommAlgCat.of k S), Algebra.FiniteType k T ∧
      IsReduced T ∧ ∃ y : Fin n → T, ∀ i, (eqToHom h ≫ CommAlgCat.ofHom S.val).hom (y i) = z i := by
    rintro _ rfl
    exact ⟨hS, hS', fun i => ⟨z i, le_sup_right (a := f.hom.range)
      (Algebra.subset_adjoin ⟨i, rfl⟩)⟩, fun i => rfl⟩
  obtain ⟨h₁, h₂, y, hy⟩ := key hw
  refine ⟨⟨⟨w.1, ⟨y⟩⟩, w.2⟩, ⟨⟨⟨q.1, ULift.ext _ _ (funext fun i => ?_)⟩, ?_⟩⟩, h₁, h₂⟩
  · exact (congrArg (fun t => t.hom (y i)) hq).trans (hy i)
  · have := q.2
    exact IsHomLift.of_fac' _ _ _ w.2 x.2
      (IsHomLift.fac' (rootedCurveBase L ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ) q.1)

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R) (ℓ : LineExtension 𝓔 L₁ L₂)
  {ρ : ModuleOperation.{u + 1}}

/-- **Chains on the curve with a lift of their last bundle to a bundle of the first group and a
point of affine space are seen at fields**, if at most one colour acts. -/
theorem isSeenAtFields_bundleLifts (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    (hρ : (actingInputs ρ).Subsingleton) : IsSeenAtFields (bundleLifts e ℓ (toLastPart ρ)) := by
  refine isSeenAtFields_of_exists_hom fun b hb => ?_
  have hb' : IsReduced ((coordinateCurveFibre L₁ n (lastPart ρ)).p.obj b.snd) := by
    rw [b.base_eq]
    exact hb
  have hσ := SatakeTheory.ModuleFibre.isIdle_identityOperation ρ.tgt
  have := hσ.subsingleton_globalCut
  obtain ⟨v, ⟨r⟩, hv, -⟩ := exists_descended_rootedCurveFibre (GlobalCut.start (lastPart ρ))
    (exists_descended_curveFibre_of_no_acting hH₁ hσ)
    (show (rootedCurveFibre L₁ (lastPart ρ)).obj from ⟨b.snd.1.1, b.snd.2⟩) hb'
  obtain ⟨d, ⟨m⟩, hd, hd'⟩ := exists_descended_curvePoint b.snd hb' r hv
  let G := fibreFunctor (curveBundleFunctor e ℓ) (𝟭 _) rfl
    (exists_lift_elements _ (rootedCurveBase_exists_lift L₁))
    (existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L₁))
    (rootedCurveBase_exists_lift L₂) (rootedCurveBase_existsUnique_factor L₂) (lastPart ρ)
  let x : (sliceTotal (rootedCurveTransport L₂ (toLastPart ρ)) (G.obj d)).obj :=
    ⟨b.fst, G.map m ≫ b.iso.inv⟩
  obtain ⟨w, ⟨s⟩, hw⟩ := exists_descended_curveSlice (v := G.obj d) hH₂
    (isNodeExtension_toLastPart ρ hρ) (isLeastOverStart_reachedNode ρ) hd hd' x hb
  obtain ⟨a, -, g, ha, -⟩ := exists_fiberProduct_hom b s.1 m w.2
    ((Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv b.iso).1 s.2))
  refine ⟨a, ⟨g⟩, ?_⟩
  change Algebra.FiniteType k ((rootedCurveFibre L₂ ρ).p.obj a.fst)
  rw [ha]
  exact hw

end MainEquivalence
