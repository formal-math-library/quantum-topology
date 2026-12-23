import Canon.Lemmas.LanglandsTheory.CartanPosition.Position
import Canon.Lemmas.MainEquivalence.Isogeny.KeptPositions

/-!
# Positions along a map of groups

A map of pinned connected reductive groups that keeps positions, such as an isogeny, takes the
rational points of the affine Grassmannian of a dominant position to points of the corresponding
position, and no other points go there.

## Main results

* `MainEquivalence.KeepsPositions.hasPosition`: the position of the image of a point.
* `MainEquivalence.mem_orbitPoints_grassmannianFibreMap_iff`: positions correspond.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsTheory LanglandsStatement LanglandsSpectral
open scoped MonObj

namespace MainEquivalence

section

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {Y Z : Over (Spec (CommRingCat.of k))}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H₁)).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H₂)).asOver (Spec (CommRingCat.of k))) Y}

/-- A moved point along a map of torsors. -/
theorem lift_act_along (w : TorsorMapAlong φ P' P) (F : Z ⟶ P'.tot)
    (a : Z ⟶ (Spec (CommRingCat.of H₁)).asOver (Spec (CommRingCat.of k))) :
    (lift F a ≫ P'.act) ≫ w.hom =
      lift (F ≫ w.hom) (a ≫ algHomEquivSpec (φ : H₂ →ₐ[k] H₁)) ≫ P.act := by
  rw [Category.assoc, w.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

end

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} {X : Over (Spec (CommRingCat.of k))}

omit [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] in
/-- The value of a cocharacter along a map that keeps positions. -/
theorem KeepsPositions.cocharacterPoint_comp (h : KeepsPositions P₁ P₂ φ f) (l : Λ₁ →+ ℤ)
    {R : CommAlgCat.{u} k} (v : (R : Type u)ˣ) :
    GrassmannianPoint.cocharacterPoint P₁.toBorelTorus l v ≫ algHomEquivSpec (φ : H₂ →ₐ[k] H₁) =
      GrassmannianPoint.cocharacterPoint P₂.toBorelTorus (l.comp f) v := by
  refine (PuncturedDiscData.testHom_comp (CommAlgCat.ofHom (φ : H₂ →ₐ[k] H₁)) _).symm.trans
    (congrArg testHom (CommAlgCat.hom_ext (AlgHom.ext fun a => congrArg (AddMonoidAlgebra.lift k R ℤ
      ((Units.coeHom R).comp (zpowersHom (R : Type u)ˣ v))) ?_)))
  change AddMonoidAlgebra.mapDomainBialgHom k l (P₁.torus (φ a)) =
    AddMonoidAlgebra.mapDomainBialgHom k (l.comp f) (P₂.torus a)
  rw [h.torus_apply, AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]

/-- A position goes to the corresponding one. -/
theorem KeepsPositions.hasPosition [IsSmoothProjectiveCurve X.hom] (h : KeepsPositions P₁ P₂ φ f)
    (hφ : DetTransfer.{u, u + 1} φ) {A : RootedGrassmannianPoint k H₁ X 0}
    {l : Λ₁ →+ ℤ} (hA : A.HasPosition P₁.toBorelTorus l) :
    ((grassmannianPoint hφ X 0).obj A).HasPosition P₂.toBorelTorus (l.comp f) := by
  obtain ⟨hk, s, hs, a, ϖ, v, hϖ, hv, hb⟩ := hasPosition_iff_shape.1 hA
  let T := induced φ A.point.chain
  let N₁ := (ChainPoint.endNode A.isHecke).around Set.univ
  let N := (ChainPoint.endNode A.isHecke).offPoints Set.univ
  let h₀ := A.startNode_le_offNode
  let e := (ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ
  let F := ChainMoves.sectionAt h₀ A.frame A.frame_proj
  let E := ChainMoves.sectionAt e s hs
  have h₁ : (s ≫ (T.along N₁).hom) ≫ (T.torsor N₁).proj = 𝟙 _ := by
    rw [Category.assoc, TorsorMapAlong.hom_proj]
    exact hs
  have h₂ : (F ≫ (T.along N).hom) ≫ (T.torsor N).proj = 𝟙 _ := by
    rw [Category.assoc, TorsorMapAlong.hom_proj]
    exact ChainMoves.sectionAt_proj h₀ _ _
  have h₃ : (E ≫ (T.along N).hom) ≫ (T.torsor N).proj = 𝟙 _ := by
    rw [Category.assoc, TorsorMapAlong.hom_proj]
    exact ChainMoves.sectionAt_proj e _ _
  have h₄ : (F ≫ (T.along N).hom) ≫ (T.restrict h₀).hom = _ := (Category.assoc _ _ _).trans
    ((congrArg (F ≫ ·) (T.restrict_along h₀).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (T.along _).hom) (ChainMoves.sectionAt_restrict h₀ _ _)).trans
        (Category.assoc _ _ _))))
  have h₅ : (E ≫ (T.along N).hom) ≫ (T.restrict e).hom = _ := (Category.assoc _ _ _).trans
    ((congrArg (E ≫ ·) (T.restrict_along e).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (T.along _).hom) (ChainMoves.sectionAt_restrict e _ _)).trans
        (Category.assoc _ _ _))))
  have h₆ := congrArg (· ≫ (T.along N).hom)
    (((A.point.chain.torsor N).action.act_mul F _ _).symm.trans hb)
  rw [lift_act_along, lift_act_along, h.cocharacterPoint_comp, Category.assoc] at h₆
  let a' : _ ⟶ hopfGroup k H₂ := a ≫ algHomEquivSpec (φ : H₂ →ₐ[k] H₁)
  have h₇ : ChainMoves.IsMove (C := T.chain) h₀ e ((grassmannianPoint hφ X 0).obj A).frame_proj h₁
      ((functionsTestHom X A.offHom ≫ a') *
        GrassmannianPoint.cocharacterPoint P₂.toBorelTorus (l.comp f) v) := by
    have hF := ChainMoves.eq_sectionAt (C := T.chain) h₀ _
      ((grassmannianPoint hφ X 0).obj A).frame_proj h₂ h₄
    have hE := ChainMoves.eq_sectionAt (C := T.chain) e _ h₁ h₃ h₅
    exact (congrArg (lift · _ ≫ (T.torsor N).act) hF.symm).trans
      (((T.torsor N).action.act_mul _ _ _).trans (h₆.trans hE))
  refine hasPosition_iff_shape.2 ⟨hk, ?_⟩
  dsimp +instances only [grassmannianPoint, rootedFunctor]
  exact ⟨s ≫ (T.along N₁).hom, h₁, a', ϖ, v, hϖ, hv, h₇⟩

variable [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  [IsSmoothProjectiveCurve X.hom] (hφ : DetTransfer.{u, u + 1} φ)
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- **Positions correspond along a map that keeps them.** -/
theorem mem_orbitPoints_grassmannianFibreMap_iff (h : KeepsPositions P₁ P₂ φ f)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (A : (grassmannianGerbeAt (H := H₁) x).obj)
    (l : Λ₁ →+ ℤ) :
    (grassmannianFibreMap hφ hH₂ x).obj A ∈
      pointsOver x (orbitPoints P₂.toBorelTorus x (l.comp f)) ↔
      A ∈ pointsOver x (orbitPoints P₁.toBorelTorus x l) := by
  rw [mem_pointsOver_orbitPoints, mem_pointsOver_orbitPoints]
  refine ⟨fun hA => ?_, fun hA => ⟨h.isDominant_comp_iff.2 hA.1, h.hasPosition hφ hA.2⟩⟩
  have hk : Function.Bijective (algebraMap k A.obj.obj.point.chain.algebra) := by
    obtain ⟨e, -⟩ := hA.2
    let e' := (CommAlgCat.algEquivOfIso e).symm
    have he : ⇑e' = ⇑(algebraMap k A.obj.obj.point.chain.algebra) := funext e'.commutes
    exact he ▸ e'.bijective
  obtain ⟨m, hm, -⟩ := LanglandsTheory.existsUnique_hasPosition P₁.toBorelTorus hH₁ A.obj.obj hk
  have hl : l = m := h.injective_comp ((LanglandsTheory.existsUnique_hasPosition P₂.toBorelTorus hH₂ _
    hk).unique hA ⟨h.isDominant_comp_iff.2 hm.1, h.hasPosition hφ hm.2⟩)
  exact hl ▸ hm

end MainEquivalence

end
