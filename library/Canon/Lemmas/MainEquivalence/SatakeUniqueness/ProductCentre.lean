import Canon.DerivedGeometry.ClassifyingMap
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.LanglandsStatement.CentralActionHomotopy

/-!
# The centre of a product of groups

The centre of a product of two affine groups is the product of their centres, and it acts on the
product of the classifying stacks by the actions of the two centres.

## Main results

* `MainEquivalence.isCentreInclusion_map`: the centre of a product.
* `MainEquivalence.exists_isCentralAction_prod`: its action.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement HopfAlgebra WithConv TensorProduct FDComod

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

section Centre

/-- The kernel of a map of Hopf algebras is a Hopf ideal. -/
theorem isHopfIdeal_ker {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
    [HopfAlgebra k H'] (φ : H →ₐc[k] H') : (RingHom.ker (φ : H →ₐ[k] H')).IsHopfIdeal k where
  counit_eq_zero a ha := by
    rw [← CoalgHomClass.counit_comp_apply φ a, show φ a = 0 from ha, map_zero]
  map_mkQ_comul_eq_zero a ha := by
    set J := (RingHom.ker (φ : H →ₐ[k] H')).restrictScalars k with hJ
    let ψ : H ⧸ J →ₗ[k] H' := J.liftQ φ.toCoalgHom.toLinearMap fun x hx => hx
    have hψ : Function.Injective ψ := LinearMap.ker_eq_bot.1
      (Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => hx)
    refine TensorProduct.map_injective_of_flat_flat ψ ψ hψ hψ ?_
    rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      show ψ ∘ₗ J.mkQ = φ.toCoalgHom.toLinearMap from J.liftQ_mkQ _ _]
    exact (CoalgHomClass.map_comp_comul_apply φ a).trans (by
      rw [show φ a = 0 from ha, map_zero])
  antipode_mem a ha := by
    rw [RingHom.mem_ker] at ha ⊢
    change φ (antipode k a) = 0
    rw [Hopf.bialgHom_antipode, show φ a = 0 from ha, map_zero]

variable {A₁ A₂ Z₁ Z₂ : Type u} [CommRing A₁] [HopfAlgebra k A₁] [CommRing A₂] [HopfAlgebra k A₂]
  [CommRing Z₁] [HopfAlgebra k Z₁] [CommRing Z₂] [HopfAlgebra k Z₂] {i₁ : A₁ →ₐc[k] Z₁}
  {i₂ : A₂ →ₐc[k] Z₂}

/-- Points of a product are equal if both components are. -/
theorem withConv_ext_tensor {R : Type u} [CommRing R] [Algebra k R]
    {g h : WithConv (A₁ ⊗[k] A₂ →ₐ[k] R)}
    (h₁ : toConv (g.ofConv.comp (includeLeftBialgHom k A₁ A₂ : A₁ →ₐ[k] A₁ ⊗[k] A₂)) =
      toConv (h.ofConv.comp (includeLeftBialgHom k A₁ A₂ : A₁ →ₐ[k] A₁ ⊗[k] A₂)))
    (h₂ : toConv (g.ofConv.comp (includeRightBialgHom k A₁ A₂ : A₂ →ₐ[k] A₁ ⊗[k] A₂)) =
      toConv (h.ofConv.comp (includeRightBialgHom k A₁ A₂ : A₂ →ₐ[k] A₁ ⊗[k] A₂))) :
    g = h :=
  WithConv.ofConv_injective (Algebra.TensorProduct.ext (toConv_injective h₁) (toConv_injective h₂))

/-- **The centre of a product** is the product of the centres. -/
theorem isCentreInclusion_map (h₁ : IsCentreInclusion i₁) (h₂ : IsCentreInclusion i₂) :
    IsCentreInclusion (Bialgebra.TensorProduct.map i₁ i₂) := by
  refine ⟨Algebra.TensorProduct.map_surjective (f := (i₁ : A₁ →ₐ[k] Z₁)) (g := (i₂ : A₂ →ₐ[k] Z₂))
    h₁.1 h₂.1, isHopfIdeal_ker _, fun R _ _ g => ?_⟩
  let l : A₁ →ₐ[k] A₁ ⊗[k] A₂ := includeLeftBialgHom k A₁ A₂
  let r : A₂ →ₐ[k] A₁ ⊗[k] A₂ := includeRightBialgHom k A₁ A₂
  have hk : RingHom.ker ((Bialgebra.TensorProduct.map i₁ i₂ : A₁ ⊗[k] A₂ →ₐc[k] Z₁ ⊗[k] Z₂) :
      A₁ ⊗[k] A₂ →ₐ[k] Z₁ ⊗[k] Z₂) = _ :=
    Algebra.TensorProduct.map_ker (f := (i₁ : A₁ →ₐ[k] Z₁)) (g := (i₂ : A₂ →ₐ[k] Z₂)) h₁.1 h₂.1
  have hg : (∀ a ∈ RingHom.ker ((Bialgebra.TensorProduct.map i₁ i₂ :
      A₁ ⊗[k] A₂ →ₐc[k] Z₁ ⊗[k] Z₂) : A₁ ⊗[k] A₂ →ₐ[k] Z₁ ⊗[k] Z₂), g a = 0) ↔
        (∀ a ∈ RingHom.ker (i₁ : A₁ →ₐ[k] Z₁), (g.comp l) a = 0) ∧
          ∀ a ∈ RingHom.ker (i₂ : A₂ →ₐ[k] Z₂), (g.comp r) a = 0 := by
    rw [hk]
    exact (sup_le_iff (c := RingHom.ker g)).trans
      (and_congr Ideal.map_le_iff_le_comap Ideal.map_le_iff_le_comap)
  have hm {S : Type u} [CommRing S] [Algebra k S] (a b : WithConv (A₁ ⊗[k] A₂ →ₐ[k] S)) :
      toConv ((a * b).ofConv.comp l) = toConv (a.ofConv.comp l) * toConv (b.ofConv.comp l) ∧
      toConv ((a * b).ofConv.comp r) = toConv (a.ofConv.comp r) * toConv (b.ofConv.comp r) :=
    ⟨congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib a b _),
      congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib a b _)⟩
  rw [hg, h₁.2.2 R (g.comp l), h₂.2.2 R (g.comp r)]
  refine ⟨fun ⟨hl, hr⟩ S _ _ φ h => withConv_ext_tensor ?_ ?_, fun H =>
    ⟨fun S _ _ φ h => ?_, fun S _ _ φ h => ?_⟩⟩
  · exact (hm (toConv (φ.comp g)) h).1.trans ((hl S φ (toConv (h.ofConv.comp l))).trans
      (hm h (toConv (φ.comp g))).1.symm)
  · exact (hm (toConv (φ.comp g)) h).2.trans ((hr S φ (toConv (h.ofConv.comp r))).trans
      (hm h (toConv (φ.comp g))).2.symm)
  · let h' : WithConv (A₁ ⊗[k] A₂ →ₐ[k] S) := toConv (Algebra.TensorProduct.lift h.ofConv
      ((Algebra.ofId k S).comp (Bialgebra.counitAlgHom k A₂)) fun _ _ => .all _ _)
    have e : toConv (h'.ofConv.comp l) = h := WithConv.ofConv_injective
      (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => .all _ _)
    exact e ▸ (hm (toConv (φ.comp g)) h').1.symm.trans
      ((congrArg (fun x => toConv (x.ofConv.comp l)) (H S φ h')).trans
        (hm h' (toConv (φ.comp g))).1)
  · let h' : WithConv (A₁ ⊗[k] A₂ →ₐ[k] S) := toConv (Algebra.TensorProduct.lift
      ((Algebra.ofId k S).comp (Bialgebra.counitAlgHom k A₁)) h.ofConv fun _ _ => .all _ _)
    have e : toConv (h'.ofConv.comp r) = h := WithConv.ofConv_injective
      (Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => .all _ _)
    exact e ▸ (hm (toConv (φ.comp g)) h').2.symm.trans
      ((congrArg (fun x => toConv (x.ofConv.comp r)) (H S φ h')).trans
        (hm h' (toConv (φ.comp g))).2)

end Centre

variable {A A' Z Z' : Type u} [CommRing A] [HopfAlgebra k A] [CommRing A'] [HopfAlgebra k A']
  [CommRing Z] [HopfAlgebra k Z] [CommRing Z'] [HopfAlgebra k Z']

/-- The homomorphism of pairs given by two homomorphisms. -/
def pairPrecomp (π : A' →ₐc[k] A) (ρ : Z' →ₐc[k] Z) :
    groupProd (affineGroupFunctor k A) (affineGroupFunctor k Z) ⟶
      groupProd (affineGroupFunctor k A') (affineGroupFunctor k Z') where
  app R := GrpCat.ofHom (MonoidHom.prodMap (pointsPrecomp π R) (pointsPrecomp ρ R))
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ =>
    Prod.ext (Units.ext rfl) (Units.ext rfl))

variable {i : A →ₐc[k] Z} {i' : A' →ₐc[k] Z'} {hi : IsCentreInclusion i}
  {hi' : IsCentreInclusion i'} {BG BZ BG' BZ' : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {ηZ : classifyingPoints k Z ⟶ BZ.obj} {η' : classifyingPoints k A' ⟶ BG'.obj}
  {ηZ' : classifyingPoints k Z' ⟶ BZ'.obj} {π : A' →ₐc[k] A} {ρ : Z' →ₐc[k] Z}

/-- Multiplication by the centre goes along homomorphisms. -/
theorem classifyingMap_centreMultiplication_comp (h : i.comp π = ρ.comp i') :
    ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi)) ≫
        classifyingPointsMap π =
      ClassicalPrestack.animatedPointsMap (classifyingMap (pairPrecomp π ρ)) ≫
        ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi')) := by
  let p : affineGroupFunctor k A ⟶ affineGroupFunctor k A' :=
    { app := fun R => GrpCat.ofHom (pointsPrecomp π R)
      naturality := fun _ _ _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl) }
  have e : centreMultiplication hi ≫ p = pairPrecomp π ρ ≫ centreMultiplication hi' := by
    ext R ⟨g, z⟩
    refine (map_mul (pointsPrecomp π R) g (restrictPoints k i R z)).trans
      (congrArg (pointsPrecomp π R g * ·) (Units.ext (WithConv.ofConv_injective
        (AlgHom.ext fun a => ?_))))
    exact congrArg z.val.ofConv (DFunLike.congr_fun h a)
  have e₁ : ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi)) ≫
      classifyingPointsMap π = ClassicalPrestack.animatedPointsMap
        (classifyingMap (centreMultiplication hi ≫ p)) := by
    ext : 1
    rfl
  rw [e₁, e]
  ext : 1
  rfl

/-- The map of pairs of points given by two maps. -/
def pairsMap (r : BG ⟶ BG') (v : BZ ⟶ BZ') :
    pullback BG.proj BZ.proj ⟶ pullback BG'.proj BZ'.proj :=
  pullback.lift (pullback.fst _ _ ≫ r.hom.left) (pullback.snd _ _ ≫ v.hom.left) (by
    rw [Category.assoc, Category.assoc]
    exact (congrArg (_ ≫ ·) (Over.w r.hom)).trans
      (pullback.condition.trans (congrArg (_ ≫ ·) (Over.w v.hom)).symm))

/-- The classifying maps of pairs go along homomorphisms. -/
theorem pairPrecomp_comp_classifyingPair {r : BG ⟶ BG'} {v : BZ ⟶ BZ'}
    (hr : η ≫ r.hom = classifyingPointsMap π ≫ η')
    (hv : ηZ ≫ v.hom = classifyingPointsMap ρ ≫ ηZ') :
    (ClassicalPrestack.animatedPointsMap (classifyingMap (pairPrecomp π ρ))).left ≫
      classifyingPair η' ηZ' = classifyingPair η ηZ ≫ pairsMap r v := by
  have h₁ : ClassicalPrestack.animatedPointsMap (classifyingMap (pairPrecomp π ρ)) ≫
      ClassicalPrestack.animatedPointsMap (classifyingMap productFst) =
        ClassicalPrestack.animatedPointsMap (classifyingMap productFst) ≫
          classifyingPointsMap π := by
    ext : 1
    rfl
  have h₂ : ClassicalPrestack.animatedPointsMap (classifyingMap (pairPrecomp π ρ)) ≫
      ClassicalPrestack.animatedPointsMap (classifyingMap productSnd) =
        ClassicalPrestack.animatedPointsMap (classifyingMap productSnd) ≫
          classifyingPointsMap ρ := by
    ext : 1
    rfl
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (·.left ≫ η'.left) h₁)).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (pullback.lift_fst _ _ _))))).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·.left) hr.symm).trans
      (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (·.left ≫ ηZ'.left) h₂)).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (pullback.lift_snd _ _ _))))).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·.left) hv.symm).trans
      (Category.assoc _ _ _).symm)

/-- A homotopy that shows a central action, behind a homomorphism. -/
theorem exists_homotopy_of_isCentralAction
    {m' : Over.mk (pullback.fst BG'.proj BZ'.proj ≫ BG'.proj) ⟶ BG'.obj}
    (hm : IsCentralAction η' ηZ' hi' m') (h : i.comp π = ρ.comp i') {r : BG ⟶ BG'} {v : BZ ⟶ BZ'}
    (hr : η ≫ r.hom = classifyingPointsMap π ≫ η')
    (hv : ηZ ≫ v.hom = classifyingPointsMap ρ ≫ ηZ') :
    ∃ F : (ClassicalPrestack.classifying
        (groupProd (affineGroupFunctor k A) (affineGroupFunctor k Z))).animatedPoints.left ⊗ Δ[1] ⟶
        BG'.points,
      F ≫ BG'.proj = fst _ _ ≫ (ClassicalPrestack.classifying
        (groupProd (affineGroupFunctor k A) (affineGroupFunctor k Z))).animatedPoints.hom ∧
      SSet.ι₀ ≫ F = classifyingPair η ηZ ≫ pairsMap r v ≫ m'.left ∧
      SSet.ι₁ ≫ F = (ClassicalPrestack.animatedPointsMap
        (classifyingMap (centreMultiplication hi))).left ≫ η.left ≫ r.hom.left := by
  obtain ⟨F, h₁, h₂, h₃⟩ := hm.exists_homotopy
  let p := ClassicalPrestack.animatedPointsMap (classifyingMap (pairPrecomp π ρ))
  refine ⟨p.left ▷ Δ[1] ≫ F, ?_, ?_, ?_⟩
  · rw [Category.assoc, h₁, ← Category.assoc, whiskerRight_fst, Category.assoc]
    exact congrArg (_ ≫ ·) (Over.w p)
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₂, ← Category.assoc,
      pairPrecomp_comp_classifyingPair hr hv, Category.assoc]
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h₃]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (·.left ≫ η'.left)
      (classifyingMap_centreMultiplication_comp (hi := hi) h).symm)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·.left) hr.symm))

variable {A₁ A₂ Z₁ Z₂ : Type u} [CommRing A₁] [HopfAlgebra k A₁] [CommRing A₂] [HopfAlgebra k A₂]
  [CommRing Z₁] [HopfAlgebra k Z₁] [CommRing Z₂] [HopfAlgebra k Z₂] {i₁ : A₁ →ₐc[k] Z₁}
  {i₂ : A₂ →ₐc[k] Z₂} {hi₁ : IsCentreInclusion i₁} {hi₂ : IsCentreInclusion i₂}
  {BG₁ BZ₁ BG₂ BZ₂ : Prestack k} {η₁ : classifyingPoints k A₁ ⟶ BG₁.obj}
  {ηZ₁ : classifyingPoints k Z₁ ⟶ BZ₁.obj} {η₂ : classifyingPoints k A₂ ⟶ BG₂.obj}
  {ηZ₂ : classifyingPoints k Z₂ ⟶ BZ₂.obj}
  {m₁ : Over.mk (pullback.fst BG₁.proj BZ₁.proj ≫ BG₁.proj) ⟶ BG₁.obj}
  {m₂ : Over.mk (pullback.fst BG₂.proj BZ₂.proj ≫ BG₂.proj) ⟶ BG₂.obj}
  (hm₁ : IsCentralAction η₁ ηZ₁ hi₁ m₁) (hm₂ : IsCentralAction η₂ ηZ₂ hi₂ m₂)
  {i : A₁ ⊗[k] A₂ →ₐc[k] Z₁ ⊗[k] Z₂} (hi : IsCentreInclusion i)
  {η : classifyingPoints k (A₁ ⊗[k] A₂) ⟶ (Prestack.prod BG₁ BG₂).obj}
  {ηZ : classifyingPoints k (Z₁ ⊗[k] Z₂) ⟶ (Prestack.prod BZ₁ BZ₂).obj}

include hm₁ hm₂

/-- **The centre of a product acts on the product of the classifying stacks** by the actions of the
two centres. -/
theorem exists_isCentralAction_prod (hη : IsClassifyingStack k (A₁ ⊗[k] A₂) η)
    (hηZ : IsClassifyingStack k (Z₁ ⊗[k] Z₂) ηZ)
    (h₁ : i.comp (includeLeftBialgHom k A₁ A₂) = (includeLeftBialgHom k Z₁ Z₂).comp i₁)
    (h₂ : i.comp (includeRightBialgHom k A₁ A₂) = (includeRightBialgHom k Z₁ Z₂).comp i₂)
    (hη₁ : η ≫ (prod.fst BG₁ BG₂).hom = classifyingPointsMap (includeLeftBialgHom k A₁ A₂) ≫ η₁)
    (hη₂ : η ≫ (prod.snd BG₁ BG₂).hom = classifyingPointsMap (includeRightBialgHom k A₁ A₂) ≫ η₂)
    (hZ₁ : ηZ ≫ (prod.fst BZ₁ BZ₂).hom = classifyingPointsMap (includeLeftBialgHom k Z₁ Z₂) ≫ ηZ₁)
    (hZ₂ : ηZ ≫ (prod.snd BZ₁ BZ₂).hom =
      classifyingPointsMap (includeRightBialgHom k Z₁ Z₂) ≫ ηZ₂) :
    ∃ m : Over.mk (pullback.fst (prod BG₁ BG₂).proj (prod BZ₁ BZ₂).proj ≫ (prod BG₁ BG₂).proj) ⟶
        (prod BG₁ BG₂).obj, IsCentralAction η ηZ hi m ∧
      m.left ≫ (prod.fst BG₁ BG₂).hom.left =
        pairsMap (prod.fst BG₁ BG₂) (prod.fst BZ₁ BZ₂) ≫ m₁.left ∧
      m.left ≫ (prod.snd BG₁ BG₂).hom.left =
        pairsMap (prod.snd BG₁ BG₂) (prod.snd BZ₁ BZ₂) ≫ m₂.left := by
  obtain ⟨F₁, a₁, b₁, c₁⟩ := exists_homotopy_of_isCentralAction (hi := hi) hm₁ h₁ hη₁ hZ₁
  obtain ⟨F₂, a₂, b₂, c₂⟩ := exists_homotopy_of_isCentralAction (hi := hi) hm₂ h₂ hη₂ hZ₂
  have e₁ : (pairsMap (prod.fst BG₁ BG₂) (prod.fst BZ₁ BZ₂) ≫ m₁.left) ≫ BG₁.proj =
      pullback.fst _ _ ≫ pullback.fst _ _ ≫ BG₁.proj :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m₁)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _))))
  have e₂ : (pairsMap (prod.snd BG₁ BG₂) (prod.snd BZ₁ BZ₂) ≫ m₂.left) ≫ BG₂.proj =
      pullback.fst _ _ ≫ pullback.snd _ _ ≫ BG₂.proj :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m₂)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _))))
  let m : Over.mk (pullback.fst (prod BG₁ BG₂).proj (prod BZ₁ BZ₂).proj ≫ (prod BG₁ BG₂).proj) ⟶
      (prod BG₁ BG₂).obj :=
    Over.homMk (pullback.lift _ _ (e₁.trans ((congrArg (_ ≫ ·) pullback.condition).trans e₂.symm)))
      ((pullback.lift_snd_assoc _ _ _ _).trans e₂)
  refine ⟨m, isCentralAction_of_homotopy hη hηZ (pullback.lift F₁ F₂ (a₁.trans a₂.symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans a₂) (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_),
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (b₁.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (b₂.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (c₁.trans (Category.assoc _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (c₂.trans (Category.assoc _ _ _).symm))

end MainEquivalence

end
