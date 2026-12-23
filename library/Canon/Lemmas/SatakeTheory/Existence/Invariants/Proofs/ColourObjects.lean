import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegationDescent
import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.Existence.Invariants.PointwiseTensorClass
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.MiddleTensor
import Canon.Lemmas.SatakeTheory.Tori.Localisation.PullbackObjects
import Canon.Lemmas.SatakeTheory.TupleFibre.PulledSections

/-!
# Objects over a tuple with one colour

The objects of a family of quasicoherent sheaves over a tuple with one colour are the quasicoherent
sheaves on the prestack of points over that colour. `colourObjects` is the comparison map. It is an
equivalence onto the fibre, every object over the colour is one of its values, and it carries tensor
products and pullbacks of sheaves to those of the objects. Hence maps over the colour, up to
homotopy, are maps of sheaves.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral InfinityCat.PointwiseTensor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : SSet.leftFibrations (lift ω a))
  (hM : SSet.leftFibrations (lift ω' a')) {Y : O} {r : Fin (π.obj Y).card} (hr : ∀ s, s = r)

/-- Points of a space together with an object. -/
theorem lift_whiskerLeft_vertex {A K Q : SSet.{w}} (T : A ⟶ K) (l : A ⟶ Δ[0]) (x : Q _⦋0⦌) :
    lift T l ≫ K ◁ SSet.yonedaEquiv.symm x = T ≫ lift (𝟙 K) (SSet.const x) := by
  rw [lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, SSet.comp_const, comp_lift, Category.comp_id,
    SSet.comp_const]

/-- **Sheaves on the points over a tuple with one colour**, as objects over the tuple. -/
def colourObjects :
    (Prestack.QCoh (operationPrestack ω a hW (Operation.identity Y r)) : SSet.{u + 1}) ⟶
      fibre (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) (nerveEquiv.symm Y) :=
  correspondenceFamily.sectionsToFibre hr (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
    (operationDGPointsIso hW (Operation.identity Y r)).inv
    ((Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hW _).symm)

/-- This is an equivalence. -/
theorem isEquivalence_colourObjects [Quasicategory (fibre (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k))
        (nerveEquiv.symm Y) : SSet.{u + 1})] :
    InfinityCat.IsEquivalence (colourObjects hW hr) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact LanglandsTheory.SpectralFibre.isEquivalence_sectionsToFibre hr _ _ _ _ _ _
    (isCoCartesianFibration_moduleFamilyProj k) fun _ => inferInstance

/-- **The value of the object of a sheaf** is the sheaf, at the points over the colour. -/
theorem colourObjects_value
    (x : (Prestack.QCoh (operationPrestack ω a hW (Operation.identity Y r)) : SSet.{u + 1}) _⦋0⦌) :
    ((colourObjects hW hr).app _ x).1.2.1 =
      partPoints.toIdentity hr (pullback.fst a (toAnimated k) ≫ ω) 0 ≫
        (operationDGPointsIso hW (Operation.identity Y r)).inv ≫ Prestack.sectionMap _ x := by
  have h := Prestack.sectionMap_eq_qcohFamily x
  refine Eq.trans ?_ (congrArg (fun s => partPoints.toIdentity hr _ 0 ≫ _ ≫ s) h.symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ Prestack.qcohFamily _)
    (lift_whiskerLeft_vertex _ _ x)) ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))

/-- **Every object over the colour is that of a sheaf.** -/
theorem exists_colourObjects_eq (z : (fibre (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k))
        (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌) :
    ∃ x, (colourObjects hW hr).app _ x = z := by
  obtain ⟨⟨σ, s, hs⟩, hz⟩ := z
  obtain rfl : σ = constChain Y 0 := ((vertex_mem_fibre_iff _ _ _).1 hz).trans
    (ComposableArrows.ext₀ rfl)
  have := LanglandsTheory.SpectralFibre.isIso_toIdentity_zero hr (pullback.fst a (toAnimated k) ≫ ω)
  let I := operationDGPointsIso hW (Operation.identity Y r)
  let t := partPoints.toIdentity hr (pullback.fst a (toAnimated k) ≫ ω) 0
  have ht : (t ≫ I.inv) ≫ lift (Prestack.dgPoints.algebra _) (SSet.const (NFin.pt.{u + 1} 1)) =
      partPoints.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
        (constChain Y 0) := by
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (LanglandsTheory.SpectralFibre.toIdentity_zero_base hr
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (Prestack.dgPoints.algebra _) I.inv
      ((Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hW _).symm))
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]
  have hb : (I.hom ≫ inv t ≫ s) ≫ moduleFamilyProj k =
      lift (Prestack.dgPoints.algebra _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [Category.assoc, Category.assoc, hs.1]
    exact (Iso.eq_inv_comp I).1 ((IsIso.inv_comp_eq t).2 (ht.symm.trans (Category.assoc _ _ _)))
  obtain ⟨x, hx⟩ := LanglandsTheory.exists_sectionMap_eq (I.hom ≫ inv t ≫ s)
    ((congrArg (_ ≫ ·) (lift_fst _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst _ _) hb).trans (lift_fst _ _))))
    ((congrArg (_ ≫ ·) (lift_snd _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) hb).trans (lift_snd _ _))))
    fun e => hs.2 _ (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨x, Subtype.ext (CorrespondenceSimplex.mk_congr ?_ _ _)⟩
  refine (colourObjects_value hW hr x).trans ?_
  rw [hx, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]

section Tensor

variable {V : SSet.{u + 1}} {ν : V ⟶ nerve FactorisationOperation.{u + 1}}
  {b : V ⟶ animatedAlgebras k}

/-- The value of a tensor product over a chain is that of the pair of values. -/
theorem exists_pairValue (τ : PointwiseTensor (moduleFamilyProj k)) {d : SimplexCategoryᵒᵖ}
    {z : (Limits.pullback (sheafFamily.proj ν b) (sheafFamily.proj ν b)).obj d}
    {σ : ComposableArrows FactorisationOperad.{u + 1} d.unop.len}
    {s s' t : partPoints (pullback.fst b (toAnimated k) ≫ ν) σ ⟶ moduleFamily k} {hs hs' ht}
    (h : (pullback.fst (sheafFamily.proj ν b) (sheafFamily.proj ν b)).app d z = ⟨σ, s, hs⟩)
    (h' : (pullback.snd (sheafFamily.proj ν b) (sheafFamily.proj ν b)).app d z = ⟨σ, s', hs'⟩)
    (e : (sheafTensor ν b τ).app d z = ⟨σ, t, ht⟩) :
    ∃ ζ : partPoints (pullback.fst b (toAnimated k) ≫ ν) σ ⟶
        pullback (moduleFamilyProj k) (moduleFamilyProj k),
      ζ ≫ pullback.fst _ _ = s ∧ ζ ≫ pullback.snd _ _ = s' ∧ ζ ≫ τ.map = t := by
  have := quasicategory_dgAlgebra k
  have sq := IsPullback.of_hasPullback (moduleFamilyProj k) (moduleFamilyProj k)
  have key : ∀ {x y : CorrespondenceSimplex (pullback.fst b (toAnimated k) ≫ ν)
      (pullback.snd b (toAnimated k)) (moduleFamilyProj k) d} (e₀ : x.1 = y.1),
      x = ⟨σ, s, hs⟩ → y = ⟨σ, s', hs'⟩ →
      (⟨x.1, (LanglandsTheory.FamilyTransform.pairSimplex _ _ sq rfl
        (fun _ h h' => isCoCartesianEdge_comp_of_isPullback sq h h') x y e₀).2.1 ≫ τ.map⟩ :
          Σ σ, partPoints (pullback.fst b (toAnimated k) ≫ ν) σ ⟶ moduleFamily k) = ⟨σ, t⟩ →
      ∃ ζ : partPoints (pullback.fst b (toAnimated k) ≫ ν) σ ⟶
        pullback (moduleFamilyProj k) (moduleFamilyProj k),
          ζ ≫ pullback.fst _ _ = s ∧ ζ ≫ pullback.snd _ _ = s' ∧ ζ ≫ τ.map = t := by
    rintro _ _ e₀ rfl rfl h
    exact ⟨_, sq.lift_fst _ _ _, (sq.lift_snd _ _ _).trans (Category.id_comp _),
      eq_of_heq (Sigma.mk.inj h).2⟩
  exact key (LanglandsTheory.FamilyTransform.pairChain _ _ z) h h' (congrArg (fun v :
    CorrespondenceSimplex (pullback.fst b (toAnimated k) ≫ ν) (pullback.snd b (toAnimated k))
      (moduleFamilyProj k) d => (⟨v.1, v.2.1⟩ : Σ σ, partPoints _ σ ⟶ moduleFamily k)) e)

variable (hV : SSet.leftFibrations (lift ν b))
  {c : FactorisationOperad.{u + 1}} {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj c).card}
  (hi : ∀ s, s = i)

/-- **The tensor product of two objects over one colour** is that of their sheaves. -/
theorem exists_sheafTensor_colourObjects (τ : PointwiseTensor (moduleFamilyProj k))
    {x y : (Prestack.QCoh (operationPrestack ν b hV (Operation.identity c i)) :
      SSet.{u + 1}) _⦋0⦌}
    {z : (Limits.pullback (sheafFamily.proj ν b) (sheafFamily.proj ν b)) _⦋0⦌}
    (hx : (pullback.fst (sheafFamily.proj ν b) (sheafFamily.proj ν b)).app _ z =
      ((colourObjects hV hi).app _ x).1)
    (hy : (pullback.snd (sheafFamily.proj ν b) (sheafFamily.proj ν b)).app _ z =
      ((colourObjects hV hi).app _ y).1) :
    ∃ t, (sheafTensor ν b τ).app _ z = ((colourObjects hV hi).app _ t).1 ∧
      IsTensorOf (Prestack.qcohProj _) ![x.1, y.1] t.1 := by
  have hz : (sheafTensor ν b τ).app _ z ∈ (fibre (sheafFamily.proj ν b)
      (nerveEquiv.symm c)).obj _ := by
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (sheafTensor_proj ν b τ) _) z).trans ?_
    exact (congrArg ((sheafFamily.proj ν b).app _) hx).trans
      ((vertex_mem_fibre_iff _ _ _).1 ((colourObjects hV hi).app _ x).2)
  obtain ⟨t, ht⟩ := exists_colourObjects_eq hV hi ⟨_, hz⟩
  refine ⟨t, congrArg Subtype.val ht.symm, ?_⟩
  have := LanglandsTheory.SpectralFibre.isIso_toIdentity_zero hi (pullback.fst b (toAnimated k) ≫ ν)
  have := quasicategory_dgAlgebra k
  let J := (operationDGPointsIso hV (Operation.identity c i)).hom ≫
    inv (partPoints.toIdentity hi (pullback.fst b (toAnimated k) ≫ ν) 0)
  have hJ : ∀ v, J ≫ ((colourObjects hV hi).app _ v).1.2.1 = Prestack.sectionMap _ v := fun v => by
    rw [colourObjects_value, Category.assoc, IsIso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  obtain ⟨ζ, h₁, h₂, h₃⟩ := exists_pairValue τ hx hy (congrArg Subtype.val ht).symm
  refine isTensorOf_of_pointwise τ (z := J ≫ ζ) ?_ ?_ ?_ (isCoCartesianFibration_moduleFamilyProj k)
  · exact (Category.assoc _ _ _).trans ((congrArg (J ≫ ·) h₁).trans (hJ x))
  · exact (Category.assoc _ _ _).trans ((congrArg (J ≫ ·) h₂).trans (hJ y))
  · exact (Category.assoc _ _ _).trans ((congrArg (J ≫ ·) h₃).trans (hJ t))

/-- Sheaves on the points over one colour, as the objects over it up to homotopy. -/
def colourFiber : ((truncation 2).obj (Prestack.QCoh (operationPrestack ν b hV
      (Operation.identity c i)) : SSet.{u + 1})).HomotopyCategory ⥤
    (indexFunctor (sheafFamily.proj ν b)).Fiber (nerveEquiv (nerveEquiv.symm c)) :=
  mapHomotopyCategory ((truncation 2).map (colourObjects hV hi)) ⋙
    fibreToFiber (sheafFamily.proj ν b) (nerveEquiv.symm c)

theorem isEquivalence_colourFiber [InnerFibration (sheafFamily.proj ν b)] :
    (colourFiber hV hi).IsEquivalence := by
  have := quasicategory_of_innerFibration (sheafFamily.proj ν b)
  have : Quasicategory (fibre (correspondenceFamily.proj (pullback.fst b (toAnimated k) ≫ ν)
      (pullback.snd b (toAnimated k)) (moduleFamilyProj k)) (nerveEquiv.symm c) : SSet.{u + 1}) :=
    quasicategory_fibre (sheafFamily.proj ν b) _
  have h₂ := isEquivalence_fibreToFiber (sheafFamily.proj ν b) (nerveEquiv.symm c)
  have h₁ : (mapHomotopyCategory ((truncation 2).map (colourObjects hV hi))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_colourObjects hV hi)
  exact @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

variable {hV hi} [InnerFibration (sheafFamily.proj ν b)]

/-- Maps over one colour are those of sheaves. -/
theorem exists_colourFiber_map
    {x y : ((truncation 2).obj (Prestack.QCoh (operationPrestack ν b hV
      (Operation.identity c i)) : SSet.{u + 1})).HomotopyCategory}
    {d : ((colourFiber hV hi).obj x).1 ⟶ ((colourFiber hV hi).obj y).1}
    (hd : (indexFunctor (sheafFamily.proj ν b)).IsHomLift (𝟙 (nerveEquiv (nerveEquiv.symm c))) d) :
    ∃ f : x ⟶ y, ((colourFiber hV hi).map f).1 = d := by
  have := isEquivalence_colourFiber hV hi
  obtain ⟨f, hf⟩ := (colourFiber hV hi).map_surjective ⟨d, hd⟩
  exact ⟨f, congrArg Subtype.val hf⟩

variable {u v : (sheafFamily ν b) _⦋0⦌}
  {x y : (Prestack.QCoh (operationPrestack ν b hV (Operation.identity c i)) : SSet.{u + 1}) _⦋0⦌}
  (hu : u = ((colourObjects hV hi).app _ x).1) (hv : v = ((colourObjects hV hi).app _ y).1)

include hu hv

/-- Isomorphic objects over one colour have sheaves of one class. -/
theorem sheafClass_eq_of_colourIso
    (e : HomotopyCategory.mk (V := (truncation 2).obj (sheafFamily ν b)) u ≅ HomotopyCategory.mk v)
    (he : (indexFunctor (sheafFamily.proj ν b)).IsHomLift (𝟙 c) e.hom) :
    Prestack.sheafClass x = Prestack.sheafClass y := by
  subst hu hv
  have := isEquivalence_colourFiber hV hi
  have h : (indexFunctor (sheafFamily.proj ν b)).IsHomLift (𝟙 (nerveEquiv (nerveEquiv.symm c)))
    e.hom := he
  have h' : (indexFunctor (sheafFamily.proj ν b)).IsHomLift (𝟙 (nerveEquiv (nerveEquiv.symm c)))
    e.inv := inferInstance
  exact Prestack.sheafClass_eq_iff.2 ⟨(colourFiber hV hi).preimageIso
    ⟨Functor.Fiber.homMk _ _ e.hom, Functor.Fiber.homMk _ _ e.inv,
      Functor.Fiber.hom_ext e.hom_inv_id, Functor.Fiber.hom_ext e.inv_hom_id⟩⟩

/-- Objects over one colour have only one map over it if their sheaves have. -/
theorem hom_eq_of_colour (h : Subsingleton (HomotopyCategory.mk (V := (truncation 2).obj
      (Prestack.QCoh (operationPrestack ν b hV (Operation.identity c i)) : SSet.{u + 1})) x ⟶
        HomotopyCategory.mk y))
    {d d' : HomotopyCategory.mk (V := (truncation 2).obj (sheafFamily ν b)) u ⟶
      HomotopyCategory.mk v} (hd : (indexFunctor (sheafFamily.proj ν b)).IsHomLift (𝟙 c) d)
    (hd' : (indexFunctor (sheafFamily.proj ν b)).IsHomLift (𝟙 c) d') : d = d' := by
  subst hu hv
  obtain ⟨f, hf⟩ := exists_colourFiber_map (hi := hi) (x := HomotopyCategory.mk x)
    (y := HomotopyCategory.mk y) (d := d) hd
  obtain ⟨f', hf'⟩ := exists_colourFiber_map (hi := hi) (x := HomotopyCategory.mk x)
    (y := HomotopyCategory.mk y) (d := d') hd'
  exact hf.symm.trans ((congrArg (fun g => ((colourFiber hV hi).map g).1) (h.allEq f f')).trans hf')

end Tensor

section Pullback

variable {G : pullback a' (toAnimated k) ⟶ pullback a (toAnimated k)}
  (hGω : G ≫ pullback.fst a (toAnimated k) ≫ ω = pullback.fst a' (toAnimated k) ≫ ω')
  (hGa : G ≫ pullback.snd a (toAnimated k) = pullback.snd a' (toAnimated k))

/-- **Pullback of objects over a tuple with one colour is pullback of sheaves.** -/
theorem colourObjects_fibreMap
    (hGg : G ≫ pullback.fst a (toAnimated k) = pullback.fst a' (toAnimated k) ≫ g) :
    colourObjects hW hr ≫ fibreMap (correspondenceFamily.pullback (moduleFamilyProj k) G hGω hGa)
        (correspondenceFamily.pullback_proj _ _ _ _) (nerveEquiv.symm Y) =
      Prestack.underlyingPullback
        (operationPrestackMap hω ha hW hM (Operation.identity Y r)) ≫ colourObjects hM hr := by
  refine (cancel_mono (fibre _ _).ι).1 ?_
  have h := ofSections_pullback hr (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
    (operationDGPointsIso hW (Operation.identity Y r)).inv
    ((Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hW _).symm) G hGω hGa
    (operationPointsMap_snd hGω (Operation.identity Y r))
  have hj := (Iso.inv_comp_eq _).2
    (operationDGPointsIso_hom_base hM (Operation.identity Y r)).symm
  have h' := underlyingPullback_ofSections hr
    (operationPrestackMap hω ha hW hM (Operation.identity Y r))
    (operationDGPointsIso hM (Operation.identity Y r)).inv hj
    (by rw [Category.assoc, Prestack.dgPointsMap_algebra, hj])
  refine (show _ = _ from h).trans (Eq.trans ?_ h'.symm)
  congr 1
  refine (Iso.eq_inv_comp _).2 ?_
  rw [← Category.assoc, operationDGPointsIso_hom_map hω ha hW hM hGω hGa hGg, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Pullback of the object of a sheaf is that of its pullback. -/
theorem pullback_colourObjects
    (hGg : G ≫ pullback.fst a (toAnimated k) = pullback.fst a' (toAnimated k) ≫ g)
    (x : (Prestack.QCoh (operationPrestack ω a hW (Operation.identity Y r)) :
      SSet.{u + 1}) _⦋0⦌) :
    (correspondenceFamily.pullback (moduleFamilyProj k) G hGω hGa).app (op ⦋0⦌)
        ((colourObjects hW hr).app (op ⦋0⦌) x).1 =
      ((colourObjects hM hr).app (op ⦋0⦌) ((Prestack.underlyingPullback
        (operationPrestackMap hω ha hW hM (Operation.identity Y r))).app (op ⦋0⦌) x)).1 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (· ≫ (fibre _ _).ι) (colourObjects_fibreMap hω ha hW hM hr hGω hGa hGg)) (op ⦋0⦌)) x
  exact h

end Pullback

end SatakeTheory

end
