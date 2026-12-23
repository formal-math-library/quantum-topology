/-
A category with a graded fibre functor and an element of degree two as representations of a
pinned group.
-/
import Canon.Lemmas.CategoryTheory.FibreFunctor.Antipode
import Canon.Lemmas.CategoryTheory.FibreFunctor.DerivationWeights
import Canon.Lemmas.CategoryTheory.FibreFunctor.InfinitesimalAutomorphism
import Canon.Lemmas.CategoryTheory.FibreFunctor.RepresentationsEquivalence
import Canon.Lemmas.CategoryTheory.FibreFunctor.TorusMap
import Canon.Lemmas.Hopf.SmallModel
import Canon.Lemmas.SatakeCategory.DualGroup.CategorySemisimple
import Canon.Lemmas.SatakeCategory.DualGroup.DegreeTwo
import Canon.Lemmas.SatakeCategory.DualGroup.DualIso
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightTensor

/-!
# The Tannakian comparison with a pinned group

Let `C` be a semisimple rigid tensor category with a fibre functor `F` graded by the characters of
the torus of a pinned group `(Spec B, P)`, with simple objects `IC μ` of highest weight `μ` for
the dominant `μ` and a derivation `N` of `F` of degree two that has a non-zero component at every
simple root. Then `C` is the category of representations of `Spec B`, so that the weights are
those of the torus and `N` acts as the sum of the pinning vectors, and uniquely so. This is the
formal part of the geometric Satake equivalence with its pinning.

## Main results

* `SatakeCategory.exists_bialgEquiv_coend`: the group of `F` is the pinned group.
* `SatakeCategory.exists_representations_equivalence`: the equivalence.
* `SatakeCategory.existsUnique_representations_iso`: its uniqueness.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits RootPairing HopfAlgebra
open CategoryTheory.FibreFunctor
open scoped TensorProduct

universe w v u t

namespace SatakeCategory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Abelian C] [Linear k C]
  (F : C ⥤ ModuleCat.{w} k) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [∀ Y, Module.Finite k (F.obj Y)]
  {B : Type w} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [ConnectedSpace (PrimeSpectrum B)] {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [DecidableEq X] {P : Pinning k B X} {ι : Type t} [Finite ι]
  {Y₀ : Type w} [AddCommGroup Y₀] {R : RootDatum ι X Y₀} {b : R.Base} [Fintype b.support]
  (hB : IsReductive k B) (hR : P.HasBasedRootDatum R b)
  (hsplit : ∀ {Y Z : C} (i : Y ⟶ Z) [Mono i], IsSplitMono i)
  (W : ∀ Y : C, X → Submodule k (F.obj Y)) (hW : ∀ Y, DirectSum.IsInternal (W Y))
  (hmap : ∀ (Y Z : C) (f : Y ⟶ Z) (a : X), ∀ v ∈ W Y a, (F.map f).hom v ∈ W Z a)
  (hμ : ∀ (Y Z : C) (a c : X), ∀ v ∈ W Y a, ∀ v' ∈ W Z c,
    tensorImage F Y Z v v' ∈ W (Y ⊗ Z) (a + c))
  (hone : unitVector F ∈ W (𝟙_ C) 0)
  (N : ∀ Y : C, F.obj Y →ₗ[k] F.obj Y)
  (hnat : ∀ (Y Z : C) (f : Y ⟶ Z) (v : F.obj Y), (F.map f).hom (N Y v) = N Z ((F.map f).hom v))
  (hN : ∀ (Y Z : C) (v : F.obj Y) (v' : F.obj Z), N (Y ⊗ Z) (tensorImage F Y Z v v') =
    tensorImage F Y Z (N Y v) v' + tensorImage F Y Z v (N Z v'))
  (deg : X →+ ℤ) (hdeg : ∀ i : b.support, deg (R.root i) = 2)
  (hNdeg : ∀ (Y : C) (a : X), ∀ v ∈ W Y a, N Y v ∈ ⨆ (c : X) (_ : deg c = deg a + 2), W Y c)
  (hne : ∀ i : b.support, ∃ (Y : C) (a : X) (v : F.obj Y), v ∈ W Y a ∧
    gradingProj (W Y) (hW Y) (a + R.root i) (N Y v) ≠ 0)
  (IC : X → C) (hIC : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → Simple (IC μ))
  (hall : ∀ Z : C, Simple Z → ∃ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) ∧ Nonempty (Z ≅ IC μ))
  (htop : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → W (IC μ) μ ≠ ⊥)
  (hle : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → ∀ χ, W (IC μ) χ ≠ ⊥ →
    μ - χ ∈ AddSubmonoid.closure (R.root '' b.support))

include hB hR hsplit hW hmap hμ hone hnat hN hdeg hNdeg hne hIC hall htop hle in
/-- The group of a fibre functor with such weights and derivation is the pinned group: there is a
torus and an element of its Lie algebra giving the weights and the derivation, and an isomorphism
taking them to the torus and the sum of the pinning vectors. -/
theorem exists_bialgEquiv_coend :
    ∃ (φ : CoendCoalgebra F →ₐc[k] AddMonoidAlgebra k X) (l : CoendCoalgebra F →ₗ[k] k)
      (Φ : B ≃ₐc[k] CoendCoalgebra F),
      (∀ (Y : C) (a : X), FDComod.weightSpace φ (comoduleObj F Y) a = W Y a) ∧
      (∀ (Y : C) (v : F.obj Y), FDComod.act l (comoduleObj F Y) v = N Y v) ∧
      (∀ f, φ (Φ f) = P.torus f) ∧
      ∀ f, l (Φ f) = PointDerivation.toForm k B (∑ i : b.support, P.rootVector (R.root i)) f := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨hred, -⟩ := exists_rootDecomposition_pinning hB hR
  obtain ⟨φ, hφ⟩ := exists_torusMap F W hW hmap hμ hone
  obtain ⟨D, hD, hDN⟩ := exists_lieAlgebra_act_eq F N hnat hN
  have hwt : ∀ (Y : C) (a : X), FDComod.weightSpace φ (comoduleObj F Y) a = W Y a := fun Y a =>
    FDComod.weightSpace_eq_of_isInternal φ (comoduleObj F Y) (W Y) (hW Y)
      (fun c v hv => hφ Y c v hv) a
  -- the highest weight data on the coend
  have hαl : LinearIndependent ℤ fun i : b.support => R.root i := b.linearIndepOn_root
  have hcl : LinearIndependent ℤ fun i : b.support => R.coroot' i :=
    b.linearIndepOn_coroot.linearIndependent.map' R.flip.toLinearMap
      (LinearMap.ker_eq_bot.2 R.flip.toPerfPair.injective)
  have hC : ∀ x ∈ AddSubmonoid.closure (R.root '' b.support),
      -x ∈ AddSubmonoid.closure (R.root '' b.support) → x = 0 := by
    rw [Set.image_eq_range]
    exact fun x hx hx' => eq_zero_of_mem_closure_of_neg_mem hαl hx hx'
  have := toComodule_isEquivalence F
  let L : X → FDComod k (CoendCoalgebra F) := fun μ => comoduleObj F (IC μ)
  have hss : ∀ M : FDComod k (CoendCoalgebra F), FDComod.IsActSemisimple M :=
    isActSemisimple_of_splitMono hsplit
  have hsimple : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → Simple (L μ) := fun μ hμ => by
    have := hIC μ hμ
    exact CategoryTheory.simple_obj (toComodule F) (IC μ)
  have hallA : ∀ Z : FDComod k (CoendCoalgebra F), Simple Z →
      ∃ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) ∧ Nonempty (Z ≅ L μ) := fun Z hZ => by
    let e := (toComodule F).objObjPreimageIso Z
    have : Simple ((toComodule F).obj ((toComodule F).objPreimage Z)) := Simple.of_iso e
    have := (CategoryTheory.simple_obj_iff (toComodule F) _).1 this
    obtain ⟨μ, hμ, ⟨e'⟩⟩ := hall ((toComodule F).objPreimage Z) this
    exact ⟨μ, hμ, ⟨e.symm ≪≫ (toComodule F).mapIso e'⟩⟩
  have htopA : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) →
      FDComod.weightSpace φ (L μ) μ ≠ ⊥ := fun μ hμ => by
    rw [hwt]
    exact htop μ hμ
  have hleA : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → ∀ χ,
      FDComod.weightSpace φ (L μ) χ ≠ ⊥ →
        μ - χ ∈ AddSubmonoid.closure (R.root '' b.support) := fun μ hμ χ h =>
    hle μ hμ χ (by rwa [hwt] at h)
  have hzero : FDComod.coeffSpan (L 0) ≤ Submodule.span k {1} :=
    coeffSpan_top_zero_le φ hC (D := {μ | ∀ i : b.support, 0 ≤ R.coroot' i μ}) htopA hleA hallA
  have hft : Algebra.FiniteType k (CoendCoalgebra F) :=
    finiteType_of_highestWeights hss hallA hzero fun μ ν hμ hν =>
      exists_injective_hom_tensorObj φ hC (D := {μ | ∀ i : b.support, 0 ≤ R.coroot' i μ}) htopA
        hleA hallA hss hμ hν
  -- the same on a small model
  obtain ⟨H, _, _, ⟨u⟩⟩ := exists_small_model k (CoendCoalgebra F)
  let f : CoendCoalgebra F →ₗc[k] H := (u.symm : CoendCoalgebra F →ₐc[k] H).toCoalgHom
  have hf : Function.Bijective f := u.symm.bijective
  let φH : H →ₐc[k] AddMonoidAlgebra k X := φ.comp (u : H →ₐc[k] CoendCoalgebra F)
  let K := FDComod.corestrict f
  have : K.IsEquivalence := FDComod.isEquivalence_corestrict f hf
  let LH : X → FDComod k H := fun μ => K.obj (L μ)
  have hwH : ∀ (M : FDComod k (CoendCoalgebra F)) (a : X),
      FDComod.weightSpace φH (K.obj M) a = FDComod.weightSpace φ M a := fun M a =>
    SetLike.ext fun v => by
      refine Iff.trans FDComod.mem_weightSpace (Iff.trans ?_ FDComod.mem_weightSpace.symm)
      change φH.toCoalgHom.toLinearMap.lTensor M (f.toLinearMap.lTensor M (M.coact v)) = _ ↔ _
      rw [← LinearMap.lTensor_comp_apply,
        show φH.toCoalgHom.toLinearMap ∘ₗ f.toLinearMap = φ.toCoalgHom.toLinearMap from
          LinearMap.ext fun a => congrArg φ (u.apply_symm_apply a)]
      rfl
  have hssH : ∀ M : FDComod k H, FDComod.IsActSemisimple M := fun M => by
    let e := K.objObjPreimageIso M
    exact (FDComod.isActSemisimple_corestrictObj f hf (hss _)).of_surjective e.hom
      ((FDComod.isIso_iff_bijective_toLinearMap e.hom).1 inferInstance)
  have hsimpleH : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → Simple (LH μ) := fun μ hμ => by
    have := hsimple μ hμ
    exact FDComod.simple_corestrictObj f hf (L μ)
  have hallH : ∀ Z : FDComod k H, Simple Z →
      ∃ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) ∧ Nonempty (Z ≅ LH μ) := fun Z hZ => by
    let e := K.objObjPreimageIso Z
    have : Simple (K.obj (K.objPreimage Z)) := Simple.of_iso e
    have := (CategoryTheory.simple_obj_iff K _).1 this
    obtain ⟨μ, hμ, ⟨e'⟩⟩ := hallA (K.objPreimage Z) this
    exact ⟨μ, hμ, ⟨e.symm ≪≫ K.mapIso e'⟩⟩
  have htopH : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) →
      FDComod.weightSpace φH (LH μ) μ ≠ ⊥ := fun μ hμ => by
    rw [hwH]
    exact htopA μ hμ
  have hleH : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → ∀ χ,
      FDComod.weightSpace φH (LH μ) χ ≠ ⊥ →
        μ - χ ∈ AddSubmonoid.closure (R.root '' b.support) := fun μ hμ χ h =>
    hleA μ hμ χ (by rwa [hwH] at h)
  have hzeroH : FDComod.coeffSpan (LH 0) ≤ Submodule.span k {1} :=
    coeffSpan_top_zero_le φH hC (D := {μ | ∀ i : b.support, 0 ≤ R.coroot' i μ}) htopH hleH hallH
  have haddH := fun μ ν hμ hν => exists_injective_hom_tensorObj φH hC
    (D := {μ | ∀ i : b.support, 0 ≤ R.coroot' i μ}) htopH hleH hallH hssH
    (μ := μ) (ν := ν) hμ hν
  have hftH : Algebra.FiniteType k H := finiteType_of_highestWeights hssH hallH hzeroH haddH
  have hconn : ConnectedSpace (PrimeSpectrum H) :=
    connectedSpace_of_highestWeights φH hssH hallH hzeroH htopH
  obtain ⟨hredH, hsurj, hmax⟩ := isReductive_and_minimal_isTorus_of_highestWeights φH
    (α := fun i : b.support => R.root i) hαl hcl hssH hsimpleH hallH htopH
    (by rwa [Set.image_eq_range] at hleH)
  obtain ⟨ι₁, _, R₁, -, _, ⟨F₁⟩⟩ := hredH.exists_rootDecomposition hsurj
    fun ξ hξ => IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero hsurj hmax hredH hξ
  -- the element of degree two
  let ξ : PointDerivation k H := PointDerivation.mk
    (WithConv.ofConv D ∘ₗ (u : H →ₐc[k] CoendCoalgebra F).toCoalgHom.toLinearMap) fun x y => by
      change D.ofConv (u (x * y)) = _
      rw [map_mul]
      refine (hD (u x) (u y)).trans ?_
      rw [CoalgHomClass.counit_comp_apply u x, CoalgHomClass.counit_comp_apply u y]
      rfl
  have hξact : ∀ (Y : C) (v : F.obj Y),
      (K.obj (comoduleObj F Y)).lieAction ξ v = N Y v := fun Y v => by
    refine Eq.trans ?_ (hDN Y v)
    rw [FDComod.lieAction_apply]
    change FDComod.act _ (FDComod.corestrictObj f (comoduleObj F Y)) v = _
    rw [FDComod.act_corestrictObj]
    exact congrArg (fun ψ => FDComod.act ψ (comoduleObj F Y) v)
      (LinearMap.ext fun a => congrArg D.ofConv (u.apply_symm_apply a))
  have hξdeg : ∀ (M : FDComod k H) (χ : X), ∀ v ∈ FDComod.weightSpace φH M χ,
      M.lieAction ξ v ∈ ⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φH M ψ := by
    intro M χ v hv
    let e := K.objObjPreimageIso M
    let e₀ := (toComodule F).objObjPreimageIso (K.objPreimage M)
    let Y := (toComodule F).objPreimage (K.objPreimage M)
    let g : K.obj (comoduleObj F Y) ≅ M := K.mapIso e₀ ≪≫ e
    let T := FDComod.Hom.toLinearMap g.hom
    obtain ⟨v₀, rfl⟩ := ((FDComod.isIso_iff_bijective_toLinearMap g.hom).1 inferInstance).2 v
    have hv₀ : v₀ ∈ W Y χ := by
      have h := map_mem_weightSpace φH g.inv hv
      have hid := congrArg (fun q => FDComod.Hom.toLinearMap q v₀) g.hom_inv_id
      simp only [FDComod.toLinearMap_comp, FDComod.toLinearMap_id, LinearMap.comp_apply,
        LinearMap.id_apply] at hid
      rw [hid, hwH, hwt] at h
      exact h
    have hcomm : M.lieAction ξ (T v₀) = T ((K.obj (comoduleObj F Y)).lieAction ξ v₀) :=
      (FDComod.lieAction_comm_of_mem_homSubmodule _ _ g.hom.2 ξ v₀).symm
    refine (congrArg (· ∈ _) (hcomm.trans (congrArg T (hξact Y v₀)))).mpr ?_
    have hle' : (⨆ (c : X) (_ : deg c = deg χ + 2), W Y c) ≤ Submodule.comap T
        (⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φH M ψ) :=
      iSup₂_le fun c hc x hx => by
        refine Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc ?_)
        refine map_mem_weightSpace φH g.hom ?_
        rw [hwH, hwt]
        exact hx
    exact hle' (hNdeg Y χ v₀ hv₀)
  obtain ⟨e, he0, he, hξsum⟩ := exists_simple_components φH F₁
    (α := fun i : b.support => R.root i) (c := fun i : b.support => R.coroot' i) hαl hcl htopH
    (by rwa [Set.image_eq_range] at hleH) ξ deg hdeg hξdeg fun i => by
      obtain ⟨Y, a, v, hv, hne⟩ := hne i
      refine ⟨K.obj (comoduleObj F Y), a, v, by rw [hwH, hwt]; exact hv, ?_⟩
      rw [hξact]
      have hproj : ∀ x : F.obj Y, FDComod.act (FDComod.weightFunctional φH (a + R.root i))
          (K.obj (comoduleObj F Y)) x = gradingProj (W Y) (hW Y) (a + R.root i) x := by
        refine LinearMap.congr_fun (f := FDComod.act (FDComod.weightFunctional φH _)
          (K.obj (comoduleObj F Y))) (CategoryTheory.FibreFunctor.ext_of_isInternal (hW Y)
            fun c x hx => ?_)
        refine Eq.trans ?_ (gradingProj_of_mem (W Y) (hW Y) hx).symm
        exact FDComod.act_weightFunctional_eq φH (K.obj (comoduleObj F Y))
          (show x ∈ FDComod.weightSpace φH (K.obj (comoduleObj F Y)) c by
            rw [hwH, hwt]; exact hx) _
      exact fun h => hne ((hproj _).symm.trans h)
  obtain ⟨Φ, hΦt, hΦe⟩ := exists_bialgEquiv_of_highestWeights hB hR hssH hsimpleH hallH hzeroH
    haddH htopH hleH e he0 he
  refine ⟨φ, WithConv.ofConv D, Φ.trans u, hwt, hDN, hΦt, fun a => ?_⟩
  change PointDerivation.toForm k H ξ (Φ a) = _
  rw [hξsum]
  simp only [← hΦe, map_sum, LinearMap.sum_apply, PointDerivation.toForm_map]
  rfl

include hB hR hsplit hW hmap hμ hone hnat hN hdeg hNdeg hne hIC hall htop hle in
/-- The category is that of the representations of the pinned group, symmetrically and compatibly
with the weights, the derivation and the highest weights. -/
theorem exists_representations_equivalence :
    ∃ (S : FDComod k B ⥤ C) (_ : S.Monoidal) (β : S ⋙ F ≅ FDComod.forgetModule),
      S.IsEquivalence ∧ (∃ _ : S.Additive, S.Linear k) ∧ β.hom.IsMonoidal ∧
      (∀ V V', Functor.LaxMonoidal.μ S V V' ≫ S.map (FDComod.flip V V') =
        (β_ (S.obj V) (S.obj V')).hom ≫ Functor.LaxMonoidal.μ S V' V) ∧
      (∀ (V : FDComod k B) (a : X) (x : F.obj (S.obj V)),
        x ∈ W (S.obj V) a ↔ overEquiv F β V x ∈ FDComod.weightSpace P.torus V a) ∧
      (∀ (V : FDComod k B) (x : F.obj (S.obj V)), overEquiv F β V (N (S.obj V) x) =
        PointDerivation.differential V (∑ i : b.support, P.rootVector (R.root i))
          (overEquiv F β V x)) ∧
      ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → ∀ V : FDComod k B, Simple V →
        FDComod.weightSpace P.torus V μ ≠ ⊥ →
        (∀ χ, FDComod.weightSpace P.torus V χ ≠ ⊥ →
          μ - χ ∈ AddSubmonoid.closure (R.root '' b.support)) →
        Nonempty (S.obj V ≅ IC μ) := by
  classical
  obtain ⟨φ, l, Φ, hwt, hl, hΦt, hΦe⟩ := exists_bialgEquiv_coend F hB hR hsplit W hW hmap hμ
    hone N hnat hN deg hdeg hNdeg hne IC hIC hall htop hle
  obtain ⟨S, hS, β, hSe, hβ, hact⟩ :=
    exists_isEquivalence_act_eq F (Φ : B →ₐc[k] CoendCoalgebra F) Φ.bijective
  have hweight : ∀ (V : FDComod k B) (a : X) (x : F.obj (S.obj V)),
      x ∈ W (S.obj V) a ↔ overEquiv F β V x ∈ FDComod.weightSpace P.torus V a := by
    intro V a x
    have hproj : ∀ ψ : X, overEquiv F β V (FDComod.act (FDComod.weightFunctional φ ψ)
        (comoduleObj F (S.obj V)) x) =
        FDComod.act (FDComod.weightFunctional P.torus ψ) V (overEquiv F β V x) := fun ψ => by
      refine (hact V _ x).trans ?_
      congr 2
      exact LinearMap.ext fun g => congrArg (fun z : AddMonoidAlgebra k X => z.coeff ψ) (hΦt g)
    rw [← hwt]
    constructor
    · refine fun h => mem_weightSpace_of_act P.torus fun ψ => ?_
      rw [← hproj, FDComod.act_weightFunctional_eq φ _ h]
      rcases eq_or_ne a ψ with h' | h'
      · exact (congrArg _ (if_pos h')).trans (if_pos h').symm
      · exact ((congrArg _ (if_neg h')).trans (map_zero _)).trans (if_neg h').symm
    · refine fun h => mem_weightSpace_of_act φ fun ψ => (overEquiv F β V).injective ?_
      rw [hproj, FDComod.act_weightFunctional_eq P.torus V h]
      rcases eq_or_ne a ψ with h' | h'
      · exact (if_pos h').trans (congrArg _ (if_pos h')).symm
      · exact (if_neg h').trans ((congrArg _ (if_neg h')).trans (map_zero _)).symm
  refine ⟨S, hS, β, hSe, linear_of_iso β, hβ, μ_map_flip β, hweight, fun V x => ?_,
    fun μ hμ V hV hVtop hVle => ?_⟩
  · refine (congrArg (overEquiv F β V) (hl _ x).symm).trans ((hact V l x).trans ?_)
    rw [PointDerivation.differential_apply, FDComod.act_apply]
    exact congrArg (fun ψ => TensorProduct.rid k V (LinearMap.lTensor V ψ
      (V.coact (overEquiv F β V x)))) (LinearMap.ext hΦe)
  · have : Simple (S.obj V) := CategoryTheory.simple_obj S V
    obtain ⟨ν, hν, ⟨e⟩⟩ := hall (S.obj V) this
    have hiso : ∀ χ, W (IC ν) χ ≠ ⊥ ↔ FDComod.weightSpace P.torus V χ ≠ ⊥ := by
      intro χ
      simp only [Submodule.ne_bot_iff]
      constructor
      · rintro ⟨x, hx, hx0⟩
        refine ⟨_, (hweight V χ _).1 (hmap _ _ e.inv χ x hx), fun h => hx0 ?_⟩
        have h' := (LinearEquiv.map_eq_zero_iff _).1 h
        have hid := congrArg (fun q => (F.map q).hom x) e.inv_hom_id
        simp only [F.map_comp, F.map_id] at hid
        exact hid.symm.trans ((congrArg (F.map e.hom).hom h').trans (map_zero _))
      · rintro ⟨y, hy, hy0⟩
        refine ⟨_, hmap _ _ e.hom χ ((overEquiv F β V).symm y) ((hweight V χ _).2
          (by rwa [LinearEquiv.apply_symm_apply])), fun h => hy0 ?_⟩
        have hid := congrArg (fun q => (F.map q).hom ((overEquiv F β V).symm y)) e.hom_inv_id
        simp only [F.map_comp, F.map_id] at hid
        exact (LinearEquiv.map_eq_zero_iff (overEquiv F β V).symm).1
          (hid.symm.trans ((congrArg (F.map e.inv).hom h).trans (map_zero _)))
    have h1 : μ - ν ∈ AddSubmonoid.closure (R.root '' b.support) :=
      hVle ν ((hiso ν).1 (htop ν hν))
    have h2 : ν - μ ∈ AddSubmonoid.closure (R.root '' b.support) :=
      hle ν hν μ ((hiso μ).2 hVtop)
    obtain rfl : ν = μ := by
      rw [Set.image_eq_range] at h1 h2
      exact eq_of_sub_eq_zero (eq_zero_of_mem_closure_of_neg_mem b.linearIndepOn_root h2
        (by rwa [neg_sub]))
    exact ⟨e⟩

omit [RightRigidCategory C] in
include hB hR hW hmap hμ hone hnat hN in
/-- Two such equivalences are related by exactly one monoidal isomorphism compatible with their
comparisons with the forgetful functor. -/
theorem existsUnique_representations_iso {S S' : FDComod k B ⥤ C} [S.Monoidal] [S'.Monoidal]
    [S.IsEquivalence] [S'.IsEquivalence]
    (β : S ⋙ F ≅ FDComod.forgetModule) [β.hom.IsMonoidal]
    (β' : S' ⋙ F ≅ FDComod.forgetModule) [β'.hom.IsMonoidal]
    (hwt : ∀ (V : FDComod k B) (a : X), ∀ x ∈ W (S.obj V) a,
      overEquiv F β V x ∈ FDComod.weightSpace P.torus V a)
    (hwt' : ∀ (V : FDComod k B) (a : X), ∀ x ∈ W (S'.obj V) a,
      overEquiv F β' V x ∈ FDComod.weightSpace P.torus V a)
    (he : ∀ (V : FDComod k B) (x : F.obj (S.obj V)), overEquiv F β V (N (S.obj V) x) =
      PointDerivation.differential V (∑ i : b.support, P.rootVector (R.root i))
        (overEquiv F β V x))
    (he' : ∀ (V : FDComod k B) (x : F.obj (S'.obj V)), overEquiv F β' V (N (S'.obj V) x) =
      PointDerivation.differential V (∑ i : b.support, P.rootVector (R.root i))
        (overEquiv F β' V x)) :
    ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧ Functor.whiskerRight θ.hom F ≫ β'.hom = β.hom := by
  obtain ⟨φ, hφ⟩ := exists_torusMap F W hW hmap hμ hone
  obtain ⟨D, -, hDN⟩ := exists_lieAlgebra_act_eq F N hnat hN
  refine existsUnique_iso_of_weight_of_act F β β' W hW φ hφ P.torus hwt hwt'
    (WithConv.ofConv D) (PointDerivation.toForm k B (∑ i : b.support, P.rootVector (R.root i)))
    (fun V x => (congrArg (overEquiv F β V) (hDN _ x)).trans (he V x))
    (fun V x => (congrArg (overEquiv F β' V) (hDN _ x)).trans (he' V x)) fun g hg hξ a => ?_
  have hid := eq_id_of_map_sum_rootVector hB hR (g : B →ₐc[k] B) hg
    (PointDerivation.ext fun z => (PointDerivation.toForm_map _ _ _).trans (hξ z))
  exact DFunLike.congr_fun hid a

end SatakeCategory
