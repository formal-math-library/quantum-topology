import Canon.Other.Proofs.Algebra.MoritaBicategory.AlgHomComp
import Canon.Other.Proofs.Algebra.MoritaBicategory.Tensor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Bimodules of algebra maps

A bimodule isomorphic to that of an algebra map has a distinguished element, the image of `1`, and
a bimodule map out of it is determined by the value there. An algebra isomorphism gives an adjoint
equivalence, and a bimodule transported along two algebra maps gives an invertible square.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A A' B B' C C' : Alg2 k}

/-- A composite of two bimodules of algebra maps is one of the composite map. -/
noncomputable def compToAlgHom {f : A ⟶ B} {g : B ⟶ C} {h : A →ₐ[k] B} {h' : B →ₐ[k] C}
    (i : f ≅ ofAlgHom h) (j : g ≅ ofAlgHom h') : f ≫ g ≅ ofAlgHom (h'.comp h) :=
  whiskerRightIso i g ≪≫ whiskerLeftIso (ofAlgHom h) j ≪≫ ofAlgHomComp h h'

/-- Bimodules of equal algebra maps are isomorphic, through the identifications. -/
noncomputable def cellOfAlgHom {f g : A ⟶ B} {h h' : A →ₐ[k] B} (i : f ≅ ofAlgHom h)
    (j : g ≅ ofAlgHom h') (e : h = h') : f ≅ g :=
  i ≪≫ eqToIso (congrArg ofAlgHom e) ≪≫ j.symm

/-- An identification of a bimodule with the bimodule of an algebra map. -/
class AlgHomRep (M : A ⟶ B) where
  /-- The algebra map. -/
  hom : A →ₐ[k] B
  /-- The identification. -/
  iso : M ≅ ofAlgHom hom

/-- The unit of the target algebra, in the bimodule of an algebra map. -/
noncomputable def onePt (h : A →ₐ[k] B) : space (ofAlgHom h) := (1 : B)

/-- The element of a bimodule corresponding to the unit under its identification with the bimodule
of an algebra map. -/
noncomputable def pt (M : A ⟶ B) [AlgHomRep M] : space M :=
  app (AlgHomRep.iso (M := M)).inv (onePt (AlgHomRep.hom M))

/-- The unit generates the bimodule of an algebra map on the left. -/
lemma exists_lact_onePt (h : A →ₐ[k] B) (y : space (ofAlgHom h)) :
    ∃ b, lact (ofAlgHom h) b (onePt h) = y :=
  ⟨y, mul_one (M := (B : Type u)) y⟩

/-- Right multiplication of the unit is left multiplication by the image. -/
lemma ract_onePt (h : A →ₐ[k] B) (a : A) :
    ract (ofAlgHom h) (onePt h) a = lact (ofAlgHom h) (h a) (onePt h) :=
  (one_mul (M := (B : Type u)) (h a)).trans (mul_one (M := (B : Type u)) (h a)).symm

/-- The inverse of composing bimodules of algebra maps sends the unit to the tensor of units. -/
lemma app_ofAlgHomComp_inv (h₁ : A →ₐ[k] B) (h₂ : B →ₐ[k] C) :
    app (ofAlgHomComp h₁ h₂).inv (onePt (h₂.comp h₁)) =
      cmk (ofAlgHom h₁) (ofAlgHom h₂) (onePt h₂) (onePt h₁) :=
  rfl

noncomputable instance algHomRepOfAlgHom (h : A →ₐ[k] B) : AlgHomRep (ofAlgHom h) :=
  ⟨h, Iso.refl _⟩

noncomputable instance algHomRepId (A : Alg2 k) : AlgHomRep (𝟙 A) :=
  ⟨AlgHom.id k A, ofAlgHomId.symm⟩

noncomputable instance algHomRepComp (f : A ⟶ B) (g : B ⟶ C) [AlgHomRep f] [AlgHomRep g] :
    AlgHomRep (f ≫ g) :=
  ⟨(AlgHomRep.hom g).comp (AlgHomRep.hom f), compToAlgHom AlgHomRep.iso AlgHomRep.iso⟩

/-- The tensor product of the bimodules of two algebra maps is the bimodule of their tensor
product. -/
noncomputable def tensorOfAlgHom (h : A →ₐ[k] B) (h' : A' →ₐ[k] B') :
    tensorBimodule (ofAlgHom h) (ofAlgHom h') ≅
      ofAlgHom (A := tensorAlg A A') (B := tensorAlg B B') (Algebra.TensorProduct.map h h') :=
  isoMk (M := tensorBimodule (ofAlgHom h) (ofAlgHom h'))
    (N := ofAlgHom (A := tensorAlg A A') (B := tensorAlg B B') (Algebra.TensorProduct.map h h'))
    (LinearEquiv.refl k (B ⊗[k] B'))
    (fun b x => LinearMap.congr_fun₂ (f := lact (tensorBimodule (ofAlgHom h) (ofAlgHom h')))
      (g := lact (ofAlgHom (A := tensorAlg A A') (B := tensorAlg B B')
        (Algebra.TensorProduct.map h h')))
      (tensor_ext₄ fun (p : B) (q : B') (r : B) (s : B') =>
        (Algebra.TensorProduct.tmul_mul_tmul (R := k) (A := (B : Type u)) (B := (B' : Type u))
          p r q s).symm) b x)
    (fun x a => LinearMap.congr_fun₂ (f := ract (tensorBimodule (ofAlgHom h) (ofAlgHom h')))
      (g := ract (ofAlgHom (A := tensorAlg A A') (B := tensorAlg B B')
        (Algebra.TensorProduct.map h h')))
      (tensor_ext₄ fun (p : B) (q : B') (r : A) (s : A') =>
        (Algebra.TensorProduct.tmul_mul_tmul (R := k) (A := (B : Type u)) (B := (B' : Type u))
          p (h r) q (h' s)).symm) x a)

/-- A tensor product of two bimodules of algebra maps is one of the tensor product of the maps. -/
noncomputable def tensorToAlgHom {f : A ⟶ B} {g : A' ⟶ B'} {h : A →ₐ[k] B} {h' : A' →ₐ[k] B'}
    (i : f ≅ ofAlgHom h) (j : g ≅ ofAlgHom h') :
    tensorBimodule f g ≅
      ofAlgHom (A := tensorAlg A A') (B := tensorAlg B B') (Algebra.TensorProduct.map h h') :=
  tensorPseudofunctor.map₂Iso (a := (A, A')) (b := (B, B')) (Iso.prod i j) ≪≫ tensorOfAlgHom h h'

noncomputable instance algHomRepTensor (f : A ⟶ B) (g : A' ⟶ B') [AlgHomRep f] [AlgHomRep g] :
    AlgHomRep (tensorBimodule f g) :=
  ⟨Algebra.TensorProduct.map (AlgHomRep.hom f) (AlgHomRep.hom g),
    tensorToAlgHom AlgHomRep.iso AlgHomRep.iso⟩

/-- The distinguished element of the bimodule of an algebra map is the unit. -/
lemma pt_ofAlgHom (h : A →ₐ[k] B) : pt (ofAlgHom h) = (1 : B) :=
  rfl

/-- The distinguished element of a composite is the tensor product of the distinguished ones. -/
lemma pt_comp (f : A ⟶ B) (g : B ⟶ C) [AlgHomRep f] [AlgHomRep g] :
    pt (f ≫ g) = cmk f g (pt g) (pt f) := by
  have h := app_ofAlgHomComp_inv (AlgHomRep.hom f) (AlgHomRep.hom g)
  show app (whiskerRightIso (AlgHomRep.iso (M := f)) g).inv
    (app (whiskerLeftIso (ofAlgHom (AlgHomRep.hom f)) (AlgHomRep.iso (M := g))).inv
      (app (ofAlgHomComp (AlgHomRep.hom f) (AlgHomRep.hom g)).inv
        (onePt ((AlgHomRep.hom g).comp (AlgHomRep.hom f))))) = _
  rw [h, whiskerLeftIso_inv, whiskerRightIso_inv, app_whiskerLeft_cmk, app_whiskerRight_cmk]
  rfl

/-- The distinguished element of a tensor product is the tensor product of the distinguished
ones. -/
lemma pt_tensorBimodule (f : A ⟶ B) (g : A' ⟶ B') [AlgHomRep f] [AlgHomRep g] :
    pt (tensorBimodule f g) = tmk f g (pt f) (pt g) :=
  rfl

/-- The distinguished element generates the bimodule of an algebra map on the left. -/
lemma exists_lact_pt (M : A ⟶ B) [AlgHomRep M] (x : space M) : ∃ b, lact M b (pt M) = x := by
  obtain ⟨b, hb⟩ := exists_lact_onePt (AlgHomRep.hom M) (app (AlgHomRep.iso (M := M)).hom x)
  refine ⟨b, ?_⟩
  rw [pt, ← app_lact, hb, ← app_comp, Iso.hom_inv_id, app_id]

/-- Bimodule maps out of the bimodule of an algebra map agree if they agree on the distinguished
element. -/
lemma hom₂_ext_pt {M N : A ⟶ B} [AlgHomRep M] {φ ψ : M ⟶ N} (h : app φ (pt M) = app ψ (pt M)) :
    φ = ψ :=
  hom₂_ext fun x => by
    obtain ⟨b, rfl⟩ := exists_lact_pt M x
    rw [app_lact, app_lact, h]

/-- A bimodule map between bimodules of algebra maps preserves the distinguished elements. -/
class PreservesPt {M N : A ⟶ B} [AlgHomRep M] [AlgHomRep N] (φ : M ⟶ N) : Prop where
  /-- The value at the distinguished element. -/
  app_pt : app φ (pt M) = pt N

/-- Two maps preserving the distinguished elements are equal. -/
lemma eq_of_preservesPt {M N : A ⟶ B} [AlgHomRep M] [AlgHomRep N] (φ ψ : M ⟶ N) [PreservesPt φ]
    [PreservesPt ψ] : φ = ψ :=
  hom₂_ext_pt ((PreservesPt.app_pt (φ := φ)).trans (PreservesPt.app_pt (φ := ψ)).symm)

section

variable {L M N : A ⟶ B} [AlgHomRep L] [AlgHomRep M] [AlgHomRep N]

instance preservesPtId : PreservesPt (𝟙 M) := ⟨rfl⟩

instance preservesPtComp (φ : L ⟶ M) (ψ : M ⟶ N) [PreservesPt φ] [PreservesPt ψ] :
    PreservesPt (φ ≫ ψ) :=
  ⟨by rw [app_comp, PreservesPt.app_pt, PreservesPt.app_pt]⟩

instance preservesPtInv (e : M ≅ N) [PreservesPt e.hom] : PreservesPt e.inv :=
  ⟨by rw [← PreservesPt.app_pt (φ := e.hom), ← app_comp, Iso.hom_inv_id, app_id]⟩

instance preservesPtTransHom (e : L ≅ M) (e' : M ≅ N) [PreservesPt e.hom] [PreservesPt e'.hom] :
    PreservesPt (e ≪≫ e').hom :=
  preservesPtComp e.hom e'.hom

instance preservesPtSymmHom (e : M ≅ N) [PreservesPt e.hom] : PreservesPt e.symm.hom :=
  preservesPtInv e

instance preservesPtRefl : PreservesPt (Iso.refl M).hom := preservesPtId

end

section

variable {f f' : A ⟶ B} {g g' : B ⟶ C} [AlgHomRep f] [AlgHomRep f'] [AlgHomRep g] [AlgHomRep g']

instance preservesPtWhiskerLeft (η : g ⟶ g') [PreservesPt η] : PreservesPt (f ◁ η) :=
  ⟨by rw [pt_comp, pt_comp, app_whiskerLeft_cmk, PreservesPt.app_pt]⟩

instance preservesPtWhiskerRight (η : f ⟶ f') [PreservesPt η] : PreservesPt (η ▷ g) :=
  ⟨by rw [pt_comp, pt_comp, app_whiskerRight_cmk, PreservesPt.app_pt]⟩

instance preservesPtWhiskerLeftIso (e : g ≅ g') [PreservesPt e.hom] :
    PreservesPt (whiskerLeftIso f e).hom :=
  preservesPtWhiskerLeft e.hom

instance preservesPtWhiskerRightIso (e : f ≅ f') [PreservesPt e.hom] :
    PreservesPt (whiskerRightIso e g).hom :=
  preservesPtWhiskerRight e.hom

instance preservesPtLeftUnitor : PreservesPt (λ_ f).hom :=
  ⟨by rw [pt_comp]; exact (app_leftUnitor_hom_cmk f (pt f) (1 : A)).trans (ract_one f _)⟩

instance preservesPtRightUnitor : PreservesPt (ρ_ f).hom :=
  ⟨by rw [pt_comp]; exact (app_rightUnitor_hom_cmk f (1 : B) (pt f)).trans (lact_one f _)⟩

instance preservesPtAssociator {D : Alg2 k} (h : C ⟶ D) [AlgHomRep h] :
    PreservesPt (α_ f g h).hom :=
  ⟨by simp only [pt_comp, app_associator_hom_cmk]⟩

end

section

variable {f f₁ : A ⟶ B} {g g₁ : A' ⟶ B'} [AlgHomRep f] [AlgHomRep f₁] [AlgHomRep g]
  [AlgHomRep g₁]

instance preservesPtTensorMap (η : f ⟶ f₁) (θ : g ⟶ g₁) [PreservesPt η] [PreservesPt θ] :
    PreservesPt (tensorMap η θ) :=
  ⟨by rw [pt_tensorBimodule, pt_tensorBimodule, app_tensorMap_tmk, PreservesPt.app_pt,
    PreservesPt.app_pt]⟩

instance preservesPtTensorId : PreservesPt (tensorIdIso A A').hom := ⟨rfl⟩

instance preservesPtInterchange (f' : B ⟶ C) (g' : B' ⟶ C') [AlgHomRep f'] [AlgHomRep g'] :
    PreservesPt (interchange f f' g g').hom :=
  ⟨by simp only [pt_tensorBimodule, pt_comp, app_interchange_hom]⟩

end

section

variable {h h' : A →ₐ[k] B}

instance preservesPtOfAlgHomId (A : Alg2 k) : PreservesPt (ofAlgHomId (A := A)).hom :=
  ⟨rfl⟩

instance preservesPtOfAlgHomComp (h₁ : A →ₐ[k] B) (h₂ : B →ₐ[k] C) :
    PreservesPt (ofAlgHomComp h₁ h₂).hom :=
  ⟨by
    have e : app (ofAlgHomComp h₁ h₂).inv (pt (ofAlgHom (h₂.comp h₁))) =
        pt (ofAlgHom h₁ ≫ ofAlgHom h₂) :=
      (app_ofAlgHomComp_inv h₁ h₂).trans (pt_comp (ofAlgHom h₁) (ofAlgHom h₂)).symm
    rw [← e, ← app_comp, Iso.inv_hom_id, app_id]⟩

instance preservesPtCompToAlgHom {f : A ⟶ B} {g : B ⟶ C} [AlgHomRep f] [AlgHomRep g]
    {h' : B →ₐ[k] C} (i : f ≅ ofAlgHom h) (j : g ≅ ofAlgHom h') [PreservesPt i.hom]
    [PreservesPt j.hom] : PreservesPt (compToAlgHom i j).hom :=
  preservesPtTransHom _ _

instance preservesPtTensorToAlgHom {f : A ⟶ B} {g : A' ⟶ B'} [AlgHomRep f] [AlgHomRep g]
    {h' : A' →ₐ[k] B'} (i : f ≅ ofAlgHom h) (j : g ≅ ofAlgHom h') [PreservesPt i.hom]
    [PreservesPt j.hom] : PreservesPt (tensorToAlgHom i j).hom :=
  ⟨by
    show app (tensorOfAlgHom h h').hom
      (app (tensorMap i.hom j.hom) (pt (tensorBimodule f g))) = _
    rw [(preservesPtTensorMap i.hom j.hom).app_pt]
    rfl⟩

instance preservesPtCellOfAlgHom {f g : A ⟶ B} [AlgHomRep f] [AlgHomRep g] (i : f ≅ ofAlgHom h)
    (j : g ≅ ofAlgHom h') [PreservesPt i.hom] [PreservesPt j.hom] (e : h = h') :
    PreservesPt (cellOfAlgHom i j e).hom :=
  ⟨by
    subst e
    show app j.inv (app i.hom (pt f)) = pt g
    rw [PreservesPt.app_pt]
    exact PreservesPt.app_pt (φ := j.inv)⟩

end

/-- The adjoint equivalence of an algebra isomorphism. -/
noncomputable def ofAlgEquiv (e : A ≃ₐ[k] B) : A ≌ B where
  hom := ofAlgHom e.toAlgHom
  inv := ofAlgHom e.symm.toAlgHom
  unit := cellOfAlgHom (f := 𝟙 A) (g := ofAlgHom e.toAlgHom ≫ ofAlgHom e.symm.toAlgHom)
    ofAlgHomId.symm (compToAlgHom (Iso.refl _) (Iso.refl _))
    (AlgHom.ext fun a => (e.symm_apply_apply a).symm)
  counit := cellOfAlgHom (f := ofAlgHom e.symm.toAlgHom ≫ ofAlgHom e.toAlgHom) (g := 𝟙 B)
    (compToAlgHom (Iso.refl _) (Iso.refl _)) ofAlgHomId.symm
    (AlgHom.ext fun b => e.apply_symm_apply b)
  left_triangle := by
    ext1
    simp only [leftZigzagIso, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso]
    exact eq_of_preservesPt _ _

noncomputable instance algHomRepOfAlgEquivHom (e : A ≃ₐ[k] B) : AlgHomRep (ofAlgEquiv e).hom :=
  algHomRepOfAlgHom e.toAlgHom

noncomputable instance algHomRepOfAlgEquivInv (e : A ≃ₐ[k] B) : AlgHomRep (ofAlgEquiv e).inv :=
  algHomRepOfAlgHom e.symm.toAlgHom

instance preservesPtOfAlgEquivUnit (e : A ≃ₐ[k] B) : PreservesPt (ofAlgEquiv e).unit.hom :=
  preservesPtCellOfAlgHom (f := 𝟙 A) (g := ofAlgHom e.toAlgHom ≫ ofAlgHom e.symm.toAlgHom)
    ofAlgHomId.symm (compToAlgHom (Iso.refl _) (Iso.refl _))
    (AlgHom.ext fun a => (e.symm_apply_apply a).symm)

instance preservesPtOfAlgEquivCounit (e : A ≃ₐ[k] B) : PreservesPt (ofAlgEquiv e).counit.hom :=
  preservesPtCellOfAlgHom (f := ofAlgHom e.symm.toAlgHom ≫ ofAlgHom e.toAlgHom) (g := 𝟙 B)
    (compToAlgHom (Iso.refl _) (Iso.refl _)) ofAlgHomId.symm
    (AlgHom.ext fun b => e.apply_symm_apply b)

/-- An algebra map hit by every element: the property of the maps underlying equivalences. -/
class IsSurjectiveRep (M : A ⟶ B) [AlgHomRep M] : Prop where
  /-- The algebra map is surjective. -/
  surjective : Function.Surjective (AlgHomRep.hom M)

instance isSurjectiveRepOfAlgEquiv (e : A ≃ₐ[k] B) : IsSurjectiveRep (ofAlgHom e.toAlgHom) :=
  ⟨e.surjective⟩

instance isSurjectiveRepId (A : Alg2 k) : IsSurjectiveRep (𝟙 A) :=
  ⟨Function.surjective_id⟩

instance isSurjectiveRepComp (f : A ⟶ B) (g : B ⟶ C) [AlgHomRep f] [AlgHomRep g]
    [IsSurjectiveRep f] [IsSurjectiveRep g] : IsSurjectiveRep (f ≫ g) :=
  ⟨(IsSurjectiveRep.surjective (M := g)).comp (IsSurjectiveRep.surjective (M := f))⟩

instance isSurjectiveRepTensor (f : A ⟶ B) (g : A' ⟶ B') [AlgHomRep f] [AlgHomRep g]
    [IsSurjectiveRep f] [IsSurjectiveRep g] : IsSurjectiveRep (tensorBimodule f g) :=
  ⟨TensorProduct.map_surjective (IsSurjectiveRep.surjective (M := f))
    (IsSurjectiveRep.surjective (M := g))⟩

/-- The distinguished element carries the right action to the left one. -/
lemma ract_pt (M : A ⟶ B) [AlgHomRep M] (a : A) :
    ract M (pt M) a = lact M (AlgHomRep.hom M a) (pt M) := by
  rw [pt, ← app_ract, ← app_lact, ract_onePt]

/-- A bimodule map out of a composite with a surjective algebra map is determined on the pure
tensors with the distinguished element. -/
lemma hom₂_ext_cmk_pt {f : A ⟶ B} {v : B ⟶ C} [AlgHomRep v] [IsSurjectiveRep v] {N : A ⟶ C}
    {φ ψ : f ≫ v ⟶ N} (h : ∀ m, app φ (cmk f v (pt v) m) = app ψ (cmk f v (pt v) m)) :
    φ = ψ :=
  hom₂_ext fun x => LinearMap.congr_fun (f := app φ) (g := app ψ) (cmk_ext f v fun y m => by
    obtain ⟨c, rfl⟩ := exists_lact_pt v y
    obtain ⟨b, rfl⟩ := IsSurjectiveRep.surjective (M := v) c
    rw [← ract_pt, cmk_ract, h]) x

section Square

variable (f : A ⟶ B) (g : A' ⟶ B') (p : A →ₐ[k] A') (q : B ≃ₐ[k] B')
  (φ : space f ≃ₗ[k] space g) (hl : ∀ b m, φ (lact f b m) = lact g (q b) (φ m))
  (hr : ∀ m a, φ (ract f m a) = ract g (φ m) (p a))

/-- The forward map of a transport square. -/
noncomputable def twistSquareHom :
    space (f ≫ ofAlgHom q.toAlgHom) →ₗ[k] space (ofAlgHom p ≫ g) :=
  cdesc (f := f) (g := ofAlgHom q.toAlgHom)
    (((lact g).compl₂ φ.toLinearMap).compr₂ ((cmk (ofAlgHom p) g).flip (onePt p)))
    (fun (y : B') b m => congrArg (fun z => cmk (ofAlgHom p) g z (onePt p))
      ((lact_mul g y (q b) (φ m)).trans (congrArg (lact g y) (hl b m).symm)))

/-- The backward map of a transport square. -/
noncomputable def twistSquareInv :
    space (ofAlgHom p ≫ g) →ₗ[k] space (f ≫ ofAlgHom q.toAlgHom) :=
  cdesc (f := ofAlgHom p) (g := g)
    ((ract g).compr₂ ((cmk f (ofAlgHom q.toAlgHom) (onePt q.toAlgHom)).comp φ.symm.toLinearMap))
    (fun n a (x : A') => congrArg (fun z => cmk f (ofAlgHom q.toAlgHom) (onePt q.toAlgHom)
        (φ.symm z))
      (ract_mul g n a x).symm)

/-- The forward map of a transport square on a pure tensor. -/
lemma twistSquareHom_cmk (y : B') (m : space f) :
    twistSquareHom f g p q φ hl (cmk f (ofAlgHom q.toAlgHom) y m) =
      cmk (ofAlgHom p) g (lact g y (φ m)) (onePt p) :=
  cdesc_cmk f (ofAlgHom q.toAlgHom) _ _ y m

/-- The backward map of a transport square on a pure tensor. -/
lemma twistSquareInv_cmk (n : space g) (x : A') :
    twistSquareInv f g p q φ (cmk (ofAlgHom p) g n x) =
      cmk f (ofAlgHom q.toAlgHom) (onePt q.toAlgHom) (φ.symm (ract g n x)) :=
  cdesc_cmk (ofAlgHom p) g _ _ n x

/-- A bimodule whose actions are transported along two algebra maps, the one on the target
invertible, gives an invertible square with their bimodules. -/
noncomputable def twistSquare : f ≫ ofAlgHom q.toAlgHom ≅ ofAlgHom p ≫ g :=
  isoMk (M := f ≫ ofAlgHom q.toAlgHom) (N := ofAlgHom p ≫ g)
    (LinearEquiv.ofLinearMap (twistSquareHom f g p q φ hl) (twistSquareInv f g p q φ)
      (cmk_ext _ _ fun n (x : A') =>
        (congrArg (twistSquareHom f g p q φ hl) (twistSquareInv_cmk f g p q φ n x)).trans
        ((twistSquareHom_cmk f g p q φ hl (1 : B') (φ.symm (ract g n x))).trans
        ((congrArg (fun z => cmk (ofAlgHom p) g z (onePt p))
          ((lact_one g _).trans (φ.apply_symm_apply _))).trans
        ((cmk_ract (ofAlgHom p) g n x (onePt p)).trans
          (congrArg (cmk (ofAlgHom p) g n) (mul_one (M := (A' : Type u)) x))))))
      (cmk_ext _ _ fun (y : B') m =>
        (congrArg (twistSquareInv f g p q φ) (twistSquareHom_cmk f g p q φ hl y m)).trans
        ((twistSquareInv_cmk f g p q φ (lact g y (φ m)) (1 : A')).trans
        ((congrArg (cmk f (ofAlgHom q.toAlgHom) (onePt q.toAlgHom))
          (φ.injective ((φ.apply_symm_apply _).trans ((ract_one g _).trans
            ((congrArg (fun b => lact g b (φ m)) (q.apply_symm_apply y).symm).trans
              (hl (q.symm y) m).symm))))).trans
        ((cmk_ract f (ofAlgHom q.toAlgHom) (onePt q.toAlgHom) (q.symm y) m).symm.trans
          (congrArg (fun z : B' => cmk f (ofAlgHom q.toAlgHom) z m)
            ((one_mul (M := (B' : Type u)) (q (q.symm y))).trans (q.apply_symm_apply y))))))))
    (comm_lact_of_cmk _ _ _ fun (c y : B') m =>
      (twistSquareHom_cmk f g p q φ hl (c * y) m).trans
        ((congrArg (fun z => cmk (ofAlgHom p) g z (onePt p)) (lact_mul g c y (φ m))).trans
        ((lact_cmk (ofAlgHom p) g c (lact g y (φ m)) (onePt p)).symm.trans
        (congrArg (lact (ofAlgHom p ≫ g) c) (twistSquareHom_cmk f g p q φ hl y m).symm))))
    (comm_ract_of_cmk _ _ _ fun (y : B') m a => by
      refine (twistSquareHom_cmk f g p q φ hl y (ract f m a)).trans ?_
      rw [hr, ← ract_lact, cmk_ract]
      refine Eq.trans ?_ (congrArg (fun z => ract (ofAlgHom p ≫ g) z a)
        (twistSquareHom_cmk f g p q φ hl y m).symm)
      refine Eq.trans ?_ (ract_cmk (ofAlgHom p) g (lact g y (φ m)) (onePt p) a).symm
      exact congrArg (cmk (ofAlgHom p) g (lact g y (φ m)))
        ((mul_one (p a)).trans (one_mul (p a)).symm))

/-- A transport square on a pure tensor with the distinguished element. -/
lemma app_twistSquare_hom (m : space f) :
    app (twistSquare f g p q φ hl hr).hom
        (cmk f (ofAlgHom q.toAlgHom) (pt (ofAlgHom q.toAlgHom)) m) =
      cmk (ofAlgHom p) g (φ m) (pt (ofAlgHom p)) :=
  (twistSquareHom_cmk f g p q φ hl (1 : B') m).trans
    (congrArg (fun z => cmk (ofAlgHom p) g z (onePt p)) (lact_one g (φ m)))

end Square

end Canon.Alg2
