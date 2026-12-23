import Canon.Other.Proofs.Algebra.MoritaBicategory.Monoidal
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory

/-!
# The symmetric monoidal Morita bicategory

The unit is the ground ring and the tensor product is the one over it, with the bimodules of the
canonical algebra isomorphisms and the cells between them as structure. Every coherence cell of
`Alg2 k` sends the unit of its source to the unit of its target, and so does any pasting of them;
this proves the coherence equations. A square whose horizontal sides are bimodules of algebra maps
is described by the linear map that it induces on pure tensors with units; these linear maps compose
under pasting, which proves that the structure squares form transformations and that the coherence
cells are modifications.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A A' A'' B B' B'' C C' C'' D D' E E' : Alg2 k}

attribute [local instance] symmetricMonoidalData

section Reps

noncomputable instance algHomRepTensorHom (f : A ⟶ A') (g : B ⟶ B') [AlgHomRep f] [AlgHomRep g] :
    AlgHomRep (tensorHom f g) :=
  algHomRepTensor f g

noncomputable instance algHomRepAssociator (A B C : Alg2 k) :
    AlgHomRep (associator A B C).hom :=
  algHomRepOfAlgHom (assocEquiv A B C).toAlgHom

noncomputable instance algHomRepAssociatorInv (A B C : Alg2 k) :
    AlgHomRep (associator A B C).inv :=
  algHomRepOfAlgHom (assocEquiv A B C).symm.toAlgHom

noncomputable instance algHomRepLeftUnitor (A : Alg2 k) : AlgHomRep (leftUnitor A).hom :=
  algHomRepOfAlgHom (leftUnitEquiv A).toAlgHom

noncomputable instance algHomRepRightUnitor (A : Alg2 k) : AlgHomRep (rightUnitor A).hom :=
  algHomRepOfAlgHom (rightUnitEquiv A).toAlgHom

noncomputable instance algHomRepBraiding (A B : Alg2 k) :
    AlgHomRep (braiding (B := Alg2 k) A B) :=
  algHomRepOfAlgHom (commEquiv A B).toAlgHom

end Reps

section Cells

instance preservesPtTensorHom₂ {f f₁ : A ⟶ A'} {g g₁ : B ⟶ B'} [AlgHomRep f] [AlgHomRep f₁]
    [AlgHomRep g] [AlgHomRep g₁] (η : f ⟶ f₁) (θ : g ⟶ g₁) [PreservesPt η] [PreservesPt θ] :
    PreservesPt (tensorHom₂ η θ) :=
  preservesPtTensorMap η θ

instance preservesPtTensorIso {f f₁ : A ⟶ A'} {g g₁ : B ⟶ B'} [AlgHomRep f] [AlgHomRep f₁]
    [AlgHomRep g] [AlgHomRep g₁] (η : f ≅ f₁) (θ : g ≅ g₁) [PreservesPt η.hom]
    [PreservesPt θ.hom] : PreservesPt (tensorIso η θ).hom :=
  preservesPtTensorMap η.hom θ.hom

instance preservesPtTensorIdHom (A B : Alg2 k) : PreservesPt (tensorId A B).hom :=
  preservesPtTensorId

instance preservesPtTensorComp {f : A ⟶ A'} {g : B ⟶ B'} {f' : A' ⟶ C} {g' : B' ⟶ C'}
    [AlgHomRep f] [AlgHomRep g] [AlgHomRep f'] [AlgHomRep g'] :
    PreservesPt (tensorComp f g f' g').hom :=
  preservesPtInv (interchange f f' g g')

instance preservesPtAssociatorUnit (A B C : Alg2 k) :
    PreservesPt (associator A B C).unit.hom :=
  preservesPtOfAlgEquivUnit (assocEquiv A B C)

instance preservesPtAssociatorCounit (A B C : Alg2 k) :
    PreservesPt (associator A B C).counit.hom :=
  preservesPtOfAlgEquivCounit (assocEquiv A B C)

instance preservesPtPentagonator (A B C D : Alg2 k) :
    PreservesPt (pentagonator A B C D).hom :=
  preservesPtPentagonatorCell A B C D

@[instance]
lemma preservesPtMiddleUnit (A B : Alg2 k) : PreservesPt (middleUnit A B).hom :=
  preservesPtMiddleUnitCell A B

instance preservesPtLeftUnit (A B : Alg2 k) : PreservesPt (leftUnit A B).hom :=
  preservesPtLeftUnitCell A B

instance preservesPtRightUnit (A B : Alg2 k) : PreservesPt (rightUnit A B).hom :=
  preservesPtRightUnitCell A B

instance preservesPtHexagonatorForward (A B C : Alg2 k) :
    PreservesPt (hexagonatorForward A B C).hom :=
  preservesPtHexagonatorForwardCell A B C

instance preservesPtHexagonatorReverse (A B C : Alg2 k) :
    PreservesPt (hexagonatorReverse A B C).hom :=
  preservesPtHexagonatorReverseCell A B C

instance preservesPtSyllepsis (A B : Alg2 k) :
    PreservesPt (syllepsis (B := Alg2 k) A B).hom :=
  preservesPtSyllepsisCell A B

end Cells

section Squares

/-- The associator square on a pure tensor with the unit regroups the three factors. -/
lemma app_associatorNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (x : space f) (y : space g)
    (z : space h) :
    app (associatorNat f g h).hom
        (cmk (tensorHom (tensorHom f g) h) (associator A' B' C').hom (pt (associator A' B' C').hom)
          (tmk (tensorBimodule f g) h (tmk f g x y) z)) =
      cmk (associator A B C).hom (tensorHom f (tensorHom g h))
          (tmk f (tensorBimodule g h) x (tmk g h y z))
        (pt (associator A B C).hom) :=
  app_associatorSquare f g h x y z

/-- The left unitor square on a pure tensor with the unit multiplies by the scalar. -/
lemma app_leftUnitorNat (f : A ⟶ A') (c : k) (x : space f) :
    app (leftUnitorNat f).hom
        (cmk (tensorHom (𝟙 (unit : Alg2 k)) f) (leftUnitor A').hom (pt (leftUnitor A').hom)
          (tmk (𝟙 (unitAlg k)) f c x)) =
      cmk (leftUnitor A).hom f (c • x) (pt (leftUnitor A).hom) :=
  app_leftUnitorSquare f c x

/-- The right unitor square on an element and the unit. -/
lemma app_rightUnitorNat (f : A ⟶ A') (x : space f) :
    app (rightUnitorNat f).hom (cmk f (rightUnitor A').hom (pt (rightUnitor A').hom) x) =
      cmk (rightUnitor A).hom (tensorHom f (𝟙 (unit : Alg2 k)))
        (tmk f (𝟙 (unitAlg k)) x (pt (𝟙 (unitAlg k)))) (pt (rightUnitor A).hom) :=
  app_rightUnitorSquare f x

/-- The braiding square on a pure tensor with the unit exchanges the factors. -/
lemma app_braidingNat (f : A ⟶ A') (g : B ⟶ B') (x : space f) (y : space g) :
    app (braidingNat f g).hom
        (cmk (tensorHom f g) (braiding A' B') (pt (braiding (B := Alg2 k) A' B')) (tmk f g x y)) =
      cmk (braiding A B) (tensorHom g f) (tmk g f y x) (pt (braiding (B := Alg2 k) A B)) :=
  app_braidingSquare f g x y

instance preservesPtAssociatorNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') [AlgHomRep f]
    [AlgHomRep g] [AlgHomRep h] : PreservesPt (associatorNat f g h).hom :=
  ⟨by rw [pt_comp, pt_comp]; exact app_associatorNat f g h (pt f) (pt g) (pt h)⟩

instance preservesPtLeftUnitorNat (f : A ⟶ A') [AlgHomRep f] :
    PreservesPt (leftUnitorNat f).hom :=
  ⟨by
    rw [pt_comp, pt_comp]
    exact (app_leftUnitorNat f 1 (pt f)).trans
      (congrArg (fun z => cmk (leftUnitor A).hom f z _) (one_smul k (pt f)))⟩

instance preservesPtRightUnitorNat (f : A ⟶ A') [AlgHomRep f] :
    PreservesPt (rightUnitorNat f).hom :=
  ⟨by rw [pt_comp, pt_comp]; exact app_rightUnitorNat f (pt f)⟩

instance preservesPtBraidingNat (f : A ⟶ A') (g : B ⟶ B') [AlgHomRep f] [AlgHomRep g] :
    PreservesPt (braidingNat f g).hom :=
  ⟨by rw [pt_comp, pt_comp]; exact app_braidingNat f g (pt f) (pt g)⟩

end Squares

section Coherence

variable {f g h i : A ⟶ B} [AlgHomRep f] [AlgHomRep g] [AlgHomRep h] [AlgHomRep i]

instance preservesPtBicategoricalComp [BicategoricalCoherence g h]
    [PreservesPt (BicategoricalCoherence.iso (f := g) (g := h)).hom] (η : f ⟶ g) (θ : h ⟶ i)
    [PreservesPt η] [PreservesPt θ] : PreservesPt (η ⊗≫ θ) :=
  preservesPtComp η (BicategoricalCoherence.iso.hom ≫ θ)

instance preservesPtBicategoricalIsoComp [BicategoricalCoherence g h]
    [PreservesPt (BicategoricalCoherence.iso (f := g) (g := h)).hom] (e : f ≅ g) (e' : h ≅ i)
    [PreservesPt e.hom] [PreservesPt e'.hom] : PreservesPt (e ≪⊗≫ e').hom :=
  preservesPtComp e.hom (BicategoricalCoherence.iso.hom ≫ e'.hom)

instance preservesPtCoherenceRefl :
    PreservesPt (BicategoricalCoherence.refl f).iso.hom :=
  preservesPtId

variable [BicategoricalCoherence f g]
  [PreservesPt (BicategoricalCoherence.iso (f := f) (g := g)).hom]

instance preservesPtCoherenceWhiskerLeft (e : C ⟶ A) [AlgHomRep e] :
    PreservesPt (BicategoricalCoherence.whiskerLeft e f g).iso.hom :=
  preservesPtWhiskerLeft _

instance preservesPtCoherenceWhiskerRight (e : B ⟶ C) [AlgHomRep e] :
    PreservesPt (BicategoricalCoherence.whiskerRight f g e).iso.hom :=
  preservesPtWhiskerRight _

instance preservesPtCoherenceLeft :
    PreservesPt (BicategoricalCoherence.left f g).iso.hom :=
  preservesPtTransHom _ _

instance preservesPtCoherenceLeft' :
    PreservesPt (BicategoricalCoherence.left' f g).iso.hom :=
  preservesPtTransHom _ _

instance preservesPtCoherenceRight :
    PreservesPt (BicategoricalCoherence.right f g).iso.hom :=
  preservesPtTransHom _ _

instance preservesPtCoherenceRight' :
    PreservesPt (BicategoricalCoherence.right' f g).iso.hom :=
  preservesPtTransHom _ _

end Coherence

section Coherence

instance preservesPtCoherenceTensorRight (f : A ⟶ B) (g : B ⟶ B) [AlgHomRep f] [AlgHomRep g]
    [BicategoricalCoherence (𝟙 B) g]
    [PreservesPt (BicategoricalCoherence.iso (f := 𝟙 B) (g := g)).hom] :
    PreservesPt (BicategoricalCoherence.tensorRight f g).iso.hom :=
  preservesPtTransHom _ _

instance preservesPtCoherenceTensorRight' (f : A ⟶ B) (g : B ⟶ B) [AlgHomRep f] [AlgHomRep g]
    [BicategoricalCoherence g (𝟙 B)]
    [PreservesPt (BicategoricalCoherence.iso (f := g) (g := 𝟙 B)).hom] :
    PreservesPt (BicategoricalCoherence.tensorRight' f g).iso.hom :=
  preservesPtTransHom _ _

variable (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (i : A ⟶ D) [AlgHomRep f] [AlgHomRep g]
  [AlgHomRep h] [AlgHomRep i]

instance preservesPtCoherenceAssoc [BicategoricalCoherence (f ≫ g ≫ h) i]
    [PreservesPt (BicategoricalCoherence.iso (f := f ≫ g ≫ h) (g := i)).hom] :
    PreservesPt (BicategoricalCoherence.assoc f g h i).iso.hom :=
  preservesPtTransHom _ _

instance preservesPtCoherenceAssoc' [BicategoricalCoherence i (f ≫ g ≫ h)]
    [PreservesPt (BicategoricalCoherence.iso (f := i) (g := f ≫ g ≫ h)).hom] :
    PreservesPt (BicategoricalCoherence.assoc' f g h i).iso.hom :=
  preservesPtTransHom _ _

end Coherence

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The pentagonators satisfy the associahedron equation. -/
lemma sm1 (A B C D E : Alg2 k) : SM1 A B C D E := by
  unfold SM1
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The unit cells and the pentagonator agree, with the unit second. -/
lemma sm2i (A C D : Alg2 k) : SM2i A C D := by
  unfold SM2i
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The unit cells and the pentagonator agree, with the unit third. -/
lemma sm2ii (A B D : Alg2 k) : SM2ii A B D := by
  unfold SM2ii
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The hexagonators agree on moving one object past three. -/
lemma sm3i (A B C D : Alg2 k) : SM3i A B C D := by
  unfold SM3i
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The hexagonators agree on moving three objects past one. -/
lemma sm3ii (A B C D : Alg2 k) : SM3ii A B C D := by
  unfold SM3ii
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The hexagonators agree on moving two objects past two. -/
lemma sm4 (A B C D : Alg2 k) : SM4 A B C D := by
  unfold SM4
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The two fillings of the hexagon of three braidings agree. -/
lemma sm5 (A B C : Alg2 k) : SM5 A B C := by
  unfold SM5
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The two syllepses agree inside a braiding. -/
lemma sm7 (A B : Alg2 k) : SM7 A B := by
  unfold SM7
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The first hexagonator is the second on inverse composites. -/
lemma sm6i (A B C : Alg2 k) : SM6i A B C := by
  unfold SM6i
  ext1
  exact eq_of_preservesPt _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
/-- The second hexagonator is the first on inverse composites. -/
lemma sm6ii (A B C : Alg2 k) : SM6ii A B C := by
  unfold SM6ii
  ext1
  exact eq_of_preservesPt _ _

/-- A square with bimodules of algebra maps as horizontal sides is described by a linear map `φ` of
its vertical sides if it sends `1 ⊗ m` to `φ m ⊗ 1`. -/
class IsSquareMap {u : A ⟶ B} {v : A' ⟶ B'} {f : A ⟶ A'} {g : B ⟶ B'} [AlgHomRep u] [AlgHomRep v]
    (s : f ≫ v ⟶ u ≫ g) (φ : outParam (space f →ₗ[k] space g)) : Prop where
  /-- The value on a pure tensor with the unit. -/
  app_cmk : ∀ m, app s (cmk f v (pt v) m) = cmk u g (φ m) (pt u)

section Calculus

variable {u : A ⟶ B} {v : A' ⟶ B'} {f : A ⟶ A'} {g : B ⟶ B'} [AlgHomRep u] [AlgHomRep v]

instance isSquareMapId (f : A ⟶ A') : IsSquareMap (BicatSquare.id f).hom LinearMap.id :=
  ⟨fun m => by
    show app (λ_ f).inv (app (ρ_ f).hom (cmk f (𝟙 A') (pt (𝟙 A')) m)) = _
    have h : app (ρ_ f).hom (cmk f (𝟙 A') (pt (𝟙 A')) m) = m :=
      (app_rightUnitor_hom_cmk f (1 : A') m).trans (lact_one f m)
    rw [h, app_leftUnitor_inv]
    rfl⟩

instance isSquareMapPaste {u' : B ⟶ C} {v' : B' ⟶ C'} {h : C ⟶ C'} [AlgHomRep u'] [AlgHomRep v']
    (s : BicatSquare u v f g) (t : BicatSquare u' v' g h) (φ : space f →ₗ[k] space g)
    (ψ : space g →ₗ[k] space h) [IsSquareMap s.hom φ] [IsSquareMap t.hom ψ] :
    IsSquareMap (BicatSquare.paste s t).hom (ψ.comp φ) :=
  ⟨fun m => by
    simp only [BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, app_comp, pt_comp, app_associator_inv_cmk, app_associator_hom_cmk,
      app_whiskerLeft_cmk, app_whiskerRight_cmk, IsSquareMap.app_cmk, LinearMap.comp_apply]⟩

/-- The tensor product of two linear maps of bimodules. -/
noncomputable def tensorLinearMap {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    (φ : space f →ₗ[k] space g) (ψ : space f' →ₗ[k] space g') :
    space (tensorHom f f') →ₗ[k] space (tensorHom g g') :=
  TensorProduct.map φ ψ

instance isSquareMapTensor {f' : C ⟶ C'} {g' : D ⟶ D'} {u' : C ⟶ D} {v' : C' ⟶ D'}
    [AlgHomRep u'] [AlgHomRep v'] (s : BicatSquare u v f g) (t : BicatSquare u' v' f' g')
    (φ : space f →ₗ[k] space g) (ψ : space f' →ₗ[k] space g') [IsSquareMap s.hom φ]
    [IsSquareMap t.hom ψ] :
    IsSquareMap (BicatSquare.tensor s t).hom (tensorLinearMap φ ψ) :=
  ⟨fun x => LinearMap.congr_fun
    (f := (app (BicatSquare.tensor s t).hom).comp (cmk (tensorHom f f') (tensorHom v v') (pt _)))
    (g := ((cmk (tensorHom u u') (tensorHom g g')).flip (pt _)).comp (tensorLinearMap φ ψ))
    (tmk_ext fun m m' => by
      have h₁ : app (CategoryTheory.Iso.inv (interchange f v f' v'))
          (cmk (tensorBimodule f f') (tensorBimodule v v') (tmk v v' (pt v) (pt v'))
            (tmk f f' m m')) =
          tmk (f ≫ v) (f' ≫ v') (cmk f v (pt v) m) (cmk f' v' (pt v') m') :=
        app_interchange_inv f v f' v' (pt v) m (pt v') m'
      show app (interchange u g u' g').hom (app (tensorMap s.hom t.hom)
        (app (interchange f v f' v').inv (cmk (tensorBimodule f f') (tensorBimodule v v')
          (tmk v v' (pt v) (pt v')) (tmk f f' m m')))) = _
      rw [h₁, app_tensorMap_tmk, IsSquareMap.app_cmk, IsSquareMap.app_cmk, app_interchange_hom]
      rfl) x⟩

/-- A composite of squares sends a pure tensor to the pure tensor of the images. -/
lemma app_comp_square {w : A'' ⟶ B''} {f' : A' ⟶ A''} {g' : B' ⟶ B''} [AlgHomRep w]
    (s : BicatSquare u v f g) (t : BicatSquare v w f' g') (φ : space f →ₗ[k] space g)
    (ψ : space f' →ₗ[k] space g') [IsSquareMap s.hom φ] [IsSquareMap t.hom ψ] (m' : space f')
    (m : space f) :
    app (BicatSquare.comp s t).hom (cmk (f ≫ f') w (pt w) (cmk f f' m' m)) =
      cmk u (g ≫ g') (cmk g g' (ψ m') (φ m)) (pt u) := by
  simp only [BicatSquare.comp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, app_comp, app_associator_inv_cmk, app_associator_hom_cmk,
    app_whiskerLeft_cmk, app_whiskerRight_cmk, IsSquareMap.app_cmk]

/-- Two squares described by equal maps are compatible along cells preserving units. -/
lemma isCompatible_of {u' : A ⟶ B} {v' : A' ⟶ B'} [AlgHomRep u'] [AlgHomRep v'] [IsSurjectiveRep v]
    {s : BicatSquare u v f g} {t : BicatSquare u' v' f g} {p : u ≅ u'} {p' : v ≅ v'}
    [PreservesPt p.hom] [PreservesPt p'.hom] {φ ψ : space f →ₗ[k] space g} [IsSquareMap s.hom φ]
    [IsSquareMap t.hom ψ] (h : φ = ψ) : BicatSquare.IsCompatible s t p p' :=
  hom₂_ext_cmk_pt fun m => by
    rw [app_comp, app_comp, app_whiskerLeft_cmk, PreservesPt.app_pt, IsSquareMap.app_cmk,
      IsSquareMap.app_cmk, app_whiskerRight_cmk, PreservesPt.app_pt, h]

/-- Squares commute with 2-cells if their maps do. -/
lemma natural_of {f₁ : A ⟶ A'} {g₁ : B ⟶ B'} [IsSurjectiveRep v] {s : BicatSquare u v f g}
    {s₁ : BicatSquare u v f₁ g₁} {φ : space f →ₗ[k] space g} {φ₁ : space f₁ →ₗ[k] space g₁}
    [IsSquareMap s.hom φ] [IsSquareMap s₁.hom φ₁] {η : f ⟶ f₁} {θ : g ⟶ g₁}
    (h : (app θ).comp φ = φ₁.comp (app η)) : η ▷ v ≫ s₁.hom = s.hom ≫ u ◁ θ :=
  hom₂_ext_cmk_pt fun m => by
    rw [app_comp, app_comp, app_whiskerRight_cmk, IsSquareMap.app_cmk, IsSquareMap.app_cmk,
      app_whiskerLeft_cmk]
    exact congrArg (fun z => cmk u g₁ z (pt u)) (LinearMap.congr_fun h m).symm

/-- A square of composites is the composite of two squares, up to given cells, if their maps agree
on pure tensors. -/
lemma squareComp_eq {w : A'' ⟶ B''} {f' : A' ⟶ A''} {g' : B' ⟶ B''} [AlgHomRep w]
    [IsSurjectiveRep w] {F : A ⟶ A''} {G : B ⟶ B''} {s : BicatSquare u v f g}
    {t : BicatSquare v w f' g'} {r : BicatSquare u w F G} {e : f ≫ f' ≅ F} {e' : g ≫ g' ≅ G}
    {φ : space f →ₗ[k] space g} {ψ : space f' →ₗ[k] space g'} {χ : space F →ₗ[k] space G}
    [IsSquareMap s.hom φ] [IsSquareMap t.hom ψ] [IsSquareMap r.hom χ]
    (h : (cmk f f').compr₂ (χ.comp (app e.hom)) =
      ((cmk g g').compr₂ (app e'.hom)).compl₁₂ ψ φ) :
    whiskerRightIso e w ≪≫ r = BicatSquare.comp s t ≪≫ whiskerLeftIso u e' := by
  ext1
  refine hom₂_ext_cmk_pt fun m => ?_
  refine LinearMap.congr_fun
    (f := (app (whiskerRightIso e w ≪≫ r).hom).comp (cmk (f ≫ f') w (pt w)))
    (g := (app (BicatSquare.comp s t ≪≫ whiskerLeftIso u e').hom).comp (cmk (f ≫ f') w (pt w)))
    (cmk_ext f f' fun n m => ?_) m
  simp only [LinearMap.comp_apply]
  rw [Iso.trans_hom, Iso.trans_hom, app_comp, app_comp, app_comp_square s t φ ψ]
  simp only [whiskerLeftIso_hom, whiskerRightIso_hom, app_whiskerRight_cmk, IsSquareMap.app_cmk,
    app_whiskerLeft_cmk]
  exact congrArg (fun z => cmk u G z (pt u)) (LinearMap.congr_fun₂ h n m)

end Calculus

section Structure

instance isSurjectiveRepTensorHom (f : A ⟶ A') (g : B ⟶ B') [AlgHomRep f] [AlgHomRep g]
    [IsSurjectiveRep f] [IsSurjectiveRep g] : IsSurjectiveRep (tensorHom f g) :=
  isSurjectiveRepTensor f g

instance isSurjectiveRepAssociator (A B C : Alg2 k) : IsSurjectiveRep (associator A B C).hom :=
  isSurjectiveRepOfAlgEquiv (assocEquiv A B C)

instance isSurjectiveRepAssociatorInv (A B C : Alg2 k) :
    IsSurjectiveRep (associator A B C).inv :=
  isSurjectiveRepOfAlgEquiv (assocEquiv A B C).symm

instance isSurjectiveRepLeftUnitor (A : Alg2 k) : IsSurjectiveRep (leftUnitor A).hom :=
  isSurjectiveRepOfAlgEquiv (leftUnitEquiv A)

instance isSurjectiveRepRightUnitor (A : Alg2 k) : IsSurjectiveRep (rightUnitor A).hom :=
  isSurjectiveRepOfAlgEquiv (rightUnitEquiv A)

instance isSurjectiveRepBraiding (A B : Alg2 k) :
    IsSurjectiveRep (braiding (B := Alg2 k) A B) :=
  isSurjectiveRepOfAlgEquiv (commEquiv A B)

/-- Reassociation of the tensor product of three bimodules. -/
noncomputable def assocMap (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    space (tensorHom (tensorHom f g) h) →ₗ[k] space (tensorHom f (tensorHom g h)) :=
  (_root_.TensorProduct.assoc k (space f) (space g) (space h)).toLinearMap

/-- Reassociation of the tensor product of three bimodules, backwards. -/
noncomputable def assocInvMap (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    space (tensorHom f (tensorHom g h)) →ₗ[k] space (tensorHom (tensorHom f g) h) :=
  (_root_.TensorProduct.assoc k (space f) (space g) (space h)).symm.toLinearMap

/-- Removal of a scalar factor from a bimodule. -/
noncomputable def lidMap (f : A ⟶ A') :
    space (tensorHom (𝟙 (unit : Alg2 k)) f) →ₗ[k] space f :=
  (_root_.TensorProduct.lid k (space f)).toLinearMap

/-- Addition of a scalar factor to a bimodule. -/
noncomputable def ridMap (f : A ⟶ A') :
    space f →ₗ[k] space (tensorHom f (𝟙 (unit : Alg2 k))) :=
  (_root_.TensorProduct.rid k (space f)).symm.toLinearMap

/-- Exchange of two tensor factors of bimodules. -/
noncomputable def commMap (f : A ⟶ A') (g : B ⟶ B') :
    space (tensorHom f g) →ₗ[k] space (tensorHom g f) :=
  (_root_.TensorProduct.comm k (space f) (space g)).toLinearMap

instance isSquareMapAssociatorNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    IsSquareMap (associatorNat f g h).hom (assocMap f g h) :=
  ⟨fun m => LinearMap.congr_fun
    (f := (app (associatorNat f g h).hom).comp
      (cmk (tensorHom (tensorHom f g) h) (associator A' B' C').hom (pt _)))
    (g := ((cmk (associator A B C).hom (tensorHom f (tensorHom g h))).flip (pt _)).comp
      (assocMap f g h))
    (TensorProduct.ext_threefold fun x y z => app_associatorNat f g h x y z) m⟩

instance isSquareMapLeftUnitorNat (f : A ⟶ A') :
    IsSquareMap (leftUnitorNat f).hom (lidMap f) :=
  ⟨fun m => LinearMap.congr_fun
    (f := (app (leftUnitorNat f).hom).comp
      (cmk (tensorHom (𝟙 (unit : Alg2 k)) f) (leftUnitor A').hom (pt _)))
    (g := ((cmk (leftUnitor A).hom f).flip (pt _)).comp (lidMap f))
    (TensorProduct.ext' fun c x => app_leftUnitorNat f c x) m⟩

instance isSquareMapRightUnitorNat (f : A ⟶ A') :
    IsSquareMap (rightUnitorNat f).hom (ridMap f) :=
  ⟨fun m => app_rightUnitorNat f m⟩

instance isSquareMapBraidingNat (f : A ⟶ A') (g : B ⟶ B') :
    IsSquareMap (braidingNat f g).hom (commMap f g) :=
  ⟨fun m => LinearMap.congr_fun
    (f := (app (braidingNat f g).hom).comp
      (cmk (tensorHom f g) (braiding A' B') (pt _)))
    (g := ((cmk (braiding A B) (tensorHom g f)).flip (pt _)).comp (commMap f g))
    (TensorProduct.ext' fun x y => app_braidingNat f g x y) m⟩

/-- A mate sends the image of an element back to the element. -/
lemma app_mate {e : A ≌ B} {e' : A' ≌ B'} {f : A ⟶ A'} {g : B ⟶ B'} [AlgHomRep e.hom]
    [AlgHomRep e.inv] [AlgHomRep e'.hom] [AlgHomRep e'.inv] [PreservesPt e.counit.hom]
    [PreservesPt e'.unit.hom] (s : BicatSquare e.hom e'.hom f g) (φ : space f →ₗ[k] space g)
    [IsSquareMap s.hom φ] (m : space f) :
    app (BicatSquare.mate s).hom (cmk g e'.inv (pt e'.inv) (φ m)) =
      cmk e.inv f m (pt e.inv) := by
  have h₁ : app e.counit.inv (pt (𝟙 B)) = cmk e.inv e.hom (pt e.hom) (pt e.inv) :=
    (PreservesPt.app_pt (φ := e.counit.inv)).trans (pt_comp e.inv e.hom)
  have h₂ : app s.inv (cmk e.hom g (φ m) (pt e.hom)) = cmk f e'.hom (pt e'.hom) m := by
    rw [← IsSquareMap.app_cmk (s := s.hom), ← app_comp, Iso.hom_inv_id, app_id]
  have h₃ : app e'.unit.inv (cmk e'.hom e'.inv (pt e'.inv) (pt e'.hom)) = pt (𝟙 A') := by
    rw [← pt_comp, PreservesPt.app_pt]
  have h₄ : app (ρ_ f).hom (cmk f (𝟙 A') (pt (𝟙 A')) m) = m :=
    (app_rightUnitor_hom_cmk f (1 : A') m).trans (lact_one f m)
  have h₀ : app (λ_ (g ≫ e'.inv)).inv (cmk g e'.inv (pt e'.inv) (φ m)) =
      cmk (𝟙 B) (g ≫ e'.inv) (cmk g e'.inv (pt e'.inv) (φ m)) (pt (𝟙 B)) :=
    app_leftUnitor_inv _ _
  simp only [BicatSquare.mate, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, app_comp]
  simp only [h₀, h₁, h₂, h₃, h₄, app_comp, app_associator_inv_cmk, app_whiskerRight_cmk,
    app_associator_hom_cmk, app_whiskerLeft_cmk]

instance preservesPtAssociatorInvUnit (A B C : Alg2 k) :
    PreservesPt (associator A B C).unit.inv :=
  preservesPtInv _

/-- Reassociation backwards inverts reassociation. -/
lemma assocInvMap_assocMap (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (n : space (tensorHom (tensorHom f g) h)) : assocInvMap f g h (assocMap f g h n) = n :=
  (_root_.TensorProduct.assoc k (space f) (space g) (space h)).symm_apply_apply n

/-- Reassociation is surjective. -/
lemma assocMap_surjective (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    Function.Surjective (assocMap f g h) :=
  (_root_.TensorProduct.assoc k (space f) (space g) (space h)).surjective

instance isSquareMapAssociatorInvNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    IsSquareMap (associatorInvNat f g h).hom (assocInvMap f g h) :=
  ⟨fun m => by
    obtain ⟨n, rfl⟩ := assocMap_surjective f g h m
    rw [assocInvMap_assocMap]
    exact app_mate (associatorNat f g h) (assocMap f g h) n⟩

end Structure

set_option maxHeartbeats 2000000 in
/-- The coherence cells are modifications. -/
theorem isModification : IsModification (Alg2 k) where
  pentagonator_natural f g h k' := by
    refine isCompatible_of ?_
    exact TensorProduct.ext_fourfold fun _ _ _ _ => rfl
  middleUnit_natural f g := by
    refine isCompatible_of ?_
    exact TensorProduct.ext' fun x y => congrArg (TensorProduct.tmul k x) (one_smul k y)
  leftUnit_natural f g := by
    refine isCompatible_of ?_
    exact TensorProduct.ext_threefold fun (c : k) x y => (TensorProduct.smul_tmul' c x y).symm
  rightUnit_natural f g := by
    refine isCompatible_of ?_
    exact TensorProduct.ext' fun _ _ => rfl
  hexagonatorForward_natural f g h := by
    refine isCompatible_of ?_
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  hexagonatorReverse_natural f g h := by
    refine isCompatible_of ?_
    exact TensorProduct.ext (LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => rfl)
  syllepsis_natural f g := by
    refine isCompatible_of ?_
    exact TensorProduct.ext' fun _ _ => rfl

/-- The tensorator on a pure tensor. -/
lemma app_tensorComp (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B'') (n : space f')
    (n' : space g') (m : space f) (m' : space g) :
    app (tensorComp f g f' g').hom
        (cmk (tensorHom f g) (tensorHom f' g') (tmk f' g' n n') (tmk f g m m')) =
      tmk (f ≫ f') (g ≫ g') (cmk f f' n m) (cmk g g' n' m') :=
  app_interchange_inv f f' g g' n m n' m'

/-- The associator squares respect composites. -/
lemma associatorNat_comp (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') (h : C ⟶ C')
    (h' : C' ⟶ C'') :
    whiskerRightIso (tensorComp (tensorHom f g) h (tensorHom f' g') h' ≪≫
          tensorIso (tensorComp f g f' g') (Iso.refl _)) _ ≪≫
        associatorNat (f ≫ f') (g ≫ g') (h ≫ h') =
      BicatSquare.comp (associatorNat f g h) (associatorNat f' g' h') ≪≫
        whiskerLeftIso _ (tensorComp f (tensorHom g h) f' (tensorHom g' h') ≪≫
          tensorIso (Iso.refl _) (tensorComp g h g' h')) := by
  refine squareComp_eq ?_
  refine tensor_ext₆ fun n₁ n₂ n₃ m₁ m₂ m₃ => ?_
  exact (congrArg (fun z => assocMap (f ≫ f') (g ≫ g') (h ≫ h')
      (app (tensorMap (tensorComp f g f' g').hom (𝟙 (h ≫ h'))) z))
      (app_tensorComp (tensorHom f g) h (tensorHom f' g') h' (tmk f' g' n₁ n₂) n₃
        (tmk f g m₁ m₂) m₃)).trans
    ((congrArg (fun z => assocMap (f ≫ f') (g ≫ g') (h ≫ h')
        (tmk (tensorHom (f ≫ f') (g ≫ g')) (h ≫ h') z (cmk h h' n₃ m₃)))
      (app_tensorComp f g f' g' n₁ n₂ m₁ m₂)).trans
    ((congrArg (fun z => tmk (f ≫ f') (tensorHom (g ≫ g') (h ≫ h')) (cmk f f' n₁ m₁) z)
      (app_tensorComp g h g' h' n₂ n₃ m₂ m₃).symm).trans
    (congrArg (app (tensorMap (𝟙 (f ≫ f')) (tensorComp g h g' h').hom))
      (app_tensorComp f (tensorHom g h) f' (tensorHom g' h') n₁ (tmk g' h' n₂ n₃) m₁
        (tmk g h m₂ m₃)).symm)))

/-- The left unitor squares respect composites. -/
lemma leftUnitorNat_comp (f : A ⟶ A') (f' : A' ⟶ A'') :
    whiskerRightIso (compTensorLeft unit f f') _ ≪≫ leftUnitorNat (f ≫ f') =
      BicatSquare.comp (leftUnitorNat f) (leftUnitorNat f') := by
  have h : whiskerRightIso (compTensorLeft unit f f') _ ≪≫ leftUnitorNat (f ≫ f') =
      BicatSquare.comp (leftUnitorNat f) (leftUnitorNat f') ≪≫
        whiskerLeftIso _ (Iso.refl (f ≫ f')) := by
    refine squareComp_eq ?_
    refine tensor_ext₄ fun (c : k) x (d : k) y => ?_
    refine (congrArg (fun z => lidMap (f ≫ f')
      (app (tensorMap (λ_ (𝟙 (unit : Alg2 k))).hom (𝟙 (f ≫ f'))) z))
      (app_tensorComp (𝟙 (unit : Alg2 k)) f (𝟙 (unit : Alg2 k)) f' c x d y)).trans ?_
    refine (congrArg (fun z => lidMap (f ≫ f') (tmk (𝟙 (unitAlg k)) (f ≫ f') z (cmk f f' x y)))
      (app_leftUnitor_hom_cmk (𝟙 (unitAlg k)) c d)).trans ?_
    show (c * d) • cmk f f' x y = cmk f f' (c • x) (d • y)
    simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm c d]
  rw [h]
  ext1
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, whiskerLeft_id, Category.comp_id]

/-- The right unitor squares respect composites. -/
lemma rightUnitorNat_comp (f : A ⟶ A') (f' : A' ⟶ A'') :
    rightUnitorNat (f ≫ f') =
      BicatSquare.comp (rightUnitorNat f) (rightUnitorNat f') ≪≫
        whiskerLeftIso _ (compTensorRight f f' unit) := by
  have h : whiskerRightIso (Iso.refl (f ≫ f')) _ ≪≫ rightUnitorNat (f ≫ f') =
      BicatSquare.comp (rightUnitorNat f) (rightUnitorNat f') ≪≫
        whiskerLeftIso _ (compTensorRight f f' unit) := by
    refine squareComp_eq ?_
    refine LinearMap.ext₂ fun x y => ?_
    refine Eq.trans ?_ (congrArg
      (app (tensorMap (𝟙 (f ≫ f')) (λ_ (𝟙 (unit : Alg2 k))).hom))
      (app_tensorComp f (𝟙 (unit : Alg2 k)) f' (𝟙 (unit : Alg2 k)) x (pt (𝟙 (unitAlg k))) y
        (pt (𝟙 (unitAlg k))))).symm
    refine Eq.trans ?_ (congrArg (fun z => tmk (f ≫ f') (𝟙 (unitAlg k)) (cmk f f' x y) z)
      (app_leftUnitor_hom_cmk (𝟙 (unitAlg k)) (1 : k) (1 : k))).symm
    exact congrArg (fun z : k => tmk (f ≫ f') (𝟙 (unitAlg k)) (cmk f f' x y) z)
      (one_mul (1 : k)).symm
  rw [← h]
  ext1
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp]

/-- The braiding squares respect composites. -/
lemma braidingNat_comp (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    whiskerRightIso (tensorComp f g f' g') _ ≪≫ braidingNat (f ≫ f') (g ≫ g') =
      BicatSquare.comp (braidingNat f g) (braidingNat f' g') ≪≫
        whiskerLeftIso _ (tensorComp g f g' f') := by
  refine squareComp_eq ?_
  refine tensor_ext₄ fun x x' y y' => ?_
  exact (congrArg (commMap (f ≫ f') (g ≫ g')) (app_tensorComp f g f' g' x x' y y')).trans
    (app_tensorComp g f g' f' x' x y' y).symm

set_option maxHeartbeats 4000000 in
/-- The structure squares form transformations. -/
theorem isTransformation : IsTransformation (Alg2 k) where
  associatorNat_natural η θ ζ := by
    refine natural_of ?_
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  associatorNat_id A B C := by
    ext1
    exact eq_of_preservesPt _ _
  associatorNat_comp f f' g g' h h' := associatorNat_comp f f' g g' h h'
  leftUnitorNat_natural η := by
    refine natural_of ?_
    exact TensorProduct.ext' fun (c : k) x => map_smul (app η) c x
  leftUnitorNat_id A := by
    ext1
    exact eq_of_preservesPt _ _
  leftUnitorNat_comp f f' := leftUnitorNat_comp f f'
  rightUnitorNat_natural η := by
    refine natural_of ?_
    exact LinearMap.ext fun _ => rfl
  rightUnitorNat_id A := by
    ext1
    exact eq_of_preservesPt _ _
  rightUnitorNat_comp f f' := rightUnitorNat_comp f f'
  braidingNat_natural η θ := by
    refine natural_of ?_
    exact TensorProduct.ext' fun _ _ => rfl
  braidingNat_id A B := by
    ext1
    exact eq_of_preservesPt _ _
  braidingNat_comp f f' g g' := braidingNat_comp f f' g g'

/-- The Morita bicategory over `k` is symmetric monoidal under the tensor product over `k`.

-/
noncomputable instance symmetricMonoidalBicategory : SymmetricMonoidalBicategory (Alg2 k) where
  toSymmetricMonoidalBicategoryData := symmetricMonoidalData
  isTransformation := isTransformation
  isModification := isModification
  sm1 := sm1
  sm2i := sm2i
  sm2ii := sm2ii
  sm3i := sm3i
  sm3ii := sm3ii
  sm4 := sm4
  sm5 := sm5
  sm6i := sm6i
  sm6ii := sm6ii
  sm7 := sm7

end Canon.Alg2
