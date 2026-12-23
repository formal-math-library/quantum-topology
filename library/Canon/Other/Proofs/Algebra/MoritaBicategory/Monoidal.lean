import Canon.Other.Proofs.Algebra.MoritaBicategory.Twist
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data

/-!
# The structure cells of the monoidal Morita bicategory

The unit is the ground ring and the tensor product is the one over it. The associator, unitors and
braiding are the bimodules of the canonical algebra isomorphisms, their naturality cells regroup
the factors of a pure tensor, and every coherence cell is the isomorphism between bimodules of one
and the same algebra map. Together they are the data of a symmetric monoidal structure.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A A' B B' C C' : Alg2 k}

variable (k) in
/-- The ground ring as an algebra over itself. -/
abbrev unitAlg : Alg2 k := ⟨k⟩

/-- The associativity isomorphism of tensor products of algebras. -/
abbrev assocEquiv (A B C : Alg2 k) :
    (tensorAlg (tensorAlg A B) C : Type u) ≃ₐ[k] (tensorAlg A (tensorAlg B C) : Type u) :=
  Algebra.TensorProduct.assoc k k k A B C

/-- The isomorphism removing a left factor `k`. -/
abbrev leftUnitEquiv (A : Alg2 k) : (tensorAlg (unitAlg k) A : Type u) ≃ₐ[k] (A : Type u) :=
  Algebra.TensorProduct.lid k A

/-- The isomorphism adding a right factor `k`. -/
abbrev rightUnitEquiv (A : Alg2 k) : (A : Type u) ≃ₐ[k] (tensorAlg A (unitAlg k) : Type u) :=
  (Algebra.TensorProduct.rid k k A).symm

/-- The exchange of two tensor factors. -/
abbrev commEquiv (A B : Alg2 k) :
    (tensorAlg A B : Type u) ≃ₐ[k] (tensorAlg B A : Type u) :=
  Algebra.TensorProduct.comm k A B

/-- Bilinear maps on triple tensor products agree if they do on pure tensors. -/
lemma tensor_ext₆ {P Q R S T U X : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q]
    [Module k Q] [AddCommGroup R] [Module k R] [AddCommGroup S] [Module k S] [AddCommGroup T]
    [Module k T] [AddCommGroup U] [Module k U] [AddCommGroup X] [Module k X]
    {φ ψ : (P ⊗[k] Q) ⊗[k] R →ₗ[k] (S ⊗[k] T) ⊗[k] U →ₗ[k] X}
    (h : ∀ p q r s t w, φ (p ⊗ₜ q ⊗ₜ r) (s ⊗ₜ t ⊗ₜ w) = ψ (p ⊗ₜ q ⊗ₜ r) (s ⊗ₜ t ⊗ₜ w)) : φ = ψ :=
  TensorProduct.ext_threefold fun p q r => TensorProduct.ext_threefold fun s t w => h p q r s t w

/-- The associator square of three bimodules. -/
noncomputable def associatorSquare (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    tensorBimodule (tensorBimodule f g) h ≫ ofAlgHom (assocEquiv A' B' C').toAlgHom ≅
      ofAlgHom (assocEquiv A B C).toAlgHom ≫ tensorBimodule f (tensorBimodule g h) :=
  twistSquare (tensorBimodule (tensorBimodule f g) h) (tensorBimodule f (tensorBimodule g h))
    (assocEquiv A B C).toAlgHom (assocEquiv A' B' C')
    (_root_.TensorProduct.assoc k (space f) (space g) (space h))
    (fun b m => LinearMap.congr_fun₂
      (f := (lact (tensorBimodule (tensorBimodule f g) h)).compr₂
        (_root_.TensorProduct.assoc k (space f) (space g) (space h)).toLinearMap)
      (g := ((lact (tensorBimodule f (tensorBimodule g h))).comp
          (assocEquiv A' B' C').toLinearMap).compl₂
        (_root_.TensorProduct.assoc k (space f) (space g) (space h)).toLinearMap)
      (tensor_ext₆ fun _ _ _ _ _ _ => rfl) b m)
    (fun m a => LinearMap.congr_fun₂
      (f := (ract (tensorBimodule (tensorBimodule f g) h)).compr₂
        (_root_.TensorProduct.assoc k (space f) (space g) (space h)).toLinearMap)
      (g := ((ract (tensorBimodule f (tensorBimodule g h))).comp
          (_root_.TensorProduct.assoc k (space f) (space g) (space h)).toLinearMap).compl₂
        (assocEquiv A B C).toLinearMap)
      (tensor_ext₆ fun _ _ _ _ _ _ => rfl) m a)

/-- The left unitor square of a bimodule. -/
noncomputable def leftUnitorSquare (f : A ⟶ A') :
    tensorBimodule (𝟙 (unitAlg k)) f ≫ ofAlgHom (leftUnitEquiv A').toAlgHom ≅
      ofAlgHom (leftUnitEquiv A).toAlgHom ≫ f :=
  twistSquare (tensorBimodule (𝟙 (unitAlg k)) f) f (leftUnitEquiv A).toAlgHom (leftUnitEquiv A')
    (_root_.TensorProduct.lid k (space f))
    (fun b m => LinearMap.congr_fun₂
      (f := (lact (tensorBimodule (𝟙 (unitAlg k)) f)).compr₂
        (_root_.TensorProduct.lid k (space f)).toLinearMap)
      (g := ((lact f).comp (leftUnitEquiv A').toLinearMap).compl₂
        (_root_.TensorProduct.lid k (space f)).toLinearMap)
      (tensor_ext₄ fun (c : k) q (d : k) s => by
        show (c * d) • lact f q s = lact f (c • q) (d • s)
        simp [smul_smul, mul_comm c d]) b m)
    (fun m a => LinearMap.congr_fun₂
      (f := (ract (tensorBimodule (𝟙 (unitAlg k)) f)).compr₂
        (_root_.TensorProduct.lid k (space f)).toLinearMap)
      (g := ((ract f).comp (_root_.TensorProduct.lid k (space f)).toLinearMap).compl₂
        (leftUnitEquiv A).toLinearMap)
      (tensor_ext₄ fun (c : k) q (d : k) s => by
        show (c * d) • ract f q s = ract f (c • q) (d • s)
        simp [smul_smul, mul_comm c d]) m a)

/-- The right unitor square of a bimodule. -/
noncomputable def rightUnitorSquare (f : A ⟶ A') :
    f ≫ ofAlgHom (rightUnitEquiv A').toAlgHom ≅
      ofAlgHom (rightUnitEquiv A).toAlgHom ≫ tensorBimodule f (𝟙 (unitAlg k)) :=
  twistSquare f (tensorBimodule f (𝟙 (unitAlg k))) (rightUnitEquiv A).toAlgHom (rightUnitEquiv A')
    (_root_.TensorProduct.rid k (space f)).symm
    (fun b m => congrArg (fun c : k => lact f b m ⊗ₜ[k] c) (one_mul (1 : k)).symm)
    (fun m a => congrArg (fun c : k => ract f m a ⊗ₜ[k] c) (one_mul (1 : k)).symm)

/-- The braiding square of two bimodules. -/
noncomputable def braidingSquare (f : A ⟶ A') (g : B ⟶ B') :
    tensorBimodule f g ≫ ofAlgHom (commEquiv A' B').toAlgHom ≅
      ofAlgHom (commEquiv A B).toAlgHom ≫ tensorBimodule g f :=
  twistSquare (tensorBimodule f g) (tensorBimodule g f) (commEquiv A B).toAlgHom (commEquiv A' B')
    (_root_.TensorProduct.comm k (space f) (space g))
    (fun b m => LinearMap.congr_fun₂
      (f := (lact (tensorBimodule f g)).compr₂
        (_root_.TensorProduct.comm k (space f) (space g)).toLinearMap)
      (g := ((lact (tensorBimodule g f)).comp (commEquiv A' B').toLinearMap).compl₂
        (_root_.TensorProduct.comm k (space f) (space g)).toLinearMap)
      (tensor_ext₄ fun _ _ _ _ => rfl) b m)
    (fun m a => LinearMap.congr_fun₂
      (f := (ract (tensorBimodule f g)).compr₂
        (_root_.TensorProduct.comm k (space f) (space g)).toLinearMap)
      (g := ((ract (tensorBimodule g f)).comp
          (_root_.TensorProduct.comm k (space f) (space g)).toLinearMap).compl₂
        (commEquiv A B).toLinearMap)
      (tensor_ext₄ fun _ _ _ _ => rfl) m a)

/-- The associator square regroups pure tensors. -/
lemma app_associatorSquare (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (x : space f) (y : space g)
    (z : space h) :
    app (associatorSquare f g h).hom
        (cmk (tensorBimodule (tensorBimodule f g) h) (ofAlgHom (assocEquiv A' B' C').toAlgHom)
          (pt (ofAlgHom (assocEquiv A' B' C').toAlgHom))
          (tmk (tensorBimodule f g) h (tmk f g x y) z)) =
      cmk (ofAlgHom (assocEquiv A B C).toAlgHom) (tensorBimodule f (tensorBimodule g h))
        (tmk f (tensorBimodule g h) x (tmk g h y z))
        (pt (ofAlgHom (assocEquiv A B C).toAlgHom)) := by
  unfold associatorSquare
  exact app_twistSquare_hom _ _ _ _ _ _ _ _

/-- The left unitor square multiplies by the scalar. -/
lemma app_leftUnitorSquare (f : A ⟶ A') (c : k) (x : space f) :
    app (leftUnitorSquare f).hom
        (cmk (tensorBimodule (𝟙 (unitAlg k)) f) (ofAlgHom (leftUnitEquiv A').toAlgHom)
          (pt (ofAlgHom (leftUnitEquiv A').toAlgHom)) (tmk (𝟙 (unitAlg k)) f c x)) =
      cmk (ofAlgHom (leftUnitEquiv A).toAlgHom) f (c • x)
        (pt (ofAlgHom (leftUnitEquiv A).toAlgHom)) := by
  unfold leftUnitorSquare
  exact app_twistSquare_hom _ _ _ _ _ _ _ _

/-- The right unitor square tensors with the unit. -/
lemma app_rightUnitorSquare (f : A ⟶ A') (x : space f) :
    app (rightUnitorSquare f).hom
        (cmk f (ofAlgHom (rightUnitEquiv A').toAlgHom)
          (pt (ofAlgHom (rightUnitEquiv A').toAlgHom)) x) =
      cmk (ofAlgHom (rightUnitEquiv A).toAlgHom) (tensorBimodule f (𝟙 (unitAlg k)))
        (tmk f (𝟙 (unitAlg k)) x (pt (𝟙 (unitAlg k))))
        (pt (ofAlgHom (rightUnitEquiv A).toAlgHom)) := by
  unfold rightUnitorSquare
  exact app_twistSquare_hom _ _ _ _ _ _ _ _

/-- The braiding square exchanges the factors of pure tensors. -/
lemma app_braidingSquare (f : A ⟶ A') (g : B ⟶ B') (x : space f) (y : space g) :
    app (braidingSquare f g).hom
        (cmk (tensorBimodule f g) (ofAlgHom (commEquiv A' B').toAlgHom)
          (pt (ofAlgHom (commEquiv A' B').toAlgHom)) (tmk f g x y)) =
      cmk (ofAlgHom (commEquiv A B).toAlgHom) (tensorBimodule g f) (tmk g f y x)
        (pt (ofAlgHom (commEquiv A B).toAlgHom)) := by
  unfold braidingSquare
  exact app_twistSquare_hom _ _ _ _ _ _ _ _

/-- The pentagonator cell: two bimodules of one rebracketing of four factors. -/
noncomputable def pentagonatorCell (A B C D : Alg2 k) :
    tensorBimodule (ofAlgHom (assocEquiv A B C).toAlgHom) (𝟙 D) ≫ ofAlgHom (assocEquiv A
      (tensorAlg B C) D).toAlgHom ≫ tensorBimodule (𝟙 A) (ofAlgHom (assocEquiv B C D).toAlgHom) ≅
      ofAlgHom (assocEquiv (tensorAlg A B) C D).toAlgHom ≫ ofAlgHom (assocEquiv A B (tensorAlg C
        D)).toAlgHom :=
  cellOfAlgHom
    (compToAlgHom (tensorToAlgHom (Iso.refl _) ofAlgHomId.symm) (compToAlgHom (Iso.refl _)
      (tensorToAlgHom ofAlgHomId.symm (Iso.refl _))))
    (compToAlgHom (Iso.refl _) (Iso.refl _))
    (AlgHom.toLinearMap_injective (TensorProduct.ext_fourfold fun _ _ _ _ => rfl))

instance preservesPtPentagonatorCell (A B C D : Alg2 k) :
    PreservesPt (pentagonatorCell A B C D).hom :=
  by unfold pentagonatorCell; infer_instance

/-- The middle unit cell: inserting and removing a factor `k` is the identity. -/
noncomputable def middleUnitCell (A B : Alg2 k) :
    tensorBimodule (ofAlgHom (rightUnitEquiv A).toAlgHom) (𝟙 B) ≫ ofAlgHom (assocEquiv A (unitAlg
      k) B).toAlgHom ≫ tensorBimodule (𝟙 A) (ofAlgHom (leftUnitEquiv B).toAlgHom) ≅
      𝟙 (tensorAlg A B) :=
  cellOfAlgHom
    (compToAlgHom (tensorToAlgHom (Iso.refl _) ofAlgHomId.symm) (compToAlgHom (Iso.refl _)
      (tensorToAlgHom ofAlgHomId.symm (Iso.refl _))))
    ofAlgHomId.symm
    (AlgHom.toLinearMap_injective (TensorProduct.ext' fun a b =>
      congrArg (a ⊗ₜ[k] ·) (one_smul k b)))

instance preservesPtMiddleUnitCell (A B : Alg2 k) :
    PreservesPt (middleUnitCell A B).hom :=
  by unfold middleUnitCell; infer_instance

/-- The left unit cell: two bimodules of the removal of a first factor `k`. -/
noncomputable def leftUnitCell (A B : Alg2 k) :
    tensorBimodule (ofAlgHom (leftUnitEquiv A).toAlgHom) (𝟙 B) ≅
      ofAlgHom (assocEquiv (unitAlg k) A B).toAlgHom ≫ ofAlgHom (leftUnitEquiv (tensorAlg A
        B)).toAlgHom :=
  cellOfAlgHom
    (tensorToAlgHom (Iso.refl _) ofAlgHomId.symm)
    (compToAlgHom (Iso.refl _) (Iso.refl _))
    (AlgHom.toLinearMap_injective (TensorProduct.ext_threefold fun c a b =>
      (TensorProduct.smul_tmul' c a b).symm))

instance preservesPtLeftUnitCell (A B : Alg2 k) :
    PreservesPt (leftUnitCell A B).hom :=
  by unfold leftUnitCell; infer_instance

/-- The right unit cell: two bimodules of the addition of a last factor `k`. -/
noncomputable def rightUnitCell (A B : Alg2 k) :
    tensorBimodule (𝟙 A) (ofAlgHom (rightUnitEquiv B).toAlgHom) ≅
      ofAlgHom (rightUnitEquiv (tensorAlg A B)).toAlgHom ≫ ofAlgHom (assocEquiv A B (unitAlg
        k)).toAlgHom :=
  cellOfAlgHom
    (tensorToAlgHom ofAlgHomId.symm (Iso.refl _))
    (compToAlgHom (Iso.refl _) (Iso.refl _))
    (AlgHom.toLinearMap_injective (TensorProduct.ext' fun _ _ => rfl))

instance preservesPtRightUnitCell (A B : Alg2 k) :
    PreservesPt (rightUnitCell A B).hom :=
  by unfold rightUnitCell; infer_instance

/-- The first hexagonator cell: moving one factor past two. -/
noncomputable def hexagonatorForwardCell (A B C : Alg2 k) :
    ofAlgHom (assocEquiv A B C).toAlgHom ≫ ofAlgHom (commEquiv A (tensorAlg B C)).toAlgHom ≫
      ofAlgHom (assocEquiv B C A).toAlgHom ≅
      tensorBimodule (ofAlgHom (commEquiv A B).toAlgHom) (𝟙 C) ≫ ofAlgHom (assocEquiv B A
        C).toAlgHom ≫ tensorBimodule (𝟙 B) (ofAlgHom (commEquiv A C).toAlgHom) :=
  cellOfAlgHom
    (compToAlgHom (Iso.refl _) (compToAlgHom (Iso.refl _) (Iso.refl _)))
    (compToAlgHom (tensorToAlgHom (Iso.refl _) ofAlgHomId.symm) (compToAlgHom (Iso.refl _)
      (tensorToAlgHom ofAlgHomId.symm (Iso.refl _))))
    (AlgHom.toLinearMap_injective (TensorProduct.ext_threefold fun _ _ _ => rfl))

instance preservesPtHexagonatorForwardCell (A B C : Alg2 k) :
    PreservesPt (hexagonatorForwardCell A B C).hom :=
  by unfold hexagonatorForwardCell; infer_instance

/-- The second hexagonator cell: moving two factors past one. -/
noncomputable def hexagonatorReverseCell (A B C : Alg2 k) :
    ofAlgHom (assocEquiv A B C).symm.toAlgHom ≫ ofAlgHom (commEquiv (tensorAlg A B) C).toAlgHom ≫
      ofAlgHom (assocEquiv C A B).symm.toAlgHom ≅
      tensorBimodule (𝟙 A) (ofAlgHom (commEquiv B C).toAlgHom) ≫ ofAlgHom (assocEquiv A C
        B).symm.toAlgHom ≫ tensorBimodule (ofAlgHom (commEquiv A C).toAlgHom) (𝟙 B) :=
  cellOfAlgHom
    (compToAlgHom (Iso.refl _) (compToAlgHom (Iso.refl _) (Iso.refl _)))
    (compToAlgHom (tensorToAlgHom ofAlgHomId.symm (Iso.refl _)) (compToAlgHom (Iso.refl _)
      (tensorToAlgHom (Iso.refl _) ofAlgHomId.symm)))
    (AlgHom.toLinearMap_injective (TensorProduct.ext (LinearMap.ext fun _ =>
      TensorProduct.ext' fun _ _ => rfl)))

instance preservesPtHexagonatorReverseCell (A B C : Alg2 k) :
    PreservesPt (hexagonatorReverseCell A B C).hom :=
  by unfold hexagonatorReverseCell; infer_instance

/-- The syllepsis cell: exchanging two factors twice is the identity. -/
noncomputable def syllepsisCell (A B : Alg2 k) :
    𝟙 (tensorAlg A B) ≅
      ofAlgHom (commEquiv A B).toAlgHom ≫ ofAlgHom (commEquiv B A).toAlgHom :=
  cellOfAlgHom
    ofAlgHomId.symm
    (compToAlgHom (Iso.refl _) (Iso.refl _))
    (AlgHom.toLinearMap_injective (TensorProduct.ext' fun _ _ => rfl))

instance preservesPtSyllepsisCell (A B : Alg2 k) :
    PreservesPt (syllepsisCell A B).hom :=
  by unfold syllepsisCell; infer_instance

/-- The data, without the laws, of the symmetric monoidal structure of the Morita bicategory: the
unit `k`, the tensor product over `k`, the bimodules of the canonical isomorphisms of algebras as
structure 1-morphisms, and the canonical isomorphisms of bimodules as structure 2-cells.



-/
@[reducible]
noncomputable def symmetricMonoidalData : SymmetricMonoidalBicategoryData (Alg2 k) where
  unit := unitAlg k
  tensor := tensorPseudofunctor
  associator A B C := ofAlgEquiv (assocEquiv A B C)
  associatorNat f g h := associatorSquare f g h
  leftUnitor A := ofAlgEquiv (leftUnitEquiv A)
  leftUnitorNat f := leftUnitorSquare f
  rightUnitor A := ofAlgEquiv (rightUnitEquiv A)
  rightUnitorNat f := rightUnitorSquare f
  braiding A B := ofAlgHom (commEquiv A B).toAlgHom
  braidingNat f g := braidingSquare f g
  pentagonator A B C D := pentagonatorCell A B C D
  middleUnit A B := middleUnitCell A B
  leftUnit A B := leftUnitCell A B
  rightUnit A B := rightUnitCell A B
  hexagonatorForward A B C := hexagonatorForwardCell A B C
  hexagonatorReverse A B C := hexagonatorReverseCell A B C
  syllepsis A B := syllepsisCell A B

end Canon.Alg2
