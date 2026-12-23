import Canon.Lemmas.LanglandsSpectral.LS.GroupClasses
import Canon.Lemmas.MainEquivalence.Groups.ProductLie
import Canon.Lemmas.MainEquivalence.Isogeny.AdjointRetraction

/-!
# Adjoint sections of products of torsors

A map of torsors along a homomorphism of groups takes adjoint sections to adjoint sections.  If the
Lie algebra of a group is the sum of those of two groups to which it maps, as for a product, then an
adjoint section of a torsor with maps to torsors of the two groups is the same as one of each.

## Main definitions

* `MainEquivalence.sectionsAlong`: the map of adjoint sections on a punctured disc.
* `MainEquivalence.LieProduct`: the decomposition of a Lie algebra for two homomorphisms.

## Main results

* `MainEquivalence.pullback_sectionsAlong`: the map commutes with restriction.
* `MainEquivalence.exists_sectionsAlong_eq`: adjoint sections with given components.
* `MainEquivalence.exists_pullback_eq_of_component`: a section that agrees with a component lifts to
  one that agrees with the given section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FDComod
open scoped TensorProduct

namespace MainEquivalence

section

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  (w : TorsorMapAlong φ P' P)

/-- The map of adjoint bundles along a map of torsors. -/
def adjointAlong : P'.associatedBundle (adjointComodule k H₁) ⟶
    P.associatedBundle (adjointComodule k H₂) :=
  associatedBundleMap (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left
    P'.schemeAct P'.schemeAct_proj (LieRetraction.lieIncl φ) ≫
      (@asIso _ _ _ _ (w.bundleRestrict (adjointComodule k H₂)) (w.isIso_bundleRestrict _)).inv

/-- **Adjoint sections along a map of torsors** over a homomorphism. -/
def sectionsAlong : DiscSections D P' →ₗ[PuncturedDiscData.functionsFunctor.obj D]
    DiscSections D P where
  toFun := (adjointAlong w).app ⊤
  map_add' := map_add ((adjointAlong w).app ⊤).hom
  map_smul' _ s := Scheme.Modules.Hom.app_smul (adjointAlong w) _ s

/-- Their values are the images of the values under the differential. -/
theorem valAlong_sectionsAlong (s : DiscSections D P') :
    valAlong w (sectionsAlong w s) = (lieMap φ).lTensor _ s.val := by
  have h : adjointAlong w ≫ w.bundleRestrict _ = associatedBundleMap
      (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left P'.schemeAct
        P'.schemeAct_proj (LieRetraction.lieIncl φ) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
  exact congrArg (fun f => Subtype.val (f.app ⊤ s)) h

section Restriction

variable {f : D ⟶ D'}
  {Q' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {Q : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  (v : TorsorMapAlong φ Q' Q)
  (m' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q' P')
  (m : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q P)
  (h : m'.hom ≫ w.hom = v.hom ≫ m.hom)

include h in
/-- **They commute with restriction.** -/
theorem pullback_sectionsAlong (s : DiscSections D P') :
    DiscSections.pullback f m (sectionsAlong w s) =
      sectionsAlong v (DiscSections.pullback f m' s) := by
  refine injective_valAlong v ?_
  rw [valAlong_pullback w v m' m h, valAlong_sectionsAlong, valAlong_sectionsAlong,
    DiscSections.val_pullback, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

end Restriction

end

section Products

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H]
  [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]

/-- The Lie algebra of a group as the sum of those of two groups to which it maps. -/
structure LieProduct (ι₁ : H₁ →ₐc[k] H) (ι₂ : H₂ →ₐc[k] H) where
  /-- The inclusion of the first Lie algebra. -/
  left : adjointComodule k H₁ →ₗ[k] adjointComodule k H
  /-- The inclusion of the second Lie algebra. -/
  right : adjointComodule k H₂ →ₗ[k] adjointComodule k H
  fst_left : lieMap ι₁ ∘ₗ left = LinearMap.id
  snd_left : lieMap ι₂ ∘ₗ left = 0
  fst_right : lieMap ι₁ ∘ₗ right = 0
  snd_right : lieMap ι₂ ∘ₗ right = LinearMap.id
  left_add_right : left ∘ₗ lieMap ι₁ + right ∘ₗ lieMap ι₂ = LinearMap.id

variable (k H₁ H₂) in
/-- The Lie algebra of a product of groups. -/
def lieProduct [Algebra.FiniteType k (H₁ ⊗[k] H₂)] :
    LieProduct (includeLeftBialgHom k H₁ H₂) (includeRightBialgHom k H₁ H₂) where
  left := lieMap (leftFactor k H₁ H₂)
  right := lieMap (rightFactor k H₁ H₂)
  fst_left := LinearMap.ext map_includeLeft_map_leftFactor
  snd_left := LinearMap.ext map_includeRight_map_leftFactor
  fst_right := LinearMap.ext map_includeLeft_map_rightFactor
  snd_right := LinearMap.ext map_includeRight_map_rightFactor
  left_add_right := LinearMap.ext fun ξ => (eq_lieLeft_add_lieRight ξ).symm

variable {ι₁ : H₁ →ₐc[k] H} {ι₂ : H₂ →ₐc[k] H}

namespace LieProduct

variable (p : LieProduct ι₁ ι₂)

/-- The two groups in the other order. -/
@[simps]
def symm : LieProduct ι₂ ι₁ where
  left := p.right
  right := p.left
  fst_left := p.snd_right
  snd_left := p.fst_right
  fst_right := p.snd_left
  snd_right := p.fst_left
  left_add_right := (add_comm _ _).trans p.left_add_right

include p in
/-- Tensors agree when their images for the two groups do. -/
theorem eq_of_rTensor_eq {N : Type u} [AddCommGroup N] [Module k N]
    {z z' : adjointComodule k H ⊗[k] N} (h₁ : (lieMap ι₁).rTensor N z = (lieMap ι₁).rTensor N z')
    (h₂ : (lieMap ι₂).rTensor N z = (lieMap ι₂).rTensor N z') : z = z' := by
  have key (z : adjointComodule k H ⊗[k] N) : p.left.rTensor N ((lieMap ι₁).rTensor N z) +
      p.right.rTensor N ((lieMap ι₂).rTensor N z) = z := by
    rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, ← LinearMap.add_apply,
      ← LinearMap.rTensor_add, p.left_add_right, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [← key z, h₁, h₂, key]

/-- The inclusion of the first Lie algebra is equivariant. -/
theorem coact_left (ξ : adjointComodule k H₁) : (adjointComodule k H).coact (p.left ξ) =
    p.left.rTensor H ((ι₁ : H₁ →ₐ[k] H).toLinearMap.lTensor _
      ((adjointComodule k H₁).coact ξ)) := by
  have h₁ : (lieMap ι₁).rTensor H ((adjointComodule k H).coact (p.left ξ)) =
      (ι₁ : H₁ →ₐ[k] H).toLinearMap.lTensor (adjointComodule k H₁)
        ((adjointComodule k H₁).coact (lieMap ι₁ (p.left ξ))) := rTensor_map_adjointCoact ι₁ _
  have h₂ : (lieMap ι₂).rTensor H ((adjointComodule k H).coact (p.left ξ)) =
      (ι₂ : H₂ →ₐ[k] H).toLinearMap.lTensor (adjointComodule k H₂)
        ((adjointComodule k H₂).coact (lieMap ι₂ (p.left ξ))) := rTensor_map_adjointCoact ι₂ _
  refine p.eq_of_rTensor_eq ?_ ?_
  · rw [h₁, ← LinearMap.rTensor_comp_apply, p.fst_left, LinearMap.rTensor_id, LinearMap.id_apply,
      show lieMap ι₁ (p.left ξ) = ξ from LinearMap.congr_fun p.fst_left ξ]
  · rw [h₂, ← LinearMap.rTensor_comp_apply, p.snd_left, LinearMap.rTensor_zero,
      LinearMap.zero_apply, show lieMap ι₂ (p.left ξ) = 0 from LinearMap.congr_fun p.snd_left ξ,
      map_zero, map_zero]

/-- The inclusion of the first Lie algebra, as a map of representations. -/
def leftHom : restrictRep ι₁ (adjointComodule k H₁) ⟶ adjointComodule k H :=
  FDComod.ofHom (M := restrictRep ι₁ (adjointComodule k H₁)) p.left <|
    LinearMap.ext fun ξ => p.coact_left ξ

end LieProduct

variable (p : LieProduct ι₁ ι₂) {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P₁ : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P₂ : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  (w₁ : TorsorMapAlong ι₁ P P₁) (w₂ : TorsorMapAlong ι₂ P P₂)

include p in
/-- Adjoint sections of a product agree when their components do. -/
theorem eq_of_sectionsAlong_eq {s t : DiscSections D P}
    (h₁ : sectionsAlong w₁ s = sectionsAlong w₁ t) (h₂ : sectionsAlong w₂ s = sectionsAlong w₂ t) :
    s = t := by
  have key (s : DiscSections D P) : p.left.lTensor _ (valAlong w₁ (sectionsAlong w₁ s)) +
      p.right.lTensor _ (valAlong w₂ (sectionsAlong w₂ s)) = s.val := by
    rw [valAlong_sectionsAlong, valAlong_sectionsAlong, ← LinearMap.lTensor_comp_apply,
      ← LinearMap.lTensor_comp_apply, ← LinearMap.add_apply, ← LinearMap.lTensor_add,
      p.left_add_right, LinearMap.lTensor_id, LinearMap.id_apply]
  refine DiscSections.ext ?_
  rw [← key s, h₁, h₂, key]

include p in
/-- **Adjoint sections of both factors** are the components of one of the product. -/
theorem exists_sectionsAlong_eq (s₁ : DiscSections D P₁) (s₂ : DiscSections D P₂) :
    ∃ s : DiscSections D P, sectionsAlong w₁ s = s₁ ∧ sectionsAlong w₂ s = s₂ := by
  let e₁ : DiscSections D P := equivariantMap
    (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left P.schemeAct
      P.schemeAct_proj p.leftHom ⊤ ((w₁.bundleRestrict (adjointComodule k H₁)).app ⊤ s₁)
  let e₂ : DiscSections D P := equivariantMap
    (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left P.schemeAct
      P.schemeAct_proj p.symm.leftHom ⊤ ((w₂.bundleRestrict (adjointComodule k H₂)).app ⊤ s₂)
  have h : (e₁ + e₂).val = p.left.lTensor _ (valAlong w₁ s₁) + p.right.lTensor _ (valAlong w₂ s₂) :=
    rfl
  refine ⟨e₁ + e₂, injective_valAlong w₁ ?_, injective_valAlong w₂ ?_⟩
  · rw [valAlong_sectionsAlong, h, map_add, ← LinearMap.lTensor_comp_apply,
      ← LinearMap.lTensor_comp_apply, p.fst_left, p.fst_right, LinearMap.lTensor_id,
      LinearMap.lTensor_zero, LinearMap.zero_apply, add_zero, LinearMap.id_apply]
  · rw [valAlong_sectionsAlong, h, map_add, ← LinearMap.lTensor_comp_apply,
      ← LinearMap.lTensor_comp_apply, p.snd_left, p.snd_right, LinearMap.lTensor_id,
      LinearMap.lTensor_zero, LinearMap.zero_apply, zero_add, LinearMap.id_apply]

variable {f : D ⟶ D'}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P₁' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {Q : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {Q₁ : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {Q₂ : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  (w₁' : TorsorMapAlong ι₁ P' P₁') (w₂' : TorsorMapAlong ι₂ P' P₂)
  (v₁ : TorsorMapAlong ι₁ Q Q₁) (v₂ : TorsorMapAlong ι₂ Q Q₂)
  (m : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q P)
  (m₁ : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q₁ P₁)
  (m₂ : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q₂ P₂)
  (m' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q P')
  (m₁' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q₁ P₁')
  (h₁ : m.hom ≫ w₁.hom = v₁.hom ≫ m₁.hom) (h₂ : m.hom ≫ w₂.hom = v₂.hom ≫ m₂.hom)
  (h₁' : m'.hom ≫ w₁'.hom = v₁.hom ≫ m₁'.hom) (h₂' : m'.hom ≫ w₂'.hom = v₂.hom ≫ m₂.hom)

include p h₁ h₂ h₁' h₂' in
/-- **A section of the first factor that agrees with the component of a section of a product lifts**
to a section of another product with the same second factor that agrees with it. -/
theorem exists_pullback_eq_of_component (s : DiscSections D P) (t : DiscSections D P₁')
    (e : DiscSections.pullback f m₁ (sectionsAlong w₁ s) = DiscSections.pullback f m₁' t) :
    ∃ s' : DiscSections D P', sectionsAlong w₁' s' = t ∧
      DiscSections.pullback f m s = DiscSections.pullback f m' s' := by
  obtain ⟨s', rfl, hs⟩ := exists_sectionsAlong_eq p w₁' w₂' t (sectionsAlong w₂ s)
  refine ⟨s', rfl, eq_of_sectionsAlong_eq p v₁ v₂ ?_ ?_⟩
  · rw [← pullback_sectionsAlong w₁ v₁ m m₁ h₁, e, pullback_sectionsAlong w₁' v₁ m' m₁' h₁']
  · rw [← pullback_sectionsAlong w₂ v₂ m m₂ h₂, ← hs, pullback_sectionsAlong w₂' v₂ m' m₂ h₂']

end Products

end MainEquivalence
