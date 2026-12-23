import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairSquares

/-!
# The squares of a section chart

The map of lattice ambients of an invertible family of matrices over a map of algebras is
cartesian over that map. For `R ⊗ K` it is the product of the ambient over `R` with `Spec K`,
twisted by the family: this is the shear `(u, j, V) ↦ (u, j V)` of a chart `U = Spec R` with the
jets `Spec K`. A point of a variety with values in an algebra moves to the product of the variety
with an ambient by base change, so closed immersions into opens do.

## Main results

* `LanglandsSatake.isPullback_familyMap`, `LanglandsSatake.isPullback_familyMap_tensor`
* `LanglandsSatake.exists_isPullback_pairPoint`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a : ℕ) {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

section Map

variable (φ : R →ₐ[k] S) (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) S)
  (hC : ∀ j, ∃ D, C j * D = 1)

/-- The map of the ambients over two algebras given by matrices, over `k`. -/
def familyMap : familySource ρ S a ⟶ familySource ρ R a :=
  Over.homMk (ρ.ambientMap a φ.toRingHom C hC) (by
    show ρ.ambientMap a φ.toRingHom C hC ≫ (ρ.latticeAmbient a R).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      (ρ.latticeAmbient a S).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k S))
    rw [← Category.assoc, ρ.ambientMap_hom a, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp,
      show φ.toRingHom.comp (algebraMap k R) = algebraMap k S from φ.comp_algebraMap])

/-- The map of ambients lies over the map of spectra. -/
theorem familyMap_parameter :
    (familyMap ρ a φ C hC).left ≫ (ρ.latticeAmbient a R).hom =
      (ρ.latticeAmbient a S).hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  ρ.ambientMap_hom a _ C hC

/-- The projections commute with the map of unit matrices. -/
theorem familyMap_one_projection :
    familyMap ρ a φ (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) ≫ ρ.ambientProjection a R =
      ρ.ambientProjection a S := by
  refine Over.OverMorphism.ext ?_
  show ρ.ambientMap a φ.toRingHom _ _ ≫ (ρ.ambientProjection a R).left = _
  rw [MatrixRealisation.ambientProjection_left_eq_ambientMap,
    MatrixRealisation.ambientProjection_left_eq_ambientMap]
  have e : ∀ j, (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) S) *
      (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) R).map φ.toRingHom = 1 := fun j => by
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rw [ρ.ambientMap_comp a _ _ _ _ _ _ fun j => ⟨1, by rw [e j, one_mul]⟩]
  exact ρ.ambientMap_congr a φ.comp_algebraMap (funext e) _ _

/-- **The map of a family of invertible matrices is cartesian over the map of algebras.** -/
theorem isPullback_familyMap :
    IsPullback (familyMap ρ a φ C hC).left (ρ.latticeAmbient a S).hom (ρ.latticeAmbient a R).hom
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  choose D hD using id hC
  have hD' : ∀ j, D j * C j = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hDi : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨C j, hD' j⟩
  let θ := ρ.ambientMap a (RingHom.id S) C hC
  let θ' := ρ.ambientMap a (RingHom.id S) D hDi
  have hθ : ∀ (A B : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) S) (hA : ∀ j, ∃ E, A j * E = 1)
      (hB : ∀ j, ∃ E, B j * E = 1), (∀ j, A j * B j = 1) →
      ρ.ambientMap a (RingHom.id S) A hA ≫ ρ.ambientMap a (RingHom.id S) B hB = 𝟙 _ := by
    intro A B hA hB h
    have e : ∀ j, A j * (B j).map (RingHom.id S) = 1 := fun j => by
      rw [RingHom.coe_id, Matrix.map_id, h j]
    rw [ρ.ambientMap_comp a _ _ _ _ _ _ fun j => ⟨1, by rw [e j, mul_one]⟩]
    exact (ρ.ambientMap_congr a rfl (funext e) _ fun j => ⟨1, mul_one 1⟩).trans
      (ρ.ambientMap_one a fun j => ⟨1, mul_one 1⟩)
  let g := familyMap ρ a φ (fun _ => 1) fun _ => ⟨1, one_mul 1⟩
  have h₁ : IsPullback g.left (ρ.latticeAmbient a S).hom (ρ.latticeAmbient a R).hom
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    refine IsPullback.of_right ?_ (familyMap_parameter ρ a φ _ _)
      (isPullback_ambientProjection ρ a R)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show φ.toRingHom.comp (algebraMap k R) = algebraMap k S from φ.comp_algebraMap,
          ← Over.comp_left,
      familyMap_one_projection]
    exact isPullback_ambientProjection ρ a S
  let e : (ρ.latticeAmbient a S).left ≅ (ρ.latticeAmbient a S).left :=
    ⟨θ', θ, hθ D C hDi hC hD', hθ C D hC hDi hD⟩
  refine h₁.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    show g.left = θ' ≫ ρ.ambientMap a φ.toRingHom C hC
    have e' : ∀ j, D j * (C j).map (RingHom.id S) = 1 := fun j => by
      rw [RingHom.coe_id, Matrix.map_id, hD' j]
    rw [ρ.ambientMap_comp a _ _ _ _ _ _ fun j => ⟨1, by rw [e' j, one_mul]⟩]
    exact ρ.ambientMap_congr a (RingHom.id_comp _).symm (funext fun j => (e' j).symm) _ _
  · rw [Iso.refl_hom, Category.comp_id]
    show _ = θ' ≫ _
    rw [ρ.ambientMap_hom a, show CommRingCat.ofHom (RingHom.id S) = 𝟙 _ from rfl, Spec.map_id,
      Category.comp_id]

end Map

variable (R) (K : Type u) [CommRing K] [Algebra k K]
  (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) (R ⊗[k] K)) (hC : ∀ j, ∃ D, C j * D = 1)

/-- The map from the ambient over `R ⊗ K` to `Spec K`. -/
def tensorParameter : (familySource ρ (R ⊗[k] K) a).left ⟶ Spec (CommRingCat.of K) :=
  (ρ.latticeAmbient a (R ⊗[k] K)).hom ≫ Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K).toRingHom)

/-- **The shear of a chart**: the map of a family over `R ⊗ K` to the ambient over `R` is the base
change of the spectrum of `K`. -/
theorem isPullback_familyMap_tensor :
    IsPullback (familyMap ρ a (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K) C hC).left
      (tensorParameter ρ a R K) (familySource ρ R a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  let l : R →ₐ[k] R ⊗[k] K := Algebra.TensorProduct.includeLeft
  let r : K →ₐ[k] R ⊗[k] K := Algebra.TensorProduct.includeRight
  have h : IsPullback (Spec.map (CommRingCat.ofHom l.toRingHom))
      (Spec.map (CommRingCat.ofHom r.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k R K)
  have h' := (isPullback_familyMap ρ a l C hC).paste_vert h
  exact h'

/-- The shear has the relative dimension of `K`. -/
theorem smoothOfRelativeDimension_familyMap_tensor {d : ℕ}
    (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    SmoothOfRelativeDimension d
      (familyMap ρ a (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K) C hC).left :=
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange d
  MorphismProperty.of_isPullback (isPullback_familyMap_tensor ρ a R K C hC).flip hd

/-- Composed with the projection, the shear is the action of the family. -/
theorem familyMap_tensor_projection (D : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K)
    (hD : ∀ j, ∃ E, D j * E = 1)
    (hDi : ∀ j, ∃ E, (D j).map
      (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K).toRingHom * E = 1) :
    familyMap ρ a (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K)
        (fun j => (D j).map (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K).toRingHom)
        hDi ≫ ρ.ambientProjection a R =
      familyMap ρ a (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K) (fun _ => 1)
        (fun _ => ⟨1, one_mul 1⟩) ≫ ρ.familyAction a D hD := by
  refine Over.OverMorphism.ext ?_
  let i : K →ₐ[k] R ⊗[k] K := Algebra.TensorProduct.includeRight
  let l : R →ₐ[k] R ⊗[k] K := Algebra.TensorProduct.includeLeft
  show ρ.ambientMap a l.toRingHom (fun j => (D j).map i.toRingHom) hDi ≫
      (ρ.ambientProjection a R).left =
    ρ.ambientMap a i.toRingHom (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) ≫
      ρ.ambientMap a (algebraMap k K) D hD
  rw [MatrixRealisation.ambientProjection_left_eq_ambientMap]
  have e₁ : ∀ j, (D j).map i.toRingHom * (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) R).map
      l.toRingHom = (D j).map i.toRingHom :=
    fun j => by rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  have e₂ : ∀ j, 1 * (D j).map i.toRingHom = (D j).map i.toRingHom := fun j => one_mul _
  rw [ρ.ambientMap_comp a _ _ _ _ _ _ fun j => (hDi j).imp fun E h => by rw [e₁ j, h],
    ρ.ambientMap_comp a _ _ _ _ _ _ fun j => (hDi j).imp fun E h => by rw [e₂ j, h]]
  exact ρ.ambientMap_congr a (l.comp_algebraMap.trans i.comp_algebraMap.symm)
    (funext fun j => (e₁ j).trans (e₂ j).symm) _ _

variable {R} in
/-- **A point moves to pairs by base change.** Let the point `f` with values in `S` factor as `f'`
through an open `U`. The pair of `f` and the projection factors through the part over `U` of the
pairs, and that factor is the base change of `f'`. -/
theorem exists_isPullback_pairPoint {X : Over (Spec (CommRingCat.of k))}
    (f : parameterSpace (k := k) S ⟶ X) (U : X.left.Opens)
    (f' : Spec (CommRingCat.of S) ⟶ U.toScheme) (hf : f' ≫ U.ι = f.left) :
    ∃ g : (familySource ρ S a).left ⟶
        ((prod.fst : X ⨯ ρ.latticeAmbient a k ⟶ X).left ⁻¹ᵁ U).toScheme,
      g ≫ Scheme.Opens.ι _ =
        (prod.lift (familyParameter ρ S a ≫ f) (ρ.ambientProjection a S)).left ∧
      IsPullback g (ρ.latticeAmbient a S).hom
        ((prod.fst : X ⨯ ρ.latticeAmbient a k ⟶ X).left ∣_ U) f' := by
  let A := ρ.latticeAmbient a k
  let Φ := prod.lift (ρ.ambientProjection a S) (familyParameter ρ S a)
  have : IsIso Φ := isIso_familySource_lift ρ S a
  let m := prod.lift (familyParameter ρ S a ≫ f) (ρ.ambientProjection a S)
  let p : X ⨯ A ⟶ X := prod.fst
  have hm : IsPullback m (familyParameter ρ S a) p f := by
    refine ⟨⟨prod.lift_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => prod.lift (s.fst ≫ prod.snd) s.snd ≫ inv Φ) (fun s => ?_) (fun s => ?_)
      fun s t h₁ h₂ => ?_⟩⟩
    · have h₂ : inv Φ ≫ familyParameter ρ S a = prod.snd := by
        rw [IsIso.inv_comp_eq, prod.lift_snd]
      have h₁ : inv Φ ≫ ρ.ambientProjection a S = prod.fst := by
        rw [IsIso.inv_comp_eq, prod.lift_fst]
      apply Limits.prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, Category.assoc, reassoc_of% h₂, prod.lift_snd_assoc]
        exact s.condition.symm
      · rw [Category.assoc, prod.lift_snd, Category.assoc, h₁, prod.lift_fst]
    · rw [Category.assoc, show inv Φ ≫ familyParameter ρ S a = prod.snd by
        rw [IsIso.inv_comp_eq, prod.lift_snd], prod.lift_snd]
    · rw [← cancel_mono Φ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      apply Limits.prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← h₁, Category.assoc, prod.lift_snd]
      · rw [Category.assoc, prod.lift_snd, prod.lift_snd, h₂]
  have hm' : IsPullback m.left (ρ.latticeAmbient a S).hom p.left f.left := hm.map (Over.forget _)
  have hU := isPullback_morphismRestrict p.left U
  let g := hU.lift ((ρ.latticeAmbient a S).hom ≫ f') m.left
    (by rw [Category.assoc, hf]; exact hm'.w.symm)
  refine ⟨g, hU.lift_snd _ _ _, IsPullback.of_right ?_ (hU.lift_fst _ _ _) hU.flip⟩
  rw [hU.lift_snd, hf]
  exact hm'

end SatakePackage.LanglandsSatake

end
