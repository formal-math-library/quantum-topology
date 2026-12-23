import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.AffineSpace
import Canon.Lemmas.Supplements.EtaleCohomology.MappingCones

/-!
# Germs of classes on a line

Let `O` be a strict localisation of `P`, and a section of the line over it. By smooth base change, a
class on an étale algebra over the line over `P` vanishes on an étale neighbourhood of the image of
`O`, if its restriction to `O` is zero. This is shown after an extension of scalars from `P` to any
algebra `E`, for example a localisation.

## Main results

* `EtaleCohomology.isTorsionEquiv_map_of_weaklyEtale`: smooth base change.
* `EtaleCohomology.exists_etale_d_eq`: the neighbourhood.
-/

universe u v

open CategoryTheory StatementNotions StatementNotions.EtaleCohomology
open ComparisonTheorems.GeometricCanonicalBasis StatementNotions.EtaleCohomology.FunctorComplex
open scoped TensorProduct Polynomial

namespace Supplements.EtaleCohomology

/-- If a cocycle becomes the coboundary of `z` over a filtered colimit of algebras, it is the
coboundary of an element with image `z` over a member. -/
theorem exists_d_eq_of_ind {k : Type u} [CommRing k] {G : FunctorComplex.{v} (CommAlgCat.{u} k)}
    (hG : ∀ n, IsFlasque (G.X n)) {R A B C : Type u} [CommRing R] [CommRing A] [Algebra k A]
    [Algebra R A] [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B] [CommRing C]
    [Algebra R C] {P : ObjectProperty (CommAlgCat.{u} R)}
    (hC : ObjectProperty.ind.{u} P (.of R C)) (i : CommAlgCat.of R B ⟶ .of R C) {n : ℤ}
    {b : G.obj (n + 1) ((baseChange k R A).obj (.of R B))}
    {z : G.obj n ((baseChange k R A).obj (.of R C))}
    (hz : G.d n _ z = G.map _ ((baseChange k R A).map i) b) :
    ∃ (W : CommAlgCat.{u} R) (h : CommAlgCat.of R B ⟶ W) (j : W ⟶ .of R C), P W ∧ h ≫ j = i ∧
      ∃ z', G.d n _ z' = G.map _ ((baseChange k R A).map h) b ∧
        G.map _ ((baseChange k R A).map j) z' = z := by
  obtain ⟨I, _, _, D, hD⟩ := hC
  have hF (m : ℤ) := (hG m).preservesFilteredColimits
  let T := baseChange k R A
  obtain ⟨i₀, g, hg⟩ := exists_comp_eq_of_isColimit D.isColimit i.hom
  have hg : CommAlgCat.ofHom g ≫ D.ι.app i₀ = i := CommAlgCat.hom_ext hg
  obtain ⟨i₁, z, rfl⟩ := exists_map_eq_of_isColimit (F := T ⋙ G.X n) D.isColimit z
  obtain ⟨i₂, α, β, -⟩ := IsFilteredOrEmpty.cocone_objs i₀ i₁
  let z' : G.obj (n + 1) (T.obj (D.diag.obj i₂)) := G.d n _ (G.map _ (T.map (D.diag.map β)) z) -
    G.map _ (T.map (CommAlgCat.ofHom g ≫ D.diag.map α)) b
  have hz' : G.map (n + 1) (T.map (D.ι.app i₂)) z' = 0 := by
    rw [map_sub, ← d_map, ← map_comp, ← map_comp, ← T.map_comp, ← T.map_comp, Category.assoc, D.w,
      D.w, hg]
    exact sub_eq_zero.2 hz
  obtain ⟨i₃, γ, hγ⟩ := exists_map_eq_zero_of_isColimit (F := T ⋙ G.X (n + 1)) D.isColimit hz'
  refine ⟨D.diag.obj i₃, CommAlgCat.ofHom g ≫ D.diag.map (α ≫ γ), D.ι.app i₃, hD i₃, ?_,
    G.map _ (T.map (D.diag.map (β ≫ γ))) z, ?_, ?_⟩
  · rw [Category.assoc, D.w, hg]
  · change G.map (n + 1) (T.map (D.diag.map γ)) _ = 0 at hγ
    rwa [map_sub, sub_eq_zero, ← d_map, ← map_comp, ← map_comp, ← T.map_comp, ← T.map_comp,
      Category.assoc, ← D.diag.map_comp, ← D.diag.map_comp] at hγ
  · rw [← map_comp, ← T.map_comp, D.w]
    rfl

attribute [local instance] Polynomial.algebra

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0) {P O B : Type u} [CommRing P] [Algebra k P] [CommRing O] [IsLocalRing O]
  [Algebra P O] [Algebra.WeaklyEtale P O] [Algebra P[X] O] [IsScalarTower P P[X] O] [CommRing B]
  [Algebra P[X] B]

include hN

/-- Let `B` be a strict localisation of the line over `P`. A local homomorphism from `B` to a strict
localisation of `P` is an equivalence, also after extensions of scalars. -/
theorem isTorsionEquiv_map_of_weaklyEtale [IsLocalRing B] [HasEtaleSections B]
    [Algebra.WeaklyEtale P[X] B] (f : B →ₐ[P[X]] O) [IsLocalHom f] (E : Type u) [CommRing E]
    [Algebra k E] [Algebra P E] [IsScalarTower k P E] :
    J.IsTorsionEquiv N ((Algebra.TensorProduct.map (AlgHom.id E[X] E[X]) f).restrictScalars k) := by
  let : Algebra P B := ((algebraMap P[X] B).comp Polynomial.C).toAlgebra
  have : IsScalarTower P P[X] B := .of_algebraMap_eq' rfl
  obtain ⟨O', _, _, _, _, _, _, hO', _, hB⟩ := exists_isStrictLocalization_polynomial P B
  have := hO'.isLocalRing
  have := hO'.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hO'.ind_etaleAlgebras
  let : Algebra O' O := (f.toRingHom.comp (algebraMap O' B)).toAlgebra
  have : IsScalarTower P O' O := .of_algebraMap_eq fun p ↦
    ((f.restrictScalars P).commutes p).symm.trans
      (congr_arg f (IsScalarTower.algebraMap_apply P O' B p))
  have : Algebra.WeaklyEtale O' O := weaklyEtale_of_isScalarTower P O' O
  have : IsLocalHom f.toRingHom := ⟨IsLocalHom.map_nonunit (f := f)⟩
  have : IsLocalHom (algebraMap O' O) := RingHom.isLocalHom_comp _ _
  let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom P O' O)
    (WeaklyEtale.bijective_algebraMap O' O)
  let : Algebra k O' := ((algebraMap P O').comp (algebraMap k P)).toAlgebra
  have : IsScalarTower k P O' := .of_algebraMap_eq' rfl
  let : Algebra k B := ((algebraMap O' B).comp (algebraMap k O')).toAlgebra
  have : IsScalarTower k O' B := .of_algebraMap_eq' rfl
  have : IsScalarTower k P B := .to₁₂₄ k P O' B
  let c : (O' ⊗[P] E) ⊗[O'] B ≃ₐ[k] E[X] ⊗[P[X]] B :=
    ((Algebra.TensorProduct.comm O' (O' ⊗[P] E) B).restrictScalars k).trans
      (((Algebra.TensorProduct.cancelBaseChange P O' O' B E).restrictScalars k).trans
        (((Algebra.TensorProduct.comm P B E).restrictScalars k).trans
          ((Algebra.IsPushout.cancelBaseChangeAlg P E P[X] E[X] B).symm.restrictScalars k)))
  let c' := (((Algebra.TensorProduct.congr e AlgEquiv.refl).trans
    (Algebra.TensorProduct.comm P O E)).restrictScalars k).trans
      ((Algebra.IsPushout.cancelBaseChangeAlg P E P[X] E[X] O).symm.restrictScalars k)
  refine .of_comp_right ((FlasqueComplex.isTorsionEquiv_algEquiv c).comp
    (isTorsionEquiv_includeLeft J hN hB (O' ⊗[P] E))) ?_
  convert FlasqueComplex.isTorsionEquiv_algEquiv (N := N) c' using 1
  refine AlgHom.ext fun x ↦ ?_
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul o x =>
    refine (congr_arg (Algebra.TensorProduct.map _ f)
      (Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul P E P[X] E[X] B x (o • 1))).trans
        (Eq.trans ?_ (Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul P E P[X] E[X] O x (e o)).symm)
    exact congr_arg (_ ⊗ₜ f ·) (Algebra.algebraMap_eq_smul_one o).symm

private theorem exists_etale_d_eq_aux [HasEtaleSections O] [Algebra.Etale P[X] B]
    (φ : CommAlgCat.of P[X] B ⟶ .of P[X] O) (E : Type u) [CommRing E] [Algebra k E] [Algebra P E]
    [IsScalarTower k P E] {n : ℤ}
    {b : (J.torsionComplex N).obj (n + 1) ((baseChange k P[X] E[X]).obj (.of P[X] B))}
    (hb : (J.torsionComplex N).d _ _ b = 0)
    (h : ∃ v, (J.torsionComplex N).d n _ v =
      (J.torsionComplex N).map _ ((baseChange k P[X] E[X]).map φ) b) :
    ∃ (W : CommAlgCat.{u} P[X]) (i : CommAlgCat.of P[X] B ⟶ W) (ψ : W ⟶ .of P[X] O),
      Algebra.Etale P[X] W ∧ i ≫ ψ = φ ∧ ∃ z, (J.torsionComplex N).d n _ z =
        (J.torsionComplex N).map _ ((baseChange k P[X] E[X]).map i) b := by
  let : Algebra B O := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower P[X] B O := .of_algebraMap_eq fun p ↦ (φ.hom.commutes p).symm
  obtain ⟨C, _, _, _, _, hC, _⟩ := exists_isStrictLocalization_isLocalHom B O
  let : Algebra P[X] C := ((algebraMap B C).comp (algebraMap P[X] B)).toAlgebra
  have : IsScalarTower P[X] B C := .of_algebraMap_eq' rfl
  have : IsScalarTower P[X] C O := .to₁₃₄ P[X] B C O
  have hC := hC.of_etale P[X]
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hC.ind_etaleAlgebras
  let f := IsScalarTower.toAlgHom P[X] C O
  have : IsLocalHom f := ⟨IsLocalHom.map_nonunit (f := algebraMap C O)⟩
  let i := CommAlgCat.ofHom (IsScalarTower.toAlgHom P[X] B C)
  have hi : i ≫ CommAlgCat.ofHom f = φ :=
    CommAlgCat.hom_ext (AlgHom.ext fun b ↦ (IsScalarTower.algebraMap_apply B C O b).symm)
  let T := baseChange k P[X] E[X]
  have hf (m : ℤ) : (J.torsionComplex N).IsEquivAt m (T.map (CommAlgCat.ofHom f)) :=
    FlasqueComplex.isTorsionEquiv_iff.1 (isTorsionEquiv_map_of_weaklyEtale J hN f E) m
  obtain ⟨v, hv⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, -, hw, -⟩ := hf m ((J.torsionComplex N).map _ (T.map i) b) v
    (by rw [d_map, hb, map_zero]) (by rw [hv, ← hi, T.map_comp, map_comp])
  obtain ⟨W, h, j, hW, hj, z, hz, -⟩ := exists_d_eq_of_ind (J.isFlasque_torsionComplex N)
    hC.ind_etaleAlgebras i hw
  exact ⟨W, h, j ≫ CommAlgCat.ofHom f, hW, by rw [← Category.assoc, hj, hi], z, hz⟩

/-- A class on an étale algebra over the line vanishes near a section of the line over a strictly
local ring, if its restriction to the section vanishes. -/
theorem exists_etale_d_eq [HasEtaleSections O] [Algebra.Etale P[X] B] (φ : B →ₐ[P[X]] O)
    (E : Type u) [CommRing E] [Algebra k E] [Algebra P E] [IsScalarTower k P E] {n : ℤ}
    {b : (J.torsionComplex N).obj (n + 1) (.of k (E[X] ⊗[P[X]] B))}
    (hb : (J.torsionComplex N).d _ _ b = 0)
    (h : ∃ v, (J.torsionComplex N).d n _ v = (J.torsionComplex N).map _ (CommAlgCat.ofHom
      ((Algebra.TensorProduct.map (AlgHom.id E[X] E[X]) φ).restrictScalars k)) b) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra P[X] W) (i : B →ₐ[P[X]] W) (ψ : W →ₐ[P[X]] O),
      Algebra.Etale P[X] W ∧ ψ.comp i = φ ∧ ∃ z, (J.torsionComplex N).d n _ z =
        (J.torsionComplex N).map _ (CommAlgCat.ofHom
          ((Algebra.TensorProduct.map (AlgHom.id E[X] E[X]) i).restrictScalars k)) b := by
  obtain ⟨W, i, ψ, hW, hi, hz⟩ := exists_etale_d_eq_aux J hN (CommAlgCat.ofHom φ) E hb h
  exact ⟨W, inferInstance, inferInstance, i.hom, ψ.hom, hW, congr_arg CommAlgCat.Hom.hom hi, hz⟩

end Supplements.EtaleCohomology
