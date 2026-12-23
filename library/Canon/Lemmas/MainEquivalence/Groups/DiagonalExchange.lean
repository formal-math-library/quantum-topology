import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.MainEquivalence.Isogeny
import Canon.MainEquivalence.Product

/-!
# The diagonal of a product of two equal groups and a torus

The product `G × G × T` of a group with itself and a torus has the automorphism that exchanges the
factors and inverts the torus. The diagonal of `G × G` is fixed by it.

## Main definitions

* `MainEquivalence.diagonalHom`: the diagonal.
* `MainEquivalence.exchangeHom`: the exchange of the factors.

## Main results

* `MainEquivalence.IsIsogeny.comp_diagonalHom`, `MainEquivalence.IsIsogeny.comp_exchangeHom`: the
  two maps on the torus of an isogenous group.
* `MainEquivalence.IsProduct.map_diagonalHom`, `MainEquivalence.IsProduct.map_exchangeHom`: the two
  maps on the vectors of a pinning.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct AddMonoidAlgebra

universe u

namespace MainEquivalence

section Homs

variable {k : Type u} [Field k] {H W X : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup W]
  [AddCommGroup X]

/-- The trivial homomorphism of tori. -/
theorem mapDomainBialgHom_zero (c : AddMonoidAlgebra k W) :
    mapDomainBialgHom k (0 : W →+ X) c = algebraMap k _ (counit (R := k) c) := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single w r => simp [coe_algebraMap]

/-- The inverse in a torus. -/
theorem mapDomainBialgHom_neg_id (c : AddMonoidAlgebra k W) :
    mapDomainBialgHom k (-AddMonoidHom.id W) c = antipode k c := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add c d hc hd => rw [map_add, map_add, hc, hd]
  | single w r => simp

variable (k H W) in
/-- The homomorphism `g ↦ (g, g, 1)`, on functions. -/
def diagonalHom : (H ⊗[k] H) ⊗[k] AddMonoidAlgebra k W →ₐc[k] H :=
  (Bialgebra.TensorProduct.rid k k H : H ⊗[k] k →ₐc[k] H).comp
    (Bialgebra.TensorProduct.map (Bialgebra.mulBialgHom k H)
      (Bialgebra.counitBialgHom k (AddMonoidAlgebra k W)))

theorem diagonalHom_tmul (a b : H) (c : AddMonoidAlgebra k W) :
    diagonalHom k H W ((a ⊗ₜ b) ⊗ₜ c) = counit (R := k) c • (a * b) := by
  simp [diagonalHom]

variable (k H W) in
/-- The automorphism `(g, h, t) ↦ (h, g, t⁻¹)`, on functions. -/
def exchangeHom : (H ⊗[k] H) ⊗[k] AddMonoidAlgebra k W →ₐc[k]
    (H ⊗[k] H) ⊗[k] AddMonoidAlgebra k W :=
  Bialgebra.TensorProduct.map (Bialgebra.TensorProduct.comm k H H : H ⊗[k] H →ₐc[k] H ⊗[k] H)
    (mapDomainBialgHom k (-AddMonoidHom.id W))

theorem exchangeHom_tmul (a b : H) (c : AddMonoidAlgebra k W) :
    exchangeHom k H W ((a ⊗ₜ b) ⊗ₜ c) = (b ⊗ₜ a) ⊗ₜ antipode k c :=
  congrArg ((b ⊗ₜ[k] a) ⊗ₜ[k] ·) (mapDomainBialgHom_neg_id c)

variable (k H W) in
/-- The exchange of the factors fixes the diagonal. -/
theorem diagonalHom_comp_exchangeHom :
    (diagonalHom k H W).comp (exchangeHom k H W) = diagonalHom k H W := by
  refine BialgHom.ext fun x ↦ LinearMap.congr_fun (TensorProduct.ext_threefold
    (g := ((diagonalHom k H W).comp (exchangeHom k H W)).toLinearMap)
    (h := (diagonalHom k H W).toLinearMap) fun a b c ↦ ?_) x
  change diagonalHom k H W (exchangeHom k H W _) = diagonalHom k H W _
  rw [exchangeHom_tmul, diagonalHom_tmul, diagonalHom_tmul, counit_antipode, mul_comm]

end Homs

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' X W V U X' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [AddCommGroup W] [Module.Free ℤ W] [Module.Finite ℤ W] [AddCommGroup V]
  [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup U] [Module.Free ℤ U] [Module.Finite ℤ U]
  [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X'] {P : Pinning k H X}
  {T : Pinning k (AddMonoidAlgebra k W) W} {PP : Pinning k (H ⊗[k] H) V}
  {R : Pinning k ((H ⊗[k] H) ⊗[k] AddMonoidAlgebra k W) U} {P' : Pinning k H' X'} {i₁ i₂ : X →+ V}
  {j : V →+ U} {j' : W →+ U} {f : U →+ X'} {φ : (H ⊗[k] H) ⊗[k] AddMonoidAlgebra k W →ₐc[k] H'}

/-- The torus of a group isogenous to a product of three groups. -/
theorem IsIsogeny.torus_tmul (hφ : IsIsogeny P' R φ f) (hP : IsProduct P P PP i₁ i₂)
    (hR : IsProduct PP T R j j') (a b c) :
    P'.torus (φ ((a ⊗ₜ b) ⊗ₜ c)) = mapDomainBialgHom k (f.comp (j.comp i₁)) (P.torus a) *
      mapDomainBialgHom k (f.comp (j.comp i₂)) (P.torus b) *
        mapDomainBialgHom k (f.comp j') (T.torus c) := by
  simp only [hφ.torus_apply, hR.torus_tmul, hP.torus_tmul, map_mul,
    mapDomainBialgHom_mapDomainBialgHom]

/-- The diagonal on the tori. -/
theorem IsIsogeny.comp_diagonalHom (hφ : IsIsogeny P' R φ f) (hP : IsProduct P P PP i₁ i₂)
    (hR : IsProduct PP T R j j') {ν : X' →+ X} (h₁ : ν.comp (f.comp (j.comp i₁)) = .id X)
    (h₂ : ν.comp (f.comp (j.comp i₂)) = .id X) (h₃ : ν.comp (f.comp j') = 0) :
    ((mapDomainBialgHom k ν).comp P'.torus).comp φ = P.torus.comp (diagonalHom k H W) := by
  refine BialgHom.ext fun x ↦ LinearMap.congr_fun (TensorProduct.ext_threefold
    (g := (((mapDomainBialgHom k ν).comp P'.torus).comp φ).toLinearMap)
    (h := (P.torus.comp (diagonalHom k H W)).toLinearMap) fun a b c ↦ ?_) x
  change mapDomainBialgHom k ν (P'.torus (φ ((a ⊗ₜ b) ⊗ₜ c))) = P.torus (diagonalHom k H W _)
  rw [hφ.torus_tmul hP hR, diagonalHom_tmul, map_mul, map_mul, map_smul, map_mul]
  simp only [mapDomainBialgHom_mapDomainBialgHom, h₁, h₂, h₃, mapDomainBialgHom_zero,
    mapDomainBialgHom_id, BialgHom.id_apply, CoalgHomClass.counit_comp_apply]
  rw [Algebra.smul_def, mul_comm]

/-- The exchange of the factors on the tori. -/
theorem IsIsogeny.comp_exchangeHom (hφ : IsIsogeny P' R φ f) (hP : IsProduct P P PP i₁ i₂)
    (hR : IsProduct PP T R j j') {σ : X' →+ X'}
    (h₁ : σ.comp (f.comp (j.comp i₁)) = f.comp (j.comp i₂))
    (h₂ : σ.comp (f.comp (j.comp i₂)) = f.comp (j.comp i₁)) (h₃ : σ.comp (f.comp j') = -f.comp j') :
    ((mapDomainBialgHom k σ).comp P'.torus).comp φ =
      P'.torus.comp (φ.comp (exchangeHom k H W)) := by
  refine BialgHom.ext fun x ↦ LinearMap.congr_fun (TensorProduct.ext_threefold
    (g := (((mapDomainBialgHom k σ).comp P'.torus).comp φ).toLinearMap)
    (h := (P'.torus.comp (φ.comp (exchangeHom k H W))).toLinearMap) fun a b c ↦ ?_) x
  change mapDomainBialgHom k σ (P'.torus (φ ((a ⊗ₜ b) ⊗ₜ c))) =
    P'.torus (φ (exchangeHom k H W _))
  rw [hφ.torus_tmul hP hR, exchangeHom_tmul, hφ.torus_tmul hP hR, Hopf.bialgHom_antipode,
    ← mapDomainBialgHom_neg_id, map_mul, map_mul]
  simp only [mapDomainBialgHom_mapDomainBialgHom, h₁, h₂, h₃]
  rw [show -f.comp j' = (f.comp j').comp (-AddMonoidHom.id W) by ext; simp]
  ring

/-- The exchange of the factors exchanges their pinning vectors. -/
theorem IsProduct.map_exchangeHom (hP : IsProduct P P PP i₁ i₂) (hR : IsProduct PP T R j j') (α) :
    PointDerivation.map (exchangeHom k H W) (R.rootVector (j (i₁ α))) = R.rootVector (j (i₂ α)) ∧
      PointDerivation.map (exchangeHom k H W) (R.rootVector (j (i₂ α))) =
        R.rootVector (j (i₁ α)) := by
  constructor <;>
  refine PointDerivation.ext fun x ↦ LinearMap.congr_fun (TensorProduct.ext_threefold
    fun a b c ↦ ?_) x <;>
  rw [PointDerivation.toForm_map, exchangeHom_tmul, hR.rootVector_left, hR.rootVector_left,
    hP.rootVector_left, hP.rootVector_right, HopfAlgebra.counit_antipode, mul_comm (counit _)]

/-- The pinning vectors of the diagonal. -/
theorem IsProduct.map_diagonalHom (hP : IsProduct P P PP i₁ i₂) (hR : IsProduct PP T R j j') (α) :
    PointDerivation.map (diagonalHom k H W) (P.rootVector α) =
      R.rootVector (j (i₁ α)) + R.rootVector (j (i₂ α)) := by
  refine PointDerivation.ext fun x ↦ LinearMap.congr_fun (TensorProduct.ext_threefold
    fun a b c ↦ ?_) x
  rw [PointDerivation.toForm_map, diagonalHom_tmul, map_smul, PointDerivation.toForm_mul, map_add,
    LinearMap.add_apply, hR.rootVector_left, hR.rootVector_left, hP.rootVector_left,
    hP.rootVector_right, smul_eq_mul]
  ring

end MainEquivalence

end
