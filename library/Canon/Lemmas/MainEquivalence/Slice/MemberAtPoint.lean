import Canon.Lemmas.MainEquivalence.Slice.PointForms
import Canon.MainEquivalence.SliceMember

/-!
# The members of a slice at the rational point

A map of the bundle of a slice carries one of the connections of the slice to a given connection if
it does so at the rational point of the bundle.

## Main results

* `MainEquivalence.SliceBundle.isMember_iff`
-/

noncomputable section

open ClassicalLanglands.BunG HopfAlgebra PositiveGradedBialgebra TensorProduct TrivSqZeroExt
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)

universe u

namespace MainEquivalence

section Defect

variable {k A A' : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
  (φ : A →ₐ[k] A') (K : Derivation k A' A') (d : SignType → Derivation k A A) (a b : A')

/-- The difference of the derivation `K` and of the combination `d₀ + a (d₁ - d₀) + b (d₋₁ - d₀)`
along the map `φ`. -/
def defect : A →ₗ[k] A' :=
  K.toLinearMap ∘ₗ φ.toLinearMap - (φ.toLinearMap ∘ₗ (d 0).toLinearMap +
    LinearMap.mulLeft k a ∘ₗ φ.toLinearMap ∘ₗ (d 1 - d 0).toLinearMap +
    LinearMap.mulLeft k b ∘ₗ φ.toLinearMap ∘ₗ (d (-1) - d 0).toLinearMap)

/-- The values of the difference. -/
theorem defect_apply (x : A) : defect φ K d a b x =
    K (φ x) - (φ (d 0 x) + a * φ (d 1 x - d 0 x) + b * φ (d (-1) x - d 0 x)) :=
  rfl

/-- The difference is a derivation along the map. -/
theorem defect_mul (x y : A) : defect φ K d a b (x * y) =
    φ x * defect φ K d a b y + φ y * defect φ K d a b x := by
  simp only [defect_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, map_sub]
  ring

variable {B B' : Type*} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {φ K d a b}

/-- The difference on the image of a subset on which the derivations are restrictions. -/
theorem forall_defect_eq_zero_iff {ψ : B →ₐ[k] B'} {L : Derivation k B' B'}
    {c : SignType → Derivation k B B} {a' b' : B'} {i : B →ₐ[k] A} {i' : B' →ₐ[k] A'}
    (hi' : Function.Injective i') (hφ : φ.comp i = i'.comp ψ) {e : A} (he : IsUnit (φ e))
    (hK : ∀ x, K (i' x) = φ e * i' (L x)) (hd : ∀ j x, d j (i x) = e * i (c j x)) (ha : i' a' = a)
    (hb : i' b' = b) :
    (∀ x, defect ψ L c a' b' x = 0) ↔ ∀ x, defect φ K d a b (i x) = 0 := by
  refine forall_congr' fun x => ?_
  have h (x) : φ (i x) = i' (ψ x) := DFunLike.congr_fun hφ x
  have h₁ : defect φ K d a b (i x) = φ e * i' (defect ψ L c a' b' x) := by
    simp only [defect_apply, h, hK, hd, map_sub, map_mul, map_add, ← ha, ← hb]
    ring
  rw [h₁, he.mul_right_eq_zero, map_eq_zero_iff _ hi']

end Defect

/-- The difference of equivariant connections is equivariant. -/
theorem isEquivariant_defect {k H A A' : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] {P : RightComodule k H A}
    {Q : RightComodule k H A'} (hQ : Q.IsAlgebraCoaction) {φ : A →ₐ[k] A'}
    (hφ : P.IsEquivariant Q φ.toLinearMap) {K : Derivation k A' A'}
    (hK : Q.IsEquivariant Q K.toLinearMap) {d : SignType → Derivation k A A}
    (hd : ∀ i, P.IsEquivariant P (d i).toLinearMap) {a b : A'} (ha : a ∈ Q.invariants)
    (hb : b ∈ Q.invariants) : P.IsEquivariant Q (defect φ K d a b) := by
  have hadd {f g : A →ₗ[k] A'} (hf : P.IsEquivariant Q f) (hg : P.IsEquivariant Q g) :
      P.IsEquivariant Q (f + g) := by
    rw [RightComodule.IsEquivariant, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      hf, hg]
  have hsub {f g : A →ₗ[k] A'} (hf : P.IsEquivariant Q f) (hg : P.IsEquivariant Q g) :
      P.IsEquivariant Q (f - g) := by
    rw [RightComodule.IsEquivariant, LinearMap.rTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub,
      hf, hg]
  have h (i : SignType) : P.IsEquivariant Q (φ.toLinearMap ∘ₗ (d i).toLinearMap) := hφ.comp (hd i)
  have e : defect φ K d a b = K.toLinearMap ∘ₗ φ.toLinearMap - (φ.toLinearMap ∘ₗ (d 0).toLinearMap +
      LinearMap.mulLeft k a ∘ₗ (φ.toLinearMap ∘ₗ (d 1).toLinearMap -
        φ.toLinearMap ∘ₗ (d 0).toLinearMap) + LinearMap.mulLeft k b ∘ₗ
          (φ.toLinearMap ∘ₗ (d (-1)).toLinearMap - φ.toLinearMap ∘ₗ (d 0).toLinearMap)) :=
    LinearMap.ext fun x => by simp [defect_apply]
  rw [e]
  exact hsub (hK.comp hφ) (hadd (hadd (h 0) ((hQ.isEquivariant_mulLeft ha).comp
    (hsub (h 1) (h 0)))) ((hQ.isEquivariant_mulLeft hb).comp (hsub (h (-1)) (h 0))))

namespace SliceBundle

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ} {C : TwoChartCurve k}
  {E : C.CoordinateFields} {ψ : k ⊗[k] C.A →ₐ[k] F} {S : SliceBundle E ψ D V l} {B : Type u}
  [CommRing B] [Algebra k B] {U : TwoChartTorsor H C B}
  {φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U} {K : FamilyConnection E U} {a b : B}

/-- It suffices to test members over the overlap of the charts. -/
theorem isMember_iff_defect : S.IsMember φ K a b ↔
    ∀ x, defect φ.map K.conn (fun i => (S.conn i).conn) (algebraMap (B ⊗[k] C.A) U.P (a ⊗ₜ 1))
      (algebraMap (B ⊗[k] C.A) U.P (b ⊗ₜ 1)) x = 0 := by
  set a' := algebraMap (B ⊗[k] C.A) U.P (a ⊗ₜ 1)
  set b' := algebraMap (B ⊗[k] C.A) U.P (b ⊗ₜ 1)
  have e₀ : φ.map (algebraMap (k ⊗[k] C.A) S.torsor.P.A (1 ⊗ₜ (E.g : C.A))) =
      algebraMap (B ⊗[k] C.A) U.P.A (1 ⊗ₜ (E.g : C.A)) := (φ.map_algebraMap _).trans (by simp)
  have h₀ := forall_defect_eq_zero_iff (φ := φ.map) (K := K.conn) (d := fun i => (S.conn i).conn)
    (a := a') (b := b') (ψ := φ.map₀) (L := K.conn₀) (c := fun i => (S.conn i).conn₀)
    (a' := algebraMap (B ⊗[k] C.A₀) U.P₀ (a ⊗ₜ 1)) (b' := algebraMap (B ⊗[k] C.A₀) U.P₀ (b ⊗ₜ 1))
    (i := S.torsor.ι₀.toAlgHom) (i' := U.ι₀.toAlgHom) (U.ι₀.injective (C.res₀_injective B)) φ.comm₀
    (e := algebraMap (k ⊗[k] C.A) S.torsor.P.A (1 ⊗ₜ (E.g : C.A)))
    (((E.g.isUnit.map (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A)).map
      (algebraMap _ S.torsor.P.A)).map φ.map)
    (fun x => (K.isRestriction₀ x).trans (congrArg (· * _) e₀.symm))
    (fun i => (S.conn i).isRestriction₀) ((U.ι₀.map_algebraMap _).trans (by simp [a']))
    ((U.ι₀.map_algebraMap _).trans (by simp [b']))
  have h₁ := forall_defect_eq_zero_iff (φ := φ.map) (K := K.conn) (d := fun i => (S.conn i).conn)
    (a := a') (b := b') (ψ := φ.map₁) (L := K.conn₁) (c := fun i => (S.conn i).conn₁)
    (a' := algebraMap (B ⊗[k] C.A₁) U.P₁ (a ⊗ₜ 1)) (b' := algebraMap (B ⊗[k] C.A₁) U.P₁ (b ⊗ₜ 1))
    (i := S.torsor.ι₁.toAlgHom) (i' := U.ι₁.toAlgHom) (U.ι₁.injective (C.res₁_injective B)) φ.comm₁
    (e := 1) (by simp) (fun x => (K.isRestriction₁ x).trans (by rw [map_one, map_one]))
    (fun i x => ((S.conn i).isRestriction₁ x).trans (by rw [map_one]))
    ((U.ι₁.map_algebraMap _).trans (by simp [a'])) ((U.ι₁.map_algebraMap _).trans (by simp [b']))
  refine ⟨fun h x => ?_, fun h => ⟨fun x => sub_eq_zero.1 (h₀.2 (fun x => h _) x),
    fun x => sub_eq_zero.1 (h₁.2 (fun x => h _) x)⟩⟩
  have h₂ := h₀.1 fun x => sub_eq_zero.2 (h.apply₀ x)
  induction x using S.torsor.ι₀.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y =>
    have h₃ : baseDerivation B E.D (Algebra.TensorProduct.map (Algebra.ofId k B)
        (AlgHom.id k C.A) x) = Algebra.TensorProduct.map (Algebra.ofId k B)
          (AlgHom.id k C.A) (baseDerivation k E.D x) := by
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp
    rw [defect_mul, h₂, mul_zero, zero_add, defect_apply, φ.map_algebraMap,
      K.isConnection.apply_algebraMap]
    simp only [(S.conn _).isConnection.apply_algebraMap, sub_self, map_zero, mul_zero, add_zero,
      φ.map_algebraMap, h₃]

variable (hψ : Function.Injective ψ) (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
include hD

/-- The connections have elements at the rational point. -/
theorem exists_isConnectionAt_frame : ∃ c : Points k H (DualNumber (B ⊗[k] F)),
    IsConnectionAt U.P.isAlgebraCoaction K.conn (baseDerivation B D) (S.frame φ) c := by
  refine (existsUnique_isConnectionAt U.P.isTorsor fun x => ?_).exists
  rw [K.isConnection.apply_algebraMap, S.frame_algebraMap, S.frame_algebraMap]
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [hD]

include hψ

/-- **A map of the bundle is a member if it is one at the rational point.** -/
theorem isMember_iff : S.IsMember φ K a b ↔ ∃ c : Points k H (DualNumber (B ⊗[k] F)),
    IsConnectionAt U.P.isAlgebraCoaction K.conn (baseDerivation B D) (S.frame φ) c ∧
      ∀ h : H, (pointHom c h).snd = 1 ⊗ₜ (pointHom (S.elem 0) h).snd +
        a ⊗ₜ ((pointHom (S.elem 1) h).snd - (pointHom (S.elem 0) h).snd) +
        b ⊗ₜ ((pointHom (S.elem (-1)) h).snd - (pointHom (S.elem 0) h).snd) := by
  have key {c : Points k H (DualNumber (B ⊗[k] F))}
      (hc : IsConnectionAt U.P.isAlgebraCoaction K.conn (baseDerivation B D) (S.frame φ) c) :
      S.IsMember φ K a b ↔ ∀ h : H, (pointHom c h).snd = 1 ⊗ₜ (pointHom (S.elem 0) h).snd +
        a ⊗ₜ ((pointHom (S.elem 1) h).snd - (pointHom (S.elem 0) h).snd) +
        b ⊗ₜ ((pointHom (S.elem (-1)) h).snd - (pointHom (S.elem 0) h).snd) := by
    let s := S.point.eval.comp S.reduction.hom.toAlgHom
    let m (i : SignType) : H →ₗ[k] F :=
      (sndHom F F).restrictScalars k ∘ₗ (pointHom (S.elem i)).toLinearMap
    let m' : H →ₗ[k] B ⊗[k] F :=
      (sndHom _ _).restrictScalars k ∘ₗ (pointHom c).toLinearMap
    let M : H →ₗ[k] B ⊗[k] F := m' - (TensorProduct.mk k B F 1 ∘ₗ m 0 +
      TensorProduct.mk k B F a ∘ₗ (m 1 - m 0) + TensorProduct.mk k B F b ∘ₗ (m (-1) - m 0))
    have h₁ (x : S.torsor.P.A) : S.frame φ (defect φ.map K.conn (fun i => (S.conn i).conn)
        (algebraMap (B ⊗[k] C.A) U.P (a ⊗ₜ 1)) (algebraMap (B ⊗[k] C.A) U.P (b ⊗ₜ 1)) x) =
          alongForm S.torsor.P.coaction (Algebra.TensorProduct.includeRight.comp s) M x := by
      have h₂ (y) : S.frame φ (φ.map y) = 1 ⊗ₜ s y := DFunLike.congr_fun (S.frame_comp φ) y
      have h₃ (i) : s ((S.conn i).conn x) = D (s x) + alongForm S.torsor.P.coaction s (m i) x :=
        (S.isConnectionAt i).apply_eq S.torsor.P.isTorsor x
      have h₄ := hc.apply_eq U.P.isTorsor (φ.map x)
      rw [alongForm_apply φ.isEquivariant, S.frame_comp, h₂, baseDerivation_tmul] at h₄
      rw [defect_apply, map_sub, map_add, map_add, map_mul, map_mul, h₄, h₂, h₂, h₂, map_sub,
        map_sub, h₃, h₃, h₃, S.frame_algebraMap, S.frame_algebraMap]
      simp only [M, alongForm_sub, alongForm_add, alongForm_mk, LinearMap.comp_sub,
        add_sub_add_left_eq_sub, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub,
        TensorProduct.tmul_add, mul_sub]
      rw [add_assoc, add_assoc, add_sub_add_left_eq_sub, ← add_assoc]
    have h₂ : Function.Injective fun x => S.frame φ (algebraMap (B ⊗[k] C.A) U.P.A x) := by
      have h₃ : Function.Injective (ψ.comp Algebra.TensorProduct.includeRight).toLinearMap :=
        hψ.comp (Algebra.TensorProduct.includeRight_injective (algebraMap k k).injective)
      convert Module.Flat.lTensor_preserves_injective_linearMap (M := B) _ h₃ using 1
      exact funext fun x => S.frame_algebraMap φ x
    refine isMember_iff_defect.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (b := M = 0) ?_)
    · exact eq_zero_of_alongForm_eq_zero S.torsor.P.isTorsor fun x => by rw [← h₁, h, map_zero]
    · have h₃ := isEquivariant_defect U.P.isAlgebraCoaction φ.isEquivariant
        K.isConnection.isEquivariant (fun i => (S.conn i).isConnection.isEquivariant)
        (U.P.isTorsor.isInvariantOver (a ⊗ₜ 1)) (U.P.isTorsor.isInvariantOver (b ⊗ₜ 1))
      exact eq_zero_of_isEquivariant U.P.isTorsor h₃ h₂ fun x => by simp [h₁, h, alongForm]
    · exact LinearMap.ext_iff.trans (forall_congr' fun x => sub_eq_zero)
  refine ⟨fun h => ?_, fun ⟨c, hc, h⟩ => (key hc).2 h⟩
  obtain ⟨c, hc⟩ := exists_isConnectionAt_frame hD (S := S) (φ := φ) (K := K)
  exact ⟨c, hc, (key hc).1 h⟩

end SliceBundle

end MainEquivalence

end
