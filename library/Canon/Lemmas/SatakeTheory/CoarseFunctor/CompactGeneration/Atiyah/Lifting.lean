/-
Lifting derivations of the parameters to torsors, and extending them along maps of torsors.
-/
import Canon.Lemmas.AffineGroup.Torsor.EquivariantDerivation
import Canon.Lemmas.AffineGroup.Torsor.HomDerivation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Naturality

/-!
# Lifts of derivations to families of torsors

For a smooth reductive group every derivation of the base of an affine torsor lifts to an
equivariant derivation of the torsor, and equivariant derivations extend along maps of torsors. So
an element of the Atiyah algebra of a family that vanishes at a point of the parameters induces an
infinitesimal automorphism of the fibre there.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.paramDerivation`: a derivation of the parameters on a chart.
* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_lift`,
  `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_extend`: lifts and extensions.
* `SatakeTheory.CoarseFunctor.exists_ofSource_eq_ofTarget`: the automorphism of the fibre.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A derivation of the parameters, extended to the functions on a chart. -/
def paramDerivation {R : Type u} [CommRing R] [Algebra k R] (D : Derivation k R R) (A : Type u)
    [CommRing A] [Algebra k A] : Derivation k (R ⊗[k] A) (R ⊗[k] A) :=
  Derivation.mk' ((D : R →ₗ[k] R).rTensor A) fun x y ↦ by
    induction x with
    | zero => simp
    | add x x' hx hx' =>
      rw [add_mul, map_add, hx, hx', map_add, add_smul, smul_add]
      abel
    | tmul r a =>
      induction y with
      | zero => simp
      | add y y' hy hy' =>
        rw [mul_add, map_add, hy, hy', map_add, add_smul, smul_add]
        abel
      | tmul s b =>
        simp [TensorProduct.add_tmul, mul_comm b a]

@[simp]
theorem paramDerivation_tmul {R A : Type u} [CommRing R] [Algebra k R] (D : Derivation k R R)
    [CommRing A] [Algebra k A] (r : R) (a : A) : paramDerivation D A (r ⊗ₜ a) = D r ⊗ₜ a :=
  rfl

/-- Extended derivations of the parameters commute with maps of charts. -/
theorem paramDerivation_map {R A A' : Type u} [CommRing R] [Algebra k R] (D : Derivation k R R)
    [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] (i : A →ₐ[k] A') (x : R ⊗[k] A) :
    paramDerivation D A' (Algebra.TensorProduct.map (AlgHom.id k R) i x) =
      Algebra.TensorProduct.map (AlgHom.id k R) i (paramDerivation D A x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

namespace IsTorsorDerivation

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {χ : B →ₐ[k] B} {χ' : B' →ₐ[k] B'}
  {i : AffineTorsor.Hom χ P P} {i' : AffineTorsor.Hom χ' P' P'}

/-- Every derivation of the base lifts to an equivariant derivation of a torsor. -/
theorem exists_lift [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hi : ∀ a, i.toAlgHom a = a) (d : Derivation k B B) :
    ∃ δ : P →ₗ[k] P, IsTorsorDerivation i d δ := by
  obtain ⟨δ, h, hd⟩ := P.exists_equivariant_derivation hμ d
  exact ⟨δ, fun a b ↦ by simp [hi], h, hd⟩

/-- Equivariant derivations extend along maps of torsors. -/
theorem exists_extend (hi : ∀ a, i.toAlgHom a = a) (hi' : ∀ a, i'.toAlgHom a = a)
    (f : AffineTorsor.Hom ψ P P') {d : Derivation k B B} {d' : Derivation k B' B'}
    (hd : ∀ b, d' (ψ b) = ψ (d b)) {δ : P →ₗ[k] P} (h : IsTorsorDerivation i d δ) :
    ∃ δ' : P' →ₗ[k] P', IsTorsorDerivation i' d' δ' ∧
      ∀ a, δ' (f.toAlgHom a) = f.toAlgHom (δ a) := by
  obtain ⟨δ', he, hb, hf⟩ := f.exists_derivation
    (Derivation.mk' δ fun a b ↦ by simpa [hi] using h.leibniz a b) h.isEquivariant
    h.apply_algebraMap d' (e := 1) (by simpa using hd)
  exact ⟨δ', ⟨fun a b ↦ by simp [hi'], he, hb⟩, fun a ↦ by simpa using hf a⟩

variable {g : AffineTorsor.Hom ψ P P'}

/-- The difference of equivariant derivations. -/
theorem sub_zsmul {d d' : B →ₗ[k] B'} {δ δ' : P →ₗ[k] P'} (h : IsTorsorDerivation g d δ)
    (h' : IsTorsorDerivation g d' δ') (n : ℤ) :
    IsTorsorDerivation g (d - n • d') (δ - n • δ') := by
  have := h.add (h'.smul (algebraMap ℤ B' (-n)))
  convert this using 1 <;> ext <;> simp [sub_eq_add_neg]

theorem sub {d d' : B →ₗ[k] B'} {δ δ' : P →ₗ[k] P'} (h : IsTorsorDerivation g d δ)
    (h' : IsTorsorDerivation g d' δ') : IsTorsorDerivation g (d - d') (δ - δ') := by
  simpa using h.sub_zsmul h' 1

/-- Vertical derivations of torsors that are induced from compatible ones are compatible. -/
theorem comm_of_comm {B₀ B A₀ A : Type u} [CommRing B₀] [Algebra k B₀]
    [CommRing B] [Algebra k B] [CommRing A₀] [Algebra k A₀] [CommRing A] [Algebra k A]
    {ψ : B₀ →ₐ[k] B} {φ : A₀ →ₐ[k] A} {χ₀ : A₀ →ₐ[k] B₀} {χ : A →ₐ[k] B}
    {P₀ : AffineTorsor k H B₀} {P : AffineTorsor k H B} {Q₀ : AffineTorsor k H A₀}
    {Q : AffineTorsor k H A} {ι : AffineTorsor.Hom ψ P₀ P} {κ : AffineTorsor.Hom φ Q₀ Q}
    {h₀ : AffineTorsor.Hom χ₀ Q₀ P₀} {h : AffineTorsor.Hom χ Q P}
    (hc : ∀ a, ι.toAlgHom (h₀.toAlgHom a) = h.toAlgHom (κ.toAlgHom a))
    {η₀ : B₀ →ₐ[k] B₀} {η : B →ₐ[k] B} {i₀ : AffineTorsor.Hom η₀ P₀ P₀} {i : AffineTorsor.Hom η P P}
    (hi₀ : ∀ a, i₀.toAlgHom a = a) (hi : ∀ a, i.toAlgHom a = a)
    {t₀ : P₀ →ₗ[k] P₀} {t : P →ₗ[k] P} (ht₀ : IsTorsorDerivation i₀ 0 t₀)
    (ht : IsTorsorDerivation i 0 t) {y₀ : Q₀ →ₗ[k] Q₀} {y : Q →ₗ[k] Q}
    (h₀y : ∀ a, t₀ (h₀.toAlgHom a) = h₀.toAlgHom (y₀ a))
    (hy : ∀ a, t (h.toAlgHom a) = h.toAlgHom (y a))
    (hyy : ∀ a, y (κ.toAlgHom a) = κ.toAlgHom (y₀ a)) (a : P₀) :
    t (ι.toAlgHom a) = ι.toAlgHom (t₀ a) := by
  induction a using h₀.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul b a =>
    simp only [map_mul, ι.map_algebraMap, ht.leibniz, ht₀.leibniz, hi, hi₀, ht.apply_algebraMap,
      ht₀.apply_algebraMap, LinearMap.zero_apply, map_zero, mul_zero, add_zero, hc, hy, h₀y, hyy]

end IsTorsorDerivation

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {U : TwoChartTorsor H C R} {F : TwoChartTorsor H C k} {z : R →ₐ[k] k}

/-- An element of the Atiyah algebra as a derivation of the parameters. -/
def Atiyah.toDerivation (x : Atiyah U) : Derivation k R R :=
  Derivation.mk' x.base x.leibniz

/-- A vector field that lifts to the family and vanishes at a point gives an infinitesimal
automorphism of the torsor at the point. -/
theorem exists_ofSource_eq_ofTarget (h : TwoChartTorsor.Hom z U F) {y : Atiyah U}
    (hy : ∀ r, z (y.base r) = 0) :
    ∃ t : Atiyah F, FamilyDerivation.ofSource h y = FamilyDerivation.ofTarget h t := by
  have hd (A : Type u) [CommRing A] [Algebra k A] (b : R ⊗[k] A) :
      (0 : Derivation k (k ⊗[k] A) (k ⊗[k] A)) (Algebra.TensorProduct.map z (AlgHom.id k A) b) =
        Algebra.TensorProduct.map z (AlgHom.id k A) (paramDerivation y.toDerivation A b) := by
    induction b with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul r a =>
      rw [paramDerivation_tmul, Algebra.TensorProduct.map_tmul]
      show 0 = z (y.base r) ⊗ₜ[k] a
      rw [hy, zero_tmul]
  obtain ⟨t₀, ht₀, hr₀⟩ := IsTorsorDerivation.exists_extend
    (d := paramDerivation y.toDerivation C.A₀) (i' := (TwoChartTorsor.Hom.id F).hom₀)
    (fun _ ↦ rfl) (fun _ ↦ rfl) h.hom₀ (hd C.A₀) y.isDerivation₀
  obtain ⟨t₁, ht₁, hr₁⟩ := IsTorsorDerivation.exists_extend
    (d := paramDerivation y.toDerivation C.A₁) (i' := (TwoChartTorsor.Hom.id F).hom₁)
    (fun _ ↦ rfl) (fun _ ↦ rfl) h.hom₁ (hd C.A₁) y.isDerivation₁
  obtain ⟨t, ht, hr⟩ := IsTorsorDerivation.exists_extend (d := paramDerivation y.toDerivation C.A)
    (i' := (TwoChartTorsor.Hom.id F).homOverlap) (fun _ ↦ rfl) (fun _ ↦ rfl) h.homOverlap (hd C.A)
    y.isDerivation
  refine ⟨{
    base := 0
    map₀ := t₀
    map₁ := t₁
    map := t
    leibniz := by simp
    isDerivation₀ := by simpa using ht₀
    isDerivation₁ := by simpa using ht₁
    isDerivation := by simpa using ht
    map_ι₀ := fun a ↦ ?_
    map_ι₁ := fun a ↦ ?_ }, ?_⟩
  · exact IsTorsorDerivation.comm_of_comm (fun a ↦ (DFunLike.congr_fun h.comm₀ a).symm)
      (fun _ ↦ rfl) (fun _ ↦ rfl) ht₀ ht hr₀ hr y.map_ι₀ a
  · exact IsTorsorDerivation.comm_of_comm (fun a ↦ (DFunLike.congr_fun h.comm₁ a).symm)
      (fun _ ↦ rfl) (fun _ ↦ rfl) ht₁ ht hr₁ hr y.map_ι₁ a
  · exact FamilyDerivation.ext (LinearMap.ext hy) (LinearMap.ext fun a ↦ (hr₀ a).symm)
      (LinearMap.ext fun a ↦ (hr₁ a).symm) (LinearMap.ext fun a ↦ (hr a).symm)

end SatakeTheory.CoarseFunctor
