import Canon.Other.Proofs.Category.TensorEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Reductive
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightFunctor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingUnique

/-!
# From a comparison of tensor products to the equivalence with the quantum group

Deformation of weight representations is a braided tensor equivalence from a Drinfeld category to
weight representations at `q` braided by the R-matrix, as soon as natural isomorphisms of the
deformed tensor product with the tensor product of the deformations carry the associator at the
semisimple tensor to the rebracketing, and the semisimple exponential to a map with the value of
the semisimple Cartan part on the vectors killed by every `E i`. The part of the form that
vanishes on the roots enters only through that Cartan part.

## Main results

* `Canon.WeightRepresentation.braidedTensorEquivalent_deform`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open PowerSeries (C)
open Canon.QuantumGroup (formalExp)

namespace Canon.WeightRepresentation

open FormalQuantumGroup SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] endAlgebra

universe u v w

variable {I : Type w} {D : CartanDatum I} {Y : Type v} [AddCommGroup Y] {R : RootDatum D Y}

section Cosets

variable {S : Type u} [CommRing S] {q : Sˣ}

/-- A function that is periodic in the simple roots is periodic in the root lattice. -/
theorem apply_add_rootHom {α : Type*} {f : Y → α} (h : ∀ i μ, f (μ + R.root i) = f μ)
    (a : I →₀ ℤ) (μ : Y) : f (μ + R.rootHom a) = f μ := by
  let P : AddSubgroup Y :=
    { carrier := {γ | ∀ μ, f (μ + γ) = f μ}
      zero_mem' := fun μ => by rw [add_zero]
      add_mem' := fun {a b} ha hb μ => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha μ => by rw [← ha (μ + -a), neg_add_cancel_right] }
  suffices hP : R.rootHom a ∈ P from hP μ
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single i n => rw [RootDatum.rootHom_single]; exact zsmul_mem (show R.root i ∈ P from h i) n

/-- A function that is periodic in the simple roots in both arguments is constant on a pair of
cosets of the root lattice. -/
theorem apply_eq_of_sub_mem_range {α : Type*} {f : Y → Y → α}
    (hl : ∀ i μ ν, f (μ + R.root i) ν = f μ ν) (hr : ∀ i μ ν, f μ (ν + R.root i) = f μ ν)
    {μ μ' ν ν' : Y} (hμ : μ' - μ ∈ Set.range R.rootHom) (hν : ν' - ν ∈ Set.range R.rootHom) :
    f μ' ν' = f μ ν := by
  obtain ⟨a, ha⟩ := hμ
  obtain ⟨b, hb⟩ := hν
  rw [eq_add_of_sub_eq' ha.symm, eq_add_of_sub_eq' hb.symm,
    apply_add_rootHom (f := (f · _)) (fun i x => hl i x _),
    apply_add_rootHom (f := f μ) (fun i x => hr i μ x)]

/-- A function of the weight that is periodic in the simple roots acts by an endomorphism. -/
def weightScalarHom (V : WeightRepresentation R q) (f : Y → S)
    (hf : ∀ i μ, f (μ + R.root i) = f μ) : V ⟶ V where
  toLinearMap := V.weightScalar f
  map_mem μ v hv := by
    rw [V.weightScalar_apply _ hv]
    exact Submodule.smul_mem _ _ hv
  comm_E i := LinearMap.congr_fun (V.ext_weight (f := V.weightScalar f ∘ₗ V.E i)
    (g := V.E i ∘ₗ V.weightScalar f) fun μ v hv => by
      simp [V.weightScalar_apply _ hv, V.weightScalar_apply _ (V.E_mem i μ v hv), hf])
  comm_F i := LinearMap.congr_fun (V.ext_weight (f := V.weightScalar f ∘ₗ V.F i)
    (g := V.F i ∘ₗ V.weightScalar f) fun μ v hv => by
      have h : f (μ - R.root i) = f μ := by rw [← hf i, sub_add_cancel]
      simp [V.weightScalar_apply _ hv, V.weightScalar_apply _ (V.F_mem i μ v hv), h])

variable (R S) in
/-- The indicator of the coset of a weight modulo the root lattice. -/
def cosetIndicator (μ : Y) : Y → S :=
  (Set.range fun a => μ + R.rootHom a).indicator 1

/-- The indicator of a coset is periodic in the simple roots. -/
theorem cosetIndicator_add_root (μ : Y) (i : I) (ν : Y) :
    cosetIndicator R S μ (ν + R.root i) = cosetIndicator R S μ ν := by
  have h : ν + R.root i ∈ Set.range (fun a => μ + R.rootHom a) ↔
      ν ∈ Set.range fun a => μ + R.rootHom a := by
    constructor <;> rintro ⟨a, ha⟩
    · exact ⟨a - Finsupp.single i 1, by
        simp only at ha ⊢
        rw [map_sub, RootDatum.rootHom_single, one_smul, ← add_sub_assoc, ha, add_sub_cancel_right]⟩
    · exact ⟨a + Finsupp.single i 1, by
        simp only at ha ⊢
        rw [map_add, RootDatum.rootHom_single, one_smul, ← add_assoc, ha]⟩
  classical
  simp only [cosetIndicator, Set.indicator_apply, h, Pi.one_apply]

/-- A periodic function of a pair of weights is a scalar on the tensors fixed by the indicators of
two cosets. -/
theorem pairWeightScalar_apply_of_coset {V W : WeightRepresentation R q} {f : Y → Y → S}
    (hl : ∀ i μ ν, f (μ + R.root i) ν = f μ ν) (hr : ∀ i μ ν, f μ (ν + R.root i) = f μ ν)
    (μ ν : Y) {z : V.space ⊗[S] W.space}
    (hz : TensorProduct.map (V.weightScalar (cosetIndicator R S μ))
      (W.weightScalar (cosetIndicator R S ν)) z = z) :
    pairWeightScalar V W f z = f μ ν • z := by
  classical
  have h : pairWeightScalar V W f ∘ₗ TensorProduct.map (V.weightScalar (cosetIndicator R S μ))
      (W.weightScalar (cosetIndicator R S ν)) = f μ ν • TensorProduct.map
        (V.weightScalar (cosetIndicator R S μ)) (W.weightScalar (cosetIndicator R S ν)) :=
    V.ext_tensor W fun μ' ν' v hv w hw => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
        V.weightScalar_apply _ hv, W.weightScalar_apply _ hw, cosetIndicator,
        Set.indicator_apply, Pi.one_apply]
      split_ifs with h₁ h₂ <;> simp only [zero_smul, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, map_zero, smul_zero, one_smul]
      obtain ⟨a, rfl⟩ := h₁
      obtain ⟨b, rfl⟩ := h₂
      rw [pairWeightScalar_tmul _ _ _ hv hw,
        apply_eq_of_sub_mem_range hl hr ⟨a, (add_sub_cancel_left μ _).symm⟩
          ⟨b, (add_sub_cancel_left ν _).symm⟩]
  rw [← hz, ← LinearMap.comp_apply, h, LinearMap.smul_apply]

end Cosets

section Deform

variable {k : Type u} [Field k] [CharZero k] [DecidableEq I] {d : I → kˣ}
  (τ : EnvelopingTrivialisation D d) (hD : D.IsFiniteType) {q : (PowerSeries k)ˣ}
  (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)

omit [CharZero k] [DecidableEq I] in
/-- A simple root is not zero. -/
theorem root_ne_zero (i : I) : R.root i ≠ 0 := fun h => by
  simpa [h, D.a_self] using R.coroot_root i i

/-- The unit is the deformation of the unit. -/
def deformUnitIso : unit R q ≅ τ.deform (unit R 1) hD hq :=
  isoOfLinearEquiv (LinearEquiv.refl _ (PowerSeries k)) (fun _ _ h => h) (fun _ _ h => h)
    (fun i (v : PowerSeries k) => by
      have h := (τ.deform (unit R 1) hD hq).E_mem i 0 v (mem_unit_weightSpace_zero R 1 v)
      rw [zero_add] at h
      exact ((Submodule.mem_bot _).1 ((unit_weightSpace_eq_bot R 1 (root_ne_zero i)).le h)).symm)
    (fun i (v : PowerSeries k) => by
      have h := (τ.deform (unit R 1) hD hq).F_mem i 0 v (mem_unit_weightSpace_zero R 1 v)
      rw [zero_sub] at h
      exact ((Submodule.mem_bot _).1
        ((unit_weightSpace_eq_bot R 1 (neg_ne_zero.2 (root_ne_zero i))).le h)).symm)

/-- Deformation is additive. -/
instance additive_deformFunctor : (τ.deformFunctor (R := R) hD hq).Additive where
  map_add := hom_ext rfl

/-- Deformation is linear over the series. -/
instance linear_deformFunctor :
    Functor.Linear (PowerSeries k) (τ.deformFunctor (R := R) hD hq) where
  map_smul _ _ := hom_ext rfl

variable {B : Y →ₗ[ℤ] Y →ₗ[ℤ] k} {Φ : FreeSeries k (Fin 2)} {c : Y → Y → k}
  {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k}
  (hl : ∀ i μ ν, c (μ + R.root i) ν = c μ ν) (hr : ∀ i μ ν, c μ (ν + R.root i) = c μ ν)
  (hΩ : ∀ (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    (Ω : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)),
      IsCasimirTensorAction B V W Ω →
        Ω = pairAction V W t + pairWeightScalar V W fun μ ν => C (c μ ν))
  {κ : Y → Y → (PowerSeries k)ˣ}
  (J : ∀ V W : WeightRepresentation R (1 : (PowerSeries k)ˣ),
    tensor (τ.deform V hD hq) (τ.deform W hD hq) ≅ τ.deform (tensor V W) hD hq)
  (hnat : ∀ {V V' W W' : WeightRepresentation R (1 : (PowerSeries k)ˣ)} (f : V ⟶ V')
    (g : W ⟶ W'),
    tensorHom ((τ.deformFunctor hD hq).map f) ((τ.deformFunctor hD hq).map g) ≫ (J V' W').hom =
      (J V W).hom ≫ (τ.deformFunctor hD hq).map (tensorHom f g))
  (hunit : ∀ V : WeightRepresentation R (1 : (PowerSeries k)ˣ),
    (J (unit R 1) V).hom.toLinearMap = LinearMap.id ∧
      (J V (unit R 1)).hom.toLinearMap = LinearMap.id)
  (hassoc : ∀ (U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    (P : Module.End (PowerSeries k)
      ((U.space ⊗[PowerSeries k] V.space) ⊗[PowerSeries k] W.space)),
    IsAdicSum (seriesTerm Φ ((pairAction U V t).rTensor W.space)
      (lastPair U V W (pairAction V W t))) P →
    ∀ (u : U.space) (v : V.space) (w : W.space),
      TensorProduct.assoc _ U.space V.space W.space
          (P ((J (tensor U V) W).hom.toLinearMap
            ((J U V).hom.toLinearMap (u ⊗ₜ[PowerSeries k] v) ⊗ₜ[PowerSeries k] w))) =
        (J U (tensor V W)).hom.toLinearMap
          (u ⊗ₜ[PowerSeries k] (J V W).hom.toLinearMap (v ⊗ₜ[PowerSeries k] w)))
  (hbraid : ∀ (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    (P : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)),
    IsAdicSum (expTerm (C (algebraMap ℚ k (1 / 2)) • pairAction V W t)) P →
    ∀ μ, ∀ u ∈ V.weightSpace μ, (∀ i, (τ.deform V hD hq).E i u = 0) →
      ∀ ν, ∀ y ∈ W.weightSpace ν,
        (formalExp (algebraMap ℚ k (1 / 2) * c μ ν) : PowerSeries k) •
          (J W V).inv.toLinearMap (TensorProduct.comm _ V.space W.space
            (P ((J V W).hom.toLinearMap (u ⊗ₜ[PowerSeries k] y)))) =
          (κ μ ν : PowerSeries k) • (y ⊗ₜ[PowerSeries k] u))

include hl hr hΩ hnat hunit hassoc hbraid

/-- Deformation is a braided tensor equivalence from the Drinfeld category to the category of
weight representations at `q` with the R-matrix braiding. -/
theorem braidedTensorEquivalent_deform (hroot : Nonempty I → ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    {M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ))}
    {b : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)) _ M}
    (hM : IsDrinfeldCategory B Φ M b) {b' : BraidedCategory (WeightRepresentation R q)}
    (hb' : ∀ V W, IsRMatrixBraiding κ (b'.braiding V W).hom) :
    @BraidedTensorEquivalent (PowerSeries k) _ (WeightRepresentation R (1 : (PowerSeries k)ˣ))
      _ _ _ M (WeightRepresentation R q) _ _ _ _ b b' := by
  obtain ⟨hΦ, α, γ, hstruct, hγ, hα, hc⟩ := hM
  obtain @⟨S₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := M
  change S₀ = _ at hstruct
  subst hstruct
  let _ : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)) :=
    @MonoidalCategory.mk _ _ (tensorStruct R 1 α) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  let core : (τ.deformFunctor (R := R) hD hq).CoreMonoidal :=
    { εIso := deformUnitIso τ hD hq
      μIso := J
      μIso_hom_natural_left := fun f X' => hnat f (𝟙 X')
      μIso_hom_natural_right := fun X' f => hnat (𝟙 X') f
      associativity := fun U V W => by
        obtain ⟨P, hP, e⟩ := exists_associator_semisimple U V W hl hr hΩ hΦ (hα U V W)
        refine hom_ext (TensorProduct.ext_threefold fun u v w => ?_)
        change (α U V W).hom.toLinearMap ((J (tensor U V) W).hom.toLinearMap
            ((J U V).hom.toLinearMap (u ⊗ₜ[PowerSeries k] v) ⊗ₜ[PowerSeries k] w)) =
          (J U (tensor V W)).hom.toLinearMap
            (u ⊗ₜ[PowerSeries k] (J V W).hom.toLinearMap (v ⊗ₜ[PowerSeries k] w))
        rw [e]
        exact hassoc U V W P hP u v w
      left_unitality := fun V => hom_ext (TensorProduct.ext' fun r v => by
        change r • v = TensorProduct.lid _ V.space
          ((J (unit R 1) V).hom.toLinearMap (r ⊗ₜ v))
        rw [(hunit V).1]
        rfl)
      right_unitality := fun V => hom_ext (TensorProduct.ext' fun v r => by
        change r • v = TensorProduct.rid _ V.space
          ((J V (unit R 1)).hom.toLinearMap (v ⊗ₜ r))
        rw [(hunit V).2]
        rfl) }
  let _ := core.toMonoidal
  refine ⟨τ.deformFunctor hD hq, { braided := fun V W => ?_ }, inferInstance, inferInstance,
    (τ.deformEquivalence hD hq).isEquivalence_functor⟩
  have hcVW : IsExpBraiding B V W (b.braiding V W).hom :=
    eq_of_heq (hγ V W) ▸ hc V W
  obtain ⟨P, hP, e⟩ := exists_braiding_semisimple V W hl hr hΩ hcVW
  let d := (J V W).hom ≫ (τ.deformFunctor hD hq).map (b.braiding V W).hom ≫ (J W V).inv
  have key : (b'.braiding (τ.deform V hD hq) (τ.deform W hD hq)).hom = d := by
    refine (hb' _ _).eq_of_apply_singular hD hroot fun μ u hu hE ν y hy => ?_
    have hz : TensorProduct.map (V.weightScalar (cosetIndicator R (PowerSeries k) μ))
        (W.weightScalar (cosetIndicator R (PowerSeries k) ν))
        ((J V W).hom.toLinearMap (u ⊗ₜ[PowerSeries k] y)) =
          (J V W).hom.toLinearMap (u ⊗ₜ[PowerSeries k] y) := by
      have hn := LinearMap.congr_fun (congrArg Hom.toLinearMap (hnat
        (weightScalarHom V _ (cosetIndicator_add_root μ))
        (weightScalarHom W _ (cosetIndicator_add_root ν)))) (u ⊗ₜ[PowerSeries k] y)
      have h1 : ∀ (U : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (l : Y) (x : U.space),
          x ∈ U.weightSpace l →
            U.weightScalar (cosetIndicator R (PowerSeries k) l) x = x := fun U l x hx => by
        rw [U.weightScalar_apply _ hx, cosetIndicator, Set.indicator_of_mem
          (show l ∈ Set.range fun a => l + R.rootHom a from ⟨0, by simp⟩),
          Pi.one_apply, one_smul]
      change (J V W).hom.toLinearMap (V.weightScalar _ u ⊗ₜ W.weightScalar _ y) = _ at hn
      rw [h1 V μ u hu, h1 W ν y hy] at hn
      exact hn.symm
    have hl' : ∀ i μ ν, (formalExp (algebraMap ℚ k (1 / 2) * c (μ + R.root i) ν) : PowerSeries k)
        = formalExp (algebraMap ℚ k (1 / 2) * c μ ν) := fun i μ ν => by rw [hl]
    have hr' : ∀ i μ ν, (formalExp (algebraMap ℚ k (1 / 2) * c μ (ν + R.root i)) : PowerSeries k)
        = formalExp (algebraMap ℚ k (1 / 2) * c μ ν) := fun i μ ν => by rw [hr]
    change (J W V).inv.toLinearMap ((b.braiding V W).hom.toLinearMap
      ((J V W).hom.toLinearMap (u ⊗ₜ[PowerSeries k] y))) = _
    rw [e]
    change (J W V).inv.toLinearMap (TensorProduct.comm _ V.space W.space
      (P (pairWeightScalar V W _ ((J V W).hom.toLinearMap (u ⊗ₜ[PowerSeries k] y))))) = _
    rw [pairWeightScalar_apply_of_coset hl' hr' μ ν hz]
    exact (map_smul ((J W V).inv.toLinearMap ∘ₗ
      (TensorProduct.comm _ V.space W.space).toLinearMap ∘ₗ P) _ _).trans
        (hbraid V W P hP μ u hu hE ν y hy)
  change (J V W).hom ≫ (τ.deformFunctor hD hq).map (b.braiding V W).hom =
    (b'.braiding _ _).hom ≫ (J W V).hom
  rw [key]
  exact ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg _ (J W V).inv_hom_id).trans (Category.comp_id _))))).symm

end Deform

end Canon.WeightRepresentation

end
