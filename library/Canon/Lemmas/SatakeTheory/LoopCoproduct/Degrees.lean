/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Primitive
import Canon.Lemmas.SatakeTheory.PinningPart2.ActionGrading

/-!
# Coproducts in each degree

A class of degree `a` on the affine Grassmannian raises the degree of cohomology by `a`, so that an
element of `H*(Gr) ⊗ H*(Gr)` acts as an element of `H*(Gr)` exactly when its parts of each degree
do.

## Main results

* `SatakeTheory.forall_degree_iff`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped DirectSum TensorProduct

namespace SatakeTheory

section Bilinear

variable {k U V W : Type*} [CommRing k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {pU : ℤ → Submodule k U} {pV : ℤ → Submodule k V}
  {pW : ℤ → Submodule k W}

/-- Bilinear maps that raise degrees by different amounts are independent. -/
theorem eq_zero_of_sum_bilinear_eq_zero (hU : iSup pU = ⊤) (hV : iSup pV = ⊤) (hW : iSupIndep pW)
    {s : Finset ℕ} {B : ℕ → U →ₗ[k] V →ₗ[k] W}
    (hB : ∀ a ∈ s, ∀ i j, ∀ u ∈ pU i, ∀ v ∈ pV j, B a u v ∈ pW (i + j + a))
    (h : ∑ a ∈ s, B a = 0) : ∀ a ∈ s, B a = 0 := by
  intro a ha
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  have hu : u ∈ iSup pU := hU ▸ Submodule.mem_top
  have hv : v ∈ iSup pV := hV ▸ Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | zero => simp
  | add u₁ u₂ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂]; simp
  | mem i u hu =>
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add v₁ v₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂]; simp
    | mem j v hv =>
      have hi : Function.Injective fun a : ℕ => i + j + (a : ℤ) := fun a b hab => by
        simpa using hab
      refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (hW.comp hi) s (fun a => B a u v)
        (fun b hb => hB b hb i j u hu v hv) ?_ a ha
      have h' := LinearMap.congr_fun (LinearMap.congr_fun h u) v
      simpa [LinearMap.sum_apply] using h'

end Bilinear

/-- Every element of a tensor product of direct sums is a finite sum of products of homogeneous
elements. -/
theorem exists_eq_sum_lof_tmul {R ι : Type*} [CommRing R] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (t : (⨁ i, M i) ⊗[R] (⨁ i, M i)) :
    ∃ (r : ℕ) (x x' : Fin r → Σ i, M i),
      t = ∑ i, DirectSum.lof R ι M (x i).1 (x i).2 ⊗ₜ[R] DirectSum.lof R ι M (x' i).1 (x' i).2 := by
  let f (x x' : Σ i, M i) := DirectSum.lof R ι M x.1 x.2 ⊗ₜ[R] DirectSum.lof R ι M x'.1 x'.2
  let C t := ∃ (r : ℕ) (x x' : Fin r → Σ i, M i), t = ∑ i, f (x i) (x' i)
  have h0 : C 0 := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  have hadd {t t'} (h : C t) (h' : C t') : C (t + t') := by
    obtain ⟨r, x, x', rfl⟩ := h
    obtain ⟨s, y, y', rfl⟩ := h'
    exact ⟨r + s, Fin.append x y, Fin.append x' y', by simp [Fin.sum_univ_add]⟩
  change C t
  induction t with
  | zero => exact h0
  | add t t' h h' => exact hadd h h'
  | tmul a b =>
    induction a using DirectSum.induction_on with
    | zero => rwa [TensorProduct.zero_tmul]
    | add a a' h h' => rw [TensorProduct.add_tmul]; exact hadd h h'
    | of i a =>
      induction b using DirectSum.induction_on with
      | zero => rwa [TensorProduct.tmul_zero]
      | add b b' h h' => rw [TensorProduct.tmul_add]; exact hadd h h'
      | of j b => exact ⟨1, fun _ => ⟨i, a⟩, fun _ => ⟨j, b⟩, by simp [f, DirectSum.lof_eq_of]⟩

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- The action of a homogeneous class on cohomology. -/
abbrev actionOf (act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)) {a : ℕ}
    (x : grassmannianCohomology ρ γ a) (A : ρ.SatakeCategory P) :
    (ρ.cohomology P γ).obj A →ₗ[k] (ρ.cohomology P γ).obj A :=
  ((act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x)).app A).hom

variable [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]
  (hmon : (ρ.cohomologyGrading P γ).IsMonoidal)
  {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
  (hact : ∀ a x, IsActionOf ρ γ P x.1
    (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x)))

omit [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal] in
include hγ hact in
theorem actionOf_mem_part {a : ℕ} (x : grassmannianCohomology ρ γ a) {A : ρ.SatakeCategory P}
    {e : ℤ} {u : (ρ.cohomology P γ).obj A} (hu : u ∈ (ρ.cohomologyGrading P γ).part A e) :
    actionOf act x A u ∈ (ρ.cohomologyGrading P γ).part A (e + a) :=
  ((isActionOf_iff P).1 (hact a x)).app_mem_part hγ A e hu

include hγ hmon hact in
/-- **Coproducts in each degree**: `∑ xᵢ ⊗ xᵢ'` acts as `y` exactly when its part of each degree
acts as that of `y`. -/
theorem forall_degree_iff {r : ℕ} {p q : Fin r → ℕ} (x : ∀ i, grassmannianCohomology ρ γ (p i))
    (x' : ∀ i, grassmannianCohomology ρ γ (q i)) (y : TotalCohomology ρ γ)
    (A B : ρ.SatakeCategory P) :
    (∀ u v, ((act y).app (A ⊗ B)).hom
        ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (u ⊗ₜ[k] v)) =
      (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom
        (TensorProduct.map (cupWith act u) (cupWith act v)
          (∑ i, DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) (p i) (x i) ⊗ₜ[k]
            DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) (q i) (x' i)))) ↔
    ∀ a u v, actionOf act (y a) (A ⊗ B)
        ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (u ⊗ₜ[k] v)) =
      ∑ i with p i + q i = a, (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom
        (actionOf act (x i) A u ⊗ₜ[k] actionOf act (x' i) B v) := by
  classical
  let m : (ρ.cohomology P γ).obj A →ₗ[k] (ρ.cohomology P γ).obj B →ₗ[k]
      (ρ.cohomology P γ).obj (A ⊗ B) :=
    (TensorProduct.mk k _ _).compr₂ (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom
  let s : Finset ℕ := y.support ∪ Finset.univ.image fun i => p i + q i
  let D : ℕ → (ρ.cohomology P γ).obj A →ₗ[k] (ρ.cohomology P γ).obj B →ₗ[k]
      (ρ.cohomology P γ).obj (A ⊗ B) := fun a =>
    m.compr₂ (actionOf act (y a) (A ⊗ B)) -
      ∑ i with p i + q i = a, m.compl₁₂ (actionOf act (x i) A) (actionOf act (x' i) B)
  have hD : ∀ a u v, D a u v = actionOf act (y a) (A ⊗ B) (m u v) -
      ∑ i with p i + q i = a, m (actionOf act (x i) A u) (actionOf act (x' i) B v) :=
        fun a u v => by
    simp [D, LinearMap.sum_apply]
  have hy : y = ∑ a ∈ s, DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a (y a) := by
    conv_lhs => rw [← DirectSum.sum_support_of y]
    exact Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [DFinsupp.notMem_support_iff.1 ha, map_zero]
  have h₁ : ∀ z, ((act y).app (A ⊗ B)).hom z = ∑ a ∈ s, actionOf act (y a) (A ⊗ B) z := fun z => by
    change cupWith act z y = _
    conv_lhs => rw [hy, map_sum]
    rfl
  have h₂ : ∀ u v, (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom
        (TensorProduct.map (cupWith act u) (cupWith act v)
          (∑ i, DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) (p i) (x i) ⊗ₜ[k]
            DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) (q i) (x' i))) =
      ∑ a ∈ s, ∑ i with p i + q i = a, m (actionOf act (x i) A u) (actionOf act (x' i) B v) :=
    fun u v => by
    rw [map_sum, map_sum, Finset.sum_fiberwise_of_maps_to fun i _ =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    rfl
  have h₀ : ∀ a, a ∉ s → D a = 0 := fun a ha => by
    have hya : y a = 0 := DFinsupp.notMem_support_iff.1 fun h => ha (Finset.mem_union_left _ h)
    have hf : ∀ i, p i + q i ≠ a := fun i h =>
      ha (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩))
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    rw [hD, Finset.filter_false_of_mem fun i _ => hf i, Finset.sum_empty, hya]
    change cupWith act _ (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a 0) - 0 = 0
    rw [map_zero, map_zero, sub_zero]
  refine ⟨fun h a u v => sub_eq_zero.1 ((hD a u v).symm.trans ?_), fun h u v => ?_⟩
  · suffices hs : ∀ a ∈ s, D a = 0 by
      rw [show D a = 0 from (em (a ∈ s)).elim (hs a) (h₀ a)]
      rfl
    refine eq_zero_of_sum_bilinear_eq_zero ((ρ.cohomologyGrading P γ).iSup_eq_top A)
      ((ρ.cohomologyGrading P γ).iSup_eq_top B) ((ρ.cohomologyGrading P γ).independent (A ⊗ B))
      (fun a _ i j u hu v hv => ?_) (LinearMap.ext fun u => LinearMap.ext fun v => ?_)
    · rw [hD]
      refine Submodule.sub_mem _ (actionOf_mem_part hγ hact _ (hmon.μ_mem hu hv))
        (Submodule.sum_mem _ fun l hl => ?_)
      have h' := hmon.μ_mem (actionOf_mem_part hγ hact (x l) hu)
        (actionOf_mem_part hγ hact (x' l) hv)
      rwa [show i + (p l : ℤ) + (j + q l) = i + j + (a : ℕ) by
        rw [← (Finset.mem_filter.1 hl).2]; push_cast; ring] at h'
    · have h' := h u v
      rw [h₁, h₂] at h'
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      simp only [hD, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h'
  · rw [h₁, h₂]
    exact Finset.sum_congr rfl fun a _ => h a u v

end SatakeTheory

end
