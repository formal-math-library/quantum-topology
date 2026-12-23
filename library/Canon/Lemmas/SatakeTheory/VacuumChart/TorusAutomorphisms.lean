import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Constants
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterBundle

/-!
# Automorphisms of families of torsors of a split torus

An automorphism of a family of torsors of a split torus on a projective curve over a field is the
action of a point of the torus, as the functions on the curve are constant.

## Main results

* `SatakeTheory.CoarseFunctor.exists_scaled_family`: the action of a point of the torus.
* `SatakeTheory.CoarseFunctor.exists_character`: **automorphisms are points of the torus**.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

section Chart

variable {k Λ B B' : Type u} [Field k] [AddCommGroup Λ] [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}

/-- An endomorphism of a torsor of a torus scales the functions of a weight. -/
theorem exists_smul_eq {φ : B →ₐ[k] B} (hφ : ∀ b, φ b = b) (u : AffineTorsor.Hom φ U U) (χ : Λ) :
    ∃ b : B, ∀ x ∈ torusWeight U χ, u.toAlgHom x = b • x := by
  obtain ⟨b, hb⟩ := (Module.Invertible.toModuleEnd_bijective B (torusWeight U χ)).2
    { mapWeight u χ with
      map_smul' := fun b x ↦ (mapWeight_smul u χ b x).trans (by rw [hφ]; rfl) }
  exact ⟨b, fun x hx ↦ (congrArg Subtype.val (LinearMap.congr_fun hb ⟨x, hx⟩)).symm⟩

/-- Scaling the images of the functions of a weight is faithful. -/
theorem eq_of_smul_eq {ψ : B →ₐ[k] B'} {U' : AffineTorsor k (AddMonoidAlgebra k Λ) B'}
    (f : AffineTorsor.Hom ψ U U') {χ : Λ} {b b' : B'}
    (h : ∀ x ∈ torusWeight U χ, b • f.toAlgHom x = b' • f.toAlgHom x) : b = b' := by
  have e : b • (LinearMap.id : torusWeight U' χ →ₗ[B'] _) = b' • LinearMap.id := by
    refine LinearMap.ext_on (span_range_mapWeight f χ) ?_
    rintro _ ⟨x, rfl⟩
    exact Subtype.ext (h x x.2)
  exact FaithfulSMul.eq_of_smul_eq_smul fun x : torusWeight U' χ ↦ LinearMap.congr_fun e x

/-- Maps of algebras that agree on the functions of weights are equal. -/
theorem algHom_ext_of_weights {A : Type u} [CommRing A] [Algebra k A] {f g : U →ₐ[k] A}
    (h : ∀ χ, ∀ x ∈ torusWeight U χ, f x = g x) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  have hx : x ∈ ⨆ χ, torusWeight U χ := by rw [iSup_torusWeight]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mem χ x hx => exact h χ x hx

end Chart

section Scaled

variable {k Λ R R' : Type u} [Field k] [AddCommGroup Λ] [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {C : TwoChartCurve k} {φ : R →ₐ[k] R'}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R} {U' : TwoChartTorsor (AddMonoidAlgebra k Λ) C R'}

/-- A torus acts on the maps of families of its torsors. -/
theorem exists_scaled_family (j : TwoChartTorsor.Hom φ U U') (ε : Multiplicative Λ →* R') :
    ∃ j' : TwoChartTorsor.Hom φ U U', ∀ χ, ∀ x ∈ torusWeight U.P χ,
      j'.map x = (ε (.ofAdd χ) ⊗ₜ 1 : R' ⊗[k] C.A) • j.map x := by
  obtain ⟨j₀, h₀⟩ := exists_scaled_torusHom j.hom₀
    ((Algebra.TensorProduct.includeLeft : R' →ₐ[k] R' ⊗[k] C.A₀).toMonoidHom.comp ε)
  obtain ⟨j₁, h₁⟩ := exists_scaled_torusHom j.hom₁
    ((Algebra.TensorProduct.includeLeft : R' →ₐ[k] R' ⊗[k] C.A₁).toMonoidHom.comp ε)
  obtain ⟨j', h⟩ := exists_scaled_torusHom j.homOverlap
    ((Algebra.TensorProduct.includeLeft : R' →ₐ[k] R' ⊗[k] C.A).toMonoidHom.comp ε)
  refine ⟨⟨j₀.toAlgHom, j₁.toAlgHom, j'.toAlgHom, j₀.map_algebraMap, j₁.map_algebraMap,
    j'.map_algebraMap, j₀.isEquivariant, j₁.isEquivariant, j'.isEquivariant, ?_, ?_⟩,
    fun χ x hx ↦ (h χ x hx).trans (Algebra.smul_def _ _).symm⟩
  · refine algHom_ext_of_weights fun χ x hx ↦ ?_
    refine (h χ _ (map_mem_torusWeight U.ι₀ hx)).trans (Eq.trans ?_
      (congrArg U'.ι₀.toAlgHom (h₀ χ x hx)).symm)
    rw [map_mul, U'.ι₀.map_algebraMap]
    refine congrArg₂ (algebraMap _ _ · * ·) ?_ (DFunLike.congr_fun j.comm₀ x)
    simp
  · refine algHom_ext_of_weights fun χ x hx ↦ ?_
    refine (h χ _ (map_mem_torusWeight U.ι₁ hx)).trans (Eq.trans ?_
      (congrArg U'.ι₁.toAlgHom (h₁ χ x hx)).symm)
    rw [map_mul, U'.ι₁.map_algebraMap]
    refine congrArg₂ (algebraMap _ _ · * ·) ?_ (DFunLike.congr_fun j.comm₁ x)
    simp

end Scaled

section Family

variable {k Λ F : Type u} [Field k] [IsAlgClosed k] [AddCommGroup Λ] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C F}

/-- An endomorphism of a family of torsors of a torus over a field scales the functions of a weight
by a constant. -/
theorem exists_constant (u : TwoChartTorsor.Hom (AlgHom.id k F) U U) (χ : Λ) :
    ∃ c : F, ∀ x ∈ torusWeight U.P χ, u.map x = (c ⊗ₜ 1 : F ⊗[k] C.A) • x := by
  obtain ⟨a₀, h₀⟩ := exists_smul_eq (fun b ↦ by simp) u.hom₀ χ
  obtain ⟨a₁, h₁⟩ := exists_smul_eq (fun b ↦ by simp) u.hom₁ χ
  obtain ⟨a, h⟩ := exists_smul_eq (fun b ↦ by simp) u.homOverlap χ
  have e₀ : C.res₀ F a₀ = a := eq_of_smul_eq U.ι₀ (χ := χ) fun x hx ↦ by
    refine Eq.trans ?_ (h _ (map_mem_torusWeight U.ι₀ hx))
    refine Eq.trans ?_ (DFunLike.congr_fun u.comm₀ x).symm
    refine Eq.trans ?_ (congrArg U.ι₀.toAlgHom (h₀ x hx)).symm
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, U.ι₀.map_algebraMap]
    rfl
  have e₁ : C.res₁ F a₁ = a := eq_of_smul_eq U.ι₁ (χ := χ) fun x hx ↦ by
    refine Eq.trans ?_ (h _ (map_mem_torusWeight U.ι₁ hx))
    refine Eq.trans ?_ (DFunLike.congr_fun u.comm₁ x).symm
    refine Eq.trans ?_ (congrArg U.ι₁.toAlgHom (h₁ x hx)).symm
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, U.ι₁.map_algebraMap]
    rfl
  have ha : a ∈ Submodule.span F {(1 : F ⊗[k] C.A)} :=
    ClassicalLanglands.Picard.TwoChartCurve.Bundle.sections_trivial_le ⟨⟨a₀, e₀⟩, a₁, e₁⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
  refine ⟨c, fun x hx ↦ (h x hx).trans (congrArg (· • x) (hc.symm.trans ?_))⟩
  rw [Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]

/-- **An endomorphism of a family of torsors of a torus over a field is the action of a point of the
torus.** -/
theorem exists_character (u : TwoChartTorsor.Hom (AlgHom.id k F) U U) :
    ∃ c : Multiplicative Λ →* F, ∀ χ, ∀ x ∈ torusWeight U.P χ,
      u.map x = (c (.ofAdd χ) ⊗ₜ 1 : F ⊗[k] C.A) • x := by
  choose c hc using exists_constant u
  have inj {a b : F} {χ : Λ} (h : ∀ x ∈ torusWeight U.P χ, (a ⊗ₜ 1 : F ⊗[k] C.A) • x =
      (b ⊗ₜ 1 : F ⊗[k] C.A) • x) : a = b :=
    Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k C.A).injective
      (eq_of_smul_eq (AffineTorsor.Hom.id U.P) h)
  refine ⟨⟨⟨fun χ ↦ c χ.toAdd, inj (χ := 0) fun x hx ↦ ?_⟩, fun χ ψ ↦
    inj (χ := χ.toAdd + ψ.toAdd) fun x hx ↦ ?_⟩, hc⟩
  · obtain ⟨b, rfl⟩ := Submodule.mem_one.1 ((torusWeight_zero U.P).le hx)
    refine (hc 0 _ hx).symm.trans ((u.map_algebraMap b).trans ?_)
    rw [Algebra.TensorProduct.map_id, AlgHom.id_apply, ← Algebra.TensorProduct.one_def, one_smul]
  · rw [← torusWeight_mul] at hx
    induction hx using Submodule.mul_induction_on' with
    | add x _ y _ hx hy => rw [smul_add, smul_add, hx, hy]
    | mem_mul_mem x hx y hy =>
      refine (hc _ _ (mul_mem_torusWeight hx hy)).symm.trans ((map_mul u.map x y).trans ?_)
      rw [hc _ x hx, hc _ y hy, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Family

end SatakeTheory.CoarseFunctor
