import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Chart
import Canon.Lemmas.MainEquivalence.Chart.TorusFrame

/-!
# Cocycles of the positive roots

The first cohomology of the line of a character is finite-dimensional.  So finitely many functions
on the overlap of two charts are bases of the first cohomology of the lines of the positive roots.

## Main results

* `LanglandsStatement.TorusFrame.finite_quotient_coboundaries`: the cohomology of one line.
* `LanglandsStatement.TorusFrame.nonempty_rootCocycles`: cocycles of the positive roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands Polynomial
open ClassicalLanglands.DetCohomology.Lattice (IsChart exists_fg_sup_eq_top)
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)

/-- The first cohomology of the line of a character is finite-dimensional. -/
theorem finite_quotient_coboundaries (α : Λ) :
    Module.Finite k (w.curve.A ⧸ w.coboundaries α) := by
  let C := w.curve
  let u : C.Aˣ := ⟨C.i₀ C.t, C.i₁ C.s, C.mul_eq_one, (mul_comm _ _).trans C.mul_eq_one⟩
  let t : C.A ≃ₗ[k] C.A := DistribMulAction.toModuleAut k C.A u
  let _ : Module k[X] C.A₀ := Module.compHom C.A₀ (aeval C.t : k[X] →ₐ[k] C.A₀).toRingHom
  let _ : Module k[X] C.A₁ := Module.compHom C.A₁ (aeval C.s : k[X] →ₐ[k] C.A₁).toRingHom
  have : IsScalarTower k k[X] C.A₀ := .of_algebraMap_smul fun r a ↦
    (congrArg (· * a) (aeval_C C.t r)).trans (Algebra.smul_def r a).symm
  have : Module.Finite k[X] C.A₀ := C.finite₀
  have ht (n : ℕ) (a : C.A) : (t ^ (n : ℤ)) a = C.i₀ C.t ^ n * a := by
    rw [← map_zpow, zpow_natCast]
    rfl
  have hs (n : ℕ) (a : C.A) : (t.symm ^ (n : ℤ)) a = C.i₁ C.s ^ n * a := by
    change (t⁻¹ ^ (n : ℤ)) a = _
    rw [← map_inv, ← map_zpow, zpow_natCast]
    rfl
  have hα : IsUnit (w.point (ofAdd α)) := (Group.isUnit _).map w.point
  have h₀ : IsChart t C.i₀.toLinearMap :=
    { map_X p := (map_mul C.i₀ _ _).trans (congrArg (fun x ↦ C.i₀ x * C.i₀ p) (aeval_X C.t))
      injective := C.injective₀
      exists_pow_mem m := by
        obtain ⟨n, a, ha⟩ := C.exists_pow₀ m
        exact ⟨n, a, ha.trans (ht n m).symm⟩ }
  have h₁ : IsChart t.symm (LinearMap.mulLeft k (w.point (ofAdd α)) ∘ₗ C.i₁.toLinearMap) :=
    { map_X p := by
        change w.point (ofAdd α) * C.i₁ (aeval C.s Polynomial.X * p) =
          C.i₁ C.s * (w.point (ofAdd α) * C.i₁ p)
        rw [aeval_X, map_mul, mul_left_comm]
      injective := hα.mul_right_injective.comp C.injective₁
      exists_pow_mem m := by
        obtain ⟨n, a, ha : C.i₁ a = _⟩ := C.exists_pow₁ (hα.unit⁻¹ * m)
        refine ⟨n, a, (congrArg (w.point (ofAdd α) * ·) ha).trans ?_⟩
        rw [hs, mul_left_comm]
        exact congrArg _ (hα.unit.mul_inv_cancel_left m) }
  obtain ⟨U, hU, htop, -⟩ := exists_fg_sup_eq_top h₀ h₁
  have : Module.Finite k U := Module.Finite.iff_fg.2 hU
  refine Module.Finite.of_surjective ((w.coboundaries α).mkQ ∘ₗ U.subtype) fun q ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := a)))
  exact ⟨⟨y, hy⟩, ((Submodule.Quotient.eq _).2 ((add_sub_cancel_right x y).symm ▸ hx)).symm⟩

variable {ι Y : Type u} [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- **Cocycles of the positive roots** exist for every frame. -/
theorem nonempty_rootCocycles [Finite ι] : Nonempty (w.RootCocycles D) := by
  have (j : ι) := w.finite_quotient_coboundaries (D.P.root j)
  let b (j : ι) := Module.finBasis k (w.curve.A ⧸ w.coboundaries (D.P.root j))
  let I := {j // D.P.root j ∈ P.positiveRoots}
  let _ : Fintype I := Fintype.ofFinite I
  let J := Σ j : I, Fin (Module.finrank k (w.curve.A ⧸ w.coboundaries (D.P.root j)))
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  choose v hv using fun z : J ↦ Submodule.mkQ_surjective _ (b z.1 z.2)
  refine ⟨⟨Fintype.card J, fun i ↦ (e.symm i).1, fun i ↦ (e.symm i).1.2, fun i ↦ v (e.symm i),
    fun j hj ↦ ?_, fun j c hc h ↦ ?_⟩⟩
  · rw [sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span, ← top_le_iff, ← (b j).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨v ⟨⟨j, hj⟩, m⟩, ⟨e ⟨⟨j, hj⟩, m⟩, ?_, ?_⟩, hv ⟨⟨j, hj⟩, m⟩⟩ <;> simp
  · have key (i : I) (hi : (i : ι) = j) (m) : c (e ⟨i, m⟩) = 0 := by
      subst hi
      refine Fintype.linearIndependent_iff.1 (b i).linearIndependent (fun m ↦ c (e ⟨i, m⟩)) ?_ m
      have h := (Submodule.Quotient.mk_eq_zero _).2 h
      rw [← e.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single i fun l hl ↦
        Finset.sum_eq_zero fun m _ ↦ by
          rw [hc _ (by simpa using Subtype.coe_ne_coe.2 hl), zero_smul]] at h
      rw [← h, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, e.symm_apply_apply]
      exact congrArg _ (hv ⟨i, m⟩).symm
    funext n
    obtain ⟨⟨i, m⟩, rfl⟩ := e.surjective n
    by_cases hi : (i : ι) = j
    · exact key i hi m
    · exact hc _ (by simpa using hi)

end LanglandsStatement.TorusFrame
