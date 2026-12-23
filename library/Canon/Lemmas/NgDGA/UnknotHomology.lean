import Canon.KnotContact.DGA
import Canon.KnotContact.StableTameIsomorphism
import Canon.Lemmas.Braid.ExponentSum
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Degree zero homology of the knot DGA of the unknot

On one strand with no letter every generator has positive degree, so the degree zero cycles are
the scalars, and the boundaries among them are the multiples of `U - λ - μ + λ μ V`.

## Main results

* `KnotContact.algebraMap_homology_unknot_eq_zero_iff`
* `KnotContact.homologyDegree_zero_unknot`
* `KnotContact.exists_linearEquiv_homologyDegree_zero_unknot`
-/

noncomputable section

namespace KnotContact

open NgDGA FreeAlgebra

variable {R : Type*} [CommRing R] (lam μ U V : Rˣ)

/-- The value of the differential on `c₀₀`. -/
theorem differentialGen_unknot_c :
    differentialGen 1 lam μ U V [] (.c 0 0) =
      algebraMap R _ ((U : R) - lam - μ + lam * μ * V) := by
  simp [differentialGen, triangleMatrix, leftMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk,
    Matrix.mul_apply]
  simp only [← map_mul, ← map_add, ← map_sub,
    ← map_one (algebraMap R (FreeAlgebra R (Generator (Fin 1))))]
  congr 1
  ring

/-- A scalar vanishes in the homology of the unknot exactly when the relation divides it. -/
theorem algebraMap_homology_unknot_eq_zero_iff (r : R) :
    algebraMap R (Homology Generator.degree (differentialGen 1 lam μ U V [])) r = 0 ↔
      (U : R) - lam - μ + lam * μ * V ∣ r := by
  set rel := (U : R) - lam - μ + lam * μ * V
  set d := differentialGen 1 lam μ U V [] with hd
  constructor
  · intro h
    let I := Ideal.span {rel}
    let ε : FreeAlgebra R (Generator (Fin 1)) →ₐ[R] R ⧸ I := FreeAlgebra.lift R fun _ => 0
    have hrel : algebraMap R (R ⧸ I) rel = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have hgen : ∀ g, ε (d g) = 0 := by
      rintro (a | b | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
      · exact (a.2 (Subsingleton.elim _ _)).elim
      · exact (b.2 (Subsingleton.elim _ _)).elim
      all_goals
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim j 0
      · rw [hd, differentialGen_unknot_c, AlgHom.commutes]
        exact hrel
      · have hd' : d (.d 0 0) = algebraMap R _ (-(lam⁻¹ : Rˣ) * rel) := by
          have h0 : ((lam⁻¹ : Rˣ) : R) * lam = 1 := lam.inv_mul
          simp [hd, rel, differentialGen, triangleMatrix, rightMatrix, longitudeDiagonal,
            ← FreeGroup.one_eq_mk, Matrix.mul_apply]
          simp only [← map_mul, ← map_add, ← map_sub, ← map_neg,
            ← map_one (algebraMap R (FreeAlgebra R (Generator (Fin 1))))]
          congr 1
          linear_combination -(1 - (V : R) * μ) * h0
        rw [hd', AlgHom.commutes, map_mul, hrel, mul_zero]
      all_goals
        simp only [hd, differentialGen]
        repeat erw [Matrix.sub_apply]
        repeat erw [Matrix.mul_apply]
        simp [ε, triangleMatrix]
    have hb : ∀ x, ε (signedDer Generator.degree d x) = 0 := fun x => by
      induction x using FreeAlgebra.induction with
      | grade0 s => simp
      | grade1 g => simpa using hgen g
      | mul a b ha hb => simp [signedDer_mul, ha, hb]
      | add a b ha hb => simp [ha, hb]
    let f : Homology Generator.degree d →ₐ[R] R ⧸ I :=
      RingQuot.liftAlgHom R ⟨ε.comp (cycles Generator.degree d).val, fun a b ⟨x, hx⟩ => by
        have := hb x
        rw [hx, map_sub, sub_eq_zero] at this
        exact this⟩
    have := congrArg f h
    rw [AlgHom.commutes, map_zero] at this
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
  · rintro ⟨s, rfl⟩
    rw [map_mul]
    suffices h : algebraMap R (Homology Generator.degree d) rel = 0 by rw [h, zero_mul]
    have h : Homology.mk Generator.degree d (algebraMap R (cycles Generator.degree d) rel) =
        Homology.mk Generator.degree d 0 :=
      RingQuot.mkAlgHom_rel R (show Homologous Generator.degree d _ _ from
        ⟨ι R (.c 0 0), by rw [signedDer_ι, hd, differentialGen_unknot_c]; simp [rel]⟩)
    rwa [AlgHom.commutes, map_zero] at h

/-- The classes of degree zero of the unknot are the scalars. -/
theorem homologyDegree_zero_unknot :
    homologyDegree Generator.degree (differentialGen 1 lam μ U V []) 0 =
      LinearMap.range (Algebra.linearMap R
        (Homology Generator.degree (differentialGen 1 lam μ U V []))) := by
  have hne : ∀ g : Generator (Fin 1), g.degree ≠ 0 := fun g => by
    cases g with
    | a p => exact absurd (Subsingleton.elim _ _) p.2
    | _ => simp [Generator.degree]
  refine le_antisymm ?_ ?_
  · rintro x ⟨z, hz, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : R, (z : FreeAlgebra R (Generator (Fin 1))) = algebraMap R _ r := by
      change (z : FreeAlgebra R (Generator (Fin 1))) ∈ homog R (M := ℕ) Generator.degree 0 at hz
      generalize (z : FreeAlgebra R (Generator (Fin 1))) = y at hz ⊢
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        cases w with
        | nil => exact ⟨1, by simp⟩
        | cons g l =>
          simp only [List.map_cons, List.sum_cons, add_eq_zero] at hw
          exact absurd hw.1 (hne g)
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨s, rfl⟩ := ha
        obtain ⟨t, rfl⟩ := hb
        exact ⟨s + t, by simp⟩
      | smul c a _ ha =>
        obtain ⟨s, rfl⟩ := ha
        exact ⟨c * s, by simp [Algebra.smul_def]⟩
    refine ⟨r, ?_⟩
    rw [Subtype.ext (a2 := algebraMap R (cycles _ _) r) hr]
    exact ((Homology.mk _ _).commutes r).symm
  · rintro _ ⟨r, rfl⟩
    exact ⟨algebraMap R _ r, algebraMap_mem_homog r, (Homology.mk _ _).commutes r⟩

/-- The degree zero homology of the unknot is the ring modulo the relation. -/
theorem exists_linearEquiv_homologyDegree_zero_unknot :
    ∃ e : (R ⧸ Ideal.span {(U : R) - lam - μ + lam * μ * V}) ≃ₗ[R]
        homologyDegree Generator.degree (differentialGen 1 lam μ U V []) 0,
      ∀ r, (e (Ideal.Quotient.mk _ r) :
          Homology Generator.degree (differentialGen 1 lam μ U V [])) = algebraMap R _ r := by
  let φ := Algebra.linearMap R (Homology Generator.degree (differentialGen 1 lam μ U V []))
  have hker : LinearMap.ker φ = Ideal.span {(U : R) - lam - μ + lam * μ * V} := by
    ext r
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    exact algebraMap_homology_unknot_eq_zero_iff lam μ U V r
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm.trans (LinearMap.quotKerEquivRange φ)).trans
    (LinearEquiv.ofEq _ _ (homologyDegree_zero_unknot lam μ U V).symm), fun r => rfl⟩

end KnotContact
