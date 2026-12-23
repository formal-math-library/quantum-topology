import Canon.Lemmas.Frobenius.OpenClosed.BoundaryKaroubi

/-!
# Boundary conditions over a closed algebra

The proofs on open-closed theories with semisimple closed algebra use the axioms
`OpenClosedTFT.BoundaryHyp` on given traces, closed-to-open maps and open-to-closed maps. When the
closed algebra has finite dimension, these axioms say that the given maps form an official boundary
theory `OpenClosed.BoundaryTheory`, over the Frobenius algebra of the given form.
-/

open CategoryTheory Module OpenClosed

universe u v u₁ w

namespace Published3.Links

variable {k : Type u₁} [Field k] {C : Type w} [CommRing C] [Algebra k C] {B : Type u}
  [Category.{v} B] [Preadditive B] [Linear k B]

/-- A linear form on a commutative algebra of finite dimension is a Frobenius form exactly when its
pairing is nondegenerate. -/
theorem isFrobeniusForm_iff [Module.Finite k C] (f : C →ₗ[k] k) :
    f.IsFrobeniusForm ↔ ∀ c, (∀ c', f (c * c') = 0) → c = 0 := by
  refine ⟨fun h => BoundaryTheory.form_nondegenerate (C := ⟨C, f, h⟩), fun h => ⟨inferInstance,
    fun I hI => (Submodule.eq_bot_iff I).2 fun c hc => h c fun c' => hI _ (I.mul_mem_right c' hc)⟩⟩

/-- **Boundary theories.** Let the closed algebra `C` have finite dimension. The traces `θ`, the
closed-to-open maps `ι` and the open-to-closed maps `adj` satisfy the axioms that the proofs use
exactly when they are the maps of an official boundary theory over `C` with the form `θC`. -/
theorem boundaryTheory_agreement [Module.Finite k C] (θC : C →ₗ[k] k)
    (θ : ∀ a : B, (a ⟶ a) →ₗ[k] k) (ι : ∀ a : B, C →ₗ[k] (a ⟶ a))
    (adj : ∀ a : B, (a ⟶ a) →ₗ[k] C) :
    OpenClosedTFT.BoundaryHyp k C B θC θ ι adj ↔
      ∃ (h : θC.IsFrobeniusForm) (T : BoundaryTheory ⟨C, θC, h⟩ B),
        T.boundaryTrace = θ ∧ (∀ a c, T.toEnd a c = ι a c) ∧ T.adjoint = adj := by
  constructor
  · intro H
    exact ⟨(isFrobeniusForm_iff θC).2 H.bulk_nondegenerate,
      { finite := H.finite
        boundaryTrace := θ
        boundaryTrace_comm := H.cyclic
        nondegenerate := H.nondegenerate
        toEnd := fun a => AlgHom.ofLinearMap (A := C) (B := End a) (ι a) (H.map_one a)
          fun c d => by rw [mul_comm c d]; exact H.map_mul a d c
        central := H.central
        adjoint := adj
        adjoint_spec := H.adjoint
        cardy := fun a b n e e' he => H.cardy a b n e e' fun ν μ => he μ ν },
      rfl, fun _ _ => rfl, rfl⟩
  · rintro ⟨h, T, rfl, hι, rfl⟩
    obtain rfl : (fun a => (T.toEnd a).toLinearMap) = ι :=
      funext fun a => LinearMap.ext fun c => hι a c
    exact T.boundaryHyp

end Published3.Links
