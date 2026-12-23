import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Square roots of a line with a generator

Let `a` be a point of a prestack in groupoids and let `ω` be a generator of a line `L` at `a`. The
square root of a generator of `L` is the one of `T ω`, where `T` is the variable of the Laurent
polynomials over the algebra of `a`. So these are the algebra of the universal point under `a` of
the gerbe of square roots with a generator of its root.

## Main results

* `LanglandsStatement.exists_isRootedPoint_laurentPolynomial`
-/

noncomputable section

universe u

open CategoryTheory LaurentPolynomial DerivedGeometry
open SatakeTheory.CoarseFunctor (span_singleton_map_eq_top)
open SatakeTheory.CoarseFunctor.Presentation (IsRootedPoint span_square_self)

namespace LanglandsStatement

/-- Two generators of an invertible module differ by a unit. -/
theorem exists_units_smul_eq {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] {e e' : M} (he : Submodule.span R {e} = ⊤)
    (he' : Submodule.span R {e'} = ⊤) : ∃ r : Rˣ, (r : R) • e = e' := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := e'))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (he' ▸ Submodule.mem_top (x := e))
  have h : r * s = 1 := smul_left_injective_of_span_eq_top he
    (by rw [one_smul, mul_comm, mul_smul, hs])
  exact ⟨Units.mkOfMulEqOne r s h, rfl⟩

/-- Homomorphisms on an algebra of Laurent polynomials agree if they agree on the coefficients and
on the variable. -/
theorem algHom_ext_of_laurentPolynomial {k A B D : Type*} [CommRing k] [CommRing A] [CommRing B]
    [CommRing D] [Algebra k A] [Algebra k B] [Algebra k D] (e : B ≃ₐ[k] A[T;T⁻¹]) {φ ψ : B →ₐ[k] D}
    (hC : ∀ r, φ (e.symm (C r)) = ψ (e.symm (C r)))
    (hT : φ (e.symm (T 1)) = ψ (e.symm (T 1))) : φ = ψ := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := e.symm.surjective x
  exact RingHom.congr_fun (AddMonoidAlgebra.ringHom_ext'
    (f := (φ.comp e.symm.toAlgHom).toRingHom) (g := (ψ.comp e.symm.toAlgHom).toRingHom)
    (RingHom.ext hC) (MonoidHom.ext_mint hT)) x

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **The universal square root with a generator** under a point where the line has a generator `ω`:
its algebra is the Laurent polynomials, and the square of the generator is `T ω`. -/
theorem exists_isRootedPoint_laurentPolynomial {a : X.obj} {ω : L.module a}
    (hω : Submodule.span (X.p.obj a) {ω} = ⊤) :
    ∃ (b : SquareRootPoint L) (m : a ⟶ b.point) (δ : b.root)
      (e : X.p.obj b.point ≃ₐ[k] (X.p.obj a)[T;T⁻¹]), IsRootedPoint m δ ∧
        (∀ r, e ((X.p.map m).hom r) = C r) ∧ b.square δ δ = e.symm (T 1) • L.map m ω := by
  obtain ⟨b, m, i, hm⟩ := X.exists_lift_iso a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) (X.p.obj a)[T;T⁻¹]))
  let e := (CommAlgCat.algEquivOfIso i).symm
  have hmr (r) : (X.p.map m).hom r = e.symm (C r) := by rw [hm]; rfl
  have he : Submodule.span (X.p.obj b) {e.symm (T 1) • L.map m ω} = ⊤ :=
    (Submodule.span_singleton_smul_eq ((isUnit_T 1).map e.symm) _).trans
      (span_singleton_map_eq_top L hω m)
  have h₁ : ((1 : X.p.obj b) * 1) • e.symm (T 1) • L.map m ω = e.symm (T 1) • L.map m ω :=
    (congrArg (· • e.symm (T 1) • L.map m ω) (one_mul (1 : X.p.obj b))).trans (one_smul _ _)
  refine ⟨.ofGenerator b _ he, m, (1 : X.p.obj b), e, ⟨Ideal.span_singleton_one, ?_⟩,
    fun r ↦ (e.symm_apply_eq.1 (hmr r).symm).symm, h₁⟩
  intro Q f ε hε
  have hf := span_singleton_map_eq_top L hω f
  obtain ⟨r, hr⟩ := exists_units_smul_eq hf (span_square_self Q hε)
  let F : (X.p.obj a)[T;T⁻¹] →ₐ[k] X.p.obj Q.point :=
    { eval₂ (X.p.map f).hom.toRingHom r with
      commutes' := fun c ↦ (eval₂_C _ _ _).trans ((X.p.map f).hom.commutes c) }
  obtain ⟨χ, hχ, hmχ⟩ := X.exists_factor m f (i.inv ≫ CommAlgCat.ofHom F) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (AlgHom.ext fun r ↦ (eval₂_C _ _ _).symm))
  have hT : (X.p.map χ).hom (e.symm (T 1)) = r := by
    rw [hχ]
    exact (congrArg F (e.apply_symm_apply _)).trans ((eval₂_T _ _ _).trans (by rw [zpow_one]))
  obtain ⟨μ, hμ, hμε⟩ := SquareRootPoint.exists_hom_ofGenerator (he := he) Q χ ε hε (by
    rw [L.map_smul, ← L.map_comp, hmχ, hT, hr])
  -- maps to a point are determined on the variable
  have key (χ' : b ⟶ Q.point) (h : m ≫ χ' = f)
      (h' : L.map χ' (e.symm (T 1) • L.map m ω) = Q.square ε ε) : χ' = χ := by
    have hC (r) : (X.p.map χ').hom (e.symm (C r)) = (X.p.map χ).hom (e.symm (C r)) := by
      rw [← hmr]
      exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ((X.p.map_comp _ _).symm.trans
        ((congrArg X.p.map (h.trans hmχ.symm)).trans (X.p.map_comp _ _)))) r
    have hT' : (X.p.map χ').hom (e.symm (T 1)) = (X.p.map χ).hom (e.symm (T 1)) := by
      refine hT ▸ smul_left_injective_of_span_eq_top hf ?_
      rw [hr, ← h', L.map_smul, ← L.map_comp, h]
    exact X.hom_ext_of_factor m (CommAlgCat.hom_ext (algHom_ext_of_laurentPolynomial e hC hT'))
      (h.trans hmχ.symm)
  refine ⟨μ, ⟨hμ ▸ hmχ, hμε⟩, fun ν ⟨hν, hνε⟩ ↦ SquareRootPoint.hom_ofGenerator_ext
    ((key _ hν ?_).trans hμ.symm) (hνε.trans hμε.symm)⟩
  have h := ν.map_square (1 : X.p.obj b) (1 : X.p.obj b)
  rw [hνε] at h
  exact (congrArg (L.map ν.point) h₁.symm).trans h

/-- The value at the variable of a map out of the universal square root. -/
theorem map_eq_of_square_eq {a : X.obj} {ω : L.module a} (hω : Submodule.span (X.p.obj a) {ω} = ⊤)
    {b Q : SquareRootPoint L} {m : a ⟶ b.point} {δ : b.root} {u : X.p.obj b.point}
    (hu : b.square δ δ = u • L.map m ω) (f : b ⟶ Q) {v : X.p.obj Q.point}
    (h : Q.square (f.root δ) (f.root δ) = v • L.map (m ≫ f.point) ω) :
    (X.p.map f.point).hom u = v := by
  refine smul_left_injective_of_span_eq_top (span_singleton_map_eq_top L hω (m ≫ f.point)) ?_
  rw [← h, ← f.map_square, hu, L.map_smul, L.map_comp]

end LanglandsStatement

end
