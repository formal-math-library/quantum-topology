/-
The cohomology of an endomorphism of a graded module as that of a cochain complex.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Graded pieces as a cochain complex

An endomorphism of a module that raises the degree by one makes the graded pieces a cochain complex
if its square is zero.  The homology of every such complex is the cohomology of the endomorphism.

## Main results

* `Supplements.nonempty_homology_equiv_gradedCohomology`
* `Supplements.exists_cochainComplex`
-/

open CategoryTheory EmbeddedKahler

universe u v w

namespace Supplements

variable {R : Type u} [CommRing R]

/-- **The homology of the complex of the graded pieces** is the cohomology of the endomorphism that
gives its differential. -/
theorem nonempty_homology_equiv_gradedCohomology {V : Type w} [AddCommGroup V] [Module R V]
    {d : V →ₗ[R] V} {S : ℤ → Submodule R V} {C : CochainComplex (ModuleCat.{v} R) ℤ}
    (e : ∀ i, C.X i ≃ₗ[R] S i) (he : ∀ i c, (e (i + 1) (C.d i (i + 1) c) : V) = d (e i c)) (k : ℤ) :
    Nonempty (C.homology k ≃ₗ[R] gradedCohomology d S k) := by
  have he' {i j : ℤ} (h : i + 1 = j) (c : C.X i) : (e j (C.d i j c) : V) = d (e i c) := h ▸ he i c
  have hmem (x : C.X k) : (e k x : V) ∈ LinearMap.ker d ↔ C.d k (k + 1) x = 0 := by
    rw [LinearMap.mem_ker, ← he, ZeroMemClass.coe_eq_zero, EmbeddingLike.map_eq_zero_iff]
  -- the cocycles
  let f : LinearMap.ker (C.d k (k + 1)).hom →ₗ[R] ↥(S k ⊓ LinearMap.ker d) :=
    ((S k).subtype ∘ₗ (e k).toLinearMap ∘ₗ Submodule.subtype _).codRestrict
      (S k ⊓ LinearMap.ker d) fun x => ⟨(e k x).2, (hmem x).2 x.2⟩
  have hf (x) : (f x : V) = e k x := rfl
  have hb : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have := congrArg Subtype.val h
      rw [hf, hf] at this
      exact Subtype.ext ((e k).injective (Subtype.ext this))
    · obtain ⟨x, hx⟩ := (e k).surjective ⟨y, y.2.1⟩
      have hx : (e k x : V) = y := congrArg Subtype.val hx
      exact ⟨⟨x, (hmem x).1 (hx ▸ y.2.2)⟩, Subtype.ext hx⟩
  refine ⟨(C.homologyIsoSc' (k - 1) k (k + 1) (by simp) (by simp)).toLinearEquiv.trans
    ((C.sc' (k - 1) k (k + 1)).moduleCatHomologyIso.toLinearEquiv.trans
      (Submodule.Quotient.equiv _ _ (.ofBijective f hb) ?_))⟩
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e (k - 1) x, (e (k - 1) x).2, (he' (sub_add_cancel k 1) x).symm⟩
  · rintro ⟨x, hx, hy⟩
    obtain ⟨c, hc⟩ := (e (k - 1)).surjective ⟨x, hx⟩
    refine ⟨_, ⟨c, rfl⟩, Subtype.ext ((he' (sub_add_cancel k 1) c).trans ?_)⟩
    rw [hc]
    exact hy

/-- **The complex of the graded pieces exists** if the square of the endomorphism is zero and it
raises the degree by one. -/
theorem exists_cochainComplex {V : Type v} [AddCommGroup V] [Module R V] {d : V →ₗ[R] V}
    (hd : d ∘ₗ d = 0) {S : ℤ → Submodule R V} (hS : ∀ i, (S i).map d ≤ S (i + 1)) :
    ∃ (C : CochainComplex (ModuleCat.{v} R) ℤ) (e : ∀ i, C.X i ≃ₗ[R] S i),
      ∀ i c, (e (i + 1) (C.d i (i + 1) c) : V) = d (e i c) := by
  let δ (i : ℤ) : ModuleCat.of R (S i) ⟶ ModuleCat.of R (S (i + 1)) :=
    ModuleCat.ofHom (d.restrict fun x hx => hS i (Submodule.mem_map_of_mem hx))
  have hδ (i : ℤ) : δ i ≫ δ (i + 1) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun hd (x : V)
  refine ⟨.of _ δ hδ, fun i => .refl R (S i), fun i c => ?_⟩
  exact congrArg (fun f : ModuleCat.of R (S i) ⟶ ModuleCat.of R (S (i + 1)) => (f c : V))
    (CochainComplex.of_d _ δ i)

end Supplements
