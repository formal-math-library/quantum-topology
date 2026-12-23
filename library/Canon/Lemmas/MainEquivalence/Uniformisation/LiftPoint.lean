import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Lifting points of torsors

A torsor under a smooth affine group on an affine scheme is affine and smooth over it, so that its
points over a closed subscheme lift if the functions are complete for its ideal, for example if the
ideal is nilpotent.  On the disc `Spec A⟦t⟧` this lifts points along a surjection of algebras
`A ⟶ K` with nilpotent kernel, since the kernel on power series is nilpotent, too.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_lift_point`: points lift.
* `AlgebraicGeometry.SchemeTorsor.exists_lift_disc_point`: points on the disc lift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

/-- A map of coefficients with nilpotent kernel has a nilpotent kernel on power series. -/
theorem PowerSeries.isNilpotent_ker_map {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : IsNilpotent (RingHom.ker f)) : IsNilpotent (RingHom.ker (PowerSeries.map f)) := by
  obtain ⟨n, hn⟩ := hf
  have key (m : ℕ) : ∀ a ∈ RingHom.ker (PowerSeries.map f) ^ m, ∀ i,
      PowerSeries.coeff i a ∈ RingHom.ker f ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun b hb c hc i => ?_)
        fun b c hb hc i => by rw [map_add]; exact add_mem (hb i) (hc i)
      rw [PowerSeries.coeff_mul, pow_succ]
      refine sum_mem fun p _ => Ideal.mul_mem_mul (ih b hb p.1) (RingHom.mem_ker.2 ?_)
      rw [← PowerSeries.coeff_map, RingHom.mem_ker.1 hc, map_zero]
  refine ⟨n, (Submodule.eq_bot_iff _).2 fun a ha => PowerSeries.ext fun i => ?_⟩
  have h := key n a ha i
  rwa [hn] at h

/-- A ring is complete for a nilpotent ideal. -/
theorem Ideal.isAdicComplete_of_isNilpotent {R : Type*} [CommRing R] {I : Ideal R}
    (h : IsNilpotent I) : IsAdicComplete I R where
  haus' x hx := by
    obtain ⟨n, hn⟩ := h
    simpa [hn, SModEq.zero] using hx n
  prec' f hf := by
    obtain ⟨n, hn⟩ := h
    refine ⟨f n, fun m => ?_⟩
    obtain hm | hm := le_total m n
    · exact hf hm
    · have e : f n = f m := by simpa [hn, SModEq.sub_mem, sub_eq_zero] using hf hm
      rw [e]

namespace AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {S S₀ : Type u} [CommRing S] [Algebra k S] [CommRing S₀] [Algebra k S₀]
  {Y : Over (Spec (CommRingCat.of k))}

/-- **A point of a torsor under a smooth affine group lifts** to a complete algebra. -/
theorem exists_lift_point (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y)
    {φ : S →ₐ[k] S₀} (hφ : Function.Surjective φ) [IsAdicComplete (RingHom.ker φ) S]
    (f : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y)
    {s₀ : (Spec (.of S₀)).asOver (Spec (.of k)) ⟶ P.tot}
    (hs₀ : s₀ ≫ P.proj = algHomEquivSpec φ ≫ f) :
    ∃ s : (Spec (.of S)).asOver (Spec (.of k)) ⟶ P.tot, s ≫ P.proj = f ∧
      algHomEquivSpec φ ≫ s = s₀ := by
  obtain ⟨A, _, _, _, _, ρ, hρ, e, he⟩ := (P.pullback f).exists_isModel
  have := he.isTorsor.smooth
  let r := (P.isPullback_pullbackFst f).lift s₀ (algHomEquivSpec φ) hs₀
  obtain ⟨a, ha⟩ := algHomEquivSpec.surjective (r ≫ e.hom)
  have hr : algHomEquivSpec a ≫ e.inv = r := by rw [ha, Category.assoc, e.hom_inv_id,
    Category.comp_id]
  have haφ : a.comp (IsScalarTower.toAlgHom k S A) = φ := algHomEquivSpec.injective (by
    rw [algHomEquivSpec_comp, ← he.inv_proj, reassoc_of% hr]
    exact IsPullback.lift_snd _ _ _ _)
  let _ := φ.toRingHom.toAlgebra
  let q := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S S₀) hφ
  have : IsAdicComplete (RingHom.ker (Algebra.ofId S S₀)) S := ‹_›
  obtain ⟨σ, hσ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (q.symm.toAlgHom.comp { a with commutes' := DFunLike.congr_fun haφ })
  have h₁ : (σ.restrictScalars k).comp (IsScalarTower.toAlgHom k S A) = AlgHom.id k S :=
    AlgHom.ext σ.commutes
  have h₂ : φ.comp (σ.restrictScalars k) = a := AlgHom.ext fun b =>
    (congrArg q (DFunLike.congr_fun hσ b)).trans (q.apply_symm_apply _)
  refine ⟨algHomEquivSpec (σ.restrictScalars k) ≫ e.inv ≫ P.pullbackFst f, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, (P.isPullback_pullbackFst f).w, reassoc_of% he.inv_proj,
      ← Category.assoc, ← algHomEquivSpec_comp, h₁, algHomEquivSpec_id, Category.id_comp]
  · rw [← Category.assoc, ← algHomEquivSpec_comp, h₂, reassoc_of% hr]
    exact IsPullback.lift_fst _ _ _ _

/-- **A point of a torsor over the disc lifts along thickenings** of the coefficients. -/
theorem exists_lift_disc_point (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y)
    {A K : CommAlgCat.{u} k} {φ : A ⟶ K} (hφ : Function.Surjective φ.hom)
    (hn : IsNilpotent (RingHom.ker φ.hom)) (f : discOver k A ⟶ Y) {s₀ : discOver k K ⟶ P.tot}
    (hs₀ : s₀ ≫ P.proj = discOverMap φ ≫ f) :
    ∃ s : discOver k A ⟶ P.tot, s ≫ P.proj = f ∧ discOverMap φ ≫ s = s₀ := by
  have : IsAdicComplete (RingHom.ker (PowerSeries.mapAlgHom φ.hom)) _ :=
    Ideal.isAdicComplete_of_isNilpotent (PowerSeries.isNilpotent_ker_map hn)
  exact P.exists_lift_point (φ := PowerSeries.mapAlgHom φ.hom) (PowerSeries.map_surjective _ hφ) f
    hs₀

end AlgebraicGeometry.SchemeTorsor

end
