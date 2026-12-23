import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.ExtendedTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingTopology
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped

/-!
# Fillings of a truncation in linear coordinates

A filling of some cusps of a truncated hyperbolic manifold can be presented with gluing maps that
are linear in the coordinates of the cusps: a point `σ` turns along the core and `t` turns of the
meridian is glued over `σ W + t v`, where `v` is the translation of the slope.

## Main results

* `Canon.IsCuspEnds.exists_isFilledModel_of_isDehnFillingBy`
* `Canon.IsCuspEnds.exists_isFilledModel`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open SolidTorus

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

/-- The turns `(σ, t)` in the basis of a linear gluing, as turns of the two circle factors. -/
theorem linearGluing_exp (p q α β : ℤ) (hαβ : α * p + β * q = 1) (σ t : ℝ) :
    linearGluing p q α β hαβ (Circle.exp (2 * Real.pi * σ), Circle.exp (2 * Real.pi * t)) =
      (Circle.exp (2 * Real.pi * (α * σ + q * t)),
        Circle.exp (2 * Real.pi * (-β * σ + p * t))) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [linearGluing, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk] <;>
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add] <;>
    push_cast <;> ring_nf

/-- Given maps of a Hausdorff filling of some cusps are presented with linear gluing maps and the
map of the quotient without the filled horoballs, with its homotopy to the map of the truncation. -/
theorem IsCuspEnds.exists_isFilledModel_of_isDehnFillingBy (hE : IsCuspEnds g h a b j e η E) (hj : IsEmbedding j)
    [Nonempty M] [T2Space M] (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (he : ∀ i, Continuous (e i)) {d : ι → PrimitiveSurgeryCoefficient}
    {jN : M → N} {tori₀ : {i : ι // (d i).isSome} → SolidTorus → N}
    (hf : IsDehnFillingBy (fun i : {i : ι // (d i).isSome} => e i.1)
      (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) jN tori₀) :
    ∃ (tori : {i | (d i).isSome} → SolidTorus → N) (A : {i | (d i).isSome} → Torus ≃ₜ Torus)
      (k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N) (v W : {i | (d i).isSome} → ℂ),
      IsFilledModel g h a b j e η E {i | (d i).isSome}
        (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) jN tori A k ∧
      (∃ G : C({x : M // x ∉ ⋃ i ∈ {i | (d i).isSome}ᶜ, range (e i)} × unitInterval, N),
        ∀ x, G (x, 0) = jN x ∧ G (x, 1) = k (j x) ∧
          ∀ s, G (x, s) ∈ k '' filledDomain {i | (d i).isSome} h E) ∧
      ∀ i : {i | (d i).isSome}, v i ≠ 0 ∧ (W i / v i).im ≠ 0 ∧
        v i = (((d i.1).get i.2).1.2 : ℂ) * a i + (((d i.1).get i.2).1.1 : ℂ) * b i ∧
        (∀ (σ t : ℝ) (x : UpperHalfSpace3), η i < x.height → x.base = σ * W i + t * v i →
          E i (A i (Circle.exp (2 * Real.pi * σ), Circle.exp (2 * Real.pi * t)), x.height) =
            Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (g i • x)) ∧
        ∃ α β : ℤ, α * ((d i.1).get i.2).1.1 + β * ((d i.1).get i.2).1.2 = 1 ∧
          W i = (α : ℂ) * a i + (-β : ℂ) * b i := by
  set F : Set ι := {i | (d i).isSome}
  let P : F → ℤ := fun i => ((d i.1).get i.2).1.1
  let Q : F → ℤ := fun i => ((d i.1).get i.2).1.2
  have hPQ : ∀ i : F, IsCoprime (P i) (Q i) := fun i => ((d i.1).get i.2).2
  choose α β hαβ using hPQ
  let A : F → Torus ≃ₜ Torus := fun i => linearGluing (P i) (Q i) (α i) (β i) (hαβ i)
  obtain ⟨tori, hfill, hglue⟩ := hf.exists_gluing A fun i =>
    isRepresentedBy_linearGluing (hαβ i) ⟨α i, β i, hαβ i⟩
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5, hk6⟩ :=
    hE.exists_partToFilling hj F hfill.isClosedEmbedding.isEmbedding
  refine ⟨tori, A, k, fun i => (Q i : ℂ) * a i + (P i : ℂ) * b i,
    fun i => (α i : ℂ) * a i + (-β i : ℂ) * b i,
    ⟨hE, hfill.t2Space_of_t2Space, he, hfill, hglue, hk1, hk2, hk3, hk4, hk5⟩, hk6, fun i => ?_⟩
  obtain ⟨hv, him⟩ : (Q i : ℂ) * a i + (P i : ℂ) * b i ≠ 0 ∧
      (((α i : ℂ) * a i + (-β i : ℂ) * b i) / ((Q i : ℂ) * a i + (P i : ℂ) * b i)).im ≠ 0 := by
    have hind : ∀ x y : ℝ, (x : ℂ) * a i + (y : ℂ) * b i = 0 → x = 0 ∧ y = 0 := fun x y hxy =>
      (LinearIndependent.pair_iff.1 (hab i)) x y (by simpa [Complex.real_smul] using hxy)
    have hdet : (α i : ℝ) * P i + β i * Q i = 1 := by exact_mod_cast hαβ i
    have hv : (Q i : ℂ) * a i + (P i : ℂ) * b i ≠ 0 := fun h0 => by
      obtain ⟨hq, hp⟩ := hind (Q i) (P i) (by push_cast; exact h0)
      rw [hq, hp] at hdet
      simp at hdet
    refine ⟨hv, fun him => ?_⟩
    set c := (((α i : ℂ) * a i + (-β i : ℂ) * b i) /
      ((Q i : ℂ) * a i + (P i : ℂ) * b i)).re with hc
    have heq : (α i : ℂ) * a i + (-β i : ℂ) * b i =
        (c : ℂ) * ((Q i : ℂ) * a i + (P i : ℂ) * b i) := by
      rw [← div_eq_iff hv]
      exact Complex.ext (by simp [hc]) (by simpa using him)
    obtain ⟨h1, h2⟩ := hind ((α i : ℝ) - c * Q i) (-(β i : ℝ) - c * P i)
      (by push_cast; linear_combination heq)
    exact absurd (show (1 : ℝ) = 0 by linear_combination P i * h1 - Q i * h2 - hdet) one_ne_zero
  refine ⟨hv, him, rfl, fun σ t x hx hbase => ?_, α i, β i, hαβ i, rfl⟩
  show E i (linearGluing (P i) (Q i) (α i) (β i) (hαβ i) _, x.height) = _
  rw [linearGluing_exp]
  refine hE.apply_eq i _ _ x hx (hbase.trans ?_)
  push_cast
  ring

/-- A Hausdorff filling of some cusps, presented with linear gluing maps and the map of the
quotient without the filled horoballs, with its homotopy to the filling map. -/
theorem IsCuspEnds.exists_isFilledModel (hE : IsCuspEnds g h a b j e η E) (hj : IsEmbedding j)
    [Nonempty M] [T2Space M] (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (he : ∀ i, Continuous (e i)) {d : ι → PrimitiveSurgeryCoefficient}
    (hN : IsDehnFillingWithPrimitiveCoefficients e d N) :
    ∃ (jN : M → N)
      (tori : {i | (d i).isSome} → SolidTorus → N) (A : {i | (d i).isSome} → Torus ≃ₜ Torus)
      (k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N) (v W : {i | (d i).isSome} → ℂ),
      IsFilledModel g h a b j e η E {i | (d i).isSome}
        (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) jN tori A k ∧
      (∃ G : C({x : M // x ∉ ⋃ i ∈ {i | (d i).isSome}ᶜ, range (e i)} × unitInterval, N),
        ∀ x, G (x, 0) = jN x ∧ G (x, 1) = k (j x) ∧
          ∀ s, G (x, s) ∈ k '' filledDomain {i | (d i).isSome} h E) ∧
      ∀ i : {i | (d i).isSome}, v i ≠ 0 ∧ (W i / v i).im ≠ 0 ∧
        v i = (((d i.1).get i.2).1.2 : ℂ) * a i + (((d i.1).get i.2).1.1 : ℂ) * b i ∧
        (∀ (σ t : ℝ) (x : UpperHalfSpace3), η i < x.height → x.base = σ * W i + t * v i →
          E i (A i (Circle.exp (2 * Real.pi * σ), Circle.exp (2 * Real.pi * t)), x.height) =
            Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (g i • x)) ∧
        ∃ α β : ℤ, α * ((d i.1).get i.2).1.1 + β * ((d i.1).get i.2).1.2 = 1 ∧
          W i = (α : ℂ) * a i + (-β : ℂ) * b i :=
  let ⟨jN, _, hf⟩ := hN
  ⟨jN, hE.exists_isFilledModel_of_isDehnFillingBy hj hab he hf⟩

end Canon

end
