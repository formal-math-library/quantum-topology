/-
Expansions to a finite order of vector valued functions and of their products.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion

/-!
# Products of finite expansions

If `f` is conormal of order `a` with an expansion to order `M` and `k` is conormal of order `b`
with an expansion to order `M'`, then `k f` has an expansion to order `min (M + b) (M' + a)`.
With this the terms of a non-linear equation can be expanded to a higher order than their factors.

## Main definitions

* `KapustinWitten.HasVectorExpansionTo W M f`: expansions to order `M` of all linear functionals.

## Main results

* `KapustinWitten.HasExpansionTo.mul_of_isConormalNear`: the scalar product.
* `KapustinWitten.HasVectorExpansionTo.bilinear`: bilinear operations.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {W : Set Coord} {M M' a b : ℝ}

/-- **The product of two finite expansions.**  The orders of conormality add to those of the
expansions. -/
theorem HasExpansionTo.mul_of_isConormalNear {k f : Coord → ℂ} (hk : HasExpansionTo W M' k)
    (hkb : IsConormalNear W b k) (hf : HasExpansionTo W M f) (hfa : IsConormalNear W a f)
    (haM : a ≤ M) : HasExpansionTo W (min (M + b) (M' + a)) fun z => k z * f z := by
  obtain ⟨T, hT, hR⟩ := hf
  obtain ⟨S, hS, hQ⟩ := hk
  refine ⟨S * T, mul_mem_termSubmodule hS hT, ?_⟩
  have hTa : IsConormalNear W a T :=
    (hfa.add ((hR.mono haM).clm (-ContinuousLinearMap.id ℝ ℂ))).congr fun z _ => by simp
  have h1 := (hQ.bilinear (ContinuousLinearMap.mul ℝ ℂ) hTa).mono (min_le_right (M + b) _)
  have h2 := (hR.bilinear (ContinuousLinearMap.mul ℝ ℂ) hkb).mono (min_le_left _ (M' + a))
  refine (h1.add h2).congr fun z _ => ?_
  simp only [ContinuousLinearMap.mul_apply', Pi.mul_apply]
  ring

/-- Expansions to order `M` of all linear functionals. -/
def HasVectorExpansionTo (W : Set Coord) (M : ℝ) (f : Coord → E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, HasExpansionTo W M fun z => (L (f z) : ℂ)

/-- A function with expansions to every order is one with full expansions. -/
theorem hasFullExpansion_iff {f : Coord → E} :
    HasFullExpansion W f ↔ ∀ M, HasVectorExpansionTo W M f :=
  ⟨fun h M L => h L M, fun h L M => h M L⟩

namespace HasVectorExpansionTo

variable {f g : Coord → E}

/-- A conormal function has an expansion without terms. -/
theorem of_isConormalNear (h : IsConormalNear W M f) : HasVectorExpansionTo W M f :=
  fun L => .of_isConormalNear (h.clm (Complex.ofRealCLM.comp L))

/-- An expansion to every order gives one to each. -/
theorem of_hasFullExpansion (h : HasFullExpansion W f) : HasVectorExpansionTo W M f :=
  fun L => h L M

/-- A smaller order. -/
theorem mono (h : HasVectorExpansionTo W M f) (hM : M' ≤ M) : HasVectorExpansionTo W M' f :=
  fun L => (h L).mono hM

/-- A function equal over the boundary part where `y > 0`. -/
theorem congr (h : HasVectorExpansionTo W M f)
    (he : EqOn f g (W ∩ tangentialProj ⁻¹' boundaryPart W ∩ upperPart)) :
    HasVectorExpansionTo W M g :=
  fun L => (h L).congr fun z hz => by simp [he hz]

/-- A sum. -/
theorem add (hf : HasVectorExpansionTo W M f) (hg : HasVectorExpansionTo W M g) :
    HasVectorExpansionTo W M fun z => f z + g z :=
  fun L => by simpa using (hf L).add (hg L)

/-- A finite sum. -/
theorem sum {κ : Type*} (s : Finset κ) {h : κ → Coord → E}
    (hh : ∀ k ∈ s, HasVectorExpansionTo W M (h k)) :
    HasVectorExpansionTo W M fun z => ∑ k ∈ s, h k z :=
  fun L => by simpa using HasExpansionTo.sum s fun k hk => hh k hk L

/-- A bounded linear image. -/
theorem clm (hf : HasVectorExpansionTo W M f) (A : E →L[ℝ] F) :
    HasVectorExpansionTo W M fun z => A (f z) :=
  fun L => hf (L.comp A)

/-- A conormal derivative. -/
theorem deriv (hW : IsOpen W) (hs : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ f z)
    (hf : HasVectorExpansionTo W M f) (μ : Fin 4) :
    HasVectorExpansionTo W M (conormalDeriv [μ] f) := fun L =>
  ((hf L).deriv hW μ).congr fun z hz => by
    have hd := ((Complex.ofRealCLM.comp L).hasFDerivAt.comp z
      ((hs z ⟨hz.1.1, hz.2⟩).differentiableAt (by simp)).hasFDerivAt).fderiv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at hd
    by_cases hμ : μ = 3 <;> simp [conormalDeriv, hd, hμ]

/-- **Bilinear operations.** -/
theorem bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : E →L[ℝ] F →L[ℝ] H)
    {f : Coord → E} {k : Coord → F} (hf : HasVectorExpansionTo W M f)
    (hfa : IsConormalNear W a f) (hk : HasVectorExpansionTo W M' k)
    (hkb : IsConormalNear W b k) (haM : a ≤ M) :
    HasVectorExpansionTo W (min (M + b) (M' + a)) fun z => B (f z) (k z) := by
  intro L
  set e := Module.finBasis ℝ E
  set c := Module.finBasis ℝ F
  set p := fun i => LinearMap.toContinuousLinearMap (e.coord i)
  set q := fun i j => L (B (e i) (c j)) • LinearMap.toContinuousLinearMap (c.coord j)
  have key : ∀ z, ((L (B (f z) (k z)) : ℝ) : ℂ) =
      ∑ i, ∑ j, ((q i j (k z) : ℝ) : ℂ) * ((p i (f z) : ℝ) : ℂ) := fun z => by
    rw [show B (f z) (k z) = B (∑ i, e.repr (f z) i • e i) (∑ j, c.repr (k z) j • c j) by
      rw [e.sum_repr, c.sum_repr]]
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
      p, q, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [key]
  exact HasExpansionTo.sum _ fun i _ => HasExpansionTo.sum _ fun j _ =>
    (hk (q i j)).mul_of_isConormalNear (hkb.clm (Complex.ofRealCLM.comp (q i j))) (hf (p i))
      (hfa.clm (Complex.ofRealCLM.comp (p i))) haM

/-- A decaying coefficient with expansions to every order raises the order. -/
theorem bilinear_coeff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : E →L[ℝ] F →L[ℝ] H)
    {f : Coord → E} {k : Coord → F} (hf : HasFullExpansion W f) (hfa : IsConormalNear W a f)
    (hk : HasVectorExpansionTo W M k) (hkb : IsConormalNear W b k) :
    HasVectorExpansionTo W (M + a) fun z => B (f z) (k z) := by
  have haM : a ≤ max a (M + a - b) := le_max_left _ _
  refine ((of_hasFullExpansion hf).bilinear B hfa hk hkb haM).mono (le_min ?_ le_rfl)
  linarith [le_max_right a (M + a - b)]

end HasVectorExpansionTo

end KapustinWitten
