import Canon.Lemmas.RepresentationTheory.CellAction.Pull
import Canon.Lemmas.Soergel.Cartan.CellBase
import Canon.Lemmas.Soergel.Cartan.CellFaithful

/-!
# Cell models from graded cells

If the ideal of each vertex is homogeneous and its quotient has top degree the depth, then maps
between the cyclic modules that are not negligible have degree at least the difference of the
depths, so the base complex is available.

* `Soergel.isHomogeneousIdeal_pull`: pulling keeps an ideal homogeneous.
* `Soergel.CellModel.ofCells`: the cell model of graded linked cells with enough paths.
-/

open MvPolynomial CellAction

noncomputable section

namespace Soergel

variable {k : Type} [Field k] {n : ℕ}

/-- A polynomial in one piece is homogeneous of half the degree. -/
theorem exists_of_mem_polyPiece {g : MvPolynomial (Fin n) k} {a : ℤ} (hg : g ∈ polyPiece k n a)
    (h0 : g ≠ 0) : ∃ e : ℕ, a = 2 * e ∧ g.IsHomogeneous e := by
  rw [polyPiece, mem_weightedHomogeneousSubmodule] at hg
  obtain ⟨d, hd⟩ := ne_zero_iff.1 h0
  have key : ∀ d, coeff d g ≠ 0 → a = 2 * ((d.degree : ℕ) : ℤ) := fun d hd => by
    rw [← hg hd, Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]
  refine ⟨d.degree, key d hd, fun d' hd' => ?_⟩
  have h1 := key d hd
  have h2 := key d' hd'
  rw [Finsupp.degree_eq_weight_one] at h1 h2
  show Finsupp.weight (fun _ : Fin n => (1 : ℕ)) d' = _
  rw [Finsupp.degree_eq_weight_one]
  omega

/-- Pulling keeps an ideal homogeneous. -/
theorem isHomogeneousIdeal_pull [NeZero (2 : k)] (Ω : Weights k (Fin n)) (t : Fin n)
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsHomogeneousIdeal J) :
    IsHomogeneousIdeal (Ω.pull t J) := by
  intro a f hf
  have hf' := (Ω.mem_pull).1 hf
  let P := fun a => Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a
  let E : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k :=
    LinearMap.mulLeft k (C (2 : k)⁻¹) ∘ₗ (LinearMap.id + (Ω.refl t).toLinearMap)
  let O : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k :=
    LinearMap.mulLeft k (C (2 : k)⁻¹) ∘ₗ Ω.demazure t
  have hE : ∀ g, E g = Ω.evenPart t g := fun g => rfl
  have hO : ∀ g, O g = Ω.oddPart t g := fun g => rfl
  have hPE : P a ∘ₗ E = E ∘ₗ P a := by
    refine LinearMap.ext fun g => Internal.proj_comm _ _ E (fun b v hv => ?_) a g
    by_cases h0 : v = 0
    · simp [h0]
    obtain ⟨e, rfl, he⟩ := exists_of_mem_polyPiece hv h0
    exact polyPiece_of_isHomogeneous (hE v ▸ Ω.isHomogeneous_evenPart he t)
  have hPO : P (a - 2) ∘ₗ O = O ∘ₗ P a := by
    refine Internal.ext_of_isInternal (polyPiece k n) (isInternal_polyPiece k n) fun b v hv => ?_
    by_cases h0 : v = 0
    · simp [h0]
    obtain ⟨e, rfl, he⟩ := exists_of_mem_polyPiece hv h0
    simp only [LinearMap.comp_apply, P]
    rcases e with _ | e
    · have : O v = 0 := by
        rw [hO, Weights.oddPart, Ω.demazure_eq_zero.2, mul_zero]
        rw [eq_C_of_isHomogeneous_zero he, Ω.refl_C]
      rw [this, map_zero]
      by_cases h : a = 2 * ((0 : ℕ) : ℤ)
      · subst h
        rw [Internal.proj_of_mem _ _ hv, this]
      · rw [Internal.proj_of_mem_ne _ _ h hv, map_zero]
    · have hm := polyPiece_of_isHomogeneous (hO v ▸ Ω.isHomogeneous_oddPart he t)
      by_cases h : a = 2 * ((e + 1 : ℕ) : ℤ)
      · subst h
        rw [Internal.proj_of_mem _ _ hv]
        rw [show (2 : ℤ) * ((e + 1 - 1 : ℕ) : ℤ) = 2 * ((e + 1 : ℕ) : ℤ) - 2 by
          push_cast [Nat.add_sub_cancel]; ring] at hm
        exact Internal.proj_of_mem _ _ hm
      · rw [Internal.proj_of_mem_ne _ _ h hv, map_zero]
        refine Internal.proj_of_mem_ne _ _ (fun h' => h ?_) hm
        omega
  refine (Ω.mem_pull).2 ⟨?_, ?_⟩
  · rw [← hE, ← LinearMap.comp_apply, ← hPE, LinearMap.comp_apply, hE]
    exact hJ a _ hf'.1
  · rw [← hO, ← LinearMap.comp_apply, ← hPO, LinearMap.comp_apply, hO]
    exact hJ (a - 2) _ hf'.2

variable [CharZero k] {C : QuantumGroup.CartanDatum (Fin n)} {V : Type}
  (𝒞 : Cells (cartanWeights k C) V)

/-- If the top degrees are the depths, a map between the rings of vertices of too small a degree
is negligible. -/
theorem negligible_of_hasTop {d : V → ℕ} (htop : ∀ v, HasTop (𝒞.ideal v) (d v))
    (hd : ∀ v, 𝒞.depth v = d v) (v w : V) (c : ℤ) (x : 𝒞.CellRing w)
    (hx : x ∈ cellPiece 𝒞 w c) (hs : 𝒞.IsSolution v x)
    (hlt : c + 𝒞.depth v < 𝒞.depth w) :
    𝒞.Negligible v x := by
  obtain ⟨q, hq, rfl⟩ := hx
  change 𝒞.IsSolution v (𝒞.cellMk w q) at hs
  change 𝒞.Negligible v (𝒞.cellMk w q)
  have hsol : ∀ f ∈ 𝒞.ideal v, f * q ∈ 𝒞.ideal w := fun f hf => by
    have := hs f hf
    rwa [Cells.smul_cellMk, Cells.cellMk, Ideal.Quotient.eq_zero_iff_mem] at this
  have hzero : q ∈ 𝒞.ideal w → 𝒞.Negligible v (𝒞.cellMk w q) := fun h => by
    rw [Cells.cellMk, Ideal.Quotient.eq_zero_iff_mem.2 h]
    exact Cells.Negligible.zero
  by_cases h0 : q = 0
  · exact hzero (h0 ▸ zero_mem _)
  obtain ⟨e, rfl, he⟩ := exists_of_mem_polyPiece hq h0
  rw [hd, hd] at hlt
  rcases e with _ | _ | e
  · obtain ⟨f, hf, hfw⟩ := (htop w).exists_not_mem
    have h1 := hsol f ((htop v).mem (by omega) hf)
    rw [eq_C_of_isHomogeneous_zero he] at h1 h0
    have hc : coeff 0 q ≠ 0 := fun e' => h0 (by rw [e', map_zero])
    refine absurd ?_ hfw
    simpa [mul_assoc, ← map_mul, hc] using
      Ideal.mul_mem_right (MvPolynomial.C (coeff 0 q)⁻¹) _ h1
  · refine hzero ((htop w).socle he fun g hg => ?_)
    rw [mul_comm]
    exact hsol g ((htop v).mem (by omega) hg)
  · intro g
    rw [show 𝒞.cellMk w q = q • 𝒞.cellMk w 1 by rw [Cells.smul_cellMk, mul_one], map_smul,
      Cells.cellLin_smul]
    have hc : ∀ {p : MvPolynomial (Fin n) k} {m : ℕ}, p.IsHomogeneous (m + 1) →
        constCoeff k p = 0 := fun {p m} hp => by
      rw [show constCoeff k p = constantCoeff p from
        (aeval_zero' (S₁ := k) p).trans (by simp), constantCoeff_eq]
      exact hp.coeff_eq_zero (by simp)
    have h1 : constCoeff k q = 0 := hc he
    have h2 : linCoeff k (𝒞.π v) q = 0 := by
      rw [← (cartanWeights k C).constCoeff_demazure]
      exact hc (m := e) (by simpa using (cartanWeights k C).isHomogeneous_demazure he (𝒞.π v))
    rw [h1, h2, zero_mul, zero_mul, add_zero]

/-- The cell model of linked cells with homogeneous ideals, top degrees equal to the depths and
enough paths. -/
def CellModel.ofCells [Fintype V] [DecidableEq V] (Λ : Links 𝒞)
    (hdet : (rootMatrix k C).det ≠ 0) (hsurj : Function.Surjective 𝒞.π)
    (hpath : ∀ v i, i ≠ 𝒞.π v →
      ∃ (P : Path Λ (𝒞.π v) i (C.coxeterMatrix i (𝒞.π v))) (p : ℤ),
        1 ≤ p ∧ p < C.coxeterMatrix i (𝒞.π v) ∧ P.place p = v)
    (hhom : ∀ v, IsHomogeneousIdeal (𝒞.ideal v)) {d : V → ℕ}
    (htop : ∀ v, HasTop (𝒞.ideal v) (d v)) (hd : ∀ v, 𝒞.depth v = d v) :
    CellModel k C where
  V := V
  cells := 𝒞
  links := Λ
  base := cellBase 𝒞 hhom
  surjective := hsurj
  exists_path := hpath
  anchor_base v := anchor_cellBase 𝒞 hhom hdet v
  anchor_base_le _ _ h := anchor_cellBase_le 𝒞 hhom hdet
    (fun v w c x => negligible_of_hasTop 𝒞 htop hd v w c x) h

end Soergel
