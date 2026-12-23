import Canon.Lemmas.Soergel.Yified.XIdentification

/-!
# y-ifications as pairs of maps

The obstruction theory of curved differentials uses pairs `D` of a map on `k[y] ⊗ M` and of the map
that it induces on Hochschild cohomology, and the condition `IsYLift S lab σ D` on them.  On a
bounded complex `M`, and with one variable `y i` for each strand `i`, these pairs are the official
y-ifications of `M`: the first map is the curved differential, and it determines the second.

## Main results

* `Published3.Links.YLift.exists_yification_iff`: the curved differentials of the y-ifications are
  the first maps of the pairs, and each comes from one pair.
* `Published3.Links.YLift.toYification`: the y-ification of a pair, for every complex.
-/

noncomputable section

open TensorProduct
open Soergel BimoduleComplex

namespace Published3.Links.YLift

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {S S' : Finset (Fin n)}
  {M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {p q : ℤ} {r : ℕ}

/-- The set `S` of variables for Hochschild cohomology does not matter for the first map of a
pair. -/
theorem exists_mem_yMaps {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) :
    ∃ y ∈ yMaps S' ι M N p q r, y.1 = x.1 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, hf, hr, rfl⟩ := hx
    exact ⟨yPair S' α ⟨f, hf.mem_biHom⟩, yPair_mem_yMaps hf hr, rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add x x' _ _ h h' =>
    obtain ⟨y, hy, h⟩ := h
    obtain ⟨y', hy', h'⟩ := h'
    exact ⟨y + y', add_mem hy hy', congrArg₂ (· + ·) h h'⟩
  | smul c x _ h =>
    obtain ⟨y, hy, h⟩ := h
    exact ⟨c • y, Submodule.smul_mem _ c hy, congrArg (c • ·) h⟩

/-- The coefficients of the second map of a pair are induced by those of the first. -/
theorem yCoeff_snd {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) (α : ι →₀ ℕ) :
    ∃ f : biHom M N, f.1 = yCoeff α x.1 ∧ hochschildHom S M N f = yCoeff α x.2 := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, f, hf, -, rfl⟩ := hx
    rw [yPair_apply, yCoeff_yTerm, yCoeff_yTerm]
    split_ifs
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨0, rfl, map_zero _⟩
  | zero => exact ⟨0, (map_zero _).symm, (map_zero _).trans (map_zero _).symm⟩
  | add x x' _ _ h h' =>
    obtain ⟨f, hf, hf'⟩ := h
    obtain ⟨g, hg, hg'⟩ := h'
    exact ⟨f + g, by simp [hf, hg], by simp [hf', hg']⟩
  | smul c x _ h =>
    obtain ⟨f, hf, hf'⟩ := h
    exact ⟨c • f, by simp [hf], by simp [hf']⟩

/-- The first map of a pair determines the second. -/
theorem eq_of_fst_eq {x y : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r)
    (hy : y ∈ yMaps S ι M N p q r) (h : x.1 = y.1) : x = y := by
  refine Prod.ext h (ext_of_comp_coeffMulX (fun c => (yMaps_commute_coeffMulX hx c).2)
    (fun c => (yMaps_commute_coeffMulX hy c).2) fun v => sub_eq_zero.1
      (eq_zero_of_coeffPart fun α => ?_))
  obtain ⟨f, hf, hf'⟩ := yCoeff_snd hx α
  obtain ⟨g, hg, hg'⟩ := yCoeff_snd hy α
  rw [map_sub, sub_eq_zero, ← yCoeff_apply, ← yCoeff_apply, ← hf', ← hg',
    show f = g from Subtype.ext (by rw [hf, hg, h])]

/-- The y-ification of a pair: its curved differential is the first map. -/
def toYification {D : YPair S (Fin n) M M} (hD : IsYLift S id σ D) : Yification M σ :=
  have h : Yification.IsLinearMap M M 1 D.1 := by
    obtain ⟨y, hy, hyD⟩ := exists_mem_yMaps (S' := Finset.univ) hD.mem
    exact hyD ▸ Yification.isLinearMap_of_mem_yMaps hy
  { D := D.1
    commute_y := fun i => (h.1 i).symm
    commute_xl := fun i => (h.2.1 i).symm
    commute_xr := fun i => (h.2.2.1 i).symm
    D_mem := h.2.2.2
    constantPart_D := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul P v =>
        induction P using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.C_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
            map_smul, constantPart_tmul, map_one, one_smul, ← coeffPart_zero_eq_constantPart,
            ← yCoeff_apply, hD.coeff_zero]
        | add P Q hP hQ => simp only [TensorProduct.add_tmul, map_add, hP, hQ]
        | mul_X P i hP =>
          have hi : (P * MvPolynomial.X i) ⊗ₜ[k] v = coeffMulX M.carrier i (P ⊗ₜ[k] v) := by
            rw [coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, mul_comm]
          have hD' := LinearMap.congr_fun (h.1 i) (P ⊗ₜ[k] v)
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at hD'
          rw [hi, hD', constantPart_coeffMulX, constantPart_coeffMulX, map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
    D_mul_D := hD.curvature }

/-- **y-ifications.** An endomorphism `F` of `k[y] ⊗ M`, for a bounded complex `M`, is the curved
differential of an official y-ification of `M` exactly when it is the first map of a pair with
`IsYLift S id σ`; the pair is then unique. -/
theorem exists_yification_iff (hM : IsHomBounded M)
    {F : Module.End k (MvPolynomial (Fin n) k ⊗[k] M.carrier)} :
    (∃ Y : Yification M σ, Y.D = F) ↔
      ∃! D : YPair S (Fin n) M M, IsYLift S id σ D ∧ D.1 = F := by
  constructor
  · rintro ⟨Y, rfl⟩
    obtain ⟨D, hD, hDY⟩ := Yification.exists_isYLift hM Y
    obtain ⟨E, hE, hED⟩ := exists_mem_yMaps (S' := S) hD.mem
    exact ⟨E, ⟨⟨hE, hED ▸ hD.coeff_zero, hED ▸ hD.curvature⟩, hED.trans hDY⟩,
      fun E' hE' => eq_of_fst_eq hE'.1.mem hE (hE'.2.trans (hED.trans hDY).symm)⟩
  · rintro ⟨D, ⟨hD, hDF⟩, -⟩
    exact ⟨toYification hD, hDF⟩

end Published3.Links.YLift
