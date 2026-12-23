/-
The linearised Seiberg-Witten operator of a configuration of Sobolev class `L²_1` on the flat
three-torus maps `L²_1` into the square integrable functions.
-/
import Canon.Lemmas.SeibergWitten.TorusHessian
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Canon.Lemmas.Manifold.TorusSobolevProduct

/-!
# Sobolev multiplication for the linearised operator on the flat three-torus

The pointwise linearised Seiberg-Witten operator depends affinely on the configuration: it is
the operator of the trivial configuration, of first order with constant coefficients, plus a
part of order zero which is bilinear in the configuration and the triple.  On the flat
three-torus functions of class `L²_1` are of class `L⁴`, so for a configuration of class `L²_1`
the part of order zero takes `L²_1` to `L²` by Hölder's inequality.

## Main results

* `SeibergWitten.torusSymbolCLM_add_smul`: the pointwise operator is affine in the
  configuration.
* `SeibergWitten.memLp_linearizationSymbol_torusFrame`: for a configuration and a triple of
  class `L²_1` the pointwise operator gives a square integrable function.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal Real

noncomputable section
open Manifold.FlatTorus

namespace SeibergWitten

/-- On the flat three-torus the pointwise linearised operator is affine in the configuration:
the operator of `(ψ + t φ, a + t b)` is the operator of `(ψ, a)` plus `t` times the difference
of the operators of `(φ, b)` and of the trivial configuration. -/
theorem torusSymbolCLM_add_smul (ψ φ : ℍ[ℝ]) (a b : Fin 3 → ℝ) (t : ℝ)
    (j : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    torusSymbolCLM (ψ + t • φ) (a + t • b) j =
      torusSymbolCLM ψ a j + t • (torusSymbolCLM φ b j - torusSymbolCLM 0 0 j) := by
  simp only [torusSymbolCLM_apply (proj 0), linearizationSymbol_torusFrame]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub,
      Prod.fst_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring

/-- On the flat three-torus the part of first order of the pointwise linearised operator does
not depend on the configuration: on a jet with vanishing value the operators of `(ψ, a)` and of
the trivial configuration agree. -/
theorem torusSymbolCLM_zero_value (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (d : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusSymbolCLM ψ a (0, d) = torusSymbolCLM 0 0 (0, d) := by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  simp only [torusSymbolCLM_apply (proj 0), linearizationSymbol_torusFrame]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [h0]
  · funext k
    simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford]
  · simp [spinorInner, spinorSMul]

/-- **Sobolev multiplication for the linearised operator.**  On the flat three-torus, for a
configuration `c` and a triple `J` of Sobolev class `L²_1`, the pointwise linearised operator
of `c` applied to `J` and its weak derivatives is a square integrable function: the part of
first order has constant coefficients, and the part of order zero is a sum of products of
components of `c` and of `J`, which are of class `L⁴`. -/
theorem memLp_linearizationSymbol_torusFrame
    (c : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ)) (isLocalFrameOn_torusFrame (d := 3))))
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3)))) :
    MemLp (fun q => linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
      (c.1 q).1.1 (c.1 q).1.2 (J.1 q)) 2 (haar 3) := by
  have hH := holderTriple_four_four_two
  set b := Module.finBasis ℝ (ℍ[ℝ] × (Fin 3 → ℝ)) with hb
  -- the difference with the operator of the trivial configuration is linear in the configuration
  have hlin : ∀ (j : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
      (x : ℍ[ℝ] × (Fin 3 → ℝ)),
      torusSymbolCLM x.1 x.2 j = torusSymbolCLM 0 0 j +
        ∑ m, b.repr x m • (torusSymbolCLM (b m).1 (b m).2 - torusSymbolCLM 0 0) j := by
    intro j x
    let Λ : ℍ[ℝ] × (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
      { toFun := fun x => torusSymbolCLM x.1 x.2 j - torusSymbolCLM 0 0 j
        map_add' := fun x y => by
          have h := torusSymbolCLM_add_smul x.1 y.1 x.2 y.2 1 j
          simp only [one_smul] at h
          show torusSymbolCLM (x + y).1 (x + y).2 j - torusSymbolCLM 0 0 j = _
          rw [Prod.fst_add, Prod.snd_add, h]
          abel
        map_smul' := fun t x => by
          have h := torusSymbolCLM_add_smul 0 x.1 0 x.2 t j
          simp only [zero_add] at h
          show torusSymbolCLM (t • x).1 (t • x).2 j - torusSymbolCLM 0 0 j = _
          rw [Prod.smul_fst, Prod.smul_snd, h, RingHom.id_apply]
          abel }
    have h1 : Λ x = ∑ m, b.repr x m • Λ (b m) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      simp only [map_smul]
    have h2 : torusSymbolCLM x.1 x.2 j = torusSymbolCLM 0 0 j + Λ x := by
      show _ = _ + (torusSymbolCLM x.1 x.2 j - torusSymbolCLM 0 0 j)
      abel
    rw [h2, h1]
    rfl
  -- the difference only sees the value of the jet
  have hval : ∀ (m : Fin (Module.finrank ℝ (ℍ[ℝ] × (Fin 3 → ℝ))))
      (j : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)),
      (torusSymbolCLM (b m).1 (b m).2 - torusSymbolCLM 0 0) j =
        ((torusSymbolCLM (b m).1 (b m).2 - torusSymbolCLM 0 0).comp
          (ContinuousLinearMap.inl ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
            (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) j.1 := by
    intro m j
    have hj : j = (j.1, 0) + (0, j.2) := by simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    conv_lhs => rw [hj]
    have hz : (torusSymbolCLM (b m).1 (b m).2 - torusSymbolCLM 0 0)
        ((0 : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ), j.2) = 0 := by
      show torusSymbolCLM (b m).1 (b m).2 (0, j.2) - torusSymbolCLM 0 0 (0, j.2) = 0
      rw [torusSymbolCLM_zero_value, sub_self]
    rw [map_add, hz, add_zero]
  have hfun : (fun q => linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      q (c.1 q).1.1 (c.1 q).1.2 (J.1 q)) = fun q => torusSymbolCLM 0 0 (J.1 q) +
        ∑ m, (LinearMap.toContinuousLinearMap (b.coord m)) (c.1 q).1 •
          ((torusSymbolCLM (b m).1 (b m).2 - torusSymbolCLM 0 0).comp
            (ContinuousLinearMap.inl ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
              (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) (J.1 q).1 := by
    funext q
    rw [← torusSymbolCLM_apply q, hlin (J.1 q) (c.1 q).1]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hval m (J.1 q)]
    rfl
  rw [hfun]
  have h0 : MemLp (fun q => torusSymbolCLM 0 0 (J.1 q)) 2 (haar 3) := by
    have h1 : MemLp (fun q => J.1 q) 2 (frameVolume (torusFrame (d := 3))) := Lp.memLp J.1
    exact ((torusSymbolCLM 0 0).comp_memLp' h1).mono_measure frameVolume_torusFrame_eq_haar.ge
  refine h0.add (memLp_finsetSum _ fun m _ => ?_)
  have hc4 : MemLp (fun q => (LinearMap.toContinuousLinearMap (b.coord m)) (c.1 q).1) 4
      (haar 3) :=
    memLp_four_of_isWeakFrameDeriv (frameSobolevJets_torusFrame_clm_memLp c _)
      (fun i => frameSobolevJets_torusFrame_clm_memLp_deriv c _ i)
      (fun i => frameSobolevJets_torusFrame_clm_isWeakFrameDeriv c _ i)
  have hJ4 : MemLp (fun q => ((torusSymbolCLM (b m).1 (b m).2 - torusSymbolCLM 0 0).comp
      (ContinuousLinearMap.inl ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) (J.1 q).1) 4 (haar 3) :=
    memLp_four_of_isWeakFrameDeriv (frameSobolevJets_torusFrame_clm_memLp J _)
      (fun i => frameSobolevJets_torusFrame_clm_memLp_deriv J _ i)
      (fun i => frameSobolevJets_torusFrame_clm_isWeakFrameDeriv J _ i)
  exact hJ4.smul hc4

end SeibergWitten
