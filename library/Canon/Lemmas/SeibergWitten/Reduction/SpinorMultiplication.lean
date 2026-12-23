/-
Right multiplication of the spinor of a triple by a field of unit quaternions of class `L²_1`.
-/
import Canon.Lemmas.SeibergWitten.GaugeGroup.Group
import Canon.Lemmas.Manifold.TorusComplexProduct
import Canon.Lemmas.SeibergWitten.Reduction.Intertwining
import Canon.Lemmas.SeibergWitten.Reduction.SpinorMultiplication.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Right multiplication of spinors by unit quaternions

A field `q` of unit quaternions with square integrable weak derivatives `dq` of class `L⁴` acts
on triples `(φ, b, f)` of class `L²_1` by `(φ q, b, f)`.  If at almost every point the symbol of
the linearised operator at one configuration is carried to the symbol at another, the two
operators are intertwined.

## Main definitions and results

* `SeibergWitten.tripleMulJet`: the jet of `(φ q, b, f)`.
* `SeibergWitten.germSpinorMul`, `SeibergWitten.germSpinorMulEquiv`: the action on classes.
* `SeibergWitten.exists_frameSobolevJets_tripleMulJet`: the action on `L²_1`.
* `SeibergWitten.isIntertwining_of_symbol`: intertwining from an identity of symbols.
* `SeibergWitten.monopoleSign_eq_of_symbol`, `SeibergWitten.invertible_iff_of_symbol`: the
  consequences for the sign and for invertibility.
-/

open scoped Manifold ContDiff ENNReal
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

/-- The first-order jet of the triple `(φ q, b, f)` from the jet `J` of `(φ, b, f)`, the value
`q` and the derivatives `dq` of the quaternion factor. -/
def tripleMulJet (q : ℍ[ℝ]) (dq : Fin 3 → ℍ[ℝ])
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  ((J.1.1 * q, J.1.2), fun j => ((J.2 j).1 * q + J.1.1 * dq j, (J.2 j).2))

section Germs

variable {X : Type*} [MeasurableSpace X]

/-- Right multiplication of the spinor of a class of triples by a field of quaternions. -/
def germSpinorMul (μ : Measure X) (q : X → ℍ[ℝ]) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun g := Germ.map₂ (fun (p : ℍ[ℝ]) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) => (v.1 * p, v.2))
    (q : (ae μ).Germ ℍ[ℝ]) g
  map_add' g g' := by
    refine Germ.inductionOn₂ g g' fun f f' => ?_
    refine Germ.coe_eq.mpr (Eventually.of_forall fun x => ?_)
    exact Prod.ext (add_mul (f x).1 (f' x).1 (q x)) rfl
  map_smul' c g := by
    refine Germ.inductionOn g fun f => ?_
    refine Germ.coe_eq.mpr (Eventually.of_forall fun x => ?_)
    exact Prod.ext (smul_mul_assoc c (f x).1 (q x)) rfl

/-- The multiplication of the class of a function. -/
theorem germSpinorMul_coe (μ : Measure X) (q : X → ℍ[ℝ]) (f : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    germSpinorMul μ q (f : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
      ((fun x => ((f x).1 * q x, (f x).2) : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  rfl

/-- Multiplying by `p` and then by `q` with `p q = 1` gives back the class. -/
theorem germSpinorMul_germSpinorMul {μ : Measure X} {p q : X → ℍ[ℝ]}
    (h : ∀ᵐ x ∂μ, p x * q x = 1) (g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germSpinorMul μ q (germSpinorMul μ p g) = g := by
  refine Germ.inductionOn g fun f => ?_
  rw [germSpinorMul_coe, germSpinorMul_coe]
  apply Germ.coe_eq.mpr
  filter_upwards [h] with x hx
  rw [mul_assoc, hx, mul_one]

/-- A field of unit quaternions has its conjugate as inverse. -/
theorem ae_star_mul_eq_one {μ : Measure X} {q : X → ℍ[ℝ]} (h : ∀ᵐ x ∂μ, normSq (q x) = 1) :
    (∀ᵐ x ∂μ, star (q x) * q x = 1) ∧ ∀ᵐ x ∂μ, q x * star (q x) = 1 := by
  constructor <;> filter_upwards [h] with x hx
  · rw [Quaternion.star_mul_self, hx, Quaternion.coe_one]
  · rw [Quaternion.self_mul_star, hx, Quaternion.coe_one]

/-- Right multiplication by unit quaternions, as a linear equivalence of classes of triples. -/
def germSpinorMulEquiv (μ : Measure X) (q : X → ℍ[ℝ]) (h : ∀ᵐ x ∂μ, normSq (q x) = 1) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  LinearEquiv.ofLinearMap (germSpinorMul μ q) (germSpinorMul μ fun x => star (q x))
    (LinearMap.ext fun g => germSpinorMul_germSpinorMul (ae_star_mul_eq_one h).1 g)
    (LinearMap.ext fun g => germSpinorMul_germSpinorMul (ae_star_mul_eq_one h).2 g)

/-- The equivalence acts by multiplication. -/
theorem germSpinorMulEquiv_apply (μ : Measure X) (q : X → ℍ[ℝ])
    (h : ∀ᵐ x ∂μ, normSq (q x) = 1) (g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germSpinorMulEquiv μ q h g = germSpinorMul μ q g :=
  rfl

/-- Multiplication by unit quaternions keeps classes square integrable. -/
theorem germSpinorMul_mem_squareIntegrableGerms {μ : Measure X} {q : X → ℍ[ℝ]}
    (hm : AEStronglyMeasurable q μ) (h : ∀ᵐ x ∂μ, normSq (q x) = 1)
    {g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hg : g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germSpinorMul μ q g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  obtain ⟨f, rfl⟩ := hg
  have hf : MemLp (fun x => f x) 2 μ := Lp.memLp f
  have hp : MemLp (fun x => ((f x).1 * q x, (f x).2)) 2 μ := by
    refine hf.congr_norm ((hf.1.fst.mul hm).prodMk hf.1.snd) ?_
    filter_upwards [h] with x hx
    simp [Prod.norm_def, norm_eq_one_of_normSq hx]
  refine ⟨hp.toLp _, Germ.coe_eq.mpr ?_⟩
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [LinearMap.id_apply, hx]
  rfl

/-- The star of a quaternion as a continuous linear map. -/
theorem exists_starCLM : ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ p, L p = star p :=
  ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' star
    ⟨fun p p' => star_add p p', fun c p => by ext <;> simp⟩), fun _ => rfl⟩

end Germs

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {q : M → ℍ[ℝ]} {dq : Fin 3 → M → ℍ[ℝ]}

/-- **Multiplication on `L²_1`.** -/
theorem exists_frameSobolevJets_tripleMulJet (hE : finrank ℝ E = 3)
    (hq : ∀ᵐ x ∂frameVolume e, normSq (q x) = 1) (hqm : MemLp q 2 (frameVolume e))
    (hd : ∀ j, IsWeakFrameDeriv he j q (dq j) ∧ MemLp (dq j) 2 (frameVolume e) ∧
      MemLp (dq j) 4 (frameVolume e))
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      ∀ᵐ x ∂frameVolume e, J'.1 x = tripleMulJet (q x) (fun j => dq j x) (J.1 x) := by
  have hJ : MemLp (fun x => J.1 x) 2 (frameVolume e) := Lp.memLp J.1
  have hJd : ∀ j, MemLp (fun x => (J.1 x).2 j) 2 (frameVolume e) := fun j =>
    memLp_pi_iff.mp hJ.snd j
  have hφd : ∀ j, IsWeakFrameDeriv he j (fun x => (J.1 x).1.1) (fun x => ((J.1 x).2 j).1) :=
    fun j => (J.2 j).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))
  have hrd : ∀ j, IsWeakFrameDeriv he j (fun x => (J.1 x).1.2) (fun x => ((J.1 x).2 j).2) :=
    fun j => (J.2 j).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))
  obtain ⟨C, hC⟩ :=
    SobolevEmbedding.exists_eLpNorm_le_sobolev (V := ℍ[ℝ]) hE he (p := 4) (by norm_num)
  have hφ4 : MemLp (fun x => (J.1 x).1.1) 4 (frameVolume e) :=
    (hC _ _ hJ.fst.fst (fun j => (hJd j).fst) hφd).1
  set B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  have hb : ∀ᵐ x ∂frameVolume e, ‖q x‖ ≤ 1 :=
    hq.mono fun x hx => (norm_eq_one_of_normSq hx).le
  set F := fun x => tripleMulJet (q x) (fun j => dq j x) (J.1 x)
  have hF : MemLp F 2 (frameVolume e) := by
    refine memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr
      ⟨memLp_bilin_of_ae_norm_le B.flip hqm.1 hb hJ.fst.fst, hJ.fst.snd⟩,
      memLp_pi_iff.mpr fun j => memLp_prod_iff.mpr ⟨?_, (hJd j).snd⟩⟩
    exact (memLp_bilin_of_ae_norm_le B.flip hqm.1 hb (hJd j).fst).add
      (memLp_two_bilin_of_memLp_four B hφ4 (hd j).2.2)
  have hw : ∀ j, IsWeakFrameDeriv he j (fun x => (F x).1) (fun x => (F x).2 j) := fun j =>
    (SobolevEmbedding.isWeakFrameDeriv_bilin he B hJ.fst.fst (fun k => (hJd k).fst) hφd hqm
      (hd j).2.1 (hd j).1).prodMk (hrd j)
  exact ⟨sobolevJetOf he F hF hw, sobolevJetOf_ae he F hF hw⟩

variable {u u' : (x : M) → TangentSpace I x} {ψ ψ' : M → ℍ[ℝ]} {a a' : M → Fin 3 → ℝ}

/-- **Intertwining from an identity of symbols.** -/
theorem isIntertwining_of_symbol (hE : finrank ℝ E = 3)
    (hq : ∀ᵐ x ∂frameVolume e, normSq (q x) = 1) (hqm : MemLp q 2 (frameVolume e))
    (hd : ∀ j, IsWeakFrameDeriv he j q (dq j) ∧ MemLp (dq j) 2 (frameVolume e) ∧
      MemLp (dq j) 4 (frameVolume e))
    (hsym : ∀ᵐ x ∂frameVolume e, ∀ J,
      linearizationSymbol he u' x (ψ' x) (a' x) (tripleMulJet (q x) (fun j => dq j x) J) =
        ((linearizationSymbol he u x (ψ x) (a x) J).1 * q x,
          (linearizationSymbol he u x (ψ x) (a x) J).2)) :
    IsIntertwining he he u u' (germSpinorMulEquiv (frameVolume e) q hq) ψ a ψ' a' := by
  have key : ∀ J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      (∀ᵐ x ∂frameVolume e, J'.1 x = tripleMulJet (q x) (fun j => dq j x) (J.1 x)) →
      sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        germSpinorMulEquiv (frameVolume e) q hq
          (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he u' ψ' a' J' =
        germSpinorMulEquiv (frameVolume e) q hq (linearization he u ψ a J) := by
    intro J J' hJ'
    simp only [germSpinorMulEquiv_apply]
    constructor
    · rw [sobolevInclusion_eq_coe_of_ae he J' hJ',
        sobolevInclusion_eq_coe_of_ae he J (F := fun x => J.1 x) (Eventually.of_forall fun _ => rfl),
        germSpinorMul_coe]
      rfl
    · rw [linearization_eq_coe_of_ae he _ _ _ J' hJ',
        linearization_eq_coe_of_ae he _ _ _ J (F := fun x => J.1 x)
          (Eventually.of_forall fun _ => rfl), germSpinorMul_coe]
      apply Germ.coe_eq.mpr
      filter_upwards [hsym] with x hx
      exact hx _
  refine ⟨fun J => ?_, fun J' => ?_⟩
  · obtain ⟨J', hJ'⟩ := exists_frameSobolevJets_tripleMulJet hE hq hqm hd J
    exact ⟨J', key J J' hJ'⟩
  · obtain ⟨L, hL⟩ := exists_starCLM
    have hq' : ∀ᵐ x ∂frameVolume e, normSq (L (q x)) = 1 :=
      hq.mono fun x hx => by rw [hL, Quaternion.normSq_star]; exact hx
    obtain ⟨J, hJ⟩ := exists_frameSobolevJets_tripleMulJet (q := fun x => L (q x))
      (dq := fun j x => L (dq j x)) hE hq' (L.comp_memLp' hqm)
      (fun j => ⟨(hd j).1.clm_comp L, L.comp_memLp' (hd j).2.1, L.comp_memLp' (hd j).2.2⟩) J'
    obtain ⟨J'', hJ''⟩ := exists_frameSobolevJets_tripleMulJet hE hq hqm hd J
    have h1 : J'' = J' := by
      refine injective_sobolevInclusion he ?_
      rw [sobolevInclusion_eq_coe_of_ae he J'' hJ'',
        sobolevInclusion_eq_coe_of_ae he J' (F := fun x => J'.1 x)
          (Eventually.of_forall fun _ => rfl)]
      apply Germ.coe_eq.mpr
      filter_upwards [hJ, (ae_star_mul_eq_one hq).1] with x hx h1
      simp only [tripleMulJet, hx, hL, mul_assoc, h1, mul_one, Prod.mk.eta]
    exact ⟨J, key J J' (h1 ▸ hJ'')⟩

/-- **The signs agree** if the symbols correspond along the two paths. -/
theorem monopoleSign_eq_of_symbol (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hq : ∀ᵐ x ∂frameVolume e, normSq (q x) = 1) (hqm : MemLp q 2 (frameVolume e))
    (hd : ∀ j, IsWeakFrameDeriv he j q (dq j) ∧ MemLp (dq j) 2 (frameVolume e) ∧
      MemLp (dq j) 4 (frameVolume e))
    {c c' : Configuration he}
    (hsym : ∀ t : ℝ, ∀ᵐ x ∂frameVolume e, ∀ J,
      linearizationSymbol he u' x (t • (c'.1 x).1.1) (c'.1 x).1.2
          (tripleMulJet (q x) (fun j => dq j x) J) =
        ((linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 J).1 * q x,
          (linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 J).2)) :
    monopoleSign he u' c' = monopoleSign he u c :=
  monopoleSign_eq_of_intertwining hu hu' Iff.rfl fun t =>
    isIntertwining_of_symbol hE hq hqm hd (hsym t)

/-- **Invertibility agrees** if the symbols correspond. -/
theorem invertible_iff_of_symbol (hE : finrank ℝ E = 3)
    (hq : ∀ᵐ x ∂frameVolume e, normSq (q x) = 1) (hqm : MemLp q 2 (frameVolume e))
    (hd : ∀ j, IsWeakFrameDeriv he j q (dq j) ∧ MemLp (dq j) 2 (frameVolume e) ∧
      MemLp (dq j) 4 (frameVolume e))
    (hsym : ∀ᵐ x ∂frameVolume e, ∀ J,
      linearizationSymbol he u' x (ψ' x) (a' x) (tripleMulJet (q x) (fun j => dq j x) J) =
        ((linearizationSymbol he u x (ψ x) (a x) J).1 * q x,
          (linearizationSymbol he u x (ψ x) (a x) J).2)) :
    (Function.Injective (linearization he u ψ a) ∧ LinearMap.range (linearization he u ψ a) =
        squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ↔
    (Function.Injective (linearization he u' ψ' a') ∧
      LinearMap.range (linearization he u' ψ' a') =
        squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  refine injective_and_range_iff_of_intertwining (isIntertwining_of_symbol hE hq hqm hd hsym)
    fun g => ?_
  rw [germSpinorMulEquiv_apply]
  refine ⟨fun hg => ?_, germSpinorMul_mem_squareIntegrableGerms hqm.1 hq⟩
  have hq' : ∀ᵐ x ∂frameVolume e, normSq (star (q x)) = 1 :=
    hq.mono fun x hx => by rw [Quaternion.normSq_star]; exact hx
  have h := germSpinorMul_mem_squareIntegrableGerms
    (continuous_star.comp_aestronglyMeasurable hqm.1) hq' hg
  rwa [germSpinorMul_germSpinorMul (ae_star_mul_eq_one hq).2] at h

end Manifold

end SeibergWitten
