/-
The gauge group of the flat three-torus acts on the configurations.
-/
import Canon.Lemmas.Manifold.TorusComplexProduct
import Canon.Lemmas.SeibergWitten.TorusGaugeRotation
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup

/-!
# The action of the gauge group on the configurations of the flat three-torus

On the flat three-torus with the spin-c structure of a vector field `u` whose direction is
continuously differentiable, every gauge transformation `γ` of class `L²_2` carries every
configuration `c = (ψ, A)` of class `L²_1` to exactly one configuration
`γ · c = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)` of class `L²_1`, whose weak derivatives are given by the product
rule.  The complex structure of the spinors is right multiplication by minus the direction `n`
of `u`, so the derivative of `γ⁻¹ ψ` has a term with the derivative of `n`.

## Main results

* `SeibergWitten.exists_configuration_gauge_torusFrame`: the configuration `γ · c`, with its
  weak derivatives, for a continuously differentiable field of directions.
* `SeibergWitten.exists_isGaugeImage_torusFrame`, `SeibergWitten.IsGaugeImage.unique_torusFrame`:
  existence and uniqueness of the configuration carried from `c` by `γ`.
* `SeibergWitten.IsGaugeImage.exists_ae_jet_torusFrame`: the weak derivatives of every
  configuration carried from `c` by `γ`, in the form in which the Seiberg-Witten map is
  equivariant at a point.
-/

open Set Quaternion Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal ComplexConjugate

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-- Complex multiplication of spinors for the unit vector `n`, split into the real and the
imaginary part of the number: `i` acts by right multiplication by `-n`. -/
theorem spinorSMul_eq_re_smul_sub_im_smul (n : Fin 3 → ℝ) (w : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n w ψ = w.re • ψ - w.im • (ψ * imQ n) := by
  simp only [spinorSMul]
  rw [mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm]

/-- **The image of a configuration under a gauge transformation of the flat three-torus.**  Let
`n` be a field of vectors on the torus whose pull-back to `ℝ³` is continuously differentiable,
giving the complex structure of the spinors.  Let `γ` be a gauge transformation of class `L²_2`
with weak derivatives `dγ i`, which have the weak derivatives `ddγ i j` along the `j`-th
coordinate field, and let `c = (ψ, a)` be a configuration of class `L²_1`.  Then there is a
configuration of class `L²_1` which is almost everywhere `(conj γ ψ, a + 2 Im (conj γ dγ))`,
with the weak derivatives given by the product rule:
`conj γ dψ j + conj (dγ j) ψ - Im (conj γ) ψ (∂ⱼ n)` and
`da j + 2 Im (conj γ ddγ · j + conj (dγ j) dγ)`.  Here `conj γ` is `γ⁻¹` almost everywhere, and
the third term of the derivative of the spinor comes from the derivative of the complex
structure, `i` acting by right multiplication by `-n`. -/
theorem exists_configuration_gauge_torusFrame {n : FlatTorus 3 → Fin 3 → ℝ}
    (hn : ContDiff ℝ 1 (n ∘ proj)) {γ : FlatTorus 3 → ℂ}
    {dγ : Fin 3 → FlatTorus 3 → ℂ} {ddγ : Fin 3 → Fin 3 → FlatTorus 3 → ℂ}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (hd : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i γ (dγ i))
    (hdd : ∀ i j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j (dγ i) (ddγ i j))
    (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    ∃ c' : Configuration (isLocalFrameOn_torusFrame (d := 3)),
      ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), c'.1 x =
        ((spinorSMul (n x) (conj (γ x)) (c.1 x).1.1,
            fun i => (c.1 x).1.2 i + 2 * (conj (γ x) * dγ i x).im),
          fun j => (spinorSMul (n x) (conj (γ x)) ((c.1 x).2 j).1
              + spinorSMul (n x) (conj (dγ j x)) (c.1 x).1.1
              - (conj (γ x)).im •
                ((c.1 x).1.1 * frameDeriv torusFrame j (fun y => imQ (n y)) x),
            fun i => ((c.1 x).2 j).2 i
              + 2 * (conj (γ x) * ddγ i j x + conj (dγ j x) * dγ i x).im)) := by
  have hμ : frameVolume (torusFrame (d := 3)) = haar 3 := frameVolume_torusFrame_eq_haar
  have toHaar : ∀ (V' : Type) [NormedAddCommGroup V'] (f : FlatTorus 3 → V') (p : ℝ≥0∞),
      MemLp f p (frameVolume (torusFrame (d := 3))) → MemLp f p (haar 3) := by
    intro V' _ f p hf
    rwa [hμ] at hf
  have ofHaar : ∀ (V' : Type) [NormedAddCommGroup V'] (f : FlatTorus 3 → V') (p : ℝ≥0∞),
      MemLp f p (haar 3) → MemLp f p (frameVolume (torusFrame (d := 3))) := by
    intro V' _ f p hf
    rwa [hμ]
  obtain ⟨hγS, hγ1⟩ := hγ
  have hγ1' : ∀ᵐ x ∂haar 3, ‖γ x‖ = 1 := by
    rwa [hμ] at hγ1
  -- the conjugate of the gauge transformation
  have hz2 : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 2 (fun x => conj (γ x)) :=
    hγS.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hz1 : ∀ᵐ x ∂haar 3, ‖conj (γ x)‖ = 1 :=
    hγ1'.mono fun x hx => by rw [RCLike.norm_conj]; exact hx
  have hdz : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun x => conj (γ x)) (fun x => conj (dγ i x)) := fun i =>
    (hd i).clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hzL : MemLp (fun x => conj (γ x)) 2 (haar 3) := toHaar _ _ _ hz2.memLp
  have hd1 : ∀ i, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (dγ i) := fun i =>
    hγS.of_isWeakFrameDeriv (hd i)
  have hdL : ∀ i, MemLp (dγ i) 2 (haar 3) := fun i => toHaar _ _ _ (hd1 i).memLp
  have hd4 : ∀ i, MemLp (dγ i) 4 (haar 3) := fun i => memLp_four_of_memFrameL2Sobolev_one (hd1 i)
  have hddL : ∀ i j, MemLp (ddγ i j) 2 (haar 3) := fun i j =>
    toHaar _ _ _ ((hd1 i).of_isWeakFrameDeriv (hdd i j)).memLp
  -- the configuration and its components
  have hFL : MemLp (fun x => c.1 x) 2 (haar 3) := toHaar _ _ _ (Lp.memLp c.1)
  have hψ : MemLp (fun x => (c.1 x).1.1) 2 (haar 3) := hFL.fst.fst
  have ha : MemLp (fun x => (c.1 x).1.2) 2 (haar 3) := hFL.fst.snd
  have hdc : ∀ j, MemLp (fun x => (c.1 x).2 j) 2 (haar 3) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ))
      j).comp_memLp' hFL.snd
  have hdψ : ∀ j, MemLp (fun x => ((c.1 x).2 j).1) 2 (haar 3) := fun j => (hdc j).fst
  have hda : ∀ j, MemLp (fun x => ((c.1 x).2 j).2) 2 (haar 3) := fun j => (hdc j).snd
  have hc : ∀ j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j
      (fun x => (c.1 x).1) (fun x => (c.1 x).2 j) := c.2
  have hwψ : ∀ j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j
      (fun x => (c.1 x).1.1) (fun x => ((c.1 x).2 j).1) := fun j =>
    (hc j).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hwa : ∀ j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j
      (fun x => (c.1 x).1.2) (fun x => ((c.1 x).2 j).2) := fun j =>
    (hc j).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  -- the spinor multiplied on the right by the field of directions
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ], ∀ v, L v = imQ v :=
    ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' imQ ⟨imQ_add, imQ_smul⟩), fun v => rfl⟩
  have hA : ContDiff ℝ 1 ((fun y => imQ (n y)) ∘ proj) := by
    have h1 : (fun y => imQ (n y)) ∘ proj = L ∘ (n ∘ proj) := by
      funext y
      simp [hL]
    rw [h1]
    exact L.contDiff.comp hn
  set B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := -(ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip with hB
  have hBv : ∀ v φ : ℍ[ℝ], B v φ = -(φ * v) := fun v φ => by simp [hB]
  have kG := fun j => isWeakFrameDeriv_bilin_of_contDiff B hA hψ (hdψ j) (hwψ j)
  -- the spinor
  have kS := fun j => isWeakFrameDeriv_re_smul_add_im_smul hz2 hz1 hdz hψ hdψ hwψ (kG 0).1
    (fun i => (kG i).2.1) (fun i => (kG i).2.2) j
  have e0 : ∀ x, (conj (γ x)).re • (c.1 x).1.1 + (conj (γ x)).im • B (imQ (n x)) (c.1 x).1.1 =
      spinorSMul (n x) (conj (γ x)) (c.1 x).1.1 := fun x => by
    rw [spinorSMul_eq_re_smul_sub_im_smul, hBv, smul_neg, sub_eq_add_neg]
  have eS : ∀ j x, ((conj (γ x)).re • ((c.1 x).2 j).1 + (conj (γ x)).im •
        (B (imQ (n x)) ((c.1 x).2 j).1
          + B (frameDeriv torusFrame j (fun y => imQ (n y)) x) (c.1 x).1.1))
      + ((conj (dγ j x)).re • (c.1 x).1.1 + (conj (dγ j x)).im • B (imQ (n x)) (c.1 x).1.1) =
      spinorSMul (n x) (conj (γ x)) ((c.1 x).2 j).1
        + spinorSMul (n x) (conj (dγ j x)) (c.1 x).1.1
        - (conj (γ x)).im •
          ((c.1 x).1.1 * frameDeriv torusFrame j (fun y => imQ (n y)) x) := fun j x => by
    rw [spinorSMul_eq_re_smul_sub_im_smul, spinorSMul_eq_re_smul_sub_im_smul, hBv, hBv, hBv]
    simp only [smul_add, smul_neg]
    abel
  have mS : MemLp (fun x => spinorSMul (n x) (conj (γ x)) (c.1 x).1.1) 2 (haar 3) :=
    (kS 0).1.ae_eq (ae_of_all _ e0)
  have mdS : ∀ j, MemLp (fun x => spinorSMul (n x) (conj (γ x)) ((c.1 x).2 j).1
      + spinorSMul (n x) (conj (dγ j x)) (c.1 x).1.1
      - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv torusFrame j (fun y => imQ (n y)) x)) 2
      (haar 3) := fun j =>
    (kS j).2.1.ae_eq (ae_of_all _ (eS j))
  have wS : ∀ j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j
      (fun x => spinorSMul (n x) (conj (γ x)) (c.1 x).1.1)
      (fun x => spinorSMul (n x) (conj (γ x)) ((c.1 x).2 j).1
        + spinorSMul (n x) (conj (dγ j x)) (c.1 x).1.1
        - (conj (γ x)).im •
          ((c.1 x).1.1 * frameDeriv torusFrame j (fun y => imQ (n y)) x)) := fun j =>
    (kS j).2.2.congr (ae_of_all _ e0) (ae_of_all _ (eS j))
  -- the one-form
  have hzb : ∀ᵐ x ∂haar 3, ‖conj (γ x)‖ ≤ 1 := hz1.mono fun x hx => hx.le
  have mP : ∀ i, MemLp (fun x => conj (γ x) * dγ i x) 2 (haar 3) := fun i =>
    memLp_mul_of_norm_le_one hzL.1 hzb (hdL i)
  have mdP : ∀ i j, MemLp (fun x => conj (dγ j x) * dγ i x + conj (γ x) * ddγ i j x) 2
      (haar 3) := fun i j =>
    (memLp_two_mul_of_memLp_four (hd4 j).star (hd4 i)).add
      (memLp_mul_of_norm_le_one hzL.1 hzb (hddL i j))
  have wP : ∀ i j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j
      (fun x => conj (γ x) * dγ i x)
      (fun x => conj (dγ j x) * dγ i x + conj (γ x) * ddγ i j x) := fun i j =>
    isWeakFrameDeriv_mul hzL (hdL i) (hdL j).star (hddL i j) (hdz j) (hdd i j) (mP i) (mdP i j)
  have wθ : ∀ j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j
      (fun x i => (c.1 x).1.2 i + 2 * (conj (γ x) * dγ i x).im)
      (fun x i => ((c.1 x).2 j).2 i
        + 2 * (conj (γ x) * ddγ i j x + conj (dγ j x) * dγ i x).im) := fun j => by
    have h1 : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j
        (fun x i => (2 : ℝ) • (conj (γ x) * dγ i x).im)
        (fun x i => (2 : ℝ) • (conj (dγ j x) * dγ i x + conj (γ x) * ddγ i j x).im) :=
      isWeakFrameDeriv_pi fun i => ((wP i j).clm_comp Complex.imCLM).const_smul 2
    refine ((hwa j).add h1).congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · funext i
      simp
    · funext i
      simp [add_comm]
  have mθ : MemLp (fun x i => (c.1 x).1.2 i + 2 * (conj (γ x) * dγ i x).im) 2 (haar 3) := by
    have h1 : MemLp (fun x i => 2 * (conj (γ x) * dγ i x).im) 2 (haar 3) :=
      memLp_pi_iff.mpr fun i => (Complex.imCLM.comp_memLp' (mP i)).const_mul 2
    exact ha.add h1
  have mdθ : ∀ j, MemLp (fun x i => ((c.1 x).2 j).2 i
      + 2 * (conj (γ x) * ddγ i j x + conj (dγ j x) * dγ i x).im) 2 (haar 3) := fun j => by
    have h1 : MemLp (fun x i => 2 * (conj (γ x) * ddγ i j x + conj (dγ j x) * dγ i x).im) 2
        (haar 3) :=
      memLp_pi_iff.mpr fun i => by
        have h2 := (Complex.imCLM.comp_memLp' (mdP i j)).const_mul 2
        refine h2.ae_eq (ae_of_all _ fun x => ?_)
        simp [add_comm]
    exact (hda j).add h1
  -- the configuration
  have hG : MemLp (fun x => ((spinorSMul (n x) (conj (γ x)) (c.1 x).1.1,
      fun i => (c.1 x).1.2 i + 2 * (conj (γ x) * dγ i x).im),
      fun j => (spinorSMul (n x) (conj (γ x)) ((c.1 x).2 j).1
          + spinorSMul (n x) (conj (dγ j x)) (c.1 x).1.1
          - (conj (γ x)).im •
            ((c.1 x).1.1 * frameDeriv torusFrame j (fun y => imQ (n y)) x),
        fun i => ((c.1 x).2 j).2 i
          + 2 * (conj (γ x) * ddγ i j x + conj (dγ j x) * dγ i x).im))) 2 (haar 3) :=
    memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr ⟨mS, mθ⟩,
      memLp_pi_iff.mpr fun j => memLp_prod_iff.mpr ⟨mdS j, mdθ j⟩⟩
  exact ⟨sobolevJetOf isLocalFrameOn_torusFrame _ (ofHaar _ _ _ hG)
    fun j => (wS j).prodMk (wθ j), sobolevJetOf_ae _ _ _ _⟩

/-- **The gauge group of the flat three-torus acts on the configurations.**  Let `u` be a vector
field whose direction is continuously differentiable.  For every gauge transformation `γ` of
class `L²_2` and every configuration `c` of class `L²_1` there is a configuration of class
`L²_1` carried from `c` by `γ`, for the spin-c structure of `u`: the products `γ⁻¹ ψ` and
`γ⁻¹ dγ` are again of class `L²_1`. -/
theorem exists_isGaugeImage_torusFrame {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ContDiff ℝ 1 (direction (isLocalFrameOn_torusFrame (d := 3)) u ∘ proj))
    {γ : FlatTorus 3 → ℂ}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    ∃ c' : Configuration (isLocalFrameOn_torusFrame (d := 3)),
      IsGaugeImage isLocalFrameOn_torusFrame u γ c c' := by
  obtain ⟨-, dγ, ddγ, hg⟩ := memFrameL2Sobolev_two_torusFrame_iff.1 hγ.1
  obtain ⟨c', hc'⟩ := exists_configuration_gauge_torusFrame hu hγ (fun i => (hg i).1)
    (fun i j => ((hg i).2.2 j).1) c
  refine ⟨c', dγ, fun i => (hg i).1, ?_⟩
  filter_upwards [hc', hγ.2] with x hx hn
  have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj hn
  rw [hx, hinv]
  exact ⟨rfl, fun i => rfl⟩

/-- **The image of a configuration under a gauge transformation is unique** on the flat
three-torus, for the spin-c structure of every vector field `u`: two configurations of class
`L²_1` carried from `c` by the same gauge transformation are equal, as elements of `L²_1` with
their weak derivatives.  The two weak derivatives of `γ` agree almost everywhere, hence so do
the spinors and one-forms, and then their weak derivatives. -/
theorem IsGaugeImage.unique_torusFrame {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    {γ : FlatTorus 3 → ℂ} {c c' c'' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (h : IsGaugeImage isLocalFrameOn_torusFrame u γ c c')
    (h' : IsGaugeImage isLocalFrameOn_torusFrame u γ c c'') : c' = c'' := by
  obtain ⟨dγ, hd, hcar⟩ := h
  obtain ⟨dγ', hd', hcar'⟩ := h'
  have hdd : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i, dγ i x = dγ' i x := by
    rw [ae_all_iff]
    exact fun i => (hd i).ae_eq (hd' i)
  have h1 : (fun x => (c'.1 x).1) =ᵐ[frameVolume (torusFrame (d := 3))]
      fun x => (c''.1 x).1 := by
    filter_upwards [hcar, hcar', hdd] with x hx hx' hdx
    refine Prod.ext (hx.1.trans hx'.1.symm) (funext fun i => ?_)
    rw [hx.2 i, hx'.2 i, hdx i]
  have h2 : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ j, (c'.1 x).2 j = (c''.1 x).2 j := by
    rw [ae_all_iff]
    exact fun j => (c'.2 j).ae_eq ((c''.2 j).congr h1.symm (ae_eq_refl _))
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [h1, h2] with x hx1 hx2
  exact Prod.ext hx1 (funext hx2)

/-- **The weak derivatives of the image of a configuration under a gauge transformation** of the
flat three-torus.  Let `u` be a vector field whose direction `n` is continuously differentiable,
and let the gauge transformation `γ` of class `L²_2` carry the configuration `c = (ψ, a)` to
`c'`, for the spin-c structure of `u`.  Then there are a real one-form `θ`, which is
`γ⁻¹ dγ / i`, and a symmetric family `dθ` of functions, the derivatives of its components, such
that almost everywhere `γ` has modulus one and `c'`, with its weak derivatives, is
`(conj γ ψ, a + 2 θ)` with the derivatives
`(-i θ j conj γ) ψ + (conj γ dψ j - Im (conj γ) ψ (∂ⱼ n))` and `da j + 2 dθ j`: the weak
derivatives of `c'` are given by the product rule. -/
theorem IsGaugeImage.exists_ae_jet_torusFrame {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ContDiff ℝ 1 (direction (isLocalFrameOn_torusFrame (d := 3)) u ∘ proj))
    {γ : FlatTorus 3 → ℂ} {c c' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (h : IsGaugeImage isLocalFrameOn_torusFrame u γ c c') :
    ∃ (θ : FlatTorus 3 → Fin 3 → ℝ) (dθ : FlatTorus 3 → Fin 3 → Fin 3 → ℝ),
      ∀ᵐ x ∂frameVolume (torusFrame (d := 3)),
        ‖γ x‖ = 1 ∧ (∀ i j, dθ x i j = dθ x j i) ∧
        c'.1 x = ((spinorSMul (direction isLocalFrameOn_torusFrame u x) (conj (γ x))
                (c.1 x).1.1,
              (c.1 x).1.2 + (2 : ℝ) • θ x),
            fun j => (spinorSMul (direction isLocalFrameOn_torusFrame u x)
                  (-Complex.I * θ x j * conj (γ x)) (c.1 x).1.1
                + (spinorSMul (direction isLocalFrameOn_torusFrame u x) (conj (γ x))
                    ((c.1 x).2 j).1
                  - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv torusFrame j
                      (fun y => imQ (direction isLocalFrameOn_torusFrame u y)) x)),
              ((c.1 x).2 j).2 + (2 : ℝ) • dθ x j)) := by
  have hμ : frameVolume (torusFrame (d := 3)) = haar 3 := frameVolume_torusFrame_eq_haar
  obtain ⟨hγL, dγ, ddγ, hg⟩ := memFrameL2Sobolev_two_torusFrame_iff.1 hγ.1
  obtain ⟨c'', hc''⟩ := exists_configuration_gauge_torusFrame hu hγ (fun i => (hg i).1)
    (fun i j => ((hg i).2.2 j).1) c
  -- the configuration `c'` is the one given by the product rule
  have hcar : IsGaugeImage isLocalFrameOn_torusFrame u γ c c'' := by
    refine ⟨dγ, fun i => (hg i).1, ?_⟩
    filter_upwards [hc'', hγ.2] with x hx hn
    have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj hn
    rw [hx, hinv]
    exact ⟨rfl, fun i => rfl⟩
  have hcc : c' = c'' := h.unique_torusFrame hcar
  -- the derivatives of a function of modulus one
  have hn : ∀ᵐ x ∂haar 3, ‖γ x‖ = 1 := by
    have := hγ.2
    rwa [hμ] at this
  have hre : ∀ᵐ x ∂haar 3, ∀ i, (conj (γ x) * dγ i x).re = 0 := by
    rw [ae_all_iff]
    exact fun i => ae_re_conj_mul_eq_zero hγL hn (hg i).2.1 (hg i).1
  have hsymm : ∀ᵐ x ∂haar 3, ∀ i j, ddγ i j x = ddγ j i x := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact ae_eq_of_isWeakFrameDeriv_comm (hg j).1 (hg i).1 ((hg j).2.2 i).1 ((hg i).2.2 j).1
      ((hg j).2.2 i).2 ((hg i).2.2 j).2 |>.symm
  refine ⟨fun x i => (conj (γ x) * dγ i x).im,
    fun x j i => (conj (γ x) * ddγ i j x + conj (dγ j x) * dγ i x).im, ?_⟩
  have hre' : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i, (conj (γ x) * dγ i x).re = 0 := by
    rw [hμ]
    exact hre
  have hsymm' : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i j, ddγ i j x = ddγ j i x := by
    rw [hμ]
    exact hsymm
  have hder : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i,
      dγ i x = Complex.I * ((conj (γ x) * dγ i x).im : ℂ) * γ x := by
    rw [hμ, ae_all_iff]
    exact fun i => ae_eq_I_mul_im_mul hγL hn (hg i).2.1 (hg i).1
  filter_upwards [hc'', hγ.2, hre', hsymm', hder] with x hx hnx hrx hsx hd
  have hdc : ∀ i, conj (dγ i x) =
      -((conj (γ x) * dγ i x).im : ℂ) * Complex.I * conj (γ x) := fun i =>
    (conj_eq_of_norm_eq_one hnx (hrx i)).2
  have hgg : γ x * conj (γ x) = 1 := by
    rw [Complex.mul_conj', hnx]
    norm_num
  have key : ∀ (a b : ℂ) (s t : ℝ), a = -(s : ℂ) * Complex.I * conj (γ x) →
      b = Complex.I * (t : ℂ) * γ x → (a * b).im = 0 := by
    intro a b s t ha hb
    have h1 : a * b = ((s * t : ℝ) : ℂ) := by
      rw [ha, hb]
      push_cast
      linear_combination (-(s : ℂ) * t * γ x * conj (γ x)) * Complex.I_mul_I
        + (s : ℂ) * t * hgg
    rw [h1, Complex.ofReal_im]
  refine ⟨hnx, fun i j => ?_, ?_⟩
  · show (conj (γ x) * ddγ j i x + conj (dγ i x) * dγ j x).im =
      (conj (γ x) * ddγ i j x + conj (dγ j x) * dγ i x).im
    rw [Complex.add_im, Complex.add_im, key _ _ _ _ (hdc i) (hd j), key _ _ _ _ (hdc j) (hd i),
      hsx j i]
  · rw [hcc, hx]
    refine Prod.ext (Prod.ext rfl ?_) (funext fun j => Prod.ext ?_ ?_)
    · funext i
      simp
    · show spinorSMul (direction isLocalFrameOn_torusFrame u x) (conj (γ x)) ((c.1 x).2 j).1
          + spinorSMul (direction isLocalFrameOn_torusFrame u x) (conj (dγ j x)) (c.1 x).1.1
          - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv torusFrame j
              (fun y => imQ (direction isLocalFrameOn_torusFrame u y)) x) =
        spinorSMul (direction isLocalFrameOn_torusFrame u x)
            (-Complex.I * ((conj (γ x) * dγ j x).im : ℂ) * conj (γ x)) (c.1 x).1.1
          + (spinorSMul (direction isLocalFrameOn_torusFrame u x) (conj (γ x)) ((c.1 x).2 j).1
            - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv torusFrame j
                (fun y => imQ (direction isLocalFrameOn_torusFrame u y)) x))
      have e1 : conj (dγ j x) = -Complex.I * ((conj (γ x) * dγ j x).im : ℂ) * conj (γ x) := by
        rw [hdc j]
        ring
      rw [e1]
      abel
    · funext i
      simp

end SeibergWitten
