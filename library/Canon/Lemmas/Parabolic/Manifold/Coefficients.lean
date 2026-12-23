/-
The coefficients of an elliptic family read through an embedding.
-/
import Canon.Lemmas.Parabolic.Manifold.Operator

/-!
# Coefficients through an embedding

For an elliptic family `L` and a map `ι` into tuples, `Parabolic.symbolCoeff` is the symbol of `L`
on the differentials of two components of `ι`, and `Parabolic.driftCoeff` is `L` on a component
without the zeroth order term.  Both depend smoothly on the time and the point.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Parabolic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- The symbol of `L` on the differentials of `f` and `g`. -/
def symbolCoeff (L : ℝ → (M → ℝ) → M → ℝ) (f g : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  (L t (fun z => f z * g z) x - f x * L t g x - g x * L t f x +
    L t (fun _ => 1) x * (f x * g x)) / 2

/-- `L` on `f` without the term of order zero. -/
def driftCoeff (L : ℝ → (M → ℝ) → M → ℝ) (f : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  L t f x - L t (fun _ => 1) x * f x

variable [IsManifold (𝓡 n) ∞ M] {τ : ℝ} {L : ℝ → (M → ℝ) → M → ℝ}

/-- The value of an elliptic family on a smooth function is smooth in time and point. -/
theorem IsEllipticFamily.contDiffOn_apply (hL : IsEllipticFamily n τ L) {u : M → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Model n => L p.1 u ((chartAt (Model n) x).symm p.2))
      (Icc 0 τ ×ˢ (chartAt (Model n) x).target) := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := hL.exists_coeff x
  set e := chartAt (Model n) x
  have hv : ContDiffOn ℝ ∞ (u ∘ e.symm) e.target :=
    contDiffOn_comp_chart_symm hu (chart_mem_atlas _ x)
  have hv1 : ContDiffOn ℝ ∞ (fderiv ℝ (u ∘ e.symm)) e.target :=
    hv.fderiv_of_isOpen e.open_target (by simp)
  have hv2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (u ∘ e.symm))) e.target :=
    hv1.fderiv_of_isOpen e.open_target (by simp)
  have hmaps : MapsTo (Prod.snd : ℝ × Model n → Model n) (Icc 0 τ ×ˢ e.target) e.target :=
    fun p hp => hp.2
  have hs : ContDiffOn ℝ ∞ (Prod.snd : ℝ × Model n → Model n) (Icc 0 τ ×ˢ e.target) :=
    contDiffOn_snd
  refine ContDiffOn.congr ?_ fun p hp => (h p.1 hp.1 p.2 hp.2).2.2 u hu
  refine ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (ha i j).mul
    ((((hv2.comp hs hmaps).clm_apply contDiffOn_const).clm_apply contDiffOn_const))).add
    (ContDiffOn.sum fun i _ => (hb i).mul ((hv1.comp hs hmaps).clm_apply contDiffOn_const))).add
    (hc.mul (hv.comp hs hmaps))

/-- The symbol is smooth in time and point. -/
theorem IsEllipticFamily.contDiffOn_symbolCoeff (hL : IsEllipticFamily n τ L) {f g : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Model n =>
        symbolCoeff L f g p.1 ((chartAt (Model n) x).symm p.2))
      (Icc 0 τ ×ˢ (chartAt (Model n) x).target) := by
  have hc : ∀ {u : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
      ContDiffOn ℝ ∞ (fun p : ℝ × Model n => u ((chartAt (Model n) x).symm p.2))
        (Icc 0 τ ×ˢ (chartAt (Model n) x).target) := fun hu =>
    (contDiffOn_comp_chart_symm hu (chart_mem_atlas _ x)).comp contDiffOn_snd fun p hp => hp.2
  exact ((((hL.contDiffOn_apply (hf.mul hg) x).sub ((hc hf).mul (hL.contDiffOn_apply hg x))).sub
    ((hc hg).mul (hL.contDiffOn_apply hf x))).add ((hL.contDiffOn_apply contMDiff_const x).mul
      ((hc hf).mul (hc hg)))).div_const 2

/-- The drift is smooth in time and point. -/
theorem IsEllipticFamily.contDiffOn_driftCoeff (hL : IsEllipticFamily n τ L) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Model n => driftCoeff L f p.1 ((chartAt (Model n) x).symm p.2))
      (Icc 0 τ ×ˢ (chartAt (Model n) x).target) :=
  (hL.contDiffOn_apply hf x).sub ((hL.contDiffOn_apply contMDiff_const x).mul
    ((contDiffOn_comp_chart_symm hf (chart_mem_atlas _ x)).comp contDiffOn_snd fun _ hp => hp.2))

variable {N : ℕ}

/-- **The operator through an embedding.**  On a function `φ ∘ ι` the family is the symbol against
the second derivatives of `φ`, the drift against the first ones and the zeroth order term; and at
each point the symbol is `∑ a_ij ∂_i ι_k ∂_j ι_l` for a positive definite `a`. -/
theorem IsEllipticFamily.exists_expansion (hL : IsEllipticFamily n τ L) {ι : M → Fin N → ℝ}
    (hι : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ ι) {t : ℝ} (ht : t ∈ Icc 0 τ) (x : M) :
    (∀ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ φ → L t (φ ∘ ι) x =
      (∑ k, ∑ l, symbolCoeff L (fun z => ι z k) (fun z => ι z l) t x *
          fderiv ℝ (fderiv ℝ φ) (ι x) (Pi.single k 1) (Pi.single l 1)) +
        (∑ k, driftCoeff L (fun z => ι z k) t x * fderiv ℝ φ (ι x) (Pi.single k 1)) +
          L t (fun _ => 1) x * φ (ι x)) ∧
    ∃ a : Fin n → Fin n → ℝ, (∀ ξ : Fin n → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j * ξ i * ξ j) ∧
      ∀ k l, symbolCoeff L (fun z => ι z k) (fun z => ι z l) t x =
        ∑ i, ∑ j, a i j *
          (fderiv ℝ (fun y => ι ((chartAt (Model n) x).symm y) k) (chartAt (Model n) x x)
              (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y => ι ((chartAt (Model n) x).symm y) l) (chartAt (Model n) x x)
              (EuclideanSpace.single j 1)) := by
  obtain ⟨a, b, c, -, -, -, h⟩ := hL.exists_coeff x
  set e := chartAt (Model n) x with he
  have hx : x ∈ e.source := mem_chart_source _ x
  obtain ⟨hsym, hpos, hop⟩ := h t ht (e x) (e.map_source hx)
  have hex : e.symm (e x) = x := e.left_inv hx
  rw [hex] at hop
  have hone : L t (fun _ => 1) x = c (t, e x) := by
    rw [hop _ contMDiff_const]
    simp [Function.comp_def, coordOp_const]
  have hιk : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun z => ι z k := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k).contMDiff.comp hι
  have hjk : ∀ k, ContDiffAt ℝ 2 (fun y => ι (e.symm y) k) (e x) := fun k =>
    ((contDiffOn_comp_chart_symm (hιk k) (chart_mem_atlas _ x)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).of_le (WithTop.coe_le_coe.2 le_top)
  have hj : ContDiffAt ℝ 2 (fun y => ι (e.symm y)) (e x) := contDiffAt_pi.2 hjk
  have hsymb : ∀ k l, symbolCoeff L (fun z => ι z k) (fun z => ι z l) t x =
      ∑ i, ∑ j, a i j (t, e x) *
        (fderiv ℝ (fun y => ι (e.symm y) k) (e x) (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => ι (e.symm y) l) (e x) (EuclideanSpace.single j 1)) := by
    intro k l
    have h1 := coordOp_mul hsym (fun i => b i (t, e x)) (c (t, e x)) (hjk k) (hjk l)
    simp only [hex] at h1
    rw [symbolCoeff, hone, hop (fun z => ι z k * ι z l) ((hιk k).mul (hιk l)), hop _ (hιk k),
      hop _ (hιk l)]
    simp only [Function.comp_def] at h1 ⊢
    linear_combination h1 / 2
  refine ⟨fun φ hφ => ?_, fun i j => a i j (t, e x), hpos, hsymb⟩
  rw [hop _ (hφ.contMDiff.comp hι)]
  have hcomp := coordOp_comp (fun i j => a i j (t, e x)) (fun i => b i (t, e x)) (c (t, e x))
    (φ := φ) (hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hj
  simp only [hex] at hcomp
  rw [show (φ ∘ ι) ∘ e.symm = φ ∘ fun y => ι (e.symm y) from rfl, hcomp]
  simp only [hsymb, hone, driftCoeff, hop _ (hιk _), Function.comp_def]

end Parabolic
