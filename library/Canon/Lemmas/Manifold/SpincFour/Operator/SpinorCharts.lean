/-
The spinor bundles of a spin-c structure as sections read in the frames of the cover.
-/
import Canon.Lemmas.Analysis.DiracSystem.OffDiagonal
import Canon.Lemmas.Manifold.SpincFour.Operator.FormCharts

/-!
# The spinor bundles on the cover

Over the charts cut down to the spinor frames positive and negative spinors are read in the frame
chosen at the centre, with values in `ℂ²` with the real part of its Hermitian inner product and
the Riemannian volume as density.  Together with the form bundles they give the domain and the
codomain of the Seiberg-Witten operator.

## Main definitions

* `Manifold.SpincStructureFour.plusCharts`, `Manifold.SpincStructureFour.minusCharts`.
* `Manifold.SpincStructureFour.domainCharts`, `Manifold.SpincStructureFour.codomainCharts`.

## Main results

* `Manifold.SpincStructureFour.mem_plusCharts_sections_iff`,
  `Manifold.SpincStructureFour.mem_minusCharts_sections_iff`: the sections are the smooth spinors.
-/

open Module Set Filter Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
private abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- Unitary matrices keep the real inner product of `ℂ²`. -/
private theorem inner_toLp_mulVec {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (v w : Fin 2 → ℂ) :
    ⟪(WithLp.toLp 2 (U *ᵥ v) : C2), WithLp.toLp 2 (U *ᵥ w)⟫ =
      ⟪(WithLp.toLp 2 v : C2), WithLp.toLp 2 w⟫ := by
  have key : ∀ a b : Fin 2 → ℂ,
      ⟪(WithLp.toLp 2 a : C2), WithLp.toLp 2 b⟫ = (star a ⬝ᵥ b).re := fun a b => by
    simp [PiLp.inner_apply, Complex.inner, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [key, key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show Uᴴ * U = 1 from Unitary.star_mul_self_of_mem hU, one_mulVec]

/-- The sections of a rank two bundle given by unitary transition matrices, read in the frames
chosen at the centres of the cover. -/
def frameCharts (co : S.Index → S.Index → M → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j, co i j x ∈ unitaryGroup (Fin 2) ℂ)
    (hmul : ∀ i j k, ∀ x ∈ S.baseSet i ∩ S.baseSet j ∩ S.baseSet k,
      co i j x * co j k x = co i k x)
    (hsmooth : ∀ i j a b,
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => co i j x a b) (S.baseSet i ∩ S.baseSet j)) :
    DiracSystem.SectionCharts (𝓡 4) S.Cover (fun _ => Fin 2 → ℂ) C2 :=
  have hone : ∀ {i x}, x ∈ S.baseSet i → co i i x = 1 := fun {i x} hx => by
    have h := congrArg (star (co i i x) * ·) (hmul i i i x ⟨⟨hx, hx⟩, hx⟩)
    rwa [← Matrix.mul_assoc, Unitary.star_mul_self_of_mem (hu i i x ⟨hx, hx⟩), Matrix.one_mul] at h
  have hinv : ∀ {i j x}, x ∈ S.baseSet i → x ∈ S.baseSet j → ∀ v,
      co i j x *ᵥ (co j i x *ᵥ v) = v := fun {i j x} hi hj v => by
    rw [mulVec_mulVec, hmul i j i x ⟨⟨hi, hj⟩, hi⟩, hone hi, one_mulVec]
  { fibre := fun _ => ⊤
    coord := fun c x => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℂ)).symm.toLinearMap ∘ₗ
      ((Matrix.mulVecLin (co (S.indexAt c.base) (S.indexAt x.base) x.base)).restrictScalars ℝ)
    vector := fun c x =>
      ((Matrix.mulVecLin (co (S.indexAt x.base) (S.indexAt c.base) x.base)).restrictScalars ℝ) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℂ)).toLinearMap
    vector_mem := fun _ _ _ _ => Submodule.mem_top
    coord_vector := fun c x hx p =>
      congrArg (WithLp.toLp 2) (hinv (Cover.mem_baseSet hx) (S.mem_baseSet_at _) p.ofLp)
    vector_coord := fun c x hx w _ => hinv (S.mem_baseSet_at _) (Cover.mem_baseSet hx) w
    inner_coord := fun c d x hc hd w _ w' _ => by
      show ⟪(WithLp.toLp 2 (_ *ᵥ w) : C2), WithLp.toLp 2 (_ *ᵥ w')⟫ =
        ⟪(WithLp.toLp 2 (_ *ᵥ w) : C2), WithLp.toLp 2 (_ *ᵥ w')⟫
      rw [inner_toLp_mulVec (hu _ _ _ ⟨Cover.mem_baseSet hd, S.mem_baseSet_at _⟩),
        inner_toLp_mulVec (hu _ _ _ ⟨Cover.mem_baseSet hc, S.mem_baseSet_at _⟩)]
    contDiffOn_transition := fun c d f O hO hOd hf => by
      set ψ : E4 → M := fun z => (extChartAt (𝓡 4) (Cover.base c)).symm z
      have hψ : ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ O := (contMDiffOn_extChartAt_symm _).mono
        fun z hz => Refined.extChartAt_target_subset c (hO hz)
      have hmaps : MapsTo ψ O (S.baseSet (S.indexAt c.base) ∩ S.baseSet (S.indexAt d.base)) :=
        fun z hz => ⟨Refined.toBase_symm_mem c (hO hz), Cover.mem_baseSet (hOd z hz)⟩
      have hm : ∀ a b, ContDiffOn ℝ ∞
          (fun z => co (S.indexAt c.base) (S.indexAt d.base) (ψ z) a b) O := fun a b =>
        ((hsmooth _ _ a b).comp hψ hmaps).contDiffOn
      have hf' : ∀ b, ContDiffOn ℝ ∞ (fun z => f z b) O := fun b => contDiffOn_pi.1
        ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).contDiff.comp_contDiffOn hf) b
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.2 fun a => ?_)
      refine ((ContDiffOn.sum fun b _ => (hm a b).mul (hf' b)) : ContDiffOn ℝ ∞ (fun z => ∑ b,
          co (S.indexAt c.base) (S.indexAt d.base) (ψ z) a b * f z b) O).congr fun z hz => ?_
      show (co _ _ (ψ z) *ᵥ (co _ _ (ψ z) *ᵥ (f z).ofLp)) a = _
      rw [mulVec_mulVec, hmul _ (S.indexAt (Cover.base ((extChartAt (𝓡 4) c).symm z))) _ (ψ z)
        ⟨⟨(hmaps hz).1, S.mem_baseSet_at _⟩, (hmaps hz).2⟩]
      rfl
    density := ((formCharts g o).refine S.frameNhds).density
    contDiffOn_density := ((formCharts g o).refine S.frameNhds).contDiffOn_density
    density_pos := ((formCharts g o).refine S.frameNhds).density_pos }

/-- A family of vectors is a section exactly when its coordinates in every frame are smooth. -/
theorem mem_frameCharts_sections_iff (co : S.Index → S.Index → M → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j, co i j x ∈ unitaryGroup (Fin 2) ℂ)
    (hmul : ∀ i j k, ∀ x ∈ S.baseSet i ∩ S.baseSet j ∩ S.baseSet k,
      co i j x * co j k x = co i k x)
    (hsmooth : ∀ i j a b,
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => co i j x a b) (S.baseSet i ∩ S.baseSet j))
    (ψ : M → Fin 2 → ℂ) :
    (fun x : S.Cover => ψ x.base) ∈ (S.frameCharts co hu hmul hsmooth).sections ↔
      ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (fun x => co i (S.indexAt x) x *ᵥ ψ x)
        (S.baseSet i) := by
  constructor
  · intro h i x hx
    set c : S.Cover := Refined.toBase.symm x
    set k := S.indexAt x
    have hext : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) x) x := contMDiffAt_extChartAt
    have hmem : extChartAt (𝓡 4) c c ∈ (extChartAt (𝓡 4) c).target := mem_extChartAt_target c
    have hr : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞
        (fun y => WithLp.ofLp ((S.frameCharts co hu hmul hsmooth).reading c
          (fun z : S.Cover => ψ z.base) (extChartAt (𝓡 4) x y))) x := by
      refine (PiLp.continuousLinearEquiv 2 ℝ
          fun _ : Fin 2 => ℂ).contDiff.contMDiff.contMDiffAt.comp
        x (?_ : ContMDiffAt (𝓡 4) 𝓘(ℝ, C2) ∞ _ x)
      exact (((h.2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hmem)).contMDiffAt).comp x
        hext
    have hk : (extChartAt (𝓡 4) x).source ∩ (S.baseSet k ∩ S.baseSet i) ∈ 𝓝 x :=
      Filter.inter_mem ((isOpen_extChartAt_source (I := 𝓡 4) x).mem_nhds (mem_extChartAt_source x))
        (Filter.inter_mem ((S.isOpen_baseSet k).mem_nhds (S.mem_baseSet_at x))
          ((S.isOpen_baseSet i).mem_nhds hx))
    have hm : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => co i k y a b) x := fun a b =>
      (hsmooth i k a b).contMDiffAt
        (((S.isOpen_baseSet i).inter (S.isOpen_baseSet k)).mem_nhds ⟨hx, S.mem_baseSet_at x⟩)
    have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (fun y => co i k y *ᵥ
        WithLp.ofLp ((S.frameCharts co hu hmul hsmooth).reading c
          (fun z : S.Cover => ψ z.base) (extChartAt (𝓡 4) x y))) x := by
      refine contMDiffAt_pi_space.2 fun a => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact ContMDiffAt.sum fun b _ => (contDiff_mul.contMDiff.contMDiffAt).comp x
        ((hm a b).prodMk_space (contMDiffAt_pi_space.1 hr b))
    refine (hprod.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hk] with y hy
    show co i (S.indexAt y) y *ᵥ ψ y = co i k y *ᵥ (co k (S.indexAt _) _ *ᵥ ψ _)
    rw [show Cover.base ((extChartAt (𝓡 4) c).symm (extChartAt (𝓡 4) x y)) = y from
        (extChartAt (𝓡 4) x).left_inv hy.1,
      mulVec_mulVec, hmul i k _ y ⟨⟨hy.2.2, hy.2.1⟩, S.mem_baseSet_at y⟩]
  · intro h
    refine ⟨fun _ => Submodule.mem_top, fun c => ?_⟩
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun a => ?_)
    exact (((contMDiffOn_pi_space.1 (h (S.indexAt c.base))) a).comp
      ((contMDiffOn_extChartAt_symm _).mono fun z hz => Refined.extChartAt_target_subset c hz)
      fun z hz => Refined.toBase_symm_mem c hz).contDiffOn

/-- Positive spinors read in the frames chosen at the centres. -/
def plusCharts : DiracSystem.SectionCharts (𝓡 4) S.Cover (fun _ => Fin 2 → ℂ) C2 :=
  S.frameCharts S.coordPlus S.coordPlus_mem_unitaryGroup S.coordPlus_mul S.contMDiffOn_coordPlus

/-- Negative spinors read in the frames chosen at the centres. -/
def minusCharts : DiracSystem.SectionCharts (𝓡 4) S.Cover (fun _ => Fin 2 → ℂ) C2 :=
  S.frameCharts S.coordMinus S.coordMinus_mem_unitaryGroup S.coordMinus_mul
    S.contMDiffOn_coordMinus

/-- **The sections of the positive spinors are the smooth positive spinors.** -/
theorem mem_plusCharts_sections_iff (ψ : M → Fin 2 → ℂ) :
    (fun x : S.Cover => ψ x.base) ∈ S.plusCharts.sections ↔ ψ ∈ S.plusSections :=
  S.mem_frameCharts_sections_iff _ _ _ _ ψ

/-- **The sections of the negative spinors are the smooth negative spinors.** -/
theorem mem_minusCharts_sections_iff (ψ : M → Fin 2 → ℂ) :
    (fun x : S.Cover => ψ x.base) ∈ S.minusCharts.sections ↔ ψ ∈ S.minusSections :=
  S.mem_frameCharts_sections_iff _ _ _ _ ψ

/-- The bundle `S⁺ ⊕ Λ¹`. -/
abbrev domainCharts := S.plusCharts.prod S.oneFormCharts

/-- The bundle `S⁻ ⊕ (Λ⁺ ⊕ ℝ)`. -/
abbrev codomainCharts := S.minusCharts.prod S.selfDualCharts

end Manifold.SpincStructureFour

end
