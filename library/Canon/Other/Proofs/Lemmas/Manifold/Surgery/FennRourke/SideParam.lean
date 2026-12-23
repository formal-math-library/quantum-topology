import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandArcs

/-!
# Parametrising a side of a band evenly

A loop that meets the cube of a band chart in a side has a change of parameter after which it runs
along the side at constant speed in the chart. A band may be turned over in the middle coordinate,
so the loop may be taken to run upwards.

## Main results

* `Canon.IsBandChart.exists_circleReparam_side`
* `Canon.SpatialFramedLink.IsBandedAlong.flip`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The points of a side have the coordinates of `bandSideEnd`. -/
lemma eq_bandSideEnd_of_mem_bandSide {a : ℝ} {q : E} (h : q ∈ bandSide a) :
    q = bandSideEnd a (q 1) := by
  ext i
  fin_cases i <;> simp [bandSideEnd, h.1, h.2.2]

/-- A side consists of the ends at heights up to two. -/
lemma bandSideEnd_mem_bandSide {a y : ℝ} (h : |y| ≤ 2) : bandSideEnd a y ∈ bandSide a := by
  simp [bandSideEnd, bandSide, h]

namespace IsBandChart

variable {φ : E → E} (hφ : IsBandChart φ) {γ : ℝ → E} (hγ : IsSimpleLoop γ)

include hφ hγ

/-- A loop along a side of the band runs at speed `40/9` along it for some parameter on
`[-9/20, 9/20]`, up or down. -/
theorem exists_circleReparam_side (hd : ContDiff ℝ ∞ γ) (hne : ∀ t, deriv γ t ≠ 0) {a : ℝ}
    (hpre : φ ⁻¹' range γ ∩ bandCube = bandSide a) :
    ∃ g : CircleReparam, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x ∈ Icc (-(9 / 20) : ℝ) (9 / 20), γ (g.toFun x) = φ (bandSideEnd a (s * (40 / 9 * x))) := by
  have hinv : ∀ q, invFun φ (φ q) = q := leftInverse_invFun hφ.injective
  obtain ⟨-, hout⟩ := IsBandSum.isConnected_inter_square hφ hγ hpre
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_subset.1 hout
  obtain ⟨g, hg, hgi⟩ := hγ.exists_inverse u
  have hside : ∀ y ∈ Icc (-2 : ℝ) 2,
      φ (bandSideEnd a y) ∈ range γ \ {γ u} ∧ φ (bandSideEnd a y) ∈ φ '' bandSquare :=
      fun y hy => by
    have hm := bandSideEnd_mem_bandSide (a := a) (abs_le.2 hy)
    obtain ⟨h1, h2⟩ := hpre.symm ▸ hm
    have hQ : φ (bandSideEnd a y) ∈ φ '' bandSquare := mem_image_of_mem φ ⟨h2, hm.2.2⟩
    exact ⟨⟨h1, fun e => hu (mem_singleton_iff.1 e ▸ hQ)⟩, hQ⟩
  set τ : ℝ → ℝ := fun y => g (φ (bandSideEnd a y))
  have hτ : ∀ y ∈ Icc (-2 : ℝ) 2, τ y ∈ Ioo u (u + 1) ∧ γ (τ y) = φ (bandSideEnd a y) :=
      fun y hy => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hside y hy
    obtain ⟨t, ht, e⟩ := hγ.exists_mem_Ioo h1 h2
    simp only [τ, ← e, hgi t ht]
    exact ⟨ht, trivial⟩
  have hτc : ContinuousOn τ (Icc (-2) 2) := hg.comp
    (hφ.smooth.continuous.comp (by unfold bandSideEnd; fun_prop)).continuousOn
      fun y hy => (hside y hy).1
  obtain ⟨s, hs, hle⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ τ (s * (-2)) ≤ τ (s * 2) := by
    rcases le_total (τ (-2)) (τ 2) with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  have hsI : ∀ y ∈ Icc (-2 : ℝ) 2, s * y ∈ Icc (-2 : ℝ) 2 := fun y hy => by
    rcases hs with rfl | rfl <;> constructor <;> linarith [hy.1, hy.2]
  have hs2 : ∀ y : ℝ, s * (s * y) = y := fun y => by rcases hs with rfl | rfl <;> ring
  set σ : ℝ → ℝ := fun y => τ (s * y)
  have hσc : ContinuousOn σ (Icc (-2) 2) := hτc.comp (by fun_prop) hsI
  have hσe : ∀ y ∈ Icc (-2 : ℝ) 2, s * invFun φ (γ (σ y)) 1 = y := fun y hy => by
    simp only [σ, (hτ _ (hsI y hy)).2, hinv]
    simpa [bandSideEnd] using hs2 y
  have hσm : StrictMonoOn σ (Icc (-2) 2) := hσc.strictMonoOn_of_injOn_Icc (by norm_num) hle
    fun y hy z hz e => by rw [← hσe y hy, e, hσe z hz]
  set p := σ (-2)
  set q := σ 2
  have hmem : ∀ y ∈ Icc (-2 : ℝ) 2, σ y ∈ Icc p q := fun y hy =>
    ⟨hσm.monotoneOn (left_mem_Icc.2 (by norm_num)) hy hy.1,
      hσm.monotoneOn hy (right_mem_Icc.2 (by norm_num)) hy.2⟩
  have hpq : p < q :=
    hσm (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) (by norm_num)
  have honto : ∀ t ∈ Icc p q, ∃ y ∈ Icc (-2 : ℝ) 2, σ y = t := fun t ht =>
    intermediate_value_Icc (by norm_num) hσc ht
  set f : ℝ → ℝ := fun t => s * invFun φ (γ t) 1
  have hO : IsOpen (γ ⁻¹' range φ) := hφ.isOpen_range.preimage hγ.continuous
  have hsub : Icc p q ⊆ γ ⁻¹' range φ := fun t ht => by
    obtain ⟨y, hy, rfl⟩ := honto t ht
    exact ⟨_, ((hτ _ (hsI y hy)).2).symm⟩
  have hfs : ContDiffOn ℝ ∞ f (γ ⁻¹' range φ) := fun t ht => by
    obtain ⟨r, hr⟩ := ht
    exact (contDiffAt_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt).comp t
        ((hr ▸ hφ.contDiffAt_invFun r).comp t hd.contDiffAt))).contDiffWithinAt
  have hmono : MonotoneOn f (Icc p q) := fun t ht t' ht' h => by
    obtain ⟨y, hy, rfl⟩ := honto t ht
    obtain ⟨z, hz, rfl⟩ := honto t' ht'
    simp only [f, hσe y hy, hσe z hz]
    exact (hσm.le_iff_le hy hz).1 h
  have hpos : ∀ t ∈ Icc p q, 0 < deriv f t := fun t ht => by
    obtain ⟨y, hy, rfl⟩ := honto t ht
    obtain ⟨m, hm, hder, -⟩ := hφ.eventually_side hγ (hd.of_le (by simp)) hne hpre
      (t₀ := σ y) ((hτ _ (hsI y hy)).2 ▸ (hside _ (hsI y hy)).2)
    have hf : HasDerivAt f (s * m) (σ y) := hder.const_mul s
    have h0 := hmono.derivWithin_nonneg (x := σ y)
    rw [hf.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hpq _ ht)] at h0
    rw [hf.deriv]
    exact h0.lt_of_ne' (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hm)
  obtain ⟨H, hH, hHd, hHsurj, hHe⟩ := exists_extension_deriv_pos hO hpq.le hsub hfs hpos
  let e := (StrictMono.orderIsoOfSurjective H (strictMono_of_deriv_pos hHd) hHsurj).toHomeomorph
  have hK : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (f' := deriv H) (fun x => (hHd x).ne')
    (fun x => (hH.differentiable (by simp) x).hasDerivAt) hH
  have hKy : ∀ y ∈ Icc (-2 : ℝ) 2, e.symm y = σ y := fun y hy => by
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((hHe (hmem y hy)).trans (hσe y hy)).symm
  have hKd : ∀ y, 0 < deriv e.symm y := fun y => by
    have h := ((hH.differentiable (by simp) (e.symm y)).hasDerivAt).of_local_left_inverse
      (hK.continuous.continuousAt) (hHd _).ne'
      (Eventually.of_forall fun z => e.apply_symm_apply z)
    rw [h.deriv]
    exact inv_pos.2 (hHd _)
  obtain ⟨G, hG⟩ := CircleReparam.exists_eventuallyEq (h := fun x => e.symm (40 / 9 * x))
    (p := -(9 / 20)) (q := 9 / 20) (hK.comp (contDiff_const.mul contDiff_id)) (by norm_num)
    (by norm_num) (fun x _ => by
      have hc : HasDerivAt (fun x => e.symm (40 / 9 * x)) _ x :=
        (hK.differentiable (by simp) _).hasDerivAt.comp x
          ((hasDerivAt_id' x).const_mul (40 / 9 : ℝ))
      rw [hc.deriv]
      nlinarith [hKd (40 / 9 * x)])
    (by
      norm_num
      rw [hKy 2 (by norm_num), hKy (-2) (by norm_num)]
      linarith [(hτ _ (hsI 2 (by norm_num))).1.2, (hτ _ (hsI (-2) (by norm_num))).1.1])
  refine ⟨G, s, hs, fun x hx => ?_⟩
  have hxI : 40 / 9 * x ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [(hG x hx).eq_of_nhds, hKy _ hxI]
  exact (hτ _ (hsI _ hxI)).2

end IsBandChart

/-- Turning the band over in the middle coordinate. -/
def bandTurn : E ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q 0, -q 1, q 2]
      invFun := fun q => !₂[q 0, -q 1, q 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp }

lemma bandTurn_apply (q : E) : bandTurn q = !₂[q 0, -q 1, q 2] := rfl

lemma bandTurn_bandTurn (q : E) : bandTurn (bandTurn q) = q := bandTurn.left_inv q

lemma bandTurn_mem_bandCube {q : E} : bandTurn q ∈ bandCube ↔ q ∈ bandCube := by
  simp [bandCube, bandTurn_apply, Fin.forall_fin_succ]

namespace SpatialFramedLink

variable {L L' : SpatialFramedLink} {e : Fin L.numComponents ≃ Fin L'.numComponents}
  {i j : Fin L.numComponents} {ε : ℝ} {φ : E → E}

/-- A band may be turned over in the middle coordinate. -/
theorem IsBandedAlong.flip (h : L.IsBandedAlong L' e i j ε φ) :
    L.IsBandedAlong L' e i j ε (φ ∘ bandTurn) := by
  obtain ⟨hij, hw, hs, hi, hd, hsame, havoid, h1, h2, hann, hout, hins, v1, v2, v, k1, k2⟩ := h
  have hcube : bandTurn '' bandCube = bandCube := ext fun q =>
    ⟨fun ⟨p, hp, e⟩ => e ▸ bandTurn_mem_bandCube.2 hp,
      fun hq => ⟨bandTurn q, bandTurn_mem_bandCube.2 hq, bandTurn_bandTurn q⟩⟩
  have himg : (φ ∘ bandTurn) '' bandCube = φ '' bandCube := by rw [image_comp, hcube]
  have hside : ∀ {a : ℝ} {q : E}, bandTurn q ∈ bandSide a ↔ q ∈ bandSide a := fun {a q} => by
    simp [bandSide, bandTurn_apply]
  have hder : ∀ q v, fderiv ℝ (φ ∘ bandTurn) q v = fderiv ℝ φ (bandTurn q) (bandTurn v) :=
    fun q v => by
      rw [fderiv_comp q (hs.differentiable (by simp) _) bandTurn.differentiableAt,
        ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
  have hz : bandTurn (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 (1 : ℝ) := by
    ext k; fin_cases k <;> simp [bandTurn_apply]
  have hv : ∀ {γ w : ℝ → E}, IsVerticalInCube φ γ w → IsVerticalInCube (φ ∘ bandTurn) γ w :=
    fun hγ t q hq e => by
      rw [hder, hz]
      exact hγ t _ (bandTurn_mem_bandCube.2 hq) e
  refine ⟨hij, hw, hs.comp bandTurn.contDiff, hi.comp bandTurn.injective,
    fun q => by
      intro v v' e'
      rw [hder, hder] at e'
      exact bandTurn.injective (hd _ e'),
    hsame, fun k hk => himg ▸ havoid k hk, ?_, ?_,
    fun s hs' t q hq hq2 => hann s hs' t _ (bandTurn_mem_bandCube.2 hq)
      (by simpa [bandTurn_apply] using hq2),
    himg ▸ hout, fun q hq => ?_, hv v1, hv v2, hv v, himg ▸ k1, himg ▸ k2⟩
  · ext q
    rw [← hside, ← h1, mem_inter_iff, mem_inter_iff, bandTurn_mem_bandCube]
    rfl
  · ext q
    rw [← hside, ← h2, mem_inter_iff, mem_inter_iff, bandTurn_mem_bandCube]
    rfl
  · have := hins ⟨hq.1, bandTurn_mem_bandCube.2 hq.2⟩
    simpa [bandTurn_apply] using this

end SpatialFramedLink

end Canon
