/-
Slices for conjugation at a tuple with central centraliser.
-/
import Canon.Lemmas.WittenVolume.SliceChart

/-!
# Slices at a tuple with central centraliser

Let a tuple `x` of a compact group of matrices have relator `1` and centraliser equal to the
finite centre.  A small slice chart at `x` meets each conjugation orbit at most once, the only
conjugations between its points are central, and the conjugates of its points fill an open set.

## Main statements

* `WittenVolume.coboundary₀_injective`: no vector is fixed by the adjoint matrices of `x`.
* `WittenVolume.exists_slice`: the slice, recorded as a `WittenVolume.Slice`.
-/

open Filter Topology MeasureTheory NormedSpace Matrix
open scoped ContDiff

namespace WittenVolume

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {ι : G →* 𝔸} (hι : Continuous ι) (hinj : Function.Injective ι)
  {𝔤 : Submodule ℝ 𝔸} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {ν : Type*} [Fintype ν] [DecidableEq ν] (bs : Module.Basis ν ℝ 𝔤)
  {ec : (ν → ℝ) → G} (hec : ∀ w, ι (ec w) = exp (ofCoordCLM bs w))
  {g : ℕ}

omit [DecidableEq ν] [T2Space G] [IsTopologicalGroup G] in
include hι hinj hec in
/-- The exponential in coordinates is continuous. -/
theorem continuous_expCoord : Continuous ec := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  rw [(hι.isClosedEmbedding hinj).isInducing.continuous_iff]
  exact (contDiff_exp_ofCoord bs).continuous.congr fun w => (hec w).symm

omit [IsTopologicalGroup G] in
include hι hinj h𝔤 hec in
/-- A tuple whose centraliser is a finite centre has no fixed vector under its adjoint
matrices. -/
theorem coboundary₀_injective (x₀ : Fin g × Fin 2 → G)
    (hcent : ∀ k, (∀ i, k * x₀ i = x₀ i * k) → k ∈ Subgroup.center G)
    [hfin : Finite (Subgroup.center G)] :
    Function.Injective
      (SymplecticVolume.coboundary₀ fun j => adMatrix h𝔤 bs (x₀ j)).mulVec := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨O, U, lg, -, -, hUo, hU0, -, hleft, -⟩ := exists_smoothLog hι hinj h𝔤 bs hec
  set d := SymplecticVolume.coboundary₀ fun j => adMatrix h𝔤 bs (x₀ j)
  suffices h : ∀ ξ, d *ᵥ ξ = 0 → ξ = 0 by
    intro u v huv
    exact sub_eq_zero.1 (h _ (by rw [mulVec_sub, sub_eq_zero]; exact huv))
  intro ξ hξ
  have hfix : ∀ i, adMatrix h𝔤 bs (x₀ i) *ᵥ ξ = ξ := by
    intro i
    funext c
    have h := congrFun hξ (i, c)
    simp only [d, SymplecticVolume.coboundary₀, mulVec, dotProduct, of_apply, Matrix.sub_apply,
      sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_eq_zero] at h
    simpa [mulVec, dotProduct] using h.symm
  have hmem : ∀ t : ℝ, ec (t • ξ) ∈ Subgroup.center G := by
    intro t
    refine hcent _ fun i => hinj ?_
    have hc : Commute (ι (x₀ i)) (ofCoordCLM bs (t • ξ)) := by
      have h := conjCLM_ofCoord h𝔤 bs (x₀ i) (t • ξ)
      rw [mulVec_smul, hfix, conjCLM_apply] at h
      have h' := congrArg (· * ι (x₀ i)) h
      simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h'
      exact h'
    rw [map_mul, map_mul, hec]
    exact (hc.exp_right).symm.eq
  have hfinset : IsClosed ((Subgroup.center G : Set G) \ {1}) :=
    ((Set.toFinite (Subgroup.center G : Set G)).subset Set.sdiff_subset).isClosed
  have ht0 : Tendsto (fun t : ℝ => t • ξ) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ ξ)
  have hec0 : ec 0 = 1 := hinj (by rw [hec, map_zero, exp_zero, map_one])
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ec (t • ξ) ∉ ((Subgroup.center G : Set G) \ {1}) ∧ t • ξ ∈ U :=
    ((((continuous_expCoord hι hinj bs hec).tendsto' 0 1 hec0).comp ht0).eventually
      (hfinset.isOpen_compl.mem_nhds (x := (1 : G)) (by simp))).and
      (ht0.eventually (hUo.mem_nhds hU0))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨h₁, h₂⟩ := hball (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have h1 : ec ((r / 2) • ξ) = 1 := by
    by_contra hne
    exact h₁ ⟨hmem _, hne⟩
  have h3 := (hleft _ h₂).2
  rw [← hec, h1, ← hec0, hec, (hleft 0 hU0).2] at h3
  exact (smul_eq_zero.1 h3.symm).resolve_left (by linarith)

/-- The data of a small slice for conjugation at a tuple: the slice `τ`, the coordinates `T` of
the conjugates by `exp ξ` of its points, and the sets `B`, `Bu`, `Bw` of their parameters. -/
structure Slice (x₀ : Fin g × Fin 2 → G) (ec : (ν → ℝ) → G) (U₀ : Set (ν → ℝ)) (ι : G →* 𝔸)
    (κ : Type*) [Fintype κ] where
  /-- The slice. -/
  τ : (κ → ℝ) → (ν → ℝ) → Fin g × Fin 2 → G
  /-- The coordinates of the conjugates of the slice. -/
  T : (ν → ℝ) × (κ → ℝ) × (ν → ℝ) → Fin g × Fin 2 → ν → ℝ
  /-- The parameters of conjugation. -/
  B : Set (ν → ℝ)
  /-- The parameters along the orbit space. -/
  Bu : Set (κ → ℝ)
  /-- The parameters of the relator. -/
  Bw : Set (ν → ℝ)
  /-- The conjugation parameters are open. -/
  isOpen_B : IsOpen B
  /-- The orbit space parameters are open. -/
  isOpen_Bu : IsOpen Bu
  /-- The relator parameters are open. -/
  isOpen_Bw : IsOpen Bw
  /-- `0` is a conjugation parameter. -/
  zero_mem_B : (0 : ν → ℝ) ∈ B
  /-- `0` is an orbit space parameter. -/
  zero_mem_Bu : (0 : κ → ℝ) ∈ Bu
  /-- `0` is a relator parameter. -/
  zero_mem_Bw : (0 : ν → ℝ) ∈ Bw
  /-- The conjugation parameters lie in the chart. -/
  B_subset : B ⊆ U₀
  /-- The relator parameters lie in the chart. -/
  Bw_subset : Bw ⊆ U₀
  /-- The parameters have a compact neighbourhood on which `T` is smooth. -/
  exists_compact : ∃ K D, IsCompact K ∧ IsOpen D ∧ B ×ˢ Bu ×ˢ Bw ⊆ K ∧ K ⊆ D ∧ ContDiffOn ℝ ∞ T D
  /-- The slice is smooth. -/
  contDiffAt_τ : ∀ u ∈ Bu, ∀ w ∈ Bw, ∀ i, ContDiffAt ℝ ∞ (fun q => ι (τ q.1 q.2 i)) (u, w)
  /-- The slice passes through the tuple. -/
  τ_zero : τ 0 0 = x₀
  /-- The coordinates lie in the chart. -/
  T_mem : ∀ p ∈ B ×ˢ Bu ×ˢ Bw, ∀ i, T p i ∈ U₀
  /-- The coordinates are those of the conjugates. -/
  chart_eq : ∀ p ∈ B ×ˢ Bu ×ˢ Bw, ∀ i,
    ec (T p i) * x₀ i = ec p.1 * τ p.2.1 p.2.2 i * (ec p.1)⁻¹
  /-- The coordinates are injective. -/
  injOn_T : Set.InjOn T (B ×ˢ Bu ×ˢ Bw)
  /-- The conjugates of open sets of parameters are open. -/
  isOpen_image : ∀ s ⊆ B ×ˢ Bu ×ˢ Bw, IsOpen s → IsOpen (tupleChart ec x₀ '' (T '' s))
  /-- The relator of the slice. -/
  relator_τ : ∀ u ∈ Bu, ∀ w ∈ Bw, relator (τ u w) g = ec w
  /-- A conjugation between points of the slice is central and fixes them. -/
  conj_τ : ∀ k, ∀ q ∈ Bu ×ˢ Bw, ∀ q' ∈ Bu ×ˢ Bw,
    (∀ i, k * τ q.1 q.2 i * k⁻¹ = τ q'.1 q'.2 i) → k ∈ Subgroup.center G ∧ q = q'
  /-- A conjugate of the slice in the chart comes from a small conjugation, up to the centre. -/
  conj_mem : ∀ k, ∀ q ∈ Bu ×ˢ Bw, ∀ p ∈ B ×ˢ Bu ×ˢ Bw,
    (∀ i, k * τ q.1 q.2 i * k⁻¹ = ec p.1 * τ p.2.1 p.2.2 i * (ec p.1)⁻¹) →
      q = p.2 ∧ (ec p.1)⁻¹ * k ∈ Subgroup.center G
  /-- The exponential separates the conjugation parameters modulo the centre. -/
  expCoord_B : ∀ ξ ∈ B, ∀ ξ' ∈ B, ∀ z ∈ Subgroup.center G, ec ξ = ec ξ' * z → ξ = ξ' ∧ z = 1

namespace Slice

variable {x₀ : Fin g × Fin 2 → G} {U₀ : Set (ν → ℝ)} {κ : Type*} [Fintype κ]
  (S : Slice x₀ ec U₀ ι κ)

/-- The conjugates of the points of the slice. -/
def orbitSet : Set (Fin g × Fin 2 → G) :=
  {x | ∃ (k : G), ∃ q ∈ S.Bu ×ˢ S.Bw, ∀ i, x i = k * S.τ q.1 q.2 i * k⁻¹}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [DecidableEq ν]
  [FiniteDimensional ℝ 𝔸] in
/-- The conjugates of the slice are stable under conjugation. -/
theorem conj_mem_orbitSet {x : Fin g × Fin 2 → G} (hx : x ∈ S.orbitSet) (k : G) :
    (fun i => k * x i * k⁻¹) ∈ S.orbitSet := by
  obtain ⟨k₀, q, hq, h⟩ := hx
  exact ⟨k * k₀, q, hq, fun i => by simp only [h i, mul_assoc, _root_.mul_inv_rev]⟩

omit [CompactSpace G] [T2Space G] [DecidableEq ν] [FiniteDimensional ℝ 𝔸] in
/-- The conjugates of the slice form an open set. -/
theorem isOpen_orbitSet : IsOpen S.orbitSet := by
  have h : S.orbitSet = ⋃ k : G, (fun y : Fin g × Fin 2 → G => fun i => k⁻¹ * y i * k) ⁻¹'
      (tupleChart ec x₀ '' (S.T '' (S.B ×ˢ S.Bu ×ˢ S.Bw))) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨k, q, hq, h⟩
      refine ⟨k * (ec 0)⁻¹, (0, q), ⟨S.zero_mem_B, hq⟩, funext fun i => ?_⟩
      rw [tupleChart, S.chart_eq _ ⟨S.zero_mem_B, hq⟩, h]
      simp [mul_assoc]
    · rintro ⟨k, p, hp, h⟩
      refine ⟨k * ec p.1, p.2, hp.2, fun i => ?_⟩
      have h' := congrFun h i
      rw [tupleChart, S.chart_eq p hp] at h'
      have h'' : x i = k * (k⁻¹ * x i * k) * k⁻¹ := by simp [mul_assoc]
      rw [h'', ← h']
      simp only [mul_assoc, _root_.mul_inv_rev]
  rw [h]
  exact isOpen_iUnion fun k => (S.isOpen_image _ subset_rfl
    (S.isOpen_B.prod (S.isOpen_Bu.prod S.isOpen_Bw))).preimage (by fun_prop)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [DecidableEq ν]
  [FiniteDimensional ℝ 𝔸] in
/-- The tuple lies among the conjugates of the slice. -/
theorem mem_orbitSet : x₀ ∈ S.orbitSet :=
  ⟨1, (0, 0), ⟨S.zero_mem_Bu, S.zero_mem_Bw⟩, fun i => by simp [S.τ_zero]⟩

end Slice

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (hO : ∀ p, adMatrix h𝔤 bs p * (adMatrix h𝔤 bs p)ᵀ = 1)

include hι hinj h𝔤 hec hO in
/-- **The slice.**  Its coordinates have at `(0, u, 0)` the square root of the determinant of the
cup product pairing of the tangent vectors of `u ↦ τ (u, 0)` as density. -/
theorem exists_slice (e : (ν ⊕ κ) ⊕ ν ≃ (Fin g × Fin 2) × ν) (x₀ : Fin g × Fin 2 → G)
    (hrel : relator x₀ g = 1) (hcent : ∀ k, (∀ i, k * x₀ i = x₀ i * k) → k ∈ Subgroup.center G)
    [Finite (Subgroup.center G)] {U₀ : Set (ν → ℝ)} (hU₀ : IsOpen U₀) (hU₀0 : (0 : ν → ℝ) ∈ U₀)
    (hU₀i : Set.InjOn ec U₀) :
    ∃ S : Slice x₀ ec U₀ ι κ, ∀ u ∈ S.Bu, ∃ H : Matrix ((Fin g × Fin 2) × ν) κ ℝ,
        SymplecticVolume.coboundary₁ (fun j => adMatrix h𝔤 bs (S.τ u 0 j)) * H = 0 ∧
        (∀ i k, fderiv ℝ (fun u' => ι (S.τ u' 0 i)) u (Pi.single k 1) =
          ofCoordCLM bs (fun c => H (i, c) k) * ι (S.τ u 0 i)) ∧
        tupleDensity bs (S.T (0, u, 0)) *
            |((fderiv ℝ S.T (0, u, 0)).comp (coordSplit e).toContinuousLinearMap).det| =
          Real.sqrt |(Hᵀ * SymplecticVolume.cupMatrix (fun j => adMatrix h𝔤 bs (S.τ u 0 j)) *
            H).det| := by
  obtain ⟨O, U₁, lg, hOo, hO1, hU₁o, hU₁0, hlg, hleft, hright⟩ :=
    exists_smoothLog hι hinj h𝔤 bs hec
  have hecc := continuous_expCoord hι hinj bs hec
  have hec0 : ec 0 = 1 := hinj (by rw [hec, map_zero, exp_zero, map_one])
  have hd₀ := coboundary₀_injective hι hinj h𝔤 bs hec x₀ hcent
  obtain ⟨τ, T, D, hDo, hD0, hτ0, hTc, hTi, hTo, hTU, hTeq, hrelτ, hτc, hdens⟩ :=
    exists_sliceChart hι hinj h𝔤 bs hec x₀ hO e hrel hd₀
      ((hU₀.inter hU₁o).mem_nhds ⟨hU₀0, hU₁0⟩)
  obtain ⟨W, hWo, hW1, hW⟩ : ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧
      ∀ z ∈ Subgroup.center G, z ∈ W → z = 1 := by
    refine ⟨((Subgroup.center G : Set G) \ {1})ᶜ, ?_, by simp, fun z hz hzW => ?_⟩
    · exact ((Set.toFinite (Subgroup.center G : Set G)).subset
        Set.sdiff_subset).isClosed.isOpen_compl
    · by_contra hne
      exact hzW ⟨hz, hne⟩
  have hnear : ∀ᶠ p in 𝓝 ((0 : ν → ℝ), (0 : ν → ℝ)),
      (ec p.1)⁻¹ * ec p.2 ∈ W ∧ p.1 ∈ U₀ ∩ U₁ ∧ p.2 ∈ U₀ ∩ U₁ :=
    ((Continuous.tendsto' (f := fun p : (ν → ℝ) × (ν → ℝ) => (ec p.1)⁻¹ * ec p.2) (by fun_prop)
        ((0 : ν → ℝ), (0 : ν → ℝ)) 1 (by simp [hec0])).eventually (hWo.mem_nhds hW1)).and
      (((continuous_fst.tendsto' ((0 : ν → ℝ), (0 : ν → ℝ)) 0 rfl).eventually
          ((hU₀.inter hU₁o).mem_nhds ⟨hU₀0, hU₁0⟩)).and
        ((continuous_snd.tendsto' ((0 : ν → ℝ), (0 : ν → ℝ)) 0 rfl).eventually
          ((hU₀.inter hU₁o).mem_nhds ⟨hU₀0, hU₁0⟩)))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hDo _ hD0
  set r := min r₁ r₂ with hr'
  have hr : 0 < r := lt_min hr₁ hr₂
  set B := Metric.ball (0 : ν → ℝ) r with hB
  have hBpair : ∀ ξ ∈ B, ∀ ξ' ∈ B, ((ec ξ)⁻¹ * ec ξ' ∈ W ∧ ξ ∈ U₀ ∩ U₁ ∧ ξ' ∈ U₀ ∩ U₁) := by
    intro ξ hξ ξ' hξ'
    refine hball (y := (ξ, ξ')) ?_
    rw [Prod.dist_eq]
    exact lt_of_lt_of_le (max_lt hξ hξ') (min_le_left _ _)
  have hBU : ∀ ξ ∈ B, ξ ∈ U₀ ∩ U₁ := fun ξ hξ => (hBpair ξ hξ ξ hξ).2.1
  have hecinj : ∀ a ∈ U₀ ∩ U₁, ∀ b ∈ U₀ ∩ U₁, ec a = ec b → a = b :=
    fun a ha b hb h => hU₀i ha.1 hb.1 h
  have himg : ∀ s ⊆ U₀ ∩ U₁, IsOpen s → IsOpen (ec '' s) := by
    intro s hs hso
    have h : ec '' s = ι ⁻¹' O ∩ (fun z => lg (ι z)) ⁻¹' s := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, ?_⟩
        · show ι (ec w) ∈ O
          rw [hec]
          exact (hleft w (hs hw).2).1
        · show lg (ι (ec w)) ∈ s
          rw [hec, (hleft w (hs hw).2).2]
          exact hw
      · rintro ⟨hz, hzs⟩
        exact ⟨_, hzs, (hright z hz).2⟩
    rw [h]
    exact (hlg.continuousOn.comp hι.continuousOn fun z hz => hz).isOpen_inter_preimage
      (hOo.preimage hι) hso
  set K : Set G := (⋃ z ∈ Subgroup.center G, (fun y => z * y) '' (ec '' B))ᶜ with hK
  have hKc : IsCompact K := (IsOpen.isClosed_compl (isOpen_biUnion fun z _ =>
    (Homeomorph.mulLeft z).isOpenMap _ (himg B hBU Metric.isOpen_ball))).isCompact
  have hclosed : IsClosed {p : G × (Fin g × Fin 2 → G) × (Fin g × Fin 2 → G) |
      ∀ i, p.1 * p.2.1 i * p.1⁻¹ = p.2.2 i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨u', v', -, hv'o, hKu', hx₀v', hsub⟩ := generalized_tube_lemma hKc
    (isCompact_singleton (x := (x₀, x₀))) hclosed.isOpen_compl (by
      rintro ⟨k, y⟩ ⟨hk, hy⟩ hmem
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      refine hk (Set.mem_iUnion₂.2 ⟨k, hcent k fun i => ?_, ec 0, ⟨0, Metric.mem_ball_self hr, rfl⟩,
        by simp [hec0]⟩)
      exact (mul_inv_eq_iff_eq_mul.1 (hmem i)))
  obtain ⟨N₁, hN₁, N₂, hN₂, hN⟩ := mem_nhds_prod_iff.1 (hv'o.mem_nhds (hx₀v' rfl))
  have hτcont : Tendsto (fun q : (κ → ℝ) × (ν → ℝ) => τ q.1 q.2) (𝓝 (0, 0)) (𝓝 x₀) := by
    have h : ∀ i, ContinuousAt (fun q : (κ → ℝ) × (ν → ℝ) => τ q.1 q.2 i)
        ((0 : κ → ℝ), (0 : ν → ℝ)) := fun i =>
      ((hι.isClosedEmbedding hinj).isInducing.continuousAt_iff).2 (hτc _ hD0 i).continuousAt
    exact hτ0 ▸ (continuousAt_pi.2 h)
  have hq : ∀ᶠ p in 𝓝 ((0 : ν → ℝ), ((0 : κ → ℝ), (0 : ν → ℝ))),
      p ∈ D ∧ τ p.2.1 p.2.2 ∈ N₁ ∩ N₂ :=
    (show ∀ᶠ p in 𝓝 ((0 : ν → ℝ), ((0 : κ → ℝ), (0 : ν → ℝ))), p ∈ D from hDo.mem_nhds hD0).and
      ((continuous_snd.tendsto' ((0 : ν → ℝ), ((0 : κ → ℝ), (0 : ν → ℝ))) _ rfl).eventually
        (hτcont.eventually (inter_mem hN₁ hN₂)))
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 hq
  set s := min r δ / 2 with hs
  have hs0 : 0 < s := by positivity
  set B' := Metric.ball (0 : ν → ℝ) s
  set Bu := Metric.ball (0 : κ → ℝ) s
  set Bw := Metric.ball (0 : ν → ℝ) s
  have hKD : ∀ p ∈ Metric.closedBall (0 : ν → ℝ) s ×ˢ Metric.closedBall (0 : κ → ℝ) s ×ˢ
      Metric.closedBall (0 : ν → ℝ) s, p ∈ D ∧ τ p.2.1 p.2.2 ∈ N₁ ∩ N₂ := by
    rintro p ⟨h₁, h₂, h₃⟩
    refine hδball ?_
    simp only [Metric.mem_closedBall] at h₁ h₂ h₃
    rw [Prod.dist_eq, Prod.dist_eq]
    exact lt_of_le_of_lt (max_le h₁ (max_le h₂ h₃)) (by rw [hs]; have := min_le_right r δ; linarith)
  have hsub' : B' ×ˢ Bu ×ˢ Bw ⊆ Metric.closedBall (0 : ν → ℝ) s ×ˢ
      Metric.closedBall (0 : κ → ℝ) s ×ˢ Metric.closedBall (0 : ν → ℝ) s :=
    Set.prod_mono Metric.ball_subset_closedBall
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hB'B : B' ⊆ B := Metric.ball_subset_ball (by rw [hs]; have := min_le_left r δ; linarith)
  have hq0 : ∀ q ∈ Bu ×ˢ Bw, ((0 : ν → ℝ), q) ∈ D ∧ τ q.1 q.2 ∈ N₁ ∩ N₂ := fun q hq =>
    hKD _ (hsub' (Set.mk_mem_prod (Metric.mem_ball_self hs0) hq))
  have hBqD : ∀ ξ ∈ B', ∀ q ∈ Bu ×ˢ Bw, (ξ, q) ∈ D := fun ξ hξ q hq =>
    (hKD _ (hsub' (Set.mk_mem_prod hξ hq))).1
  -- the key uniqueness
  have huniq : ∀ k, ∀ q ∈ Bu ×ˢ Bw, ∀ q' ∈ Bu ×ˢ Bw,
      (∀ i, k * τ q.1 q.2 i * k⁻¹ = τ q'.1 q'.2 i) →
      ∀ ξ ∈ B, (ξ, q) ∈ D → ∀ z ∈ Subgroup.center G, k = z * ec ξ → ξ = 0 ∧ q = q' := by
    intro k q hq q' hq' hk ξ hξ hξD z hz hkz
    have hD' := (hq0 q' hq').1
    have h : T (ξ, q) = T ((0 : ν → ℝ), q') := by
      funext i
      refine hecinj _ (hTU _ hξD i) _ (hTU _ hD' i) (mul_right_cancel (b := x₀ i) ?_)
      rw [hTeq _ hξD, hTeq _ hD']
      simp only [hec0, one_mul, inv_one, mul_one]
      rw [← hk i, hkz]
      have hz' : ∀ y : G, z * y * z⁻¹ = y := fun y => by
        rw [← Subgroup.mem_center_iff.1 hz y, mul_inv_cancel_right]
      conv_rhs => rw [show z * ec ξ * τ q.1 q.2 i * (z * ec ξ)⁻¹ =
        z * (ec ξ * τ q.1 q.2 i * (ec ξ)⁻¹) * z⁻¹ by simp only [mul_assoc, _root_.mul_inv_rev],
        hz']
    have h' := hTi hξD hD' h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have hcentral : ∀ k, ∀ q ∈ Bu ×ˢ Bw, ∀ q' ∈ Bu ×ˢ Bw,
      (∀ i, k * τ q.1 q.2 i * k⁻¹ = τ q'.1 q'.2 i) → ∃ ξ ∈ B, ∃ z ∈ Subgroup.center G,
        k = z * ec ξ := by
    intro k q hq q' hq' hk
    by_contra hne
    have hkK : k ∈ K := by
      simp only [hK, Set.mem_compl_iff, Set.mem_iUnion₂, not_exists]
      rintro z hz ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
      exact hne ⟨ξ, hξ, z, hz, rfl⟩
    exact hsub (Set.mk_mem_prod (hKu' hkK)
      (hN (Set.mk_mem_prod (hq0 q hq).2.1 (hq0 q' hq').2.2))) hk
  have hall : ∀ ξ ∈ B, ∀ q ∈ Bu ×ˢ Bw, ∀ q' ∈ Bu ×ˢ Bw, ∀ k, ∀ z ∈ Subgroup.center G,
      k = z * ec ξ → (∀ i, k * τ q.1 q.2 i * k⁻¹ = τ q'.1 q'.2 i) → (ξ, q) ∈ D →
      k ∈ Subgroup.center G ∧ q = q' := by
    intro ξ hξ q hq q' hq' k z hz hkz hk hξD
    obtain ⟨hξ0, hqq⟩ := huniq k q hq q' hq' hk ξ hξ hξD z hz hkz
    exact ⟨by rw [hkz, hξ0, hec0, mul_one]; exact hz, hqq⟩
  have hBD : ∀ ξ ∈ B, ∀ q ∈ Bu ×ˢ Bw, (ξ, q) ∈ D := by
    intro ξ hξ q hq
    refine hball₂ ?_
    have hs' : s < r₂ := by
      rw [hs]
      have h₁ := min_le_left r δ
      have h₂ := min_le_right r₁ r₂
      linarith [hr']
    obtain ⟨hq1, hq2⟩ := hq
    simp only [Bu, Bw, Metric.mem_ball] at hq1 hq2
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hξ (min_le_right _ _))
      (max_lt (hq1.trans hs') (hq2.trans hs'))
  have hsame : ∀ k, ∀ q ∈ Bu ×ˢ Bw, ∀ q' ∈ Bu ×ˢ Bw,
      (∀ i, k * τ q.1 q.2 i * k⁻¹ = τ q'.1 q'.2 i) → k ∈ Subgroup.center G ∧ q = q' := by
    intro k q hq q' hq' hk
    obtain ⟨ξ, hξ, z, hz, hkz⟩ := hcentral k q hq q' hq' hk
    exact hall ξ hξ q hq q' hq' k z hz hkz hk (hBD ξ hξ q hq)
  refine ⟨⟨τ, T, B', Bu, Bw, Metric.isOpen_ball, Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.mem_ball_self hs0, Metric.mem_ball_self hs0, Metric.mem_ball_self hs0,
    fun w hw => (hBU w (hB'B hw)).1, fun w hw => (hBU w (hB'B hw)).1, ⟨_, D, (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)), hDo, hsub', fun p hp => (hKD p hp).1, hTc⟩,
    fun u hu w hw i => hτc _ (hq0 (u, w) ⟨hu, hw⟩).1 i, hτ0,
    fun p hp i => (hTU p (hKD p (hsub' hp)).1 i).1, fun p hp => hTeq p (hKD p (hsub' hp)).1,
    hTi.mono fun p hp => (hKD p (hsub' hp)).1, ?_,
    fun u hu w hw => hrelτ _ (hq0 (u, w) ⟨hu, hw⟩).1, ?_, ?_, ?_⟩,
    fun u hu => hdens u (hq0 (u, 0) ⟨hu, Metric.mem_ball_self hs0⟩).1⟩
  · intro S hS hSo
    have hTS : IsOpen (T '' S) := hTo S (fun p hp => (hKD p (hsub' (hS hp))).1) hSo
    have hU : ∀ v ∈ T '' S, ∀ i, v i ∈ U₁ := by
      rintro _ ⟨p, hp, rfl⟩ i
      exact (hTU p (hKD p (hsub' (hS hp))).1 i).2
    have h : tupleChart ec x₀ '' (T '' S) = {y | ∀ i, ι (y i * (x₀ i)⁻¹) ∈ O} ∩
        (fun y i => lg (ι (y i * (x₀ i)⁻¹))) ⁻¹' (T '' S) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hy : ∀ i, tupleChart ec x₀ v i * (x₀ i)⁻¹ = ec (v i) := fun i => by
          simp [tupleChart]
        refine ⟨fun i => ?_, ?_⟩
        · rw [hy, hec]
          exact (hleft _ (hU v hv i)).1
        · show (fun i => lg (ι (tupleChart ec x₀ v i * (x₀ i)⁻¹))) ∈ T '' S
          simp only [hy, hec]
          rw [funext fun i => (hleft _ (hU v hv i)).2]
          exact hv
      · rintro ⟨hy, hy'⟩
        refine ⟨_, hy', funext fun i => ?_⟩
        simp only [tupleChart]
        rw [(hright _ (hy i)).2, inv_mul_cancel_right]
    have hyo : IsOpen {y : Fin g × Fin 2 → G | ∀ i, ι (y i * (x₀ i)⁻¹) ∈ O} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => hOo.preimage (hι.comp (by fun_prop))
    rw [h]
    refine (continuousOn_pi.2 fun i => ?_).isOpen_inter_preimage hyo hTS
    exact hlg.continuousOn.comp (hι.comp (by fun_prop)).continuousOn fun y hy => hy i
  · exact hsame
  · rintro k q hq ⟨ξ, q'⟩ ⟨hξ, hq'⟩ hk
    obtain ⟨h₁, h₂⟩ := hsame ((ec ξ)⁻¹ * k) q hq q' hq' fun i => by
      have h := congrArg (fun y => (ec ξ)⁻¹ * y * ec ξ) (hk i)
      simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one] at h
      simpa [mul_assoc] using h
    exact ⟨h₂, h₁⟩
  · intro ξ hξ ξ' hξ' z hz h
    obtain ⟨hW', hU', hU''⟩ := hBpair ξ' (hB'B hξ') ξ (hB'B hξ)
    have hz1 : z = 1 := hW z hz (by rwa [h, inv_mul_cancel_left] at hW')
    exact ⟨hecinj _ hU'' _ hU' (by rw [h, hz1, mul_one]), hz1⟩

end WittenVolume
