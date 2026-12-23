/-
One colour more.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.PatchGlue

/-!
# Systems of patches for all colours

On each small block of a new colour the glued maps of the neighbours are a short isotopy in the
multiple `lam`, so controlled extensions give a move of the model block which makes the map of
the block agree with them and is as small as the isotopy is short.  So systems of patches exist
for all colours.

## Main results

* `Topology.LocusFrame.IsPatchSystem.exists_blockMoves`: the moves of a new colour.
* `Topology.LocusFrame.exists_patchSystem`: patch systems exist.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open Conical PartialFamily

variable {Y : ConicallySmoothStratifiedSpace}

namespace Conical

theorem dyadic_le_two_mul {k k' : ℕ} (h : k ≤ k' + 1) : dyadic k' ≤ 2 * dyadic k := by
  rw [← two_mul_dyadic_succ k']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le (by norm_num) h) zero_le

theorem stillRadius_succ (d n : ℕ) : stillRadius d (n + 1) = 3 * stillRadius d n := by
  rw [stillRadius, stillRadius, pow_succ]
  ring

theorem stillRadius_nonneg (d n : ℕ) : 0 ≤ stillRadius d n := by
  rw [stillRadius]
  positivity

theorem le_stillRadius (d n : ℕ) : 6 * (d + 1) * (d + 2) ≤ stillRadius d n :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

end Conical

namespace LocusFrame

variable {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : LocusFrame φ E}
  {σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ} {B : Set (EuclideanSpace ℝ (Fin φ.dim))}
  {C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))} {μ a : ℝ} {K : Set E} {k₀ : ℕ}
  {Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y}

namespace IsPatchSystem

variable [FiniteDimensional ℝ E]

/-- **The moves of a new colour**: for each closeness and all small sizes every block has a move
which is that close to the identity, starts at it, is trivial where the isotopy is still and
makes the map of the block agree with those of the colours treated so far. -/
theorem exists_blockMoves (h : F.IsPatchSystem σ B C μ a K k₀ Ψ)
    (hCE : ControlledExtensionIn Y (φ.map '' {x | x.2 ≠ OpenCone.apex})) (ha : a ≤ 3)
    (hK : IsCompact K) (hKU : K ⊆ F.params) (hB : IsCompact B) (hBF : B ⊆ F.base)
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (hσs : HasCompactSupport σ) (hσ1 : ∀ z, |σ z| ≤ 1)
    (hμ : μ ≤ 1 / 16) {μ₁ a₁ : ℝ} (hμ₁ : μ₁ < μ) (ha₁ : a₁ < a)
    {K₁ : Set E} (hK₁ : IsCompact K₁) (hK₁K : K₁ ⊆ interior K) {W : Set (φ.Basic × φ.Basic)}
    (hW : W ∈ 𝓝ˢ (diagonal φ.Basic)) :
    ∀ᶠ k in atTop, ∀ n, centre (k, n) ∈ B → ∃ ψ : PartialFamily (ℝ × E) Y, ψ.IsMove ∧
      (∀ z, z.2 ∉ φ.map '' band φ.dim (1 / 8) → ψ.fn z = z.2) ∧
      (∀ e y, ψ.fn ((0, e), y) = y) ∧
      (∀ p (x : φ.Basic), (x, φ.read ψ.fn ((p, x.1), x.2)) ∈ W) ∧
      (∀ e ∈ K₁, F.StillOn σ e (centre (k, n)) (dyadic k * stillRadius φ.dim (C.card + 1)) →
        ∀ lam ∈ Icc (-a₁) a₁, ∀ y, ψ.fn ((lam, e), y) = y) ∧
      ∀ b', colour b' ∈ C → k₀ ≤ b'.1 → centre b' ∈ B → ∀ lam ∈ Icc (-a₁) a₁, ∀ e ∈ K₁,
        ∀ x ∈ closedBand φ.dim μ₁, ∀ x' ∈ closedBand φ.dim μ₁, toBlock (k, n) x = toBlock b' x' →
          F.blockValue σ (fun _ => ψ) (k, n) (lam, e) x = F.blockValue σ Ψ b' (lam, e) x' := by
  classical
  have := Y.str.compactSpace_link F.mem_charts
  have : Nonempty (OpenCone φ.link.carrier) := ⟨OpenCone.apex⟩
  have hemb := Y.str.isOpenEmbedding_map F.mem_charts
  obtain ⟨ν, hν₁, hνμ⟩ := exists_between hμ₁
  have hν8 : ν ≤ 1 / 8 := by linarith
  obtain ⟨V₀, hV₀, hV₀W⟩ := exists_nhdsSet_diagonal_chart F.mem_charts
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8)) hW
  -- the sets of the controlled extensions, one for each set of positions
  have hctrl : ∀ J ∈ (neighbours φ.dim).powerset, ∃ Vδ ∈ 𝓝ˢ (diagonal Y.carrier),
      ∀ (H : PartialFamily (ℝ × ℝ × E) Y) (U : Set (ℝ × E)) (Cz : Set ((ℝ × E) × Y.carrier)),
        H.StartsAtId → IsOpen U → H.ShortOn U (φ.map '' overlap J ν) Vδ → IsCompact Cz →
          Cz ⊆ U ×ˢ (φ.map '' closedOverlap J μ₁) →
            ∃ ψ, H.Solves ψ Cz (univ ×ˢ (φ.map '' overlap J ν)) ∅ ∧ ∀ z, (z.2, ψ.fn z) ∈ V₀ := by
    intro J _
    have hcl : closure (φ.map '' (overlap J ν : Set φ.Basic)) ⊆ φ.map '' closedOverlap J ν :=
      closure_minimal (image_mono (overlap_subset_closedOverlap J ν))
        ((isCompact_closedOverlap J ν).image hemb.continuous).isClosed
    obtain ⟨Vδ, hVδ, hsol⟩ := hCE _ _ ((isCompact_closedOverlap J μ₁).image hemb.continuous)
      (hemb.isOpenMap _ (isOpen_overlap J ν)) (image_mono (closedOverlap_subset_overlap J hν₁))
      (((isCompact_closedOverlap J ν).image hemb.continuous).of_isClosed_subset isClosed_closure
        hcl)
      (hcl.trans (image_mono fun x hx => snd_ne_apex_of_mem_closedBand (by linarith)
        (closedOverlap_subset_closedBand J ν hx)))
      univ univ_mem V₀ hV₀
    exact ⟨Vδ, hVδ, fun H U Cz hH hU hsh hCz hCU => hsol (ℝ × E) H U Cz ∅ hH hU hsh hCz hCU
      isClosed_empty (fixedNear_empty H) fun _ hz => hz.elim⟩
  choose! Vδ hVδ hsol using hctrl
  have hshort : {w : φ.Basic × φ.Basic | ∀ J ∈ (neighbours φ.dim).powerset,
      Prod.map φ.map φ.map w ∈ Vδ J} ∈ 𝓝ˢ (diagonal φ.Basic) :=
    (Finset.eventually_all _).2 fun J hJ =>
      (hemb.continuous.prodMap hemb.continuous).tendsto_nhdsSet
        (fun z hz => congrArg φ.map hz) (hVδ J hJ)
  obtain ⟨δ, hδ, hbox⟩ := F.exists_eventually_close hK hKU hB hBF
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8))
    (univ_mem (f := 𝓝ˢ (diagonal _)))
  filter_upwards [h.eventually_exists_glued ha hK hKU hB hBF hσ hσs hσ1 (by linarith) hνμ hshort,
    tendsto_dyadic.eventually hbox] with k hk hbox n hn
  have hsrc : ∀ τ ∈ Icc (-3 : ℝ) 3, ∀ e ∈ K, ∀ x ∈ closedBand φ.dim (1 / 8),
      ((τ, e), φ.map (toBlock (k, n) x)) ∈ F.family.source := fun τ hτ e he x hx =>
    (hbox (dyadic_pos k) e he _ hn x hx τ hτ τ hτ (by rw [sub_self, abs_zero]; exact hδ.le)).1
  -- the positions of the neighbours treated so far
  let Rel : ℤ × (Fin φ.dim → ℤ) → ℕ × (Fin φ.dim → ℤ) → Prop := fun t b' =>
    colour b' ∈ C ∧ k₀ ≤ b'.1 ∧ centre b' ∈ B ∧
      (∀ y : φ.Basic, toBlock (k, n) (neighbourMap t y) = toBlock b' y) ∧ (k : ℤ) = b'.1 + t.1
  let J := (neighbours φ.dim).filter fun t => ∃ b', Rel t b'
  obtain ⟨bn, hbn⟩ : ∃ bn : ℤ × (Fin φ.dim → ℤ) → ℕ × (Fin φ.dim → ℤ), ∀ t ∈ J, Rel t (bn t) := by
    choose! bn hbn using fun t (ht : t ∈ J) => (Finset.mem_filter.1 ht).2
    exact ⟨bn, hbn⟩
  obtain ⟨G, hGs, hG⟩ := hk n hn J (Finset.filter_subset _ _) bn hbn
  have hmem : ∀ (p : ℝ × E) (y : Y.carrier), (p, y) ∈ G.source →
      p.1 ∈ Ioo (-a) a ∧ p.2 ∈ interior K ∧ ∃ x : φ.Basic, ∃ t ∈ J, x ∈ band φ.dim ν ∧
        neighbourInv t x ∈ band φ.dim ν ∧ y = φ.map x := by
    intro p y hy
    rw [hGs] at hy
    obtain ⟨⟨h1, h2⟩, x, hx, rfl⟩ := hy
    obtain ⟨t, ht, hxt, hyt⟩ := mem_iUnion₂.1 hx
    exact ⟨h1, h2, x, t, ht, hxt, hyt, rfl⟩
  -- where the map of each neighbour is the isotopy at the time of the centre, so is the glued one
  have hid : ∀ lam ∈ Ioo (-a) a, ∀ e ∈ interior K,
      (∀ t ∈ J, (∀ y, (Ψ (bn t)).fn ((lam, e), y) = y) ∧ ∀ x ∈ band φ.dim ν,
        F.family.fn ((lam * σ (e, centre (bn t)), e), φ.map (toBlock (k, n) x)) =
          F.family.fn ((lam * σ (e, centre (k, n)), e), φ.map (toBlock (k, n) x))) →
      ∀ y, ((lam, e), y) ∈ G.source → G.fn ((lam, e), y) = y := by
    intro lam hlam e he hall y hy
    obtain ⟨-, -, x, t, ht, hxt, hyt, rfl⟩ := hmem _ _ hy
    obtain ⟨x', hx', -, hsrc', hval⟩ := hG lam hlam e he t ht x hxt hyt
    have hy' : toBlock (bn t) (neighbourInv t x) = toBlock (k, n) x := by
      rw [← (hbn t ht).2.2.2.1, neighbourMap_neighbourInv]
    simp only [blockValue, h.read_eq_self ((hall t ht).1 _), hy', (hall t ht).2 x hxt] at hval
    have hlamσ : lam * σ (e, centre (k, n)) ∈ Icc (-3 : ℝ) 3 := by
      have h3 : |lam * σ (e, centre (k, n))| ≤ 3 * 1 := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith [hlam.1], by linarith [hlam.2]⟩) (hσ1 _)
          (abs_nonneg _) (by norm_num)
      rw [mul_one, abs_le] at h3
      exact h3
    rw [hx', toBlock_injective _ (hemb.injective (F.family.eq_of_fn_eq hsrc'
      (hsrc _ hlamσ e (interior_subset he) x (band_subset_closedBand _ (band_mono hν8 hxt)))
      hval.symm))]
  -- the isotopy in the multiple
  have hGstart : G.StartsAtId := fun e y hy => by
    obtain ⟨h0, he, -⟩ := hmem _ _ hy
    exact hid 0 h0 e he (fun t _ => ⟨fun y => h.start _ e y, fun x _ => by rw [zero_mul, zero_mul]⟩)
      y hy
  have hmul : ∀ p ∈ Ioo (-a) a ×ˢ interior K, ∀ τ ∈ Icc (0 : ℝ) 1,
      τ * p.1 ∈ Ioo (-a) a := fun p hp τ hτ => by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hτ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hτ.2) (abs_lt.2 hp.1)
  have hGsh : G.mulTime.ShortOn (Ioo (-a) a ×ˢ interior K) (φ.map '' overlap J ν) (Vδ J) := by
    rintro ⟨lam, e⟩ hp _ ⟨x, hx, rfl⟩ τ hτ
    obtain ⟨t, ht, hxt, hyt⟩ := mem_iUnion₂.1 hx
    obtain ⟨x', hx', hxW, -⟩ := hG _ (hmul _ hp τ hτ) e hp.2 t ht x hxt hyt
    refine ⟨?_, ?_⟩
    · show ((τ * lam, e), φ.map x) ∈ G.source
      rw [hGs]
      exact ⟨⟨hmul _ hp τ hτ, hp.2⟩, x, hx, rfl⟩
    · show (φ.map x, G.fn ((τ * lam, e), φ.map x)) ∈ Vδ J
      rw [hx']
      exact hxW J (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  have hJ : J ∈ (neighbours φ.dim).powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  obtain ⟨ψ, hψ, hψW⟩ := hsol J hJ G.mulTime (Ioo (-a) a ×ˢ interior K)
    ((Icc (-a₁) a₁ ×ˢ K₁) ×ˢ (φ.map '' closedOverlap J μ₁)) hGstart.mulTime
    (isOpen_Ioo.prod isOpen_interior) hGsh
    ((isCompact_Icc.prod hK₁).prod ((isCompact_closedOverlap J μ₁).image hemb.continuous))
    (prod_mono (prod_mono (fun lam hlam => ⟨by linarith [hlam.1], by linarith [hlam.2]⟩) hK₁K)
      subset_rfl)
  have hsupp : ∀ z : (ℝ × E) × Y.carrier,
      z.2 ∉ φ.map '' band φ.dim (1 / 8) → ψ.fn z = z.2 := fun z hz =>
    hψ.eq_self z fun h' => hz (image_mono (fun x hx => by
      obtain ⟨t, -, hx', -⟩ := mem_iUnion₂.1 hx
      exact band_mono hν8 hx') h'.2)
  refine ⟨ψ, hψ.isMove, hsupp, fun e y => ?_, fun p x => ?_, ?_, ?_⟩
  · -- it starts at the identity
    refine hψ.trivial (0, e) (fun τ z hz => ?_) y
    have hz' : ((τ * 0, e), z) ∈ G.source := hz
    show G.fn ((τ * 0, e), z) = z
    rw [mul_zero] at hz' ⊢
    exact hGstart e z hz'
  · -- it is small
    by_cases hx : x ∈ band φ.dim (1 / 8)
    · obtain ⟨x', hx', hxW⟩ :=
        hV₀W x (band_subset_closedBand _ hx) _ (hψW (p, φ.map x))
      rwa [BasicChart.read_eq F.mem_charts (x := ((p, x.1), x.2)) (y := x') hx']
    · rw [BasicChart.read_eq F.mem_charts (x := ((p, x.1), x.2)) (y := x)
        (hsupp (p, φ.map x) fun ⟨x₂, hx₂, he⟩ => hx (hemb.injective he ▸ hx₂))]
      exact subset_of_mem_nhdsSet hW rfl
  · -- it is trivial where the isotopy is still
    intro e _ hstill lam hlam y
    refine hψ.trivial (lam, e) (fun τ z hz => ?_) y
    have hz' : ((τ * lam, e), z) ∈ G.source := hz
    obtain ⟨h1, h2, -⟩ := hmem _ _ hz'
    refine hid _ h1 e h2 (fun t ht => ?_) z hz'
    obtain ⟨hc, hl, hB', hb, hlev⟩ := hbn t ht
    have ht' := Finset.filter_subset _ _ ht
    have hcentre := centre_eq_of_neighbour (X := φ.link.carrier) hb
    have hnear : ‖centre (bn t) - centre (k, n)‖ ≤
        dyadic k * (3 * (φ.dim + 1) * (φ.dim + 2)) := by
      rw [hcentre, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_lattice_le ht') (NNReal.coe_nonneg _)
    have hs0 : (0 : ℝ) ≤ dyadic k := NNReal.coe_nonneg _
    have hρ := le_stillRadius φ.dim C.card
    have hd0 : (0 : ℝ) ≤ ((φ.dim : ℝ) + 1) * (φ.dim + 2) := by positivity
    have hd1 : (φ.dim : ℝ) + 2 ≤ ((φ.dim : ℝ) + 1) * (φ.dim + 2) :=
      le_mul_of_one_le_left (by positivity) (by simp)
    have hsm : (dyadic (bn t).1 : ℝ) ≤ 2 * dyadic k := by
      have := Finset.mem_Icc.1 (Finset.mem_product.1 ht').1
      exact_mod_cast dyadic_le_two_mul (k := k) (k' := (bn t).1) (by omega)
    have hρ0 := stillRadius_nonneg φ.dim C.card
    refine ⟨fun y => h.still _ hc hl hB' e (interior_subset h2) (hstill.mono ?_) _
      (Ioo_subset_Icc_self h1) y, fun x hx => ?_⟩
    · rw [stillRadius_succ]
      have h5 := mul_le_mul_of_nonneg_right hsm hρ0
      have h6 := mul_le_mul_of_nonneg_left hρ hs0
      nlinarith
    · have hbig : (dyadic k : ℝ) * (φ.dim + 2) ≤
          dyadic k * stillRadius φ.dim (C.card + 1) := by
        rw [stillRadius_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) hs0
      have hwid : width φ.dim + ν ≤ (φ.dim : ℝ) + 2 := by simp only [width]; linarith
      refine hstill _ (mem_closedBall_iff_norm.2 (hnear.trans ?_)) _
        (Metric.mem_closedBall_self (mul_nonneg hs0 (stillRadius_nonneg _ _))) _ ?_ ?_ _
        ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · rw [stillRadius_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) hs0
      · refine le_trans ?_ hbig
        simp only [toBlock, affine, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hx.1.le.trans hwid) hs0
      · refine le_trans ?_ hbig
        simp only [toBlock, affine, OpenCone.radius_scale, NNReal.coe_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [hx.2.2]) hs0
  · -- it makes the maps agree
    intro b' hc hl hB' lam hlam e he x hx x' hx' hxx
    obtain ⟨t, ht, hmap, hlev, -⟩ := exists_neighbour (closedBand_subset_band
      (show μ₁ < 1 / 8 by linarith) hx |> band_subset_closedBand _)
      (closedBand_subset_band (show μ₁ < 1 / 8 by linarith) hx' |> band_subset_closedBand _) hxx
    have htJ : t ∈ J := Finset.mem_filter.2 ⟨ht, b', hc, hl, hB', hmap, hlev⟩
    have hxt : neighbourMap t x' = x := toBlock_injective _ ((hmap x').trans hxx.symm)
    have hinv : neighbourInv t x = x' := by rw [← hxt, neighbourInv_neighbourMap]
    have hlam' : lam ∈ Ioo (-a) a := ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    have hxC : x ∈ closedOverlap J μ₁ :=
      mem_iUnion₂.2 ⟨t, htJ, hx, show neighbourInv t x ∈ _ from hinv.symm ▸ hx'⟩
    obtain ⟨-, heq⟩ := (hψ.exact_near ((lam, e), φ.map x)
      ⟨⟨hlam, he⟩, x, hxC, rfl⟩).self_of_nhds
    have heq' : ψ.fn ((lam, e), φ.map x) = G.fn ((1 * lam, e), φ.map x) := heq
    rw [one_mul] at heq'
    obtain ⟨x'', hx'', -, -, hval⟩ := hG lam hlam' e (hK₁K he) t htJ x
      (closedBand_subset_band hν₁ hx) (hinv.symm ▸ closedBand_subset_band hν₁ hx')
    rw [hx''] at heq'
    obtain ⟨hc', hl', hB₁, hb, -⟩ := hbn t htJ
    rw [hinv] at hval
    rw [blockValue, BasicChart.read_eq F.mem_charts (y := x'') (show
      ψ.fn (φ.prodMap (ℝ × E) (((lam, e), x.1), x.2)) = φ.map x'' from heq'), ← hval]
    exact h.agree _ _ hc' hc hl' hl hB₁ hB' lam (Ioo_subset_Icc_self hlam') e
      (interior_subset (hK₁K he)) x' ((closedBand_subset_band hμ₁).trans
        (band_subset_closedBand _) hx') x'
      ((closedBand_subset_band hμ₁).trans (band_subset_closedBand _) hx') (by rw [← hb, hmap])

/-- A patch system for one colour more. -/
theorem exists_insert (h : F.IsPatchSystem σ B C μ a K k₀ Ψ)
    (hCE : ControlledExtensionIn Y (φ.map '' {x | x.2 ≠ OpenCone.apex})) (ha : a ≤ 3)
    (hK : IsCompact K) (hKU : K ⊆ F.params) (hB : IsCompact B) (hBF : B ⊆ F.base)
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (hσs : HasCompactSupport σ) (hσ1 : ∀ z, |σ z| ≤ 1)
    (hμ : μ ≤ 1 / 16) {μ₁ a₁ : ℝ} (hμ₁ : μ₁ < μ) (ha₁ : a₁ < a)
    {K₁ : Set E} (hK₁ : IsCompact K₁) (hK₁K : K₁ ⊆ interior K)
    {c : ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1))} (hc : c ∉ C) :
    ∃ k₁ Ψ', F.IsPatchSystem σ B (insert c C) μ₁ a₁ K₁ k₁ Ψ' := by
  classical
  have := Y.str.compactSpace_link F.mem_charts
  have : SecondCountableTopology φ.link.carrier := secondCountableTopology_of_compact
    φ.str.2.isCZeroStratified.exists_open_secondCountable
  have : SecondCountableTopology (OpenCone φ.link.carrier) := OpenCone.secondCountableTopology
  have hemb := Y.str.isOpenEmbedding_map F.mem_charts
  obtain ⟨W, hW, hWanti, hWgen⟩ := exists_seq_nhdsSet_diagonal
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8))
  let Q : ℕ → ℕ → ((Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y) → Prop := fun m k f => ∀ n,
    ((f n).IsMove ∧ (∀ z, z.2 ∉ φ.map '' band φ.dim (1 / 8) → (f n).fn z = z.2) ∧
      (∀ e y, (f n).fn ((0, e), y) = y) ∧
      ∀ p (x : φ.Basic), (x, φ.read (f n).fn ((p, x.1), x.2)) ∈ W m) ∧
    (centre (k, n) ∈ B →
      (∀ e ∈ K₁, F.StillOn σ e (centre (k, n)) (dyadic k * stillRadius φ.dim (C.card + 1)) →
        ∀ lam ∈ Icc (-a₁) a₁, ∀ y, (f n).fn ((lam, e), y) = y) ∧
      ∀ b', colour b' ∈ C → k₀ ≤ b'.1 → centre b' ∈ B → ∀ lam ∈ Icc (-a₁) a₁, ∀ e ∈ K₁,
        ∀ x ∈ closedBand φ.dim μ₁, ∀ x' ∈ closedBand φ.dim μ₁, toBlock (k, n) x = toBlock b' x' →
          F.blockValue σ (fun _ => f n) (k, n) (lam, e) x = F.blockValue σ Ψ b' (lam, e) x')
  obtain ⟨f, hf⟩ : ∃ f : ℕ → (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y,
      ∀ m, ∀ᶠ k in atTop, Q m k (f k) := by
    have : Nonempty ((Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y) :=
      ⟨fun _ => PartialFamily.refl _ Y⟩
    refine exists_seq_forall_eventually (fun m m' k f hm hQ n => ⟨⟨(hQ n).1.1, (hQ n).1.2.1,
      (hQ n).1.2.2.1, fun p x => hWanti hm ((hQ n).1.2.2.2 p x)⟩, (hQ n).2⟩) fun m => ?_
    filter_upwards [h.exists_blockMoves hCE ha hK hKU hB hBF hσ hσs hσ1 hμ hμ₁ ha₁ hK₁ hK₁K
      (hW m)] with k hk
    have : Nonempty (PartialFamily (ℝ × E) Y) := ⟨PartialFamily.refl _ Y⟩
    choose! ψ hψ using hk
    refine ⟨fun n => if centre (k, n) ∈ B then ψ n else PartialFamily.refl _ Y, fun n => ?_⟩
    by_cases hn : centre (k, n) ∈ B
    · simp only [if_pos hn]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hψ n hn
      exact ⟨⟨h1, h2, h3, h4⟩, fun _ => ⟨h5, h6⟩⟩
    · simp only [if_neg hn]
      refine ⟨⟨PartialFamily.isMove_refl, fun _ _ => rfl, fun _ _ => rfl, fun p x => ?_⟩,
        fun hn' => absurd hn' hn⟩
      rw [BasicChart.read_eq F.mem_charts (x := ((p, x.1), x.2)) (y := x) rfl]
      exact subset_of_mem_nhdsSet (hW m) rfl
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 (hf 0)
  let Ψ' : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y := fun b =>
    if colour b = c ∧ k₂ ≤ b.1 then f b.1 b.2 else Ψ b
  have hnew : ∀ b, colour b = c → k₂ ≤ b.1 → Ψ' b = f b.1 b.2 := fun b h1 h2 => if_pos ⟨h1, h2⟩
  have hold : ∀ b, colour b ∈ C → Ψ' b = Ψ b := fun b hb =>
    if_neg fun (h' : colour b = c ∧ k₂ ≤ b.1) => hc (h'.1 ▸ hb)
  refine ⟨max k₀ k₂, Ψ', fun b => ?_, fun b => ?_, fun V hV => ?_, fun b => ?_,
    fun b hb hl hB₁ e he hst lam hlam => ?_, ?_⟩
  · simp only [Ψ']
    split_ifs with hcase
    exacts [(hk₂ _ hcase.2 _).1.1, h.isMove b]
  · simp only [Ψ']
    split_ifs with hcase
    exacts [(hk₂ _ hcase.2 _).1.2.1, h.support b]
  · obtain ⟨m, hm⟩ := hWgen V hV
    filter_upwards [hf m, h.small V hV, eventually_ge_atTop k₂] with k hk hkV hk₂' n p x
    simp only [Ψ']
    split_ifs with hcase
    · by_cases hx : x ∈ closedBand φ.dim (1 / 8)
      · exact hm x hx _ ((hk n).1.2.2.2 p x)
      · rw [BasicChart.read_eq F.mem_charts (x := ((p, x.1), x.2)) (y := x)
          ((hk n).1.2.1 (p, φ.map x) fun ⟨x₂, hx₂, he⟩ =>
            hx (band_subset_closedBand _ (hemb.injective he ▸ hx₂)))]
        exact subset_of_mem_nhdsSet hV rfl
    · exact hkV n p x
  · simp only [Ψ']
    split_ifs with hcase
    exacts [(hk₂ _ hcase.2 _).1.2.2.1, h.start b]
  · rw [Finset.card_insert_of_notMem hc] at hst
    rcases Finset.mem_insert.1 hb with hb' | hb'
    · rw [hnew b hb' (le_of_max_le_right hl)]
      exact ((hk₂ _ (le_of_max_le_right hl) b.2).2 hB₁).1 e he hst lam hlam
    · rw [hold b hb']
      have h0 := stillRadius_nonneg φ.dim C.card
      refine h.still b hb' (le_of_max_le_left hl) hB₁ e (interior_subset (hK₁K he)) (hst.mono ?_)
        lam ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
      rw [stillRadius_succ, sub_self, norm_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg _)
  · intro b b' hb hb' hl hl' hB₁ hB₁' lam hlam e he x hx x' hx' hxx
    have hle8 : closedBand φ.dim μ₁ ⊆ (closedBand φ.dim (1 / 8) : Set φ.Basic) :=
      (closedBand_subset_band (by linarith)).trans (band_subset_closedBand _)
    have hval : ∀ d, colour d ∈ C → ∀ z,
        F.blockValue σ Ψ' d (lam, e) z = F.blockValue σ Ψ d (lam, e) z := fun d hd z => by
      rw [blockValue, blockValue, hold d hd]
    have hval' : ∀ d, colour d = c → k₂ ≤ d.1 → ∀ z, F.blockValue σ Ψ' d (lam, e) z =
        F.blockValue σ (fun _ => f d.1 d.2) (d.1, d.2) (lam, e) z := fun d h1 h2 z => by
      rw [blockValue, blockValue, hnew d h1 h2]
    rcases Finset.mem_insert.1 hb with hb | hb <;> rcases Finset.mem_insert.1 hb' with hb' | hb'
    · obtain rfl := eq_of_colour_eq (hle8 hx) (hle8 hx') hxx (hb.trans hb'.symm)
      rw [toBlock_injective _ hxx]
    · rw [hval' b hb (le_of_max_le_right hl), hval b' hb']
      exact ((hk₂ _ (le_of_max_le_right hl) b.2).2 hB₁).2 b' hb' (le_of_max_le_left hl') hB₁'
        lam hlam e he x hx x' hx' hxx
    · rw [hval' b' hb' (le_of_max_le_right hl'), hval b hb]
      exact (((hk₂ _ (le_of_max_le_right hl') b'.2).2 hB₁').2 b hb (le_of_max_le_left hl) hB₁
        lam hlam e he x' hx' x hx hxx.symm).symm
    · rw [hval b hb, hval b' hb']
      exact h.agree b b' hb hb' (le_of_max_le_left hl) (le_of_max_le_left hl') hB₁ hB₁' lam
        ⟨by linarith [hlam.1], by linarith [hlam.2]⟩ e (interior_subset (hK₁K he)) x
        ((closedBand_subset_band hμ₁).trans (band_subset_closedBand _) hx) x'
        ((closedBand_subset_band hμ₁).trans (band_subset_closedBand _) hx') hxx

end IsPatchSystem

variable (F) [FiniteDimensional ℝ E]

/-- **Systems of patches exist** for every set of colours. -/
theorem exists_patchSystem (hCE : ControlledExtensionIn Y (φ.map '' {x | x.2 ≠ OpenCone.apex}))
    (hB : IsCompact B) (hBF : B ⊆ F.base) (hσ : ContDiff ℝ (⊤ : ℕ∞) σ)
    (hσs : HasCompactSupport σ) (hσ1 : ∀ z, |σ z| ≤ 1)
    (C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))) :
    ∀ μ a, μ < 1 / 16 → a < 3 → ∀ K, IsCompact K → K ⊆ F.params →
      ∃ k₀ Ψ, F.IsPatchSystem σ B C μ a K k₀ Ψ := by
  classical
  induction C using Finset.induction_on with
  | empty => exact fun μ a _ _ K _ _ => ⟨0, _, IsPatchSystem.refl F σ B μ a K 0⟩
  | insert c C hc ih =>
    intro μ a hμ ha K hK hKF
    obtain ⟨μ', hμ', hμ'16⟩ := exists_between hμ
    obtain ⟨a', ha', ha'3⟩ := exists_between ha
    obtain ⟨K', hK', hKK', hK'F⟩ := exists_compact_between hK F.isOpen_params hKF
    obtain ⟨k₀, Ψ, h⟩ := ih μ' a' hμ'16 ha'3 K' hK' hK'F
    exact h.exists_insert hCE ha'3.le hK' hK'F hB hBF hσ hσs hσ1 hμ'16.le hμ' ha' hK hKK' hc

end LocusFrame

end Topology
