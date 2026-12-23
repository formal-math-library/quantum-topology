/-
Thick discs with a given circle of a regular level as rim.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandCircle
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelMove
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.DiscCone
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ThickDisc

/-!
# Thick discs with a given rim

The middle of an open band of a regular level, null-homotopic in a side, is the rim of a thick
disc: the loop theorem gives one whose rim runs round the band, and a move of the level carries
that rim onto the middle.

## Main results

* `Manifold3.SeifertIsotopy.exists_thickDisc_of_band`
-/

open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **The middle of a band of a level, null in the side below, is the rim of a thick disc.** -/
theorem exists_thickDisc_of_band {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {t : ℝ}
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {e : Circle × ℝ → {x // h x = t}} (he : IsOpenEmbedding e) {g : C(Circle, ↥(h ⁻¹' Iic t))}
    (hg : ∀ z, (g z : M) = e (z, 0)) (hnull : g.Nullhomotopic) :
    ∃ d : ℂ × ℝ → M, IsOpenEmbedding d ∧ (∀ p, h (d p) = t ↔ ‖p.1‖ = 1) ∧
      (∀ p, h (d p) ≤ t ↔ ‖p.1‖ ≤ 1) ∧
      (range fun z : Circle => d ((z : ℂ), 0)) = range fun z => (e (z, 0) : M) := by
  obtain ⟨Θ, δ, hΘ, -, -⟩ := Thin.exists_isBandFlow hh hreg
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 he.isOpen_range
  set W : Set M := {x | h x = t → x ∈ O}
  have hW : IsOpen W := by
    rw [show W = {x | h x ≠ t} ∪ O by ext x; simp [W, imp_iff_not_or]]
    exact (isOpen_ne_fun hh.continuous continuous_const).union hO
  set H : M → ℝ := fun x => t - h x
  have hH0 : ∀ {x}, H x = 0 ↔ h x = t := fun {x} => by simp only [H]; constructor <;> intro <;> linarith
  have hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W := (contMDiff_const.sub hh).contMDiffOn
  have hHreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x _ hx hd => by
    refine hreg x (hH0.1 hx) ?_
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) H x 0 := by
      have := ((contMDiff_const.sub hh).mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3)
        𝓘(ℝ, ℝ) H x).hasMFDerivAt
      rwa [hd] at this
    have h3 := (hasMFDerivAt_const t x).sub h2
    rw [show (fun _ => t) - H = h from funext fun y => by simp [H]] at h3
    rw [h3.mfderiv]
    exact sub_zero _
  have hmem : ∀ {x}, h x = t → x ∈ W → ∃ p, (e p : M) = x := fun {x} hx hxW => by
    have : (⟨x, hx⟩ : {x // h x = t}) ∈ range e := hOe ▸ (hxW hx : _)
    obtain ⟨p, hp⟩ := this
    exact ⟨p, congrArg Subtype.val hp⟩
  have heW : ∀ p, (e p : M) ∈ W ∧ H (e p) = 0 := fun p =>
    ⟨fun _ => (hOe.symm ▸ mem_range_self p : e p ∈ Subtype.val ⁻¹' O), hH0.2 (e p).2⟩
  -- the disc of the null homotopy, pushed off the level
  obtain ⟨G, hG⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hnull
  let retr : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _⟩
  have hretr : Continuous retr := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.max continuous_norm).inv₀
      fun z => (lt_max_of_lt_left one_pos).ne').smul continuous_id
  let drop : ℂ → ℝ := fun z =>
    max 0 (min (δ / 2) (1 - ‖z‖)) * max 0 (1 - (t - h (G (retr z))) / δ)
  let F₀ : ℂ → M := fun z => Θ (-drop z) (G (retr z))
  have hGc : Continuous fun z => (G (retr z) : M) :=
    continuous_subtype_val.comp (G.continuous.comp hretr)
  have hF₀ : Continuous F₀ := by
    refine hΘ.continuous.comp (Continuous.prodMk ?_ hGc)
    exact ((continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))).mul
      (continuous_const.max (continuous_const.sub
        ((continuous_const.sub (hh.continuous.comp hGc)).div_const δ)))).neg
  have hretr1 : ∀ z : Circle, retr (z : ℂ) = Circle.toClosedBall z := fun z =>
    Subtype.ext (by
      show (max 1 ‖(z : ℂ)‖)⁻¹ • (z : ℂ) = (z : ℂ)
      rw [Circle.norm_coe, max_self, inv_one, one_smul])
  have hF₀h : ∀ z, ‖z‖ ≤ 1 → F₀ z ∈ W ∧ 0 ≤ H (F₀ z) := fun z hz => by
    have hδ := hΘ.pos
    have hle : h (G (retr z)) ≤ t := (G (retr z)).2
    set v := t - h (G (retr z)) with hv
    set s := max 0 (min (δ / 2) (1 - ‖z‖)) with hs
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ δ / 2 := max_le (by linarith) (min_le_left _ _)
    rcases le_total δ v with hv' | hv'
    · have : drop z = 0 := by
        show s * max 0 (1 - v / δ) = 0
        rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 hv')), mul_zero]
      have he : F₀ z = G (retr z) := by simp [F₀, this, hΘ.map_zero]
      rw [he]
      exact ⟨fun h0 => absurd h0 (by linarith), by simp [H, hle]⟩
    · set c := max 0 (1 - v / δ) with hc
      have hc1 : c = 1 - v / δ := max_eq_right (sub_nonneg.2 ((div_le_one hδ).2 hv'))
      have hvd : v / δ * δ = v := div_mul_cancel₀ v hδ.ne'
      have hc0 : 0 ≤ c := le_max_left _ _
      have hv0 : 0 ≤ v := by simp only [hv]; linarith
      have hbound : v + s * c ≤ δ := by
        nlinarith [mul_le_mul_of_nonneg_right hs1 hc0, div_nonneg hv0 hδ.le]
      have hh' : h (F₀ z) = h (G (retr z)) + -(s * c) := hΘ.height _ _
        (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith [mul_nonneg hs0 hc0]⟩)
      refine ⟨fun h0 => ?_, by simp only [H]; linarith [mul_nonneg hs0 hc0]⟩
      have hsc : s * c = 0 := by linarith [mul_nonneg hs0 hc0]
      have he : F₀ z = G (retr z) := by
        show Θ (-(s * c)) _ = _
        rw [hsc, neg_zero, hΘ.map_zero]
      have hvz : v = 0 := by linarith
      have hs' : s = 0 := by
        rw [hc1, hvz, zero_div, sub_zero, mul_one] at hsc
        exact hsc
      have hz1 : ‖z‖ = 1 := by
        by_contra hne
        have : 0 < s := lt_max_of_lt_right
          (lt_min (by linarith) (by linarith [lt_of_le_of_ne hz hne]))
        linarith
      obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, rfl⟩
      rw [he, hretr1, hG, hg]
      exact (heW _).1 (e _).2
  have hrim : ∀ z : Circle, F₀ z = e (z, 0) := fun z => by
    have hd : drop z = 0 := by simp [drop, Circle.norm_coe]
    show Θ (-drop z) _ = _
    rw [hd, neg_zero, hΘ.map_zero, hretr1, hG, hg]
  set ρ := Complex.orthonormalBasisOneI.repr
  let toC : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
    ρ.symm.toHomeomorph.subtype fun x => by
      change x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ ρ.symm x ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, ρ.symm.norm_map]
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}) :=
    ⟨fun p => ⟨e (toC p, 0), heW _⟩,
      (continuous_subtype_val.comp (he.continuous.comp (toC.continuous.prodMk
        continuous_const))).subtype_mk _⟩
  let ι : C({x // x ∈ W ∧ H x = 0}, Circle × ℝ) :=
    ⟨fun x => he.isEmbedding.toHomeomorph.symm ⟨⟨x, hH0.1 x.2.2⟩, by
      obtain ⟨p, hp⟩ := hmem (hH0.1 x.2.2) x.2.1
      exact ⟨p, Subtype.ext hp⟩⟩,
      he.isEmbedding.toHomeomorph.symm.continuous.comp (by fun_prop)⟩
  have hι : ∀ x, (e (ι x) : M) = x := fun x => by
    show ((e (he.isEmbedding.toHomeomorph.symm _) : {x // h x = t}) : M) = x
    rw [← he.isEmbedding.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
  have hnn : ¬((ContinuousMap.fst.comp ι).comp γ).Nullhomotopic := fun hn => by
    refine Circle.not_nullhomotopic_id ?_
    have := hn.comp_left (toC.symm : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    convert this using 1
    ext z
    have h1 : ι (γ (toC.symm z)) = (z, 0) := he.injective (Subtype.ext ((hι _).trans
      (by show (e (toC (toC.symm z), 0) : M) = e (z, 0); rw [toC.apply_symm_apply])))
    show (z : ℂ) = ((ι (γ (toC.symm z))).1 : Circle)
    rw [h1]
  obtain ⟨d, rim, hd, -, hdH, hdle, hrimd, hrimn⟩ := Canon.exists_thickDisc hW hH hHreg
    (F := fun p => F₀ (ρ.symm p)) (hF₀.comp ρ.symm.continuous).continuousOn
    (fun p hp => hF₀h _ (by rw [ρ.symm.norm_map]; exact mem_closedBall_zero_iff.1 hp))
    γ (fun p => by
      show (e (toC p, 0) : M) = F₀ (ρ.symm p)
      rw [← hrim]
      rfl) (ContinuousMap.fst.comp ι) hnn
  -- the rim onto the middle of the band
  let δ' : C(Circle, {x // h x = t}) :=
    ⟨fun z => ⟨d ((z : ℂ), 0), hH0.1 ((hdH _).2 (Circle.norm_coe z))⟩, by
      refine Continuous.subtype_mk (hd.continuous.comp ?_) _; fun_prop⟩
  have : CompactSpace {x // h x = t} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hh.continuous continuous_const).isCompact
  obtain ⟨K, hK, hK0, hK1⟩ := exists_isotopy_band_middle he
    (δ := δ') (fun z z' hz => by
      have := hd.injective (congrArg Subtype.val hz)
      exact Circle.coe_injective (congrArg Prod.fst this))
    (w := ι.comp rim) (fun z => Subtype.ext ((hι (rim z)).trans (hrimd z))) hrimn
  obtain ⟨k, -, hkh, -, hk1⟩ :=
    exists_isotopicThrough_extend_level hh.continuous hΘ K hK hK0
  refine ⟨k ∘ d, k.isOpenEmbedding.comp hd, fun p => by
    rw [comp_apply, hkh, ← hH0, hdH], fun p => by
    rw [comp_apply, hkh, ← hdle p]
    simp only [H]
    constructor <;> intro <;> linarith, ?_⟩
  have hval : ∀ z : Circle, (k ∘ d) ((z : ℂ), 0) = K 1 (δ' z) := fun z =>
    hk1 _ (δ' z).2
  simp only [hval]
  rw [show (range fun z => (K 1 (δ' z) : M)) = Subtype.val '' (K 1 '' range δ') by
    rw [← range_comp, ← range_comp]; rfl, hK1, ← range_comp]
  rfl

end Manifold3.SeifertIsotopy

end
