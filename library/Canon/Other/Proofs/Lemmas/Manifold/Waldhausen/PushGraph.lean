import Canon.Other.Proofs.Lemmas.Knot.Tube.CoreStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Pushing a graph down in an open piece of a product

Where an open piece of `Y × ℝ` is an open subspace, the graph of a function is carried to the
graph of another one, equal to the first outside a compact set, and what is below the one to
what is below the other, by an isotopy that moves only points of a compact set of the piece on
lines on which the two differ: on each line the points near the first value are translated and the
others near the interval between the two values are moved linearly.

A set that lies below the first graph and one that lies above height zero then meet only where
they met before on lines that are not moved.

## Main results

* `Canon.exists_isotopy_pushGraph`
* `Canon.exists_isotopy_pushAcross`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

/-- The bump over `[a, b]` which is `1` on `[c, d]` and linear on the two sides. -/
private def bump (a c d b z : ℝ) : ℝ := max 0 (min 1 (min ((z - a) / (c - a)) ((b - z) / (b - d))))

private theorem bump_sub_mem {a c d b : ℝ} (hac : a < c) (hdb : d < b) {z w : ℝ} (h : z ≤ w) :
    bump a c d b w - bump a c d b z ∈ Icc (-((w - z) / (b - d))) ((w - z) / (c - a)) := by
  have h1 : 0 < c - a := by linarith
  have h2 : 0 < b - d := by linarith
  have hΔ : 0 ≤ (w - z) / (c - a) := div_nonneg (by linarith) h1.le
  have hΔ' : 0 ≤ (w - z) / (b - d) := div_nonneg (by linarith) h2.le
  have h3 : (w - a) / (c - a) = (z - a) / (c - a) + (w - z) / (c - a) := by
    rw [← add_div]; ring_nf
  have h4 : (b - z) / (b - d) = (b - w) / (b - d) + (w - z) / (b - d) := by
    rw [← add_div]; ring_nf
  simp only [bump, mem_Icc]
  constructor <;>
    grind

private theorem bump_eq_zero {a c d b z : ℝ} (hac : a < c) (hdb : d < b) (hz : z ∉ Icc a b) :
    bump a c d b z = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases not_and_or.1 hz with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h])
      (by linarith))
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h])
      (by linarith))

private theorem bump_middle {a c d b z : ℝ} (hac : a < c) (hdb : d < b) (hz : z ∈ Icc c d) :
    bump a c d b z = 1 := by
  rw [bump, min_eq_left (le_min ((one_le_div (by linarith)).2 (by linarith [hz.1]))
    ((one_le_div (by linarith)).2 (by linarith [hz.2]))), max_eq_right zero_le_one]

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y]

/-- In an open piece of `Y × ℝ` the graph of `φ` is carried to that of `φ'`, the points below the
first to those below the second and those near the first by translation, by an isotopy that keeps
every point outside the lines of a compact set on which the two differ. -/
theorem exists_isotopy_pushGraph {U : Set (Y × ℝ)} {j : U → X} (hj : IsOpenEmbedding j)
    {φ φ' : Y → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ') {δ : ℝ} (hδ : 0 < δ)
    {K : Set (Y × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hmem : ∀ y z, φ' y ≠ φ y → z ∈ Icc (min (φ' y) (φ y) - δ) (max (φ' y) (φ y) + δ) →
      (y, z) ∈ K) :
    ∃ ψ : X ≃ₜ X,
      IsIsotopicToIdRel (j '' {p | (p : Y × ℝ) ∈ K ∧ φ' p.1.1 ≠ φ p.1.1})ᶜ ψ ∧
      ∀ p : U, ∃ w : U, ψ (j p) = j w ∧ w.1.1 = p.1.1 ∧ (w.1.2 = φ' p.1.1 ↔ p.1.2 = φ p.1.1) ∧
        (w.1.2 ≤ φ' p.1.1 ↔ p.1.2 ≤ φ p.1.1) ∧
        (|p.1.2 - φ p.1.1| ≤ δ / 2 → w.1.2 = p.1.2 + (φ' p.1.1 - φ p.1.1)) := by
  classical
  let lo : Y → ℝ := fun y => min (φ' y) (φ y) - δ
  let hi : Y → ℝ := fun y => max (φ' y) (φ y) + δ
  let m : ℝ → Y × ℝ → ℝ := fun t q => q.2 + t * (φ' q.1 - φ q.1) *
    bump (lo q.1) (φ q.1 - δ / 2) (φ q.1 + δ / 2) (hi q.1) q.2
  have hlo : ∀ y, lo y < φ y - δ / 2 := fun y => by
    linarith [min_le_right (φ' y) (φ y)]
  have hhi : ∀ y, φ y + δ / 2 < hi y := fun y => by
    linarith [le_max_right (φ' y) (φ y)]
  let f : I × Y × ℝ → I × Y × ℝ := fun p => (p.1, p.2.1, m p.1 p.2)
  have hfc : Continuous f := by
    refine continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk ?_)
    show Continuous fun p : I × Y × ℝ => p.2.2 + (p.1 : ℝ) * (φ' p.2.1 - φ p.2.1) *
      max 0 (min 1 (min ((p.2.2 - lo p.2.1) / (φ p.2.1 - δ / 2 - lo p.2.1))
        ((hi p.2.1 - p.2.2) / (hi p.2.1 - (φ p.2.1 + δ / 2)))))
    have h1 : ∀ p : I × Y × ℝ, φ p.2.1 - δ / 2 - lo p.2.1 ≠ 0 := fun p =>
      (sub_pos.2 (hlo p.2.1)).ne'
    have h2 : ∀ p : I × Y × ℝ, hi p.2.1 - (φ p.2.1 + δ / 2) ≠ 0 := fun p =>
      (sub_pos.2 (hhi p.2.1)).ne'
    exact (continuous_snd.comp continuous_snd).add (((continuous_subtype_val.comp
      continuous_fst).mul (by fun_prop)).mul (continuous_const.max (continuous_const.min
        ((Continuous.div (by fun_prop) (by fun_prop) h1).min
          (Continuous.div (by fun_prop) (by fun_prop) h2)))))
  -- the map is monotone on the lines and fixes what is outside the intervals
  have hmono : ∀ (t : I) y, StrictMono fun z => m t (y, z) := fun t y z w hzw => by
    obtain ⟨h1, h2⟩ := bump_sub_mem (hlo y) (hhi y) hzw.le
    have hl := sub_pos.2 (hlo y)
    have hr := sub_pos.2 (hhi y)
    simp only [m]
    rcases le_total (φ' y) (φ y) with hd | hd
    · have hc : (t : ℝ) * (φ y - φ' y) < φ y - δ / 2 - lo y := by
        have := mul_le_of_le_one_left (sub_nonneg.2 hd) t.2.2
        simp only [lo, min_eq_left hd]
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg t.2.1 (sub_nonneg.2 hd))
      have h4 : (t : ℝ) * (φ y - φ' y) * ((w - z) / (φ y - δ / 2 - lo y)) < w - z := by
        rw [← mul_div_assoc, div_lt_iff₀ hl, mul_comm (w - z)]
        exact mul_lt_mul_of_pos_right hc (sub_pos.2 hzw)
      nlinarith
    · have hc : (t : ℝ) * (φ' y - φ y) < hi y - (φ y + δ / 2) := by
        have := mul_le_of_le_one_left (sub_nonneg.2 hd) t.2.2
        simp only [hi, max_eq_left hd]
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg t.2.1 (sub_nonneg.2 hd))
      have h4 : (t : ℝ) * (φ' y - φ y) * ((w - z) / (hi y - (φ y + δ / 2))) < w - z := by
        rw [← mul_div_assoc, div_lt_iff₀ hr, mul_comm (w - z)]
        exact mul_lt_mul_of_pos_right hc (sub_pos.2 hzw)
      nlinarith
  have hout : ∀ t : I, ∀ q : Y × ℝ, q ∉ K → m t q = q.2 := fun t q hq => by
    by_cases hy : φ' q.1 = φ q.1
    · simp [m, hy]
    · simp [m, bump_eq_zero (hlo q.1) (hhi q.1) fun h => hq (hmem q.1 q.2 hy h)]
  have hfix : ∀ p : I × Y × ℝ, p.2 ∉ K → f p = p := fun p hp => by simp [f, hout p.1 p.2 hp]
  have hfb : Bijective f := by
    refine ⟨fun ⟨t, y, z⟩ ⟨t', y', z'⟩ e => ?_, fun ⟨t, y, w⟩ => ?_⟩
    · simp only [f, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      rw [(hmono t y).injective e]
    · have hcm : Continuous fun z => m t (y, z) :=
        (continuous_snd.comp continuous_snd).comp (hfc.comp (f := fun z : ℝ => (t, y, z))
          (by fun_prop))
      set a := min w (lo y) - 1
      set b := max w (hi y) + 1
      have hab : a ≤ b := by linarith [min_le_left w (lo y), le_max_left w (hi y)]
      have hy : ∀ z, z ∉ Icc (lo y) (hi y) → m t (y, z) = z := fun z hz => by
        simp [m, bump_eq_zero (hlo y) (hhi y) hz]
      obtain ⟨z, -, hz⟩ := intermediate_value_Icc hab hcm.continuousOn
        (show w ∈ Icc (m t (y, a)) (m t (y, b)) by
          rw [hy a fun h => by linarith [h.1, min_le_right w (lo y)],
            hy b fun h => by linarith [h.2, le_max_right w (hi y)]]
          exact ⟨by linarith [min_le_left w (lo y)], by linarith [le_max_left w (hi y)]⟩)
      exact ⟨(t, y, z), by simp [f, hz]⟩
  have hIK : IsCompact ((univ : Set I) ×ˢ K) := isCompact_univ.prod hK
  obtain ⟨r, hr⟩ := SolidTorus.exists_homeomorph_of_bijective hfc hfb hIK
    fun p hp => hfix p fun h => hp ⟨mem_univ _, h⟩
  have hmemK : ∀ p : I × Y × ℝ, p.2 ∈ U ↔ (f p).2 ∈ U := fun p => by
    by_cases h : (f p).2 ∈ K
    · refine iff_of_true (hKU ?_) (hKU h)
      by_contra hp
      exact hp (hfix p hp ▸ h)
    · rw [hfb.injective (hfix (f p) h)]
  let e : I × U ≃ₜ {p : I × Y × ℝ // p.2 ∈ U} :=
    { toFun := fun p => ⟨(p.1, p.2), p.2.2⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let rU : I × U ≃ₜ I × U :=
    (e.trans (r.subtype fun p => by rw [hr]; exact hmemK p)).trans e.symm
  have hrU : ∀ p : I × U, ((rU p).1, ((rU p).2 : Y × ℝ)) = f (p.1, p.2) := fun p => congrFun hr _
  have hKsub : IsCompact (Subtype.val ⁻¹' K : Set U) :=
    Subtype.isCompact_iff.2 (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKU])
  obtain ⟨Ψ, hΨ, hΨfix⟩ := exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hj) rU
    (isCompact_univ.prod hKsub) fun p hp => by
      have h := (hrU p).trans (hfix (p.1, p.2) fun h => hp ⟨mem_univ _, h⟩)
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
      exact Prod.ext h1 (Subtype.ext h2)
  have hΨj : ∀ s p, Ψ (s, j p) = (s, j (rU (s, p)).2) := fun s p => by
    have h1 : (rU (s, p)).1 = s := congrArg Prod.fst (hrU (s, p))
    exact (hΨ (s, p)).trans (Prod.ext h1 rfl)
  have hΨK : ∀ s, ∀ x ∉ j '' (Subtype.val ⁻¹' K), Ψ (s, x) = (s, x) := fun s x hx => by
    refine hΨfix _ ?_
    rintro ⟨⟨s', p⟩, ⟨-, hp⟩, he⟩
    exact hx ⟨p, hp, congrArg Prod.snd he⟩
  have hΨkeep : ∀ s, ∀ x ∉ j '' {p : U | (p : Y × ℝ) ∈ K ∧ φ' p.1.1 ≠ φ p.1.1},
      Ψ (s, x) = (s, x) := fun s x hx => by
    by_cases hxK : x ∈ j '' (Subtype.val ⁻¹' K)
    · obtain ⟨p, hp, rfl⟩ := hxK
      have hy : φ' p.1.1 = φ p.1.1 := by
        by_contra h
        exact hx ⟨p, ⟨hp, h⟩, rfl⟩
      refine (hΨj s p).trans (congrArg (fun q => (s, j q)) (Subtype.ext ?_))
      exact (congrArg Prod.snd (hrU (s, p))).trans (by simp [f, m, hy])
    · exact hΨK s x hxK
  have hΨfst : ∀ p, (Ψ p).1 = p.1 := fun ⟨s, x⟩ => by
    by_cases hx : x ∈ j '' (Subtype.val ⁻¹' K)
    · obtain ⟨p, -, rfl⟩ := hx
      rw [hΨj]
    · rw [hΨK s x hx]
  have hfst' : ∀ p, (Ψ.symm p).1 = p.1 := fun p => by
    rw [← hΨfst (Ψ.symm p), Ψ.apply_symm_apply]
  let ψ : X ≃ₜ X :=
    { toFun := fun x => (Ψ (1, x)).2
      invFun := fun x => (Ψ.symm (1, x)).2
      left_inv := fun x => by
        show (Ψ.symm (1, (Ψ (1, x)).2)).2 = x
        rw [show ((1 : I), (Ψ (1, x)).2) = Ψ (1, x) from Prod.ext (hΨfst (1, x)).symm rfl,
          Ψ.symm_apply_apply]
      right_inv := fun x => by
        show (Ψ (1, (Ψ.symm (1, x)).2)).2 = x
        rw [show ((1 : I), (Ψ.symm (1, x)).2) = Ψ.symm (1, x) from
          Prod.ext (hfst' (1, x)).symm rfl, Ψ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨ψ, ⟨Ψ, hΨfst, fun x => ?_, fun x => Prod.ext (hΨfst _) rfl, hΨkeep⟩, fun p => ?_⟩
  · by_cases hx : x ∈ j '' (Subtype.val ⁻¹' K)
    · obtain ⟨p, -, rfl⟩ := hx
      refine (hΨj 0 p).trans (congrArg (fun q => ((0 : I), j q)) (Subtype.ext ?_))
      exact (congrArg Prod.snd (hrU (0, p))).trans (by simp [f, m])
    · exact hΨK 0 x hx
  · refine ⟨(rU (1, p)).2, congrArg Prod.snd (hΨj 1 p), ?_⟩
    have hpq : ((rU (1, p)).2 : Y × ℝ) = (p.1.1, m 1 p.1) := congrArg Prod.snd (hrU (1, p))
    have hm : m 1 (p.1.1, φ p.1.1) = φ' p.1.1 := by
      simp [m, bump_middle (hlo p.1.1) (hhi p.1.1)
        (show φ p.1.1 ∈ Icc (φ p.1.1 - δ / 2) (φ p.1.1 + δ / 2) by constructor <;> linarith)]
    rw [hpq]
    refine ⟨rfl, ?_, ?_, fun h => ?_⟩
    · rw [← hm]
      exact (hmono 1 p.1.1).injective.eq_iff
    · rw [← hm]
      exact (hmono 1 p.1.1).le_iff_le
    · obtain ⟨h1, h2⟩ := abs_le.1 h
      simp [m, bump_middle (hlo p.1.1) (hhi p.1.1)
        (show p.1.2 ∈ Icc (φ p.1.1 - δ / 2) (φ p.1.1 + δ / 2) by constructor <;> linarith)]

/-- If in an open piece of `Y × ℝ` the set `T` lies below the graph of `φ` and `S` above height
zero, and `φ'` is negative where it differs from `φ`, then an isotopy of compact support in the
piece carries `T` to a set that meets `S` only in the points off the lines that are moved. -/
theorem exists_isotopy_pushAcross {U : Set (Y × ℝ)} {j : U → X} (hj : IsOpenEmbedding j)
    {φ φ' : Y → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ') (hle : ∀ y, φ' y ≤ φ y) {δ : ℝ}
    (hδ : 0 < δ) {K : Set (Y × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hmem : ∀ y z, φ' y ≠ φ y → z ∈ Icc (φ' y - δ) (φ y + δ) → (y, z) ∈ K) {S T : Set X}
    (hT : ∀ p : U, j p ∈ T → p.1.2 ≤ φ p.1.1) (hS : ∀ p : U, j p ∈ S → 0 ≤ p.1.2)
    (hneg : ∀ p : U, φ' p.1.1 < 0 ∨ φ' p.1.1 = φ p.1.1) :
    ∃ ψ : X ≃ₜ X, IsIsotopicToIdRel (j '' (Subtype.val ⁻¹' K))ᶜ ψ ∧
      (∀ x ∉ j '' (Subtype.val ⁻¹' K), ψ x = x) ∧
      S ∩ ψ '' T = (S ∩ T) \ j '' {p | φ' p.1.1 ≠ φ p.1.1} := by
  obtain ⟨ψ, hψ, hψj⟩ := exists_isotopy_pushGraph hj hφ hφ' hδ hK hKU fun y z hne hz =>
    hmem y z hne (by rwa [min_eq_left (hle y), max_eq_right (hle y)] at hz)
  have hfix : ∀ x ∉ j '' {p : U | (p : Y × ℝ) ∈ K ∧ φ' p.1.1 ≠ φ p.1.1}, ψ x = x := by
    obtain ⟨F, -, -, hF1, hFA⟩ := hψ
    exact fun x hx => congrArg Prod.snd ((hF1 x).symm.trans (hFA 1 x hx))
  have hsub : j '' {p : U | (p : Y × ℝ) ∈ K ∧ φ' p.1.1 ≠ φ p.1.1} ⊆ j '' (Subtype.val ⁻¹' K) :=
    image_mono fun p hp => hp.1
  refine ⟨ψ, hψ.mono (compl_subset_compl.2 hsub), fun x hx => hfix x fun h => hx (hsub h), ?_⟩
  ext x
  by_cases hx : x ∈ j '' {p : U | φ' p.1.1 ≠ φ p.1.1}
  · refine iff_of_false ?_ fun h => h.2 hx
    obtain ⟨q, hq, rfl⟩ := hx
    rintro ⟨hqS, y, hyT, hy⟩
    obtain ⟨p, rfl⟩ : y ∈ range j := by
      by_contra hyr
      rw [hfix y fun h => hyr (image_subset_range _ _ h)] at hy
      exact hyr (hy ▸ mem_range_self q)
    obtain ⟨w, hw, hwy, -, hwle, -⟩ := hψj p
    obtain rfl : w = q := hj.injective (hw.symm.trans hy)
    rw [← hwy] at hwle
    linarith [hwle.2 (hwy ▸ hT p hyT), hS _ hqS, (hneg w).resolve_right hq]
  · rw [mem_sdiff, and_iff_left hx, mem_inter_iff, mem_inter_iff]
    refine and_congr_right fun _ => ?_
    rw [← ψ.injective.mem_set_image (s := T) (a := x),
      hfix x fun h => hx (image_mono (fun p hp => hp.2) h)]

end Canon

end
