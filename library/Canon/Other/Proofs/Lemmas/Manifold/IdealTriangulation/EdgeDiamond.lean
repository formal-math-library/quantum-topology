import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.QuadChart
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideProgress
import Mathlib.Analysis.Complex.Basic

/-!
# The diamond chart of an edge star

The two closed sectors along an interior edge, possibly of one face, glue to a continuous map of
the closed diamond `|x| + |y| ≤ 1`: the diameter runs along the edge, the upper half is the sector
of a chosen side and the apices go to the barycentres. The open diamond goes injectively onto the
star of the edge and the rest of the diamond off it.
-/

noncomputable section

open Set Topology

namespace Canon

/-- The closed diamond `|x| + |y| ≤ 1` of the plane. -/
def diamond : Set ℂ := {z | |z.re| + |z.im| ≤ 1}

/-- The open diamond `|x| + |y| < 1` of the plane. -/
def openDiamond : Set ℂ := {z | |z.re| + |z.im| < 1}

/-- The diamond is convex. -/
lemma convex_diamond : Convex ℝ diamond := by
  intro z hz w hw a b ha hb hab
  simp only [diamond, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hz hw ⊢
  have h₁ := abs_add_le (a * z.re) (b * w.re)
  have h₂ := abs_add_le (a * z.im) (b * w.im)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h₁ h₂
  nlinarith [mul_le_mul_of_nonneg_left hz ha, mul_le_mul_of_nonneg_left hw hb]

/-- The diamond is compact. -/
lemma isCompact_diamond : IsCompact diamond :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz =>
      mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans hz))

/-- The interior of the diamond is the open diamond. -/
lemma interior_diamond : interior diamond = openDiamond := by
  refine Subset.antisymm (fun z hz => ?_)
    (interior_maximal (fun z (hz : |z.re| + |z.im| < 1) => show |z.re| + |z.im| ≤ 1 from hz.le)
      (isOpen_lt (by fun_prop) continuous_const))
  have hzd : z ∈ diamond := interior_subset hz
  refine lt_of_le_of_ne (α := ℝ) hzd fun e => ?_
  have hc : Continuous fun t : ℝ => (t : ℂ) * z := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ) * z ∈ interior diamond :=
    (hc.tendsto 1).eventually (by simpa using isOpen_interior.mem_nhds hz)
  obtain ⟨t, ht, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ))).exists
  have h := interior_subset ht
  simp only [diamond, mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul] at h
  rw [abs_of_pos (one_pos.trans (show (1 : ℝ) < t from ht1))] at h
  nlinarith [show (1 : ℝ) < t from ht1]

/-- The interior of the diamond is not empty. -/
lemma interior_diamond_nonempty : (interior diamond).Nonempty :=
  ⟨0, by simp [interior_diamond, openDiamond]⟩

/-- The barycentre of the standard triangle. -/
def stdTriangleBary : EuclideanSpace ℝ (Fin 2) := stdTriangleCombo fun _ => (3 : ℝ)⁻¹

/-- The point of the closed sector along the side `k` above the point at `θ` of the position
`x / (1 - τ)`, scaled from `[-1, 1]` to the unit interval, at height `τ` towards the barycentre. -/
def diamondPoint (k : Fin 3) (θ : ℝ → ℝ) (x τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - τ) • stdTriangleVertex k + τ • stdTriangleBary +
    ((1 - τ) * θ (projIcc 0 1 zero_le_one ((1 + x / (1 - τ)) / 2))) •
      (stdTriangleVertex (k + 1) - stdTriangleVertex k)

/-- The position inside the unit interval of a point below the upper edges of the diamond. -/
lemma half_mem_Icc {x τ : ℝ} (h : |x| + τ ≤ 1) :
    (1 + x / (1 - τ)) / 2 ∈ Icc (0 : ℝ) 1 := by
  have hx := abs_le.1 (show |x / (1 - τ)| ≤ 1 by
    rw [abs_div]
    refine div_le_one_of_le₀ ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith [abs_nonneg x] : (0 : ℝ) ≤ 1 - τ)]
    linarith)
  constructor <;> linarith [hx.1, hx.2]

/-- The coordinates of a point of a sector written by position and height. -/
lemma stdTriangleCoord_diamondPoint (k : Fin 3) {θ : ℝ → ℝ} {x τ u : ℝ}
    (hu : θ (projIcc 0 1 zero_le_one ((1 + x / (1 - τ)) / 2)) = u) :
    stdTriangleCoord k (diamondPoint k θ x τ) = (1 - τ) * (1 - u) + τ / 3 ∧
      stdTriangleCoord (k + 1) (diamondPoint k θ x τ) = (1 - τ) * u + τ / 3 ∧
      stdTriangleCoord (k + 2) (diamondPoint k θ x τ) = τ / 3 := by
  rw [diamondPoint, hu]
  fin_cases k <;>
    simp [stdTriangleCoord, stdTriangleBary, stdTriangleCombo, stdTriangleVertex, Fin.add_def,
      PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- On the diameter the point is on the side. -/
lemma diamondPoint_zero (k : Fin 3) {θ : ℝ → ℝ} {x : ℝ} (hx : |x| ≤ 1) :
    diamondPoint k θ x 0 = sidePath k (θ ((1 + x) / 2)) := by
  have hu : (1 + x / (1 - 0)) / 2 ∈ Icc (0 : ℝ) 1 := half_mem_Icc (by linarith)
  rw [diamondPoint, projIcc_of_mem _ hu]
  simp only [sub_zero, div_one, sidePath]
  module

/-- The map to a sector is continuous. -/
lemma continuous_diamondPoint (k : Fin 3) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 1))
    (hθm : MapsTo θ (Icc 0 1) (Icc 0 1)) :
    Continuous fun p : ℝ × ℝ => diamondPoint k θ p.1 p.2 := by
  set r : ℝ → ℝ := fun y => θ (projIcc 0 1 zero_le_one ((1 + y) / 2))
  have hr : Continuous r := hθ.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))) fun y => Subtype.mem _
  have hM : ∀ y, |r y| ≤ 1 := fun y => by
    obtain ⟨a, b⟩ := hθm (projIcc (0 : ℝ) 1 zero_le_one ((1 + y) / 2)).2
    exact abs_le.2 ⟨by linarith, b⟩
  have h : Continuous fun p : ℝ × ℝ => (1 - p.2) * r (p.1 / (1 - p.2)) :=
    (continuous_mul_apply_div hr hM).comp
      ((continuous_const.sub continuous_snd).prodMk continuous_fst)
  exact (((continuous_const.sub continuous_snd).smul continuous_const).add
    (continuous_snd.smul continuous_const)).add (h.smul continuous_const)

section Sector

variable (k : Fin 3) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 1))
  (hθb : BijOn θ (Icc 0 1) (Icc 0 1)) (hθe : θ 0 = 0 ∧ θ 1 = 1 ∨ θ 0 = 1 ∧ θ 1 = 0)

include hθb in
/-- The upper half of the diamond goes into the closed sector. -/
lemma diamondPoint_mem_closedSector {x τ : ℝ} (h : |x| + τ ≤ 1) (hτ : 0 ≤ τ) :
    diamondPoint k θ x τ ∈ stdTriangleClosedSector k := by
  obtain ⟨a, b⟩ := hθb.mapsTo (projIcc (0 : ℝ) 1 zero_le_one ((1 + x / (1 - τ)) / 2)).2
  obtain ⟨c₀, c₁, c₂⟩ := stdTriangleCoord_diamondPoint k (θ := θ) (x := x) (τ := τ) rfl
  have hτ1 : τ ≤ 1 := by linarith [abs_nonneg x]
  refine ⟨mem_stdTriangle_iff_coord.2 fun j => ?_, ?_, ?_⟩
  · rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl
      <;> nlinarith
  · rw [c₀, c₂]; nlinarith
  · rw [c₁, c₂]; nlinarith

include hθb hθe in
/-- Strictly inside the upper half the point is in the open sector, and on the upper edges it is
in no open sector. -/
lemma diamondPoint_mem_sector_iff {x τ : ℝ} (h : |x| + τ ≤ 1) (hτ : 0 < τ) :
    diamondPoint k θ x τ ∈ stdTriangleSector k ↔ |x| + τ < 1 := by
  obtain ⟨c₀, c₁, c₂⟩ := stdTriangleCoord_diamondPoint k (θ := θ) (x := x) (τ := τ) rfl
  have hI := half_mem_Icc h
  rw [projIcc_of_mem _ hI] at c₀ c₁
  simp only at c₀ c₁
  obtain ⟨a, b⟩ := hθb.mapsTo hI
  set u := θ ((1 + x / (1 - τ)) / 2) with hu
  constructor
  · rintro ⟨-, h₀, h₁⟩
    rw [c₂, c₀] at h₀
    rw [c₂, c₁] at h₁
    refine h.lt_of_ne fun e => ?_
    have hτ1 : τ < 1 := by nlinarith [abs_nonneg x]
    have hx : x / (1 - τ) = 1 ∨ x / (1 - τ) = -1 := by
      have : |x / (1 - τ)| = 1 := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - τ), div_eq_one_iff_eq (by linarith)]
        linarith
      exact abs_eq (zero_le_one' ℝ) |>.1 this
    have hu' : u = 0 ∨ u = 1 := by
      rcases hx with hx | hx <;> rw [hu, hx] <;> norm_num <;>
        rcases hθe with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> simp [e0, e1]
    rcases hu' with e' | e' <;> rw [e'] at h₀ h₁ <;> linarith
  · intro hlt
    have hτ1 : τ < 1 := by linarith [abs_nonneg x]
    have hne : u ≠ 0 ∧ u ≠ 1 := by
      have key : ∀ t ∈ Icc (0 : ℝ) 1, θ t = u → t = (1 + x / (1 - τ)) / 2 :=
        fun t ht e => hθb.injOn ht hI e
      have hx := abs_lt.1 (show |x / (1 - τ)| < 1 by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - τ), div_lt_one (by linarith)]
        linarith)
      have k0 := key 0 (left_mem_Icc.2 zero_le_one)
      have k1 := key 1 (right_mem_Icc.2 zero_le_one)
      constructor <;> intro e <;> rcases hθe with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · linarith [k0 (e0.trans e.symm), hx.1]
      · linarith [k1 (e1.trans e.symm), hx.2]
      · linarith [k1 (e1.trans e.symm), hx.2]
      · linarith [k0 (e0.trans e.symm), hx.1]
    have hu0 : 0 < u := lt_of_le_of_ne a hne.1.symm
    have hu1 : u < 1 := lt_of_le_of_ne b hne.2
    refine ⟨mem_stdTriangleInterior_iff_coord.2 fun j => ?_, ?_, ?_⟩
    · rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl
        <;> nlinarith
    · rw [c₀, c₂]; nlinarith
    · rw [c₁, c₂]; nlinarith

include hθb in
/-- Different points of the upper half go to different points, apart from the apex. -/
lemma diamondPoint_inj {x τ x' τ' : ℝ} (h : |x| + τ < 1) (h' : |x'| + τ' < 1)
    (e : diamondPoint k θ x τ = diamondPoint k θ x' τ') : x = x' ∧ τ = τ' := by
  obtain ⟨-, c₁, c₂⟩ := stdTriangleCoord_diamondPoint k (θ := θ) (x := x) (τ := τ) rfl
  obtain ⟨-, d₁, d₂⟩ := stdTriangleCoord_diamondPoint k (θ := θ) (x := x') (τ := τ') rfl
  rw [e] at c₁ c₂
  obtain rfl : τ = τ' := by linarith
  have hτ1 : τ < 1 := by linarith [abs_nonneg x]
  have h₁ := half_mem_Icc h.le
  have h₂ := half_mem_Icc h'.le
  rw [projIcc_of_mem _ h₁] at c₁
  rw [projIcc_of_mem _ h₂] at d₁
  simp only at c₁ d₁
  have := hθb.injOn h₁ h₂ (mul_left_cancel₀ (by linarith : (1 : ℝ) - τ ≠ 0) (by linarith))
  refine ⟨?_, rfl⟩
  have hd : x / (1 - τ) = x' / (1 - τ) := by linarith
  exact (div_left_inj' (by linarith : (1 : ℝ) - τ ≠ 0)).1 hd

include hθb in
/-- The upper half of the diamond fills the closed sector. -/
lemma exists_diamondPoint_eq {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangleClosedSector k) :
    ∃ x τ, |x| + τ ≤ 1 ∧ 0 ≤ τ ∧ diamondPoint k θ x τ = z := by
  obtain ⟨ht, h₀, h₁⟩ := hz
  have hm := (mem_stdTriangle_iff_coord.1 ht) (k + 2)
  have hsum : stdTriangleCoord k z + stdTriangleCoord (k + 1) z + stdTriangleCoord (k + 2) z =
      1 := by
    have := sum_stdTriangleCoord z
    fin_cases k <;> simp [Fin.add_def] at * <;> linarith
  set τ := 3 * stdTriangleCoord (k + 2) z with hτ
  have hτ1 : τ ≤ 1 := by linarith
  have eqn : ∀ x, (∀ u, θ (projIcc 0 1 zero_le_one ((1 + x / (1 - τ)) / 2)) = u →
      (1 - τ) * u + τ / 3 = stdTriangleCoord (k + 1) z) → diamondPoint k θ x τ = z := by
    intro x hx
    obtain ⟨c₀, c₁, c₂⟩ := stdTriangleCoord_diamondPoint k (θ := θ) (x := x) (τ := τ) rfl
    rw [hx _ rfl] at c₁
    have := hx _ rfl
    refine eq_of_stdTriangleCoord_eq fun j => ?_
    rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl
      <;> linarith
  rcases hτ1.eq_or_lt with h1 | h1
  · exact ⟨0, τ, by simp [h1], by linarith, eqn 0 fun u _ => by rw [h1]; linarith⟩
  obtain ⟨t, htI, het⟩ := hθb.surjOn (show
    (stdTriangleCoord (k + 1) z - τ / 3) / (1 - τ) ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩)
  refine ⟨(1 - τ) * (2 * t - 1), τ, ?_, by linarith, eqn _ fun u hu => ?_⟩
  · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - τ)]
    have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [htI.1], by linarith [htI.2]⟩
    nlinarith
  · have e : (1 + (1 - τ) * (2 * t - 1) / (1 - τ)) / 2 = t := by
      rw [mul_div_cancel_left₀ _ (by linarith : (1 : ℝ) - τ ≠ 0)]; ring
    rw [e, projIcc_of_mem _ htI] at hu
    simp only at hu
    rw [← hu, het, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - τ ≠ 0)]
    ring

end Sector

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- An interior edge along the side `k` of the face `f` has a diamond chart: the diameter runs
along the edge, the upper half is the sector of this side, and the open diamond goes injectively
onto the star of the edge, the rest of the diamond off it. -/
theorem exists_edgeDiamond {f : Fin T.numFaces} {k : Fin 3}
    (hint : (T.edge (T.side f k)).IsInterior) :
    ∃ G : ℂ → S.carrier, ContinuousOn G diamond ∧ InjOn G openDiamond ∧
      G '' openDiamond = T.edgeStar (T.side f k) ∧
      (∀ z ∈ diamond, z ∉ openDiamond → G z ∉ T.edgeStar (T.side f k)) ∧
      ∀ z ∈ diamond, 0 ≤ z.im → G z = T.face f (diamondPoint k id z.re z.im) := by
  classical
  obtain ⟨⟨g, l⟩, hgl, hne⟩ := Set.exists_ne_of_one_lt_ncard
    (s := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = T.side f k})
    (by rw [T.ncard_interior _ hint]; norm_num) (f, k)
  change T.side g l = T.side f k at hgl
  obtain ⟨b, θ, hθc, hθm, hθ₀, hθ₁, hseam⟩ := T.exists_seam hgl
  set θ' : ℝ → ℝ := fun u => θ (if b then u else 1 - u) with hθ'
  have hflip : BijOn (fun u : ℝ => if b then u else 1 - u) (Icc 0 1) (Icc 0 1) := by
    cases b
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩, fun u _ v _ e => by linarith,
        fun u hu => ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp⟩⟩
    · exact (bijOn_id (Icc (0 : ℝ) 1)).congr fun u _ => by simp
  have hθb : BijOn θ (Icc 0 1) (Icc 0 1) := by
    refine ⟨fun u hu => ⟨hθ₀ ▸ hθm.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1,
      hθ₁ ▸ hθm.monotoneOn hu (right_mem_Icc.2 zero_le_one) hu.2⟩, hθm.injOn, ?_⟩
    have := intermediate_value_Icc zero_le_one hθc
    rwa [hθ₀, hθ₁] at this
  have hθ'b : BijOn θ' (Icc 0 1) (Icc 0 1) := hθb.comp hflip
  have hθ'c : ContinuousOn θ' (Icc 0 1) :=
    hθc.comp (by cases b <;> simp <;> fun_prop) hflip.mapsTo
  have hθ'e : θ' 0 = 0 ∧ θ' 1 = 1 ∨ θ' 0 = 1 ∧ θ' 1 = 0 := by
    cases b <;> simp [hθ', hθ₀, hθ₁]
  have hidb : BijOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) := bijOn_id _
  have hide : (id : ℝ → ℝ) 0 = 0 ∧ (id : ℝ → ℝ) 1 = 1 ∨ (id : ℝ → ℝ) 0 = 1 ∧ (id : ℝ → ℝ) 1 = 0 :=
    .inl ⟨rfl, rfl⟩
  set up : ℂ → S.carrier := fun z => T.face f (diamondPoint k id z.re z.im)
  set dn : ℂ → S.carrier := fun z => T.face g (diamondPoint l θ' z.re (-z.im))
  let G : ℂ → S.carrier := fun z => if 0 ≤ z.im then up z else dn z
  have hu : ∀ z ∈ diamond, 0 ≤ z.im → |z.re| + z.im ≤ 1 := fun z hz h => by
    simpa only [diamond, mem_ofPred_eq, abs_of_nonneg h] using hz
  have hd : ∀ z ∈ diamond, z.im ≤ 0 → |z.re| + -z.im ≤ 1 := fun z hz h => by
    simpa only [diamond, mem_ofPred_eq, abs_of_nonpos h] using hz
  have hG1 : ∀ z, 0 ≤ z.im → G z = up z := fun z h => if_pos h
  have hG2 : ∀ z ∈ diamond, z.im ≤ 0 → G z = dn z := by
    intro z hz h
    rcases h.eq_or_lt with h | h
    · have hx : |z.re| ≤ 1 := by linarith [hu z hz h.ge]
      rw [hG1 z h.ge]
      simp only [up, dn, h, neg_zero]
      rw [diamondPoint_zero k hx, diamondPoint_zero l hx]
      simp only [id]
      exact hseam _ ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
    · exact if_neg h.not_ge
  have sect : ∀ {e : Fin T.numFaces} {n : Fin 3} {z}, T.side e n = T.side f k →
      z ∈ stdTriangleSector n → T.face e z ∈ T.edgeStar (T.side f k) := fun {e n z} hs hz =>
    .inr (mem_iUnion₂.2 ⟨(e, n), hs, mem_image_of_mem _ hz⟩)
  have hcl := isCompact_diamond.isClosed
  have hsub : openDiamond ⊆ diamond := fun z (hz : |z.re| + |z.im| < 1) => le_of_lt hz
  have hcont : ContinuousOn G diamond := by
    rw [show diamond = diamond ∩ {z | 0 ≤ z.im} ∪ diamond ∩ {z | z.im ≤ 0} from by
      ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => (le_total 0 z.im).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hcl.inter (isClosed_le continuous_const Complex.continuous_im))
      (hcl.inter (isClosed_le Complex.continuous_im continuous_const))
    · refine ContinuousOn.congr (f := up) ?_ fun z hz => hG1 z hz.2
      exact (T.face_continuousOn f).comp ((continuous_diamondPoint k continuousOn_id
        hidb.mapsTo).comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn
        fun z hz => (diamondPoint_mem_closedSector k hidb (hu z hz.1 hz.2) hz.2).1
    · refine ContinuousOn.congr (f := dn) ?_ fun z hz => hG2 z hz.1 hz.2
      exact (T.face_continuousOn g).comp ((continuous_diamondPoint l hθ'c hθ'b.mapsTo).comp
        (Complex.continuous_re.prodMk Complex.continuous_im.neg)).continuousOn fun z hz =>
        (diamondPoint_mem_closedSector l hθ'b (hd z hz.1 hz.2) (neg_nonneg.2 hz.2)).1
  have side0 : ∀ x : ℝ, |x| < 1 → T.face f (diamondPoint k id x 0) ∈ (T.edge (T.side f k)).inner :=
    fun x hx => by
      rw [diamondPoint_zero k hx.le]
      refine (T.face_side f k).mapsTo ?_
      rw [← sidePath_image]
      exact mem_image_of_mem _ ⟨by simp only [id]; linarith [(abs_lt.1 hx).1],
        by simp only [id]; linarith [(abs_lt.1 hx).2]⟩
  have hmaps : ∀ z ∈ openDiamond, G z ∈ T.edgeStar (T.side f k) := by
    intro z hz
    have hz' : z ∈ diamond := hsub hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [hG2 z hz' h.le]
      refine sect hgl ((diamondPoint_mem_sector_iff l hθ'b hθ'e (hd z hz' h.le)
        (neg_pos.2 h)).2 ?_)
      simpa [openDiamond, abs_of_neg h] using hz
    · rw [hG1 z h.ge]
      simp only [up, h]
      exact .inl (side0 _ (by simpa [openDiamond, h] using hz))
    · rw [hG1 z h.le]
      refine sect rfl ((diamondPoint_mem_sector_iff k hidb hide (hu z hz' h.le) h).2 ?_)
      simpa [openDiamond, abs_of_pos h] using hz
  have hoff : ∀ z ∈ diamond, z ∉ openDiamond → G z ∉ T.edgeStar (T.side f k) := by
    intro z hz hno hmem
    have hbd : |z.re| + |z.im| = 1 :=
      le_antisymm hz (not_lt.1 fun h => hno h)
    have key : ∀ (e : Fin T.numFaces) (n : Fin 3) (η : ℝ → ℝ) (τ : ℝ), BijOn η (Icc 0 1) (Icc 0 1) →
        (η 0 = 0 ∧ η 1 = 1 ∨ η 0 = 1 ∧ η 1 = 0) → |z.re| + τ = 1 → 0 ≤ τ →
        T.face e (diamondPoint n η z.re τ) ∈ T.edgeStar (T.side f k) → False := by
      intro e n η τ hη hηe hτ1 hτ0 hin
      rcases hτ0.eq_or_lt with rfl | hτ
      · rw [add_zero] at hτ1
        rw [diamondPoint_zero n hτ1.le] at hin
        have hv : T.face e (sidePath n (η ((1 + z.re) / 2))) ∈ S.marked := by
          have hends : η ((1 + z.re) / 2) = 0 ∨ η ((1 + z.re) / 2) = 1 := by
            rcases (abs_eq (zero_le_one' ℝ)).1 hτ1 with h | h <;> rw [h] <;> norm_num <;>
              rcases hηe with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> simp [e0, e1]
          rcases hends with h | h <;> rw [h]
          · simpa [sidePath] using T.face_vertex_mem_marked e n
          · simpa [sidePath] using T.face_vertex_mem_marked e (n + 1)
        rcases hin with ⟨t, ht, het⟩ | hin
        · exact (T.edge _).notMem_marked t ht (het ▸ hv)
        · obtain ⟨⟨e', n'⟩, -, w, hw, hwe⟩ := mem_iUnion₂.1 hin
          exact T.notMem_marked e' w hw.1 (hwe ▸ hv)
      · have hmem' := diamondPoint_mem_closedSector n hη (x := z.re) (τ := τ) hτ1.le hτ.le
        have hi : diamondPoint n η z.re τ ∈ stdTriangleInterior := by
          refine mem_stdTriangleInterior_iff_coord.2 fun j => ?_
          obtain ⟨-, -, c₂⟩ := stdTriangleCoord_diamondPoint n (θ := η) (x := z.re) (τ := τ) rfl
          obtain ⟨-, g₀, g₁⟩ := hmem'
          rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j n
            with rfl | rfl | rfl <;> linarith
        obtain ⟨n', -, w, hw, hwe⟩ := T.exists_sector_of_mem_edgeStar hin ⟨_, hi, rfl⟩
        obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) hi hwe
        obtain rfl := stdTriangleSector_inj hw hmem'
        exact absurd ((diamondPoint_mem_sector_iff n' hη hηe hτ1.le hτ).1 hw) (by linarith)
    rcases le_total 0 z.im with h | h
    · rw [hG1 z h] at hmem
      exact key f k id z.im hidb hide (by rwa [abs_of_nonneg h] at hbd) h hmem
    · rw [hG2 z hz h] at hmem
      exact key g l θ' (-z.im) hθ'b hθ'e (by rwa [abs_of_nonpos h] at hbd) (neg_nonneg.2 h) hmem
  refine ⟨G, hcont, ?_, Subset.antisymm (image_subset_iff.2 hmaps) fun x hx => ?_, hoff,
    fun z _ h => hG1 z h⟩
  · have mixed : ∀ z ∈ openDiamond, ∀ w ∈ openDiamond, 0 < z.im → w.im ≤ 0 → G z ≠ G w := by
      intro z hz w hw hzi hwi e
      have hzs : diamondPoint k id z.re z.im ∈ stdTriangleSector k :=
        (diamondPoint_mem_sector_iff k hidb hide (hu z (hsub hz) hzi.le) hzi).2
          (by simpa [openDiamond, abs_of_pos hzi] using hz)
      rw [hG1 z hzi.le] at e
      rcases hwi.eq_or_lt with h | h
      · rw [hG1 w h.ge] at e
        simp only [up, h] at e
        exact disjoint_left.1 (T.edge_face_disjoint _ f)
          (e ▸ side0 w.re (by simpa [openDiamond, h] using hw)) (mem_image_of_mem _ hzs.1)
      · rw [hG2 w (hsub hw) h.le] at e
        have hws : diamondPoint l θ' w.re (-w.im) ∈ stdTriangleSector l :=
          (diamondPoint_mem_sector_iff l hθ'b hθ'e (hd w (hsub hw) h.le) (neg_pos.2 h)).2
            (by simpa [openDiamond, abs_of_neg h] using hw)
        obtain ⟨rfl, e'⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hzs.1) hws.1 e
        rw [e'] at hzs
        exact hne (Prod.ext rfl (stdTriangleSector_inj hws
          (stdTriangleSector_subset_closedSector _ hzs)))
    have low : ∀ z ∈ openDiamond, ∀ w ∈ openDiamond, z.im ≤ 0 → w.im ≤ 0 → G z = G w → z = w := by
      have inner : ∀ z ∈ openDiamond, z.im < 0 →
          diamondPoint l θ' z.re (-z.im) ∈ stdTriangleInterior := fun z hz h =>
        ((diamondPoint_mem_sector_iff l hθ'b hθ'e (hd z (hsub hz) h.le) (neg_pos.2 h)).2
          (by simpa [openDiamond, abs_of_neg h] using hz)).1
      have edge : ∀ z ∈ openDiamond, z.im = 0 → |z.re| < 1 ∧ G z ∈ (T.edge (T.side f k)).inner :=
        fun z hz h => by
          have hx : |z.re| < 1 := by simpa [openDiamond, h] using hz
          refine ⟨hx, ?_⟩
          rw [hG1 z h.ge]
          simp only [up, h]
          exact side0 _ hx
      intro z hz w hw hzi hwi e
      rcases hzi.lt_or_eq with h | h <;> rcases hwi.lt_or_eq with h' | h'
      · rw [hG2 z (hsub hz) h.le, hG2 w (hsub hw) h'.le] at e
        obtain ⟨-, e'⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset (inner z hz h))
          (inner w hw h') e
        obtain ⟨a, b⟩ := diamondPoint_inj l hθ'b
          (by simpa [openDiamond, abs_of_neg h] using hz)
          (by simpa [openDiamond, abs_of_neg h'] using hw) e'
        exact Complex.ext a (neg_injective b)
      · rw [hG2 z (hsub hz) h.le] at e
        exact absurd (mem_image_of_mem _ (inner z hz h)) fun hm =>
          disjoint_left.1 (T.edge_face_disjoint _ g) (e ▸ (edge w hw h').2) hm
      · rw [hG2 w (hsub hw) h'.le] at e
        exact absurd (mem_image_of_mem _ (inner w hw h')) fun hm =>
          disjoint_left.1 (T.edge_face_disjoint _ g) (e ▸ (edge z hz h).2) hm
      · rw [hG1 z h.ge, hG1 w h'.ge] at e
        simp only [up, h, h', diamondPoint_zero k (edge z hz h).1.le,
          diamondPoint_zero k (edge w hw h').1.le] at e
        have hside : ∀ x : ℝ, |x| < 1 → sidePath k ((1 + x) / 2) ∈ stdTriangleSide k := fun x hx =>
          sidePath_image k ▸ mem_image_of_mem _
            ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩
        have := sidePath_injective k ((T.face_side f k).injOn (hside _ (edge z hz h).1)
          (hside _ (edge w hw h').1) e)
        exact Complex.ext (by linarith) (h.trans h'.symm)
    intro z hz w hw e
    rcases lt_or_ge 0 z.im with hzi | hzi <;> rcases lt_or_ge 0 w.im with hwi | hwi
    · rw [hG1 z hzi.le, hG1 w hwi.le] at e
      have hzs : diamondPoint k id z.re z.im ∈ stdTriangleInterior :=
        ((diamondPoint_mem_sector_iff k hidb hide (hu z (hsub hz) hzi.le) hzi).2
          (by simpa [openDiamond, abs_of_pos hzi] using hz)).1
      have hws := (diamondPoint_mem_closedSector k hidb (hu w (hsub hw) hwi.le) hwi.le).1
      obtain ⟨-, e'⟩ := T.eq_of_face_eq_interior hws hzs e.symm
      obtain ⟨a, b⟩ := diamondPoint_inj k hidb (by simpa [openDiamond, abs_of_pos hwi] using hw)
        (by simpa [openDiamond, abs_of_pos hzi] using hz) e'
      exact Complex.ext a.symm b.symm
    · exact absurd e (mixed z hz w hw hzi hwi)
    · exact absurd e.symm (mixed w hw z hz hwi hzi)
    · exact low z hz w hw hzi hwi e
  · rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := (T.face_side f k).surjOn hx
      rw [← sidePath_image] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      have h1 : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨((2 * s - 1 : ℝ) : ℂ), by simpa [openDiamond] using h1, ?_⟩
      rw [hG1 _ (by simp)]
      simp only [up, Complex.ofReal_re, Complex.ofReal_im]
      rw [diamondPoint_zero k h1.le]
      simp
    · obtain ⟨⟨e, n⟩, hen, y, hy, rfl⟩ := mem_iUnion₂.1 hx
      have pre : ∀ (η : ℝ → ℝ) (hη : BijOn η (Icc 0 1) (Icc 0 1))
          (hηe : η 0 = 0 ∧ η 1 = 1 ∨ η 0 = 1 ∧ η 1 = 0),
          ∃ x τ, |x| + τ < 1 ∧ 0 < τ ∧ diamondPoint n η x τ = y := by
        intro η hη hηe
        obtain ⟨x, τ, h, hτ, exy⟩ :=
          exists_diamondPoint_eq n hη (stdTriangleSector_subset_closedSector n hy)
        have hτ' : 0 < τ := by
          refine hτ.lt_of_ne fun h0 => ?_
          have := mem_stdTriangleInterior_iff_coord.1 hy.1 (n + 2)
          rw [← exy, (stdTriangleCoord_diamondPoint n rfl).2.2, ← h0] at this
          linarith
        exact ⟨x, τ, (diamondPoint_mem_sector_iff n hη hηe h hτ').1 (exy ▸ hy), hτ', exy⟩
      rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f, k)) (b := (g, l))
        (c := (e, n)) rfl hgl hen with h | h | h
      · exact absurd h.symm hne
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        obtain ⟨x, τ, hlt, hτ, exy⟩ := pre id hidb hide
        refine ⟨⟨x, τ⟩, by simpa [openDiamond, abs_of_pos hτ] using hlt, ?_⟩
        rw [hG1 _ hτ.le]
        simp only [up, exy]
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        obtain ⟨x, τ, hlt, hτ, exy⟩ := pre θ' hθ'b hθ'e
        refine ⟨⟨x, -τ⟩, by simpa [openDiamond, abs_of_pos hτ] using hlt, ?_⟩
        rw [hG2 _ (by simpa [diamond, abs_of_pos hτ] using hlt.le) (by simp [hτ.le])]
        simp only [dn, neg_neg, exy]

end IdealTriangulation

end Canon
