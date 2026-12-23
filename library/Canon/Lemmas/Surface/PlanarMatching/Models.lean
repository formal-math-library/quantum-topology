/-
Planar models of complements of cores.
-/
import Canon.Lemmas.Surface.PlanarMatching.Bands

/-!
# Planar models of complements of cores
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace PlanarMatching


open AxisPunctures

/-- A chart of the complement of the cores of bands by the plane without punctures, in which the
sides of the bands are polar coordinates about the punctures and infinity. -/
structure PlanarModel {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : ℕ} (e : Fin g → ℝ × ℝ → S) (n : ℕ) where
  /-- The end at which each side is. -/
  endEquiv : Fin g × Bool ≃ Option (Fin n)
  /-- The chart. -/
  toFun : ℂ → S
  /-- Its inverse. -/
  invFun : S → ℂ
  /-- The sense in which each side runs round its end. -/
  sign : Fin g × Bool → ℤˣ
  /-- The width of the sides seen in the chart. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius * (n + 4) ≤ 1
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ toFun (complement n)
  contMDiffOn_invFun : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ invFun (coreCompl e)
  mapsTo_toFun : MapsTo toFun (complement n) (coreCompl e)
  mapsTo_invFun : MapsTo invFun (coreCompl e) (complement n)
  leftInvOn : LeftInvOn invFun toFun (complement n)
  rightInvOn : RightInvOn invFun toFun (coreCompl e)
  toFun_endPoint : ∀ k r t, 0 < r → r < radius →
    toFun (endPoint (endEquiv k) r ((sign k : ℤ) * t)) = e k.1 (t, coreSide k.2 * r)

end PlanarMatching

end

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval ComplexConjugate
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace PlanarMatching

namespace AxisPunctures

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x a b : X}

/-- Tying loops at the end of a path to its source. -/
def tieHom (w : Quotient x a) : FundamentalGroup X a →* FundamentalGroup X x where
  toFun c := tie w c
  map_one' := by
    change tie w (Quotient.refl a) = _
    rw [tie, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
    rfl
  map_mul' c d := by
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
    simp only [tie, FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
    have hww : ∀ {y : X} (q : Quotient a y), w.symm.trans (w.trans q) = q := fun q => by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    simp only [hww]

/-- The homomorphism of tying is tying. -/
theorem tieHom_apply (w : Quotient x a) (c : Quotient a a) :
    tieHom w (FundamentalGroup.fromPath c) = tie w c := rfl

/-- A tie along a longer path, when the loops are carried along the further path. -/
theorem tie_trans (w : Quotient x a) (s : Quotient a b) {c : Quotient a a} {d : Quotient b b}
    (hs : c.trans s = s.trans d) : tie (w.trans s) d = tie w c := by
  have hc : c = (s.trans d).trans s.symm := by
    rw [← hs, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  have hsym : Path.Homotopic.Quotient.symm (w.trans s) = s.symm.trans w.symm := by
    induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
    induction s using Path.Homotopic.Quotient.ind with | mk s => ?_
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm]
  rw [tie, tie, hsym, hc]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- A map sends a tied loop to the tied image. -/
theorem map_tie (f : C(X, Y)) (w : Quotient x a) (c : Quotient a a) :
    FundamentalGroup.map f x (tie w c) = tie (w.map f) (c.map f) := by
  induction w, c using Path.Homotopic.Quotient.ind₂ with | _ w c => ?_
  change (((mk w).trans (mk c)).trans (mk w).symm).map f = _
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.map_trans, ← Path.map_symm]
  rfl

/-- Opposite angles give conjugate points at an end. -/
theorem endPoint_neg {n : ℕ} (l : Option (Fin n)) (r t : ℝ) :
    endPoint l r (-t) = conj (endPoint l r t) := by
  cases l <;>
    simp [endPoint, ← Complex.exp_conj, Complex.conj_ofReal, map_natCast, map_ofNat]

/-- Tying commutes with powers, across an equality of end points. -/
theorem tie_cast_zpow {a' : X} (h : a' = a) (v : Quotient x a') (c : FundamentalGroup X a)
    (k : ℤ) :
    tie v ((FundamentalGroup.toPath (c ^ k)).cast h h) =
      tie (v.cast rfl h.symm) (FundamentalGroup.toPath c) ^ k := by
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact map_zpow (tieHom v) c k

/-- The complement of the punctures is stable under conjugation. -/
theorem conj_mem_complement {n : ℕ} {z : ℂ} (hz : z ∈ complement n) : conj z ∈ complement n :=
  fun k hk => hz k (by rw [← Complex.conj_conj z, hk, map_natCast])

end AxisPunctures

open AxisPunctures

namespace PlanarModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g n : ℕ}
  {e : Fin g → ℝ × ℝ → S} (M : PlanarModel e n)

/-- The chart as a map of the punctured plane. -/
def chart : C(complement n, S) :=
  ⟨fun z => M.toFun z.1, M.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
    fun z => z.2⟩

/-- The chart as a homeomorphism onto the complement of the cores. -/
def homeomorph : complement n ≃ₜ coreCompl e where
  toFun z := ⟨M.toFun z.1, M.mapsTo_toFun z.2⟩
  invFun y := ⟨M.invFun y.1, M.mapsTo_invFun y.2⟩
  left_inv z := Subtype.ext (M.leftInvOn z.2)
  right_inv y := Subtype.ext (M.rightInvOn y.2)
  continuous_toFun := M.chart.continuous.subtype_mk _
  continuous_invFun := (M.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val
    fun y => y.2).subtype_mk _

/-- The action of the chart on loops. -/
def hom : FundamentalGroup (complement n) (base n) →* FundamentalGroup S (M.chart (base n)) :=
  FundamentalGroup.map M.chart (base n)

/-- A path in the complement of the cores comes from the plane. -/
theorem exists_map_chart_eq {a b : complement n} (p : Path (M.chart a) (M.chart b))
    (hp : ∀ t, p t ∈ coreCompl e) :
    ∃ p₀ : Path a b, ∀ t, M.chart (p₀ t) = p t :=
  ⟨{ toFun := fun t => M.homeomorph.symm ⟨p t, hp t⟩
     continuous_toFun := M.homeomorph.symm.continuous.comp (p.continuous.subtype_mk _)
     source' := by
       rw [show (⟨p 0, hp 0⟩ : coreCompl e) = M.homeomorph a from Subtype.ext p.source]
       exact M.homeomorph.symm_apply_apply a
     target' := by
       rw [show (⟨p 1, hp 1⟩ : coreCompl e) = M.homeomorph b from Subtype.ext p.target]
       exact M.homeomorph.symm_apply_apply b },
    fun t => congrArg Subtype.val (M.homeomorph.apply_symm_apply ⟨p t, hp t⟩)⟩

/-- The loops of the chart are those in the complement of the cores. -/
theorem mem_range_hom_iff {c : FundamentalGroup S (M.chart (base n))} :
    c ∈ M.hom.range ↔ ∃ p : Path (M.chart (base n)) (M.chart (base n)),
      (∀ t, p t ∈ coreCompl e) ∧ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = c := by
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
    exact ⟨q.map M.chart.continuous, fun t => M.mapsTo_toFun (q t).2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨p₀, h₀⟩ := M.exists_map_chart_eq p hp
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p₀),
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h₀))⟩

/-- A radius below that of the model is small for the punctures. -/
theorem radius_mul_le {r : ℝ} (hrρ : r < M.radius) : r * (n + 4) ≤ 1 :=
  (mul_le_mul_of_nonneg_right hrρ.le (by positivity)).trans M.radius_le

/-- The point of a side at angle zero. -/
theorem chart_endPt (k : Fin g × Bool) {r : ℝ} (hr : 0 < r) (hrρ : r < M.radius) :
    M.chart (endPt (M.endEquiv k) hr (M.radius_mul_le hrρ)) = e k.1 (0, coreSide k.2 * r) := by
  simpa [chart, endPt] using M.toFun_endPoint k r 0 hr hrρ

/-- The circle at an end is the edge of the band there, in the sense of the model. -/
theorem map_endCircle (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (k : Fin g × Bool) {r : ℝ}
    (hr : 0 < r) (hrρ : r < M.radius) :
    (Path.Homotopic.Quotient.mk (endCircle (M.endEquiv k) hr (M.radius_mul_le hrρ))).map M.chart =
      (FundamentalGroup.toPath (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (bandEdge (he k.1) (coreSide k.2 * r))) ^ (M.sign k : ℤ))).cast
        (M.chart_endPt k hr hrρ) (M.chart_endPt k hr hrρ) := by
  rw [← Path.Homotopic.Quotient.mk_map]
  rcases Int.units_eq_one_or (M.sign k) with h | h
  · rw [h, Units.val_one, zpow_one]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    change M.toFun (endPoint (M.endEquiv k) r t) = e k.1 ((t : ℝ), coreSide k.2 * r)
    simpa [h] using M.toFun_endPoint k r t hr hrρ
  · rw [h, Units.val_neg, Units.val_one, zpow_neg_one, FundamentalGroup.inv_def]
    change _ = (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk _)).cast _ _
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    change M.toFun (endPoint (M.endEquiv k) r t) = e k.1 (((σ t : I) : ℝ), coreSide k.2 * r)
    rw [unitInterval.coe_symm_eq]
    have h2 := M.toFun_endPoint k r (-t) hr hrρ
    rw [h, show ((((-1 : ℤˣ) : ℤ) : ℝ)) * -(t : ℝ) = t by simp] at h2
    rw [h2, show (1 : ℝ) - t = -t + 1 by ring, (he k.1).periodic]

/-- A circle at an end tied to the base point is the edge of the band tied to it. -/
theorem hom_tie_endCircle (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (k : Fin g × Bool) {r : ℝ}
    (hr : 0 < r) (hrρ : r < M.radius)
    (w : Quotient (base n) (endPt (M.endEquiv k) hr (M.radius_mul_le hrρ))) :
    M.hom (tie w (Path.Homotopic.Quotient.mk (endCircle (M.endEquiv k) hr (M.radius_mul_le hrρ)))) =
      tie ((w.map M.chart).cast rfl (M.chart_endPt k hr hrρ).symm)
        (Path.Homotopic.Quotient.mk (bandEdge (he k.1) (coreSide k.2 * r))) ^ (M.sign k : ℤ) := by
  rw [hom, map_tie, M.map_endCircle he k hr hrρ]
  exact tie_cast_zpow (M.chart_endPt k hr hrρ) _ _ _

/-- The model reflected in the axis. -/
def reflect : PlanarModel e n where
  endEquiv := M.endEquiv
  toFun z := M.toFun (conj z)
  invFun y := conj (M.invFun y)
  sign k := -M.sign k
  radius := M.radius
  radius_pos := M.radius_pos
  radius_le := M.radius_le
  contMDiffOn_toFun := M.contMDiffOn_toFun.comp
    (Complex.conjCLE.contDiff.contMDiff.contMDiffOn) fun z hz => conj_mem_complement hz
  contMDiffOn_invFun := Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn M.contMDiffOn_invFun
  mapsTo_toFun z hz := M.mapsTo_toFun (conj_mem_complement hz)
  mapsTo_invFun y hy := conj_mem_complement (M.mapsTo_invFun hy)
  leftInvOn z hz := by
    change conj (M.invFun (M.toFun (conj z))) = z
    rw [M.leftInvOn (conj_mem_complement hz), Complex.conj_conj]
  rightInvOn y hy := by
    change M.toFun (conj (conj (M.invFun y))) = y
    rw [Complex.conj_conj, M.rightInvOn hy]
  toFun_endPoint k r t hr hrρ := by
    show M.toFun (conj (endPoint _ r _)) = _
    rw [← endPoint_neg, Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
    exact M.toFun_endPoint k r t hr hrρ

/-- Reflection reverses the senses. -/
@[simp] theorem sign_reflect (k : Fin g × Bool) : M.reflect.sign k = -M.sign k := rfl

end PlanarModel

end PlanarMatching

end

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace PlanarMatching

open AxisPunctures

namespace AxisPunctures

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x a b : X}

/-- Tying twice is tying by the composed path. -/
theorem tie_tie (u : Quotient x a) (w : Quotient a b) (c : Quotient b b) :
    tieHom u (tie w c) = tie (u.trans w) c := by
  change (u.trans ((w.trans c).trans w.symm)).trans u.symm = _
  have hsym : Path.Homotopic.Quotient.symm (u.trans w) = w.symm.trans u.symm := by
    induction u using Path.Homotopic.Quotient.ind with | mk u => ?_
    induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm]
  rw [tie, hsym]
  simp only [Path.Homotopic.Quotient.trans_assoc]

end AxisPunctures

end PlanarMatching

end
