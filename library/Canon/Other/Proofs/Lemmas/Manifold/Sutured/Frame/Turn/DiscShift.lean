import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Rotate

/-!
# The discs of a frame moved to a turned level

Near the discs of a frame a field raises the turn of the disc map at unit speed and keeps the edge,
the sutures and the edges of the cores. So for small angles a homeomorphism that keeps the piece,
its parts and the cores carries the discs to the turned level, and there the turn is independent
of the functions that vanish at the point.

## Main definitions

* `Canon.Sutured.Frame.IndependentTurn`

## Main results

* `Canon.Sutured.exists_turn_extension`
* `Canon.Sutured.Frame.eventually_discShift`
* `Canon.Sutured.Frame.exists_turn_extension`
* `Canon.Sutured.Frame.independentTurn_of_mem_discSet`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A set of zeros that a curve cannot leave: the function is constant near it along the curve. -/
theorem mem_iff_of_eventually_mem {γ : ℝ → N} (hγ : Continuous γ) {Z : Set N} (hZ : IsClosed Z)
    (h : ∀ t, γ t ∈ Z → ∀ᶠ s in 𝓝 t, γ s ∈ Z) (t : ℝ) : γ t ∈ Z ↔ γ 0 ∈ Z := by
  have hc : IsClopen (γ ⁻¹' Z) := ⟨hZ.preimage hγ, isOpen_iff_mem_nhds.2 h⟩
  rcases isClopen_iff.1 hc with he | he
  · exact iff_of_false (fun ht => he.subset (show t ∈ γ ⁻¹' Z from ht))
      fun h0 => he.subset (show (0 : ℝ) ∈ γ ⁻¹' Z from h0)
  · exact iff_of_true (show t ∈ γ ⁻¹' Z from he.superset (mem_univ t))
      (show (0 : ℝ) ∈ γ ⁻¹' Z from he.superset (mem_univ _))

/-- A function with zeros that a curve cannot leave keeps its sign along it. -/
theorem nonneg_iff_of_zero_iff {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t, f t = 0 ↔ f 0 = 0) (t : ℝ) : (0 ≤ f t ↔ 0 ≤ f 0) ∧ (f t ≤ 0 ↔ f 0 ≤ 0) := by
  by_cases h0 : f 0 = 0
  · simp [(h t).2 h0, h0]
  have hne : ∀ s, f s ≠ 0 := fun s hs => h0 ((h s).1 hs)
  have hiff : 0 < f t ↔ 0 < f 0 := by
    constructor <;> intro hp <;> by_contra hn
    · obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hf ⟨not_lt.1 hn, hp.le⟩
      exact hne s hs
    · obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hf ⟨not_lt.1 hn, hp.le⟩
      exact hne s hs
  rw [(hne t).symm.le_iff_lt, (hne 0).symm.le_iff_lt, ← not_lt, ← not_lt, hiff]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A smooth function on the manifold that is the turn of a smooth map where the real part of the
map is over a half. -/
theorem exists_turn_extension [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {ψ : N → ℂ} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) : ∃ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
    ∀ x, 1 / 2 < (ψ x).re → u =ᶠ[𝓝 x] fun y => turn (ψ y) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set Wre : Set N := {x | 0 < (ψ x).re}
  have hWre : IsOpen Wre :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hψ.continuous)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hWre.isClosed_compl
    (isClosed_le continuous_const (Complex.continuous_re.comp hψ.continuous) :
      IsClosed {x | (1 / 2 : ℝ) ≤ (ψ x).re})
    (disjoint_left.2 fun x hx (hx' : (1 / 2 : ℝ) ≤ (ψ x).re) =>
      hx (show 0 < (ψ x).re by linarith))
  let u : N → ℝ := fun x => χ x * turn (ψ x)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := fun x => by
    by_cases hx : x ∈ Wre
    · exact χ.contMDiff.contMDiffAt.mul ((contDiffAt_turn
        (Complex.mem_slitPlane_iff.2 (.inl hx))).contMDiffAt.comp x (hψ x))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [mem_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
      simp [u, show χ y = 0 from hy]
  refine ⟨u, hu, fun x hx => ?_⟩
  filter_upwards [mem_nhdsSet_iff_forall.1 hχ1 x (show (1 / 2 : ℝ) ≤ _ from hx.le)] with y hy
  simp [u, show χ y = 1 from hy]

variable (F : Frame O P)

namespace Frame

/-- Along the turn of the disc map and the functions among height, suture function and cores that
vanish at the point the tangent vectors take all values. -/
def IndependentTurn (x : N) : Prop :=
  ∀ (a b c : ℝ) (d : Fin F.card → ℝ), ∃ w : TangentSpace (𝓡 3) x,
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (F.disc y)) x w = a ∧
      (P.height x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x w = b) ∧
      (x ∈ P.sutures → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x w = c) ∧
      ∀ i, F.core i x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x w = d i

/-- On the discs the turn is independent of what vanishes there. -/
theorem independentTurn_of_mem_discSet [IsManifold (𝓡 3) ∞ N] {x : N}
    (hx : x ∈ discSet P F.core F.disc) : F.IndependentTurn x := by
  intro a b c d
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
    P.isCompactSide.contMDiff.mdifferentiableAt (by simp)
  have hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.sign x :=
    P.contMDiff_sign.mdifferentiableAt (by simp)
  have hk : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x := fun i =>
    (F.isStage i).isCompactSide.contMDiff.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x :=
    (Complex.imCLM.contMDiff.comp F.contMDiff).mdifferentiableAt (by simp)
  have him : (fun y => (turnedMap F.disc 0 y).im) = fun y => (F.disc y).im := by
    simp [turnedMap]
  have hd := hasMFDerivAt_im_turnedMap F.contMDiff (η := 0) (by norm_num) (x := x)
    (by simp [turnedMap, show F.disc x = 1 from hx.2])
  rw [him] at hd
  have ha : ∀ w : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x w = (2 * π * a : ℝ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (F.disc y)) x w = a := fun w hw => by
    rw [hd.mfderiv] at hw
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (F.disc y)) x
    have h : 2 * π * D w = 2 * π * a := hw
    exact (mul_left_cancel₀ Real.two_pi_pos.ne' h :)
  by_cases hc : ∃ i, F.core i x = 0
  · obtain ⟨i, hi0⟩ := hc
    have huniq : ∀ j, F.core j x = 0 → j = i := fun j hj =>
      by_contra fun h => (F.disjoint h).le_bot ⟨hj.ge, hi0.ge⟩
    have hns : x ∉ P.sutures := fun hs => F.mouth_off_sutures i x hs.1 hi0.ge hs.2
    by_cases h0 : P.height x = 0
    · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple hh (hk i) hi
        (F.transverse_mouth i x hx h0 hi0) b (d i) (2 * π * a)
      exact ⟨w, ha w hw3, fun _ => hw1, fun hs => absurd hs hns,
        fun j hj => by rw [huniq j hj]; exact hw2⟩
    · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hk i) hi (F.transverse_core i x hx hi0)
        (d i) (2 * π * a)
      exact ⟨w, ha w hw2, fun h => absurd h h0, fun hs => absurd hs hns,
        fun j hj => by rw [huniq j hj]; exact hw1⟩
  · push Not at hc
    by_cases hs : x ∈ P.sutures
    · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple hh hσ hi
        (F.transverse_sutures x hx hs.1 hs.2) b c (2 * π * a)
      exact ⟨w, ha w hw3, fun _ => hw1, fun _ => hw2, fun j hj => absurd hj (hc j)⟩
    · by_cases h0 : P.height x = 0
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair hh hi (F.transverse_edge x hx h0) b (2 * π * a)
        exact ⟨w, ha w hw2, fun _ => hw1, fun h => absurd h hs, fun j hj => absurd hj (hc j)⟩
      · obtain ⟨w, hw⟩ := exists_mfderiv_single (F.regular x hx) (2 * π * a)
        exact ⟨w, ha w hw, fun h => absurd h h0, fun h => absurd h hs, fun j hj => absurd hj (hc j)⟩

/-- The functions that may vanish on the discs: the height, the suture function and the cores. -/
private def walls : Option (Option (Fin F.card)) → N → ℝ
  | none => P.height
  | some none => P.sign
  | some (some i) => F.core i

/-- Where they matter. -/
private def wallSets : Option (Option (Fin F.card)) → Set N
  | none => P.edge
  | some none => P.sutures
  | some (some i) => {x | F.core i x = 0}

/-- The part of the piece off the cores where the disc map has a given small turn, with positive
real part. -/
theorem turnedDiscSet_eq {t : ℝ} (ht : |t| < 1 / 4) :
    discSet P F.core (turnedMap F.disc t) =
      offCores P F.core ∩ {x | 0 < (F.disc x).re ∧ turn (F.disc x) = t} := by
  ext x
  refine and_congr_right fun hx => ?_
  show turnedMap F.disc t x = 1 ↔ _
  rw [turnedMap_eq_one_iff]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  · rw [h]
    exact turn_exp (ht.trans (by norm_num))
  · rw [← exp_turn (F.norm_eq_one x hx), h.2]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A smooth function on the manifold that is the turn of the disc map where its real part is
over a half. -/
theorem exists_turn_extension : ∃ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
    ∀ x, 1 / 2 < (F.disc x).re → u =ᶠ[𝓝 x] fun y => turn (F.disc y) :=
  Sutured.exists_turn_extension F.contMDiff

/-- **The discs follow the turn.** For small angles a homeomorphism that keeps the piece, its
edge, sutures and filled sutures and the cores carries the discs to the turned level, on which the
turn is independent of what vanishes there. -/
theorem eventually_discShift :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ T : N ≃ₜ N, (∀ x, 0 ≤ P.height (T x) ↔ 0 ≤ P.height x) ∧
      (∀ x, P.height (T x) = 0 ↔ P.height x = 0) ∧
      (∀ i x, (F.core i (T x) ≤ 0 ↔ F.core i x ≤ 0) ∧ (F.core i (T x) = 0 ↔ F.core i x = 0)) ∧
      (∀ x, T x ∈ P.sutures ↔ x ∈ P.sutures) ∧ (∀ x, T x ∈ P.filled ↔ x ∈ P.filled) ∧
      T '' discSet P F.core F.disc = discSet P F.core (turnedMap F.disc t) ∧
      ∀ x ∈ discSet P F.core (turnedMap F.disc t), F.IndependentTurn x := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨u, hu, huV⟩ := F.exists_turn_extension
  set V₀ : Set N := {x | (1 / 2 : ℝ) < (F.disc x).re}
  have hV₀ : IsOpen V₀ :=
    isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)
  have hdV : discSet P F.core F.disc ⊆ V₀ := fun x hx => by
    show (1 / 2 : ℝ) < (F.disc x).re
    rw [show F.disc x = 1 from hx.2]
    norm_num
  have hσ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.walls i) := by
    rintro (_ | _ | i)
    exacts [P.isCompactSide.contMDiff, P.contMDiff_sign, (F.isStage i).isCompactSide.contMDiff]
  have hZ : ∀ i, IsClosed (F.wallSets i) := by
    rintro (_ | _ | i)
    exacts [P.isCompact_edge.isClosed, P.isCompact_sutures.isClosed,
      isClosed_eq (F.continuous_core i) continuous_const]
  have hind : ∀ x ∈ discSet P F.core F.disc, ∀ (c : ℝ) (v : Option (Option (Fin F.card)) → ℝ),
      ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = c ∧
        ∀ i, x ∈ F.wallSets i → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.walls i) x w = v i := fun x hx c v => by
    obtain ⟨w, hw, hh, hs, hk⟩ := F.independentTurn_of_mem_discSet hx c (v none) (v (some none))
      fun i => v (some (some i))
    refine ⟨w, by rw [(huV x (hdV hx)).mfderiv_eq]; exact hw, ?_⟩
    rintro (_ | _ | i) hi
    exacts [hh hi, hs hi, hk i hi]
  obtain ⟨X, K, V, W, hX, hK, hX0, hV, hCV, hXu, hW⟩ :=
    exists_constrained_field hu hσ F.isCompact_discSet hZ hind
  -- where the turn is independent
  obtain ⟨J, hJ, hdJ, hJI⟩ : ∃ J : Set N, IsOpen J ∧ discSet P F.core F.disc ⊆ J ∧
      ∀ x ∈ J, F.IndependentTurn x := by
    refine ⟨interior {x | F.IndependentTurn x}, isOpen_interior, fun x hx => ?_,
      fun x hx => interior_subset hx⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [eventually_independent hu hσ hZ (hind x hx),
      hV₀.mem_nhds (hdV hx)] with y hy hyV a b c d
    obtain ⟨w, hw, hwi⟩ := hy a fun i => i.elim b fun j => j.elim c d
    refine ⟨w, by rw [← (huV y hyV).mfderiv_eq]; exact hw, fun h => hwi none h,
      fun h => hwi (some none) h, fun i h => hwi (some (some i)) h⟩
  -- cut the field down to a neighbourhood in which the walls stand still
  set V₁ : Set N := V ∩ V₀ ∩ J ∩ ⋂ i, W i ∪ (F.wallSets i)ᶜ
  have hV₁ : IsOpen V₁ := ((hV.inter hV₀).inter hJ).inter
    (isOpen_iInter_of_finite fun i => (hW i).1.union (hZ i).isOpen_compl)
  have hdV₁ : discSet P F.core F.disc ⊆ V₁ := fun x hx =>
    ⟨⟨⟨hCV hx, hdV hx⟩, hdJ hx⟩, mem_iInter.2 fun i =>
      (em (x ∈ F.wallSets i)).imp (fun h => (hW i).2.1 ⟨hx, h⟩) id⟩
  obtain ⟨L, hL, hdL, hLV⟩ := exists_compact_between F.isCompact_discSet hV₁ hdV₁
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓡 3) (n := ⊤) F.isCompact_discSet.isClosed hdL
  obtain ⟨Q, hQ, hdQ, hρQ⟩ := eventually_nhdsSet_iff_exists.1 hρ1
  set Y : (y : N) → TangentSpace (𝓡 3) y := fun y => ρ y • X y
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) :=
    ρ.contMDiff.smul_section hX
  have hY0 : ∀ y ∉ K, Y y = 0 := fun y hy => by
    simp only [Y, hX0 y hy]
    exact smul_zero _
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hK hY0
  have hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2 :=
    (contMDiff_flow_of_eq_zero hY h0 hint hK hY0).continuous
  have hγ : ∀ x, Continuous fun s => Φ s x := fun x =>
    hΦ.comp (continuous_id.prodMk continuous_const)
  have hstand : ∀ i, ∃ U, IsOpen U ∧ F.wallSets i ⊆ U ∧ ∀ y ∈ U,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F.walls i) y ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.walls i) y (Y y) = (0 : ℝ) := fun i => by
    refine ⟨W i ∪ Lᶜ, (hW i).1.union hL.isClosed.isOpen_compl, fun y hy => ?_,
      fun y hy => ⟨(hσ i).mdifferentiableAt (by simp), ?_⟩⟩
    · by_cases hyL : y ∈ L
      · exact .inl ((mem_iInter.1 (hLV hyL).2 i).resolve_right fun h => h hy)
      · exact .inr hyL
    · refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.walls i) y) (ρ y) (X y)).trans ?_
      rcases hy with hy | hy
      · rw [(hW i).2.2 y hy]
        exact mul_zero (ρ y)
      · rw [hρ0 y hy]
        exact zero_smul ℝ _
  -- along a curve a wall keeps its value near where it matters
  have hlocal : ∀ i x t, Φ t x ∈ F.wallSets i →
      ∀ᶠ s in 𝓝 t, F.walls i (Φ s x) = F.walls i (Φ t x) := fun i x t ht => by
    obtain ⟨U, hU, hZU, hd⟩ := hstand i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((hγ x).continuousAt.preimage_mem_nhds (hU.mem_nhds (hZU ht)))
    filter_upwards [Metric.ball_mem_nhds t (half_pos hr)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    simpa using map_curve_eq_add_smul (v := (0 : ℝ)) (hint x) (hσ i).continuous hU hd
      (a := t - r / 2) (b := t + r / 2) (t₀ := t) ⟨by linarith, by linarith⟩
      (fun t' ht' _ => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht'.1, ht'.2])) s ⟨by linarith, by linarith⟩
  have hedge : ∀ x t, P.height (Φ t x) = 0 ↔ P.height x = 0 := fun x t => by
    have h := mem_iff_of_eventually_mem (hγ x) (hZ none) (fun t ht => (hlocal none x t ht).mono
      fun s hs => hs.trans ht) t
    rw [h0] at h
    exact h
  have hsut : ∀ x t, Φ t x ∈ P.sutures ↔ x ∈ P.sutures := fun x t => by
    have h := mem_iff_of_eventually_mem (hγ x) (hZ (some none)) (fun t ht =>
      (hlocal (some none) x t ht).mono fun s hs =>
        ⟨(hedge x s).2 ((hedge x t).1 ht.1), hs.trans ht.2⟩) t
    rw [h0] at h
    exact h
  have hcore : ∀ i x t, F.core i (Φ t x) = 0 ↔ F.core i x = 0 := fun i x t => by
    have h := mem_iff_of_eventually_mem (hγ x) (hZ (some (some i))) (fun t ht =>
      (hlocal (some (some i)) x t ht).mono fun s hs => hs.trans ht) t
    rw [h0] at h
    exact h
  have hfill : ∀ x t, x ∈ P.filled → Φ t x ∈ P.filled := fun x t hx =>
    P.filled_components x hx ((isPreconnected_univ.image _ (hγ x).continuousOn
      ).subset_connectedComponentIn ⟨0, mem_univ _, h0 x⟩
        (by rintro _ ⟨s, -, rfl⟩; exact (hsut x s).2 (P.filled_subset hx))
        (mem_image_of_mem _ (mem_univ t)))
  have hback : ∀ t x, Φ (-t) (Φ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, h0]
  have hfwd : ∀ t x, Φ t (Φ (-t) x) = x := fun t x => by rw [← hadd, add_neg_cancel, h0]
  have hside : ∀ x t, 0 ≤ P.height (Φ t x) ↔ 0 ≤ P.height x := fun x t => by
    have := (nonneg_iff_of_zero_iff (P.continuous_height.comp (hγ x))
      (fun s => by simp only [comp_apply, h0]; exact hedge x s) t).1
    simpa [h0] using this
  have hneg : ∀ i x t, F.core i (Φ t x) ≤ 0 ↔ F.core i x ≤ 0 := fun i x t => by
    have := (nonneg_iff_of_zero_iff ((F.continuous_core i).comp (hγ x))
      (fun s => by simp only [comp_apply, h0]; exact hcore i x s) t).2
    simpa [h0] using this
  have hoff : ∀ x t, Φ t x ∈ offCores P F.core ↔ x ∈ offCores P F.core := fun x t =>
    and_congr (hside x t) (forall_congr' fun i => hneg i x t)
  -- for a short time the discs stay where the turn rises at unit speed
  set U : Set N := Q ∩ V₁
  have hU : IsOpen U := hQ.inter hV₁
  have hspeed : ∀ x (t : ℝ), (∀ s, |s| ≤ |t| → Φ s x ∈ U) →
      turn (F.disc (Φ t x)) = turn (F.disc x) + t := fun x t hmem => by
    have h := map_curve_eq_add_smul (v := (1 : ℝ)) (hint x) hu.continuous hU
      (fun y hy => ⟨hu.mdifferentiableAt (by simp), by
        refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y) (ρ y) (X y)).trans ?_
        rw [hXu y hy.2.1.1.1, show ρ y = 1 from hρQ y hy.1]
        exact one_smul ℝ _⟩)
      (a := -|t|) (b := |t|) (t₀ := 0) ⟨by linarith [abs_nonneg t], abs_nonneg t⟩
      (fun s hs _ => hmem s (abs_le.2 hs)) t ⟨neg_abs_le t, le_abs_self t⟩
    rw [h0] at h
    have h1 := (huV (Φ t x) (hmem t le_rfl).2.1.1.2).eq_of_nhds
    have h3 := (hmem 0 (by simp)).2.1.1.2
    rw [h0] at h3
    have h2 := (huV x h3).eq_of_nhds
    simp only [h1, h2, sub_zero, smul_eq_mul, mul_one] at h
    exact h
  obtain ⟨δ, hδ, hshort⟩ : ∃ δ > (0 : ℝ), ∀ s, |s| ≤ δ → ∀ x ∈ discSet P F.core F.disc,
      Φ s x ∈ U := by
    have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ discSet P F.core F.disc, Φ s x ∈ U :=
      F.isCompact_discSet.eventually_forall_of_forall_eventually fun x hx =>
        hΦ.continuousAt.preimage_mem_nhds (hU.mem_nhds (by
          show Φ 0 x ∈ U
          rw [h0]
          exact ⟨hdQ hx, hdV₁ hx⟩))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨r / 2, half_pos hr, fun s hs => hball (by
      rw [Real.dist_eq, sub_zero]; linarith)⟩
  -- points of small turn are near the discs
  obtain ⟨M, hM, hdM, hMU⟩ : ∃ M, IsOpen M ∧ discSet P F.core F.disc ⊆ M ∧
      ∃ δ' > (0 : ℝ), ∀ y ∈ M, ∀ s, |s| ≤ δ' → Φ s y ∈ U := by
    have hloc : ∀ x ∈ discSet P F.core F.disc, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 x,
        ∀ s, |s| ≤ r → Φ s y ∈ U := fun x hx => by
      obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1
        (show ∀ᶠ z in 𝓝 (0 : ℝ) ×ˢ 𝓝 x, Φ z.1 z.2 ∈ U by
          rw [← nhds_prod_eq]
          exact hΦ.continuousAt.preimage_mem_nhds (hU.mem_nhds (by
            show Φ 0 x ∈ U
            rw [h0]
            exact ⟨hdQ hx, hdV₁ hx⟩)))
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hp
      exact ⟨r / 2, half_pos hr, hq.mono fun y hy s hs => hpq (hball (by
        rw [Real.dist_eq, sub_zero]; linarith)) hy⟩
    choose! r hr hev using hloc
    obtain ⟨c, hc, hcov⟩ := F.isCompact_discSet.elim_nhds_subcover
      (fun x => interior {y | ∀ s, |s| ≤ r x → Φ s y ∈ U})
      fun x hx => interior_mem_nhds.2 (hev x hx)
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, isOpen_empty, hcov.trans (by simp), 1, one_pos, fun y hy => absurd hy id⟩
    · refine ⟨⋃ x ∈ c, interior {y | ∀ s, |s| ≤ r x → Φ s y ∈ U},
        isOpen_biUnion fun x _ => isOpen_interior, hcov, c.inf' hne r,
        (Finset.lt_inf'_iff hne).2 fun x hx => hr x (hc x hx), fun y hy s hs => ?_⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      exact interior_subset hyx s (hs.trans (Finset.inf'_le r hx))
  obtain ⟨δ', hδ', hMU⟩ := hMU
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > (0 : ℝ), ∀ y ∈ offCores P F.core, 0 < (F.disc y).re →
      |turn (F.disc y)| < ε → y ∈ M := by
    have hcpt : IsCompact ((offCores P F.core \ M) ∩ {y | 0 ≤ (F.disc y).re}) :=
      (F.isCompact_offCores.diff hM).inter_right
        (isClosed_le continuous_const (Complex.continuous_re.comp F.contMDiff.continuous))
    have hne : ∀ y ∈ (offCores P F.core \ M) ∩ {y | 0 ≤ (F.disc y).re}, ‖F.disc y - 1‖ ≠ 0 :=
      fun y hy h => hy.1.2 (hdM ⟨hy.1.1, sub_eq_zero.1 (norm_eq_zero.1 h)⟩)
    obtain ⟨m, hm, hmle⟩ := hcpt.exists_forall_le' (a := (0 : ℝ))
      ((F.contMDiff.continuous.sub continuous_const).norm.continuousOn)
      fun y hy => lt_of_le_of_ne (norm_nonneg _) (hne y hy).symm
    refine ⟨m / (2 * π), by positivity, fun y hy hre ht => by_contra fun hyM => ?_⟩
    have h1 := (hmle y ⟨⟨hy, hyM⟩, le_of_lt hre⟩).trans
      (Piece.norm_sub_one_le_turn (F.norm_eq_one y hy))
    rw [lt_div_iff₀ Real.two_pi_pos] at ht
    linarith
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (lt_min hδ hδ')
    (lt_min hε (show (0 : ℝ) < 1 / 4 by norm_num)))] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff, lt_min_iff, lt_min_iff] at ht
  obtain ⟨⟨htδ, htδ'⟩, htε, ht4⟩ := ht
  let T : N ≃ₜ N :=
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := hback t
      right_inv := hfwd t
      continuous_toFun := hΦ.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hΦ.comp (continuous_const.prodMk continuous_id) }
  have hturned : ∀ y ∈ discSet P F.core (turnedMap F.disc t),
      y ∈ M ∧ y ∈ offCores P F.core ∧ turn (F.disc y) = t := fun y hy => by
    rw [F.turnedDiscSet_eq ht4] at hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    exact ⟨hsmall y hy1 hy2 (hy3.symm ▸ htε), hy1, hy3⟩
  refine ⟨T, fun x => hside x t, fun x => hedge x t, fun i x => ⟨hneg i x t, hcore i x t⟩,
    fun x => hsut x t, fun x => ⟨fun h => hback t x ▸ hfill _ (-t) h, hfill x t⟩, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : ∀ s, |s| ≤ |t| → Φ s x ∈ U := fun s hs => hshort s (hs.trans htδ.le) x hx
      have h1 := hspeed x t hmem
      rw [show F.disc x = 1 from hx.2, show turn (1 : ℂ) = 0 by simp [turn], zero_add] at h1
      rw [F.turnedDiscSet_eq ht4]
      exact ⟨(hoff x t).2 hx.1,
        lt_trans (by norm_num) (show (1 / 2 : ℝ) < _ from (hmem t le_rfl).2.1.1.2), h1⟩
    · intro hy
      obtain ⟨hyM, hyo, hyt⟩ := hturned y hy
      have hmem : ∀ s, |s| ≤ |-t| → Φ s y ∈ U := fun s hs =>
        hMU y hyM s (hs.trans (by rw [abs_neg]; exact htδ'.le))
      have h1 := hspeed y (-t) hmem
      rw [hyt, add_neg_cancel] at h1
      refine ⟨Φ (-t) y, ⟨(hoff y (-t)).2 hyo, ?_⟩, hfwd t y⟩
      exact Piece.eq_one_of_turn_eq_zero (F.norm_eq_one _ ((hoff y (-t)).2 hyo)) h1
  · intro y hy
    obtain ⟨hyM, -, -⟩ := hturned y hy
    have h1 := hMU y hyM 0 (by simpa using hδ'.le)
    rw [h0] at h1
    exact hJI y h1.2.1.2

end Frame

end Canon.Sutured

end
