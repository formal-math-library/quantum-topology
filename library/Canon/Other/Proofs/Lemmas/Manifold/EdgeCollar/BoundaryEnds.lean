import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EndPiece
import Canon.Other.Proofs.Skein.Marked.Diagram

/-!
# Arcs following a boundary arc

The band of a boundary ideal arc of a surface with all marked points on the boundary has, at one
small height, an end piece at each end, in disjoint boxes or, for a loop, on opposite sides of one
box. The low line of the band between them completes to a smooth arc with the ends of the boundary
arc, transversal to the boundary at both.

## Main results

* `Canon.IdealArc.exists_boundaryEnds`
* `Canon.IdealArc.BoundaryEnds.exists_arc`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open MarkedSurface

/-- The blend of `u`, kept up to `c`, into the affine function of value `β` at `c` and slope `k`,
reached at `m`. -/
private def blend (u : ℝ → ℝ) (c m β k t : ℝ) : ℝ :=
  β + k * (t - c) +
    (1 - Real.smoothTransition ((t - c) / (m - c))) * (u t - (β + k * (t - c)))

/-- A function kept up to `c` and blended by `m` into an affine one above it stays smooth with
positive derivative. -/
private lemma blend_spec {u : ℝ → ℝ} {a c m d β k : ℝ} (hcm : c < m) (hmd : m < d)
    (hu : ContDiffOn ℝ ∞ u (Ioo a d)) (hu' : ∀ t ∈ Ioo a d, 0 < deriv u t)
    (hub : ∀ t ∈ Ioo a d, u t < β) (hk : 0 < k) :
    (∀ t, a < t → ContDiffAt ℝ ∞ (blend u c m β k) t ∧ 0 < deriv (blend u c m β k) t) ∧
      (∀ t ≤ c, blend u c m β k t = u t) ∧
      ∀ t, m ≤ t → blend u c m β k t = β + k * (t - c) := by
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - c) / (m - c))
  let f : ℝ → ℝ := fun t => β + k * (t - c) + (1 - χ t) * (u t - (β + k * (t - c)))
  show (∀ t, a < t → ContDiffAt ℝ ∞ f t ∧ 0 < deriv f t) ∧ (∀ t ≤ c, f t = u t) ∧
    ∀ t, m ≤ t → f t = β + k * (t - c)
  have hχ0 : ∀ t ≤ c, χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 hcm.le))
  have hχ1 : ∀ t, m ≤ t → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hcm)).2 (by linarith))
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχm : Monotone χ := fun x y hxy => Real.smoothTransition.monotone (by
    have := sub_pos.2 hcm
    gcongr)
  refine ⟨fun t ht => ?_, fun t ht => by simp [f, hχ0 t ht], fun t ht => by simp [f, hχ1 t ht]⟩
  have hL : ∀ t, HasDerivAt (fun t => β + k * (t - c)) k t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const c).const_mul k).const_add β
  by_cases htd : d ≤ t
  · have he : f =ᶠ[𝓝 t] fun t => β + k * (t - c) := by
      filter_upwards [Ioi_mem_nhds (hmd.trans_le htd)] with r hr
      simp [f, hχ1 r (le_of_lt hr)]
    exact ⟨ContDiffAt.congr_of_eventuallyEq (by fun_prop) he,
      by rw [he.deriv_eq, (hL t).deriv]; exact hk⟩
  · have hmem : t ∈ Ioo a d := ⟨ht, not_le.1 htd⟩
    have hut : ContDiffAt ℝ ∞ u t := hu.contDiffAt (Ioo_mem_nhds hmem.1 hmem.2)
    have hχd := (hχs.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt f
        (k + ((-deriv χ t) * (u t - (β + k * (t - c))) + (1 - χ t) * (deriv u t - k))) t :=
      (hL t).add ((hχd.const_sub 1).mul
        ((hut.differentiableAt (by simp)).hasDerivAt.sub (hL t)))
    refine ⟨((contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
      |>.add ((contDiff_const.sub hχs).contDiffAt.mul (hut.sub (by fun_prop)))), ?_⟩
    rw [hd.deriv]
    have h0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
    have h1 : χ t ≤ 1 := Real.smoothTransition.le_one _
    have h2 : 0 ≤ deriv χ t * (β + k * (t - c) - u t) := by
      by_cases htc : t < c
      · have : χ =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds htc] with r hr
          exact hχ0 r (le_of_lt hr)
        simp [this.deriv_eq]
      · exact mul_nonneg hχm.deriv_nonneg (by nlinarith [hub t hmem, not_lt.1 htc])
    rcases h0.eq_or_lt with e | e
    · nlinarith [hu' t hmem]
    · nlinarith [hu' t hmem, mul_pos e hk,
        mul_nonneg (sub_nonneg.2 h1) (hu' t hmem).le]

namespace MarkedSurface.BoundaryBox

variable {S : MarkedSurface} {p : S.carrier} (B : BoundaryBox S p) {γ : ℝ → S.carrier}

/-- A coordinate of a curve that is affine near a time has the velocity of its coefficient. -/
private lemma differential_velocity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) t) {x : S.carrier} (hx : γ t = x)
    (hN : x ∈ B.nbhd) (i : Fin 2) {v k : ℝ}
    (he : ∀ᶠ r in 𝓝[Icc 0 1] t, B.coord (γ r) i = v + k * r) :
    differential (𝓡∂ 2) (𝓡 2) B.coord x (curveVelocityWithin S true γ t) i = k := by
  subst hx
  have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡 2) B.coord (γ t)
      (differential (𝓡∂ 2) (𝓡 2) B.coord (γ t)) :=
    ((B.contMDiffOn_coord.contMDiffAt (B.isOpen_nbhd.mem_nhds hN)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h2 := h1.comp_hasMFDerivWithinAt t (hγ.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (differential (𝓡∂ 2) (𝓡 2) B.coord (γ t)).comp
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ (Icc 0 1) t)
  have h3' : HasFDerivWithinAt (fun r => B.coord (γ r)) L (Icc 0 1) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h2
  have h3 : HasDerivWithinAt (fun r => B.coord (γ r))
      (differential (𝓡∂ 2) (𝓡 2) B.coord (γ t) (curveVelocityWithin S true γ t)) (Icc 0 1) t :=
    h3'.hasDerivWithinAt
  have h4 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t h3
  have h5 : HasDerivWithinAt (fun r => B.coord (γ r) i) k (Icc 0 1) t := by
    have h := (((hasDerivAt_id t).const_mul k).const_add v).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    simp only [id_eq, mul_one] at h
    exact h.congr_of_eventuallyEq he (he.self_of_nhdsWithin ht)
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h4 h5

end MarkedSurface.BoundaryBox

namespace IdealArc

variable {S : MarkedSurface}

/-- End pieces at one height at the two ends of a band along the arc, in boxes at its ends. -/
structure BoundaryEnds (a : IdealArc S) where
  /-- The band. -/
  band : ℝ × ℝ → S.carrier
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ band {z | 0 ≤ z.2}
  injOn : InjOn band {z | 0 ≤ z.2}
  injective_mfderiv : ∀ z : ℝ × ℝ, 0 ≤ z.2 →
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) band {z | 0 ≤ z.2} z)
  mem_boundary_iff : ∀ z : ℝ × ℝ, 0 ≤ z.2 → (band z ∈ S.boundary ↔ z.2 = 0)
  notMem_marked : ∀ z : ℝ × ℝ, 0 ≤ z.2 → band z ∉ S.marked
  mem_inner : ∀ s, band (s, 0) ∈ a.inner
  /-- The boxes at the marked points. -/
  box : ∀ p : S.marked, BoundaryBox S p
  box_disjoint : Pairwise fun p q => Disjoint (box p).nbhd (box q).nbhd
  box_marked : ∀ p : S.marked, ∀ q ∈ S.marked, q ∈ (box p).nbhd → q = p
  /-- The first end. -/
  first : S.marked
  /-- The last end. -/
  last : S.marked
  first_eq : (first : S.carrier) = a 0
  last_eq : (last : S.carrier) = a 1
  /-- The sign at the first end. -/
  σ₀ : ℝ
  /-- The sign at the last end. -/
  σ₁ : ℝ
  /-- The time bound at the first end. -/
  β₀ : ℝ
  /-- The time bound at the last end. -/
  β₁ : ℝ
  /-- The height. -/
  ε : ℝ
  sq₀ : σ₀ * σ₀ = 1
  sq₁ : σ₁ * σ₁ = 1
  β₀_neg : β₀ < 0
  β₁_neg : β₁ < 0
  ε_pos : 0 < ε
  /-- The end piece at the first end. -/
  start : EndPiece (box first) band σ₀ β₀ (2 - β₁) ε
  /-- The end piece at the last end, for the band run backwards. -/
  finish : EndPiece (box last) (fun z => band (-z.1, z.2)) σ₁ β₁ (2 - β₀) ε
  flip : first = last → σ₁ = -σ₀

/-- A boundary ideal arc has such ends. -/
theorem exists_boundaryEnds (a : IdealArc S) (hb : S.BoundaryMarked) (ha : a.IsBoundary) :
    Nonempty a.BoundaryEnds := by
  obtain ⟨b, hbs, hbi, hbd, -, hbase, hbW, hbint, hb0, hb1⟩ :=
    a.exists_band_boundary ha isOpen_univ (subset_univ _)
  have hsig : ∀ s, b (s, 0) ∈ a.inner := fun s =>
    hbase s ▸ mem_image_of_mem _ ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩
  have hmb : ∀ z : ℝ × ℝ, 0 ≤ z.2 → (b z ∈ S.boundary ↔ z.2 = 0) := fun z hz => by
    refine ⟨fun h => by_contra fun h0 => hbint z (hz.lt_of_ne' h0) h, fun h => ?_⟩
    obtain ⟨s, y⟩ := z
    obtain rfl : y = 0 := h
    exact ha (hsig s)
  set F : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hF : ∀ z, F z = (-z.1, z.2) := fun z => by simp [F]
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.2}
  have hFH : MapsTo F H H := fun z hz => by
    show 0 ≤ (F z).2
    rw [hF]
    exact hz
  have hFi : LeftInverse F F := fun z => by simp [hF]
  have band₀ : IsEndBand b (a 0) := ⟨hbs, hbi, hbd, hmb, fun z hz => (hbW z hz).2, hb0⟩
  have band₁ : IsEndBand (fun z => b (-z.1, z.2)) (a 1) := by
    rw [show (fun z : ℝ × ℝ => b (-z.1, z.2)) = b ∘ F from funext fun z => by simp [hF]]
    refine ⟨hbs.comp F.contDiff.contMDiff.contMDiffOn hFH, hbi.comp hFi.injective.injOn hFH,
      fun z hz => ?_, fun z hz => ?_, fun z hz => (hbW _ (hFH hz)).2, hb1.comp ?_⟩
    · have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b ∘ F) H z
          ((mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H (F z)).comp F) :=
        ((hbs _ (hFH hz)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp z
          F.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hFH
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) H z := by
        rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt,
          show H = univ ×ˢ Ici (0 : ℝ) by ext; simp [H]]
        exact uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Ici 0 _ hz)
      rw [hd.mfderivWithin hu]
      exact (hbd _ (hFH hz)).comp hFi.injective
    · have h := hmb (F z) (hFH hz)
      rw [hF] at h
      simpa [hF] using h
    · rw [show (F : ℝ × ℝ → ℝ × ℝ) = Prod.map Neg.neg id from funext fun z => hF z]
      exact tendsto_neg_atBot_atTop.prodMap tendsto_id
  obtain ⟨B, hBd, hBm⟩ := exists_boundaryBoxes (P := S.marked) hb
  obtain ⟨P, hP⟩ : ∃ P : S.marked, (P : S.carrier) = a 0 := ⟨⟨_, a.zero_mem⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : S.marked, (Q : S.carrier) = a 1 := ⟨⟨_, a.one_mem⟩, rfl⟩
  rw [← hP] at band₀
  rw [← hQ] at band₁
  obtain ⟨σ₀, β₀, hσ₀, hβ₀, ht₀, hE₀⟩ := band₀.exists_endPiece (B P) P.2
  obtain ⟨σ₁, β₁, hσ₁, hβ₁, ht₁, hE₁⟩ := band₁.exists_endPiece (B Q) Q.2
  obtain ⟨ε, hε, ⟨E₀⟩, ⟨E₁⟩⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((hE₀ (2 - β₁)).and (hE₁ (2 - β₀)))).exists
  replace hε : 0 < ε := hε
  -- the two ends see the boundary of a loop from opposite sides
  have hflip : P = Q → σ₁ = -σ₀ := by
    rintro rfl
    by_contra hne
    obtain rfl : σ₁ = σ₀ := by
      rcases mul_self_eq_one_iff.1 hσ₀ with rfl | rfl <;>
        rcases mul_self_eq_one_iff.1 hσ₁ with rfl | rfl <;> simp_all
    obtain ⟨t, ⟨s, hs, hN, e⟩, ⟨s', hs', hN', e'⟩⟩ := (ht₀.and ht₁).exists
    have h0 : ∀ r, b (r, 0) ∈ (B P).nbhd → (B P).coord (b (r, 0)) 0 = 0 := fun r hr =>
      ((B P).coord_zero_iff _ hr).2 ((hmb (r, 0) le_rfl).2 rfl)
    have heq : (B P).coord (b (s, 0)) = (B P).coord (b (-s', 0)) :=
      PiLp.ext (Fin.forall_fin_two.2 ⟨(h0 _ hN).trans (h0 _ hN').symm,
        mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hσ₀) (e.trans e'.symm)⟩)
    have h := congrArg Prod.fst (hbi (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl)
      (((B P).point_coord _ hN).symm.trans
        ((congrArg (B P).point heq).trans ((B P).point_coord _ hN'))))
    simp only at h
    linarith
  exact ⟨⟨b, hbs, hbi, hbd, hmb, fun z hz => (hbW z hz).2, hsig, B, hBd, hBm, P, Q, hP, hQ, σ₀,
    σ₁, β₀, β₁, ε, hσ₀, hσ₁, hβ₀, hβ₁, hε, E₀, E₁, hflip⟩⟩

namespace BoundaryEnds

variable {a : IdealArc S} (D : a.BoundaryEnds)

/-- A point at positive signed coordinate in the box at a marked point is not marked. -/
lemma notMem_marked_box (p : S.marked) {x : S.carrier} {σ t : ℝ} (hx : x ∈ (D.box p).nbhd)
    (ht : 0 < t) (e : σ * (D.box p).coord x 1 = t) : x ∉ S.marked := fun hm => by
  rw [D.box_marked p x hm hx, (D.box p).coord_self] at e
  simp only [PiLp.zero_apply, mul_zero] at e
  exact ht.ne e

/-- The positive sides of the two boxes are disjoint. -/
lemma box_sides {x : S.carrier} {t t' : ℝ} (hx : x ∈ (D.box D.first).nbhd)
    (hx' : x ∈ (D.box D.last).nbhd) (ht : 0 < t) (ht' : 0 < t')
    (e : D.σ₀ * (D.box D.first).coord x 1 = t) :
    D.σ₁ * (D.box D.last).coord x 1 ≠ t' := fun e' => by
  by_cases h : D.first = D.last
  · rw [D.flip h, ← h] at e'
    linarith
  · exact disjoint_left.1 (D.box_disjoint h) hx hx'

/-- Between the ends of the first and last pieces a time in the band increases, following the
times of the pieces near their cuts. -/
lemma exists_time : ∃ s : ℝ → ℝ,
    (∀ t ∈ Ioo D.start.start (1 - D.finish.start), ContDiffAt ℝ ∞ s t ∧ 0 < deriv s t) ∧
      StrictMonoOn s (Ioo D.start.start (1 - D.finish.start)) ∧
      (∀ t ≤ D.start.stop, s t = D.start.time t) ∧
      ∀ t, 1 - D.finish.stop ≤ t → s t = -D.finish.time (1 - t) := by
  obtain ⟨b, hbs, hbi, hbd, hmb, hmk, hsig, B, hBd, hBm, P, Q, hP, hQ, σ₀, σ₁, β₀, β₁, ε, hσ₀,
    hσ₁, hβ₀, hβ₁, hε, E₀, E₁, hflip⟩ := D
  obtain ⟨hs0₀, hsc₀, hcd₀, hd₀⟩ := E₀.lt
  obtain ⟨hs0₁, hsc₁, hcd₁, hd₁⟩ := E₁.lt
  set c₀ := E₀.stop
  set c₁ := E₁.stop
  have hlen : 0 < 1 - c₁ - c₀ := by linarith
  -- the time in the band of the middle of the arc
  set k := (-β₁ - β₀) / (1 - c₁ - c₀) with hkdef
  have hk : 0 < k := div_pos (by linarith) hlen
  set m₀ := (c₀ + E₀.bound) / 2 with hm₀
  set m₁ := (c₁ + E₁.bound) / 2 with hm₁
  have hm₀' : c₀ < m₀ ∧ m₀ < E₀.bound := by constructor <;> rw [hm₀] <;> linarith
  have hm₁' : c₁ < m₁ ∧ m₁ < E₁.bound := by constructor <;> rw [hm₁] <;> linarith
  obtain ⟨hf₀, hf₀u, hf₀L⟩ := blend_spec (β := β₀) hm₀'.1 hm₀'.2 E₀.contDiffOn_time
    E₀.deriv_time_pos E₀.time_lt hk
  obtain ⟨hf₁, hf₁u, hf₁L⟩ := blend_spec (β := β₁) hm₁'.1 hm₁'.2 E₁.contDiffOn_time
    E₁.deriv_time_pos E₁.time_lt hk
  set f₀ := blend E₀.time c₀ m₀ β₀ k
  set f₁ := blend E₁.time c₁ m₁ β₁ k
  set s : ℝ → ℝ := fun t => if t ≤ 1 / 2 then f₀ t else -f₁ (1 - t)
  have hs₀ : ∀ t < 2 / 3, s t = f₀ t := fun t ht => by
    simp only [s]
    split_ifs with h
    · rfl
    · have hne : 1 - c₁ - c₀ ≠ 0 := hlen.ne'
      rw [hf₀L t (by linarith [not_le.1 h]), hf₁L (1 - t) (by linarith), hkdef]
      field_simp
      ring
  have hs₁ : ∀ t, 1 / 2 < t → s t = -f₁ (1 - t) := fun t ht => if_neg (not_le.2 ht)
  have hssm : ∀ t ∈ Ioo E₀.start (1 - E₁.start), ContDiffAt ℝ ∞ s t ∧ 0 < deriv s t := by
    intro t ht
    by_cases h : t < 2 / 3
    · have he : s =ᶠ[𝓝 t] f₀ := by
        filter_upwards [Iio_mem_nhds h] with r hr using hs₀ r hr
      exact ⟨(hf₀ t ht.1).1.congr_of_eventuallyEq he, he.deriv_eq ▸ (hf₀ t ht.1).2⟩
    · have he : s =ᶠ[𝓝 t] fun r => -f₁ (1 - r) := by
        filter_upwards [Ioi_mem_nhds (show 1 / 2 < t by linarith [not_lt.1 h])] with r hr
          using hs₁ r hr
      obtain ⟨h1, h2⟩ := hf₁ (1 - t) (by linarith [ht.2])
      refine ⟨((h1.comp (f := fun r : ℝ => 1 - r) t (by fun_prop)).neg).congr_of_eventuallyEq he,
        ?_⟩
      rw [he.deriv_eq, deriv.fun_neg, deriv_comp_const_sub, neg_neg]
      exact h2
  have hsm : StrictMonoOn s (Ioo E₀.start (1 - E₁.start)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hssm t ht).1.continuousAt.continuousWithinAt) fun t ht =>
        (hssm t (interior_subset ht)).2
  have hsl : ∀ t ≤ c₀, s t = E₀.time t := fun t ht => (hs₀ t (by linarith)).trans (hf₀u t ht)
  have hsr : ∀ t, 1 - c₁ ≤ t → s t = -E₁.time (1 - t) := fun t ht => by
    rw [hs₁ t (by linarith), hf₁u (1 - t) (by linarith)]
  exact ⟨s, hssm, hsm, hsl, hsr⟩

/-- The end pieces and the band between them make a smooth arc, transversal to the boundary at the
ends. -/
theorem exists_arc (hb : S.BoundaryMarked) : ∃ (γ : ℝ → S.carrier) (s : ℝ → ℝ),
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true γ t ≠ 0) ∧
    (∀ e, endVelocity S γ e 0 ≠ 0) ∧
    (γ 0 = γ 1 → ∀ r : ℝ, endVelocity S γ false ≠ r • endVelocity S γ true) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧
    ContinuousOn s (Icc D.start.stop (1 - D.finish.stop)) ∧
    StrictMonoOn s (Icc D.start.stop (1 - D.finish.stop)) ∧
    s D.start.stop = D.start.cut D.ε ∧ s (1 - D.finish.stop) = -D.finish.cut D.ε ∧
    (∀ t ≤ D.start.stop, γ t = D.start.arc t) ∧
    (∀ t, 1 - D.finish.stop ≤ t → γ t = D.finish.arc (1 - t)) ∧
    ∀ t ∈ Icc D.start.stop (1 - D.finish.stop), γ t = D.band (s t, D.ε) := by
  obtain ⟨s, hssm, hsm, hsl, hsr⟩ := D.exists_time
  obtain ⟨b, hbs, hbi, hbd, hmb, hmk, hsig, B, hBd, hBm, P, Q, hP, hQ, σ₀, σ₁, β₀, β₁, ε, hσ₀,
    hσ₁, hβ₀, hβ₁, hε, E₀, E₁, hflip⟩ := D
  dsimp only at hssm hsm hsl hsr ⊢
  obtain ⟨hs0₀, hsc₀, hcd₀, hd₀⟩ := E₀.lt
  obtain ⟨hs0₁, hsc₁, hcd₁, hd₁⟩ := E₁.lt
  set c₀ := E₀.stop
  set c₁ := E₁.stop
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.2}
  set γ : ℝ → S.carrier := fun t =>
    if t ≤ c₀ then E₀.arc t else if t < 1 - c₁ then b (s t, ε) else E₁.arc (1 - t) with hγdef
  have hγl : ∀ t ≤ c₀, γ t = E₀.arc t := fun t ht => if_pos ht
  have hγr : ∀ t, 1 - c₁ ≤ t → γ t = E₁.arc (1 - t) := fun t ht => by
    simp only [hγdef, if_neg (show ¬ t ≤ c₀ by linarith), if_neg (not_lt.2 ht)]
  have hγm : ∀ t ∈ Ioo E₀.start (1 - E₁.start), γ t = b (s t, ε) := fun t ht => by
    rcases le_or_gt t c₀ with h | h
    · rw [hγl t h, hsl t h, E₀.arc_eq t ⟨ht.1, by linarith⟩]
    rcases lt_or_ge t (1 - c₁) with h' | h'
    · simp only [hγdef, if_neg (not_le.2 h), if_pos h']
    · rw [hγr t h', hsr t h', E₁.arc_eq (1 - t) ⟨by linarith [ht.2], by linarith⟩]
  have hwhere : ∀ t ∈ Icc (0 : ℝ) 1,
      t < c₀ ∨ t ∈ Ioo E₀.start (1 - E₁.start) ∨ 1 - c₁ < t := fun t ht => by
    rcases lt_or_ge t c₀ with h | h
    · exact .inl h
    rcases le_or_gt t (1 - c₁) with h' | h'
    · exact .inr (.inl ⟨by linarith, by linarith⟩)
    · exact .inr (.inr h')
  have hHs : ∀ x : ℝ, H ∈ 𝓝 (x, ε) := fun x =>
    mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < ε from hε))
      fun z (hz : (0 : ℝ) < z.2) => hz.le
  have hγs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) := by
    intro t ht
    rcases hwhere t ht with h | h | h
    · refine ((E₀.contMDiffOn_arc t ⟨ht.1, by linarith⟩).mono_of_mem_nhdsWithin ?_)
        |>.congr_of_eventuallyEq ?_ (hγl t h.le)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
          with r hr hr'
        exact ⟨hr.1, (show r < c₀ from hr').trans hcd₀⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr
        exact hγl r (le_of_lt hr)
    · refine ((ContMDiffAt.comp (g := b) (f := fun r => (s r, ε)) t
        (hbs.contMDiffAt (hHs _)) ((hssm t h).1.prodMk contDiffAt_const).contMDiffAt
        ).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [Ioo_mem_nhds h.1 h.2] with r hr using hγm r hr
    · refine ((E₁.contMDiffOn_arc (1 - t) ⟨by linarith [ht.2], by linarith⟩).comp t
        (f := fun r : ℝ => 1 - r)
        (show ContDiff ℝ ∞ fun r : ℝ => 1 - r by fun_prop).contMDiff.contMDiffAt.contMDiffWithinAt
        (s := Icc 0 1 ∩ Ioi (1 - c₁)) fun r hr => ⟨by linarith [hr.1.2], ?_⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)))
        |>.congr_of_eventuallyEq ?_ (hγr t h.le)
      · have : (1 : ℝ) - c₁ < r := hr.2
        linarith
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with r hr
        exact hγr r (le_of_lt hr)
  -- the coordinates of the velocity near the ends
  have hvel₀ : ∀ t ∈ Ico 0 c₀, ∀ x, γ t = x →
      differential (𝓡∂ 2) (𝓡 2) (B P).coord x (curveVelocityWithin S true γ t) 1 = σ₀ := by
    intro t ht x hx
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨hN, -⟩ := E₀.arc_mem t ⟨ht.1, ht.2.trans hcd₀⟩
    rw [← hγl t ht.2.le, hx] at hN
    refine (B P).differential_velocity ht' (hγs t ht') hx hN 1 (v := 0) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with r hr hr'
    replace hr' : r < c₀ := hr'
    obtain ⟨-, e, -⟩ := E₀.arc_mem r ⟨hr.1, hr'.trans hcd₀⟩
    rw [hγl r hr'.le]
    linear_combination σ₀ * e - (B P).coord (E₀.arc r) 1 * hσ₀
  have hvel₁ : ∀ t ∈ Ioc (1 - c₁) 1, ∀ x, γ t = x →
      differential (𝓡∂ 2) (𝓡 2) (B Q).coord x (curveVelocityWithin S true γ t) 1 = -σ₁ := by
    intro t ht x hx
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    obtain ⟨hN, -⟩ := E₁.arc_mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← hγr t ht.1.le, hx] at hN
    refine (B Q).differential_velocity ht' (hγs t ht') hx hN 1 (v := σ₁) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)]
      with r hr hr'
    replace hr' : 1 - c₁ < r := hr'
    obtain ⟨-, e, -⟩ := E₁.arc_mem (1 - r) ⟨by linarith [hr.2], by linarith⟩
    rw [hγr r hr'.le]
    linear_combination σ₁ * e - (B Q).coord (E₁.arc (1 - r)) 1 * hσ₁
  have hγ0 : γ 0 = P ∧ γ 1 = Q := by
    refine ⟨?_, ?_⟩
    · rw [hγl 0 (by linarith), ← E₀.piece_top 0 ⟨le_rfl, by linarith⟩,
        E₀.piece_zero 1 (right_mem_Icc.2 zero_le_one)]
    · rw [hγr 1 (by linarith), sub_self, ← E₁.piece_top 0 ⟨le_rfl, by linarith⟩,
        E₁.piece_zero 1 (right_mem_Icc.2 zero_le_one)]
  have hend₀ : differential (𝓡∂ 2) (𝓡 2) (B P).coord P (endVelocity S γ false) 0 = 1 ∧
      differential (𝓡∂ 2) (𝓡 2) (B P).coord P (endVelocity S γ false) 1 = σ₀ := by
    simp only [endVelocity, endParam, cond_false, one_smul]
    refine ⟨(B P).differential_velocity (left_mem_Icc.2 zero_le_one) (hγs 0 (by simp))
      hγ0.1 (B P).mem_nbhd 0 (v := 0) ?_, hvel₀ 0 ⟨le_rfl, by linarith⟩ _ hγ0.1⟩
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
    filter_upwards [E₀.arc_start, Ico_mem_nhdsGE (show (0 : ℝ) < c₀ by linarith)] with r hr hr'
    rw [hγl r hr'.2.le, hr, zero_add, one_mul]
  have hend₁ : differential (𝓡∂ 2) (𝓡 2) (B Q).coord Q (endVelocity S γ true) 0 = 1 ∧
      differential (𝓡∂ 2) (𝓡 2) (B Q).coord Q (endVelocity S γ true) 1 = σ₁ := by
    simp only [endVelocity, endParam, cond_true, map_smul, PiLp.smul_apply, smul_eq_mul, neg_mul,
      one_mul]
    refine ⟨?_, by rw [hvel₁ 1 ⟨by linarith, le_rfl⟩ _ hγ0.2, neg_neg]⟩
    rw [(B Q).differential_velocity (right_mem_Icc.2 zero_le_one) (hγs 1 (by simp))
      hγ0.2 (B Q).mem_nbhd 0 (v := 1) (k := -1) ?_, neg_neg]
    have hT : Tendsto (fun r : ℝ => 1 - r) (𝓝[Icc 0 1] 1) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 1 0 (sub_self 1))
        |>.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun r hr => sub_nonneg.2 hr.2⟩
    filter_upwards [hT.eventually E₁.arc_start,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show 1 - c₁ < 1 by linarith))] with r hr hr'
    replace hr' : 1 - c₁ < r := hr'
    rw [hγr r hr'.le, hr]
    ring
  have hIsub : Icc c₀ (1 - c₁) ⊆ Ioo E₀.start (1 - E₁.start) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨γ, s, hγs, fun t ht hv => ?_, fun e => ?_, fun e r hr => ?_, fun t ht => ?_,
    fun t ht => (hssm t (hIsub ht)).1.continuousAt.continuousWithinAt, hsm.mono hIsub,
    (hsl c₀ le_rfl).trans E₀.cut_last.symm, ?_, hγl, hγr, fun t ht => hγm t (hIsub ht)⟩
  · -- the velocity vanishes nowhere
    rcases hwhere t ht with h | h | h
    · have := hvel₀ t ⟨ht.1, h⟩ _ rfl
      rw [hv, map_zero, PiLp.zero_apply] at this
      exact left_ne_zero_of_mul_eq_one hσ₀ this.symm
    · have h0 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
      obtain ⟨hs1, hs2⟩ := hssm t h
      have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r => (s r, ε)) t
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((deriv s t, (0 : ℝ)) : ℝ × ℝ))) :=
        (((hs1.differentiableAt (by simp)).hasDerivAt.prodMk
          (hasDerivAt_const t ε)).hasFDerivAt).hasMFDerivAt
      have hb' := ((hbs.contMDiffAt (hHs (s t))).mdifferentiableAt (by simp)).hasMFDerivAt
      have hc := (hb'.comp t hd).congr_of_eventuallyEq (f₁ := γ) (by
        filter_upwards [Ioo_mem_nhds h.1 h.2] with r hr using hγm r hr)
      have hinj := hbd (s t, ε) hε.le
      rw [mfderivWithin_of_mem_nhds (hHs (s t))] at hinj
      unfold curveVelocityWithin at hv
      rw [show paramDomain true = Icc (0 : ℝ) 1 from rfl,
        mfderivWithin_of_mem_nhds (Icc_mem_nhds h0.1 h0.2), hc.mfderiv] at hv
      have h1 := hinj (hv.trans (map_zero _).symm)
      exact hs2.ne' (congrArg Prod.fst
        (show ((deriv s t, (0 : ℝ)) : ℝ × ℝ) = 0 from (one_smul ℝ _).symm.trans h1))
    · have := hvel₁ t ⟨h, ht.2⟩ _ rfl
      rw [hv, map_zero, PiLp.zero_apply] at this
      exact left_ne_zero_of_mul_eq_one hσ₁ (neg_eq_zero.1 this.symm)
  · intro h0
    cases e
    · have := ((B P).differential_zero_iff (B P).mem_nbhd (hb P.2) _).2 h0
      rw [hend₀.1] at this
      exact one_ne_zero this
    · have := ((B Q).differential_zero_iff (B Q).mem_nbhd (hb Q.2) _).2 h0
      rw [hend₁.1] at this
      exact one_ne_zero this
  · obtain rfl : P = Q := Subtype.ext (hγ0.1.symm.trans (e.trans hγ0.2))
    obtain ⟨h1, h2⟩ := hend₀
    rw [hr, map_smul, PiLp.smul_apply, hend₁.1, smul_eq_mul, mul_one] at h1
    rw [hr, map_smul, PiLp.smul_apply, hend₁.2, smul_eq_mul, h1, one_mul, hflip rfl] at h2
    exact left_ne_zero_of_mul_eq_one hσ₀ (by linarith)
  · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hbd' => ?_
    replace hbd' : γ t ∈ S.boundary := hbd'
    rcases hwhere t (Ioo_subset_Icc_self ht) with h | h | h
    · obtain ⟨hN, -, hp⟩ := E₀.arc_mem t ⟨ht.1.le, by linarith⟩
      rw [hγl t h.le] at hbd'
      exact (hp ht.1).ne' (((B P).coord_zero_iff _ hN).2 hbd')
    · rw [hγm t h] at hbd'
      exact hε.ne' ((hmb _ hε.le).1 hbd')
    · obtain ⟨hN, -, hp⟩ := E₁.arc_mem (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [hγr t h.le] at hbd'
      exact (hp (by linarith [ht.2])).ne' (((B Q).coord_zero_iff _ hN).2 hbd')
  · rw [hsr _ le_rfl, sub_sub_cancel]
    exact congrArg Neg.neg E₁.cut_last.symm

end BoundaryEnds

end IdealArc

end Canon
