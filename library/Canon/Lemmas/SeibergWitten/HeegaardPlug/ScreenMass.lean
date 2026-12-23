/-
The lengths of the spinors of exact lines that follow a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorSizes
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField

/-!
# The lengths of the spinors on some closed pages

The mass of a solution measures the part `α` of its spinors. Where the field of a plug does not move
the other part is small, so the mass bounds the difference of the squares of the lengths of the
spinors and of the vacuum, too. For lines that follow a disc this is bounded at all times over the
closed pages `F.screen`.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.FollowDisc.exists_forall_integral_screen_le`
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} [MeasurableSpace M] [BorelSpace M] {P : PathSequence o}
  {A : Set M} {ε D : ℝ}

section

variable [T2Space M] [CompactSpace M] (hPF : ∀ n, P.field n = F.toExactField)
  (hH : Disjoint F.handles (F.inner ε))
  (hP : ∀ᶠ n in atTop, ∀ S, LargeField.IsPathOn (P.field n).isFrame
    (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S
      (F.inner ε) (P.path n))
include hPF hH hP

/-- The spinors are not much longer than one off the edges of the pages. -/
theorem exists_forall_norm_sq_le {K : Set M} (hK : IsCompact K) (hKF : K ⊆ F.inner ε) :
    ∃ κ, ∀ᶠ n in atTop, ∀ t, ∀ y ∈ K, ‖(P.path n t).2 y‖ ^ 2 ≤ 1 + κ / P.strength n := by
  have hr := P.tendsto_strength.eventually_gt_atTop 0
  refine hK.induction_on (p := fun K => ∃ κ, ∀ᶠ n in atTop, ∀ t, ∀ y ∈ K,
    ‖(P.path n t).2 y‖ ^ 2 ≤ 1 + κ / P.strength n) ⟨0, .of_forall fun n t y hy => hy.elim⟩
    (fun K K' hKK ⟨κ, h⟩ => ⟨κ, h.mono fun n hn t y hy => hn t y (hKK hy)⟩)
    (fun K K' ⟨κ, h⟩ ⟨κ', h'⟩ => ⟨max κ κ', ?_⟩) fun x hx => ?_
  · filter_upwards [h, h', hr] with n h1 h2 hr t y hy
    obtain hy | hy := hy
    · refine (h1 t y hy).trans ?_
      gcongr
      exact le_max_left κ κ'
    · refine (h2 t y hy).trans ?_
      gcongr
      exact le_max_right κ κ'
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hO := F.isOpen_inner ε
  obtain ⟨v, hv, hv1, hvF⟩ := exists_unit_field_eventuallyEq F.contMDiff (x := x)
    (eventually_of_mem (hO.mem_nhds (hKF hx)) fun y hy => F.dotProduct_self y fun h1 =>
      disjoint_left.1 hH h1 hy)
  obtain ⟨C, hC⟩ := MovingPath.exists_isFieldAt_const F.isFrame (l := fun _ => 1) contMDiff_const hv
    (fun _ => one_pos) hv1
  obtain ⟨O, hOv, hO', hxO⟩ := mem_nhds_iff.1 (hvF.and (hO.mem_nhds (hKF hx)))
  obtain ⟨B, hB, hxB, hBO⟩ := exists_compact_subset hO' hxO
  obtain ⟨A, hA, hxA, hAB⟩ := exists_compact_subset isOpen_interior hxB
  have hd := P.contMDiff_direction_field 0
  have hd1 := P.direction_field_self 0
  rw [hPF] at hd hd1
  obtain ⟨κ, -, H⟩ := MovingPath.exists_defect_nonneg_inside (he := F.isFrame) hd hd1 C
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hB)
    ((isCompact_singleton (x := (0 : ℝ))).prod hA) (by
      rw [interior_prod_eq, interior_Icc]
      exact prod_mono (singleton_subset_iff.2 (by norm_num)) hAB)
  refine ⟨A, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxA), κ, ?_⟩
  have hs : LargeField.IsSameOn F.isFrame F.isFrame (fun x => F.vector (P.direction x) x)
      (fun x => F.vector (P.direction x) x) F.field v O :=
    ⟨hO', fun _ _ _ => rfl, fun _ _ => rfl, fun y hy => (hOv hy).1.symm⟩
  filter_upwards [hP, hr] with n hn hr t y hy
  rw [hPF] at hn
  have h1 := H (fun _ _ => 1) (fun _ => v) (P.strength n) (fun s => P.path n (s + t)) hr
    (fun p hp => ⟨hC _ _, MovingPath.isPathAt_const_iff.2 (hs.isPathAt (hBO hp.2)
      ((hn (|p.1 + t| + 1)).isPathAt (p.1 + t) (by linarith [abs_nonneg (p.1 + t)]) p.2
        (hOv (hBO hp.2)).2).comp_add_const)⟩) (0, y) ⟨rfl, hy⟩
  simp only [MovingPath.defect, zero_add] at h1
  linarith

/-- The lengths of the spinors over a compact set, from the mass. -/
theorem exists_forall_integral_length_le {K : Set M} (hK : IsCompact K) (hKF : K ⊆ F.inner ε)
    (hm : ∃ C, ∀ᶠ n in atTop, ∀ τ, (P.shift fun _ => τ).mass n 1 K ≤ C) :
    ∃ E, ∀ᶠ n in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ K,
      P.strength n * |1 - ‖(P.path n p.1).2 p.2‖ ^ 2| ∂(volume.prod (frameVolume F.frame)) ≤ E := by
  obtain ⟨κ, h1⟩ := exists_forall_norm_sq_le hPF hH hP hK hKF
  obtain ⟨C, hC⟩ := hm
  refine ⟨C + 2 * |κ| * (frameVolume F.frame).real K, ?_⟩
  filter_upwards [h1, hC, hP, P.tendsto_strength.eventually_gt_atTop 0] with n h1 hC hn hr s
  have := isFiniteMeasure_frameVolume (P.field n).isFrame
  obtain rfl | ⟨y₀, hy₀⟩ := K.eq_empty_or_nonempty
  · simpa [PathSequence.mass, LargeField.mass] using hC s
  have hz := ((hn 1).isPathAt 0 (by simp) y₀ (hKF hy₀)).smooth
  let f (p : ℝ × M) : ℝ := P.strength n * |1 - ‖LargeField.alphaPath (P.field n).isFrame
    (fun x => (P.field n).vector (P.direction x) x) (P.field n).field (P.path n) p.1 p.2‖ ^ 2|
  have hf : Continuous f := continuous_const.mul (continuous_const.sub
    ((LargeField.isSmoothFunctionFamily_alphaPath (P.contMDiff_direction_field n)
      (P.field n).contMDiff hz).continuous.norm.pow 2)).abs
  have h0 : Continuous fun p : ℝ × M => P.strength n * |1 - ‖(P.path n p.1).2 p.2‖ ^ 2| :=
    continuous_const.mul (continuous_const.sub (hz.2.continuous.norm.pow 2)).abs
  have hI : IsCompact (Icc s (s + 1) ×ˢ K) := isCompact_Icc.prod hK
  have hfi := hf.continuousOn.integrableOn_compact
    (μ := volume.prod (frameVolume (P.field n).frame)) hI
  -- the length of the part along the field is at most that of the spinor
  have h2 (p : ℝ × M) (hp : p ∈ Icc s (s + 1) ×ˢ K) :
      P.strength n * |1 - ‖(P.path n p.1).2 p.2‖ ^ 2| ≤ f p + 2 * |κ| := by
    have h3 := h1 p.1 p.2 hp.2
    have hF1 : (P.field n).field p.2 ⬝ᵥ (P.field n).field p.2 = 1 := by
      rw [hPF]
      exact F.dotProduct_self _ fun h => disjoint_left.1 hH h (hKF hp.2)
    have h4 := LargeField.norm_sq_eq (φ := (P.path n p.1).2 p.2) hF1 (P.direction_field_self n p.2)
    have h5 : |1 - ‖(P.path n p.1).2 p.2‖ ^ 2| ≤ |1 - ‖LargeField.alphaPath (P.field n).isFrame
        (fun x => (P.field n).vector (P.direction x) x) (P.field n).field (P.path n) p.1 p.2‖ ^ 2| +
          2 * (|κ| / P.strength n) := by
      have h6 : κ / P.strength n ≤ |κ| / P.strength n := by
        gcongr
        exact le_abs_self κ
      have h7 : 0 ≤ |κ| / P.strength n := by positivity
      refine abs_le'.2 ⟨?_, ?_⟩
      · refine le_trans ?_ (add_le_add_left (le_abs_self _) _)
        rw [h4, LargeField.alphaPath]
        linarith [sq_nonneg ‖LargeField.betaPart ((P.field n).field p.2)
          (SeibergWitten.direction (P.field n).isFrame
            (fun x => (P.field n).vector (P.direction x) x) p.2) ((P.path n p.1).2 p.2)‖]
      · linarith [abs_nonneg (1 - ‖LargeField.alphaPath (P.field n).isFrame (fun x =>
          (P.field n).vector (P.direction x) x) (P.field n).field (P.path n) p.1 p.2‖ ^ 2)]
    calc P.strength n * |1 - ‖(P.path n p.1).2 p.2‖ ^ 2| ≤ _ := mul_le_mul_of_nonneg_left h5 hr.le
      _ = f p + 2 * |κ| := by
        rw [mul_add, mul_left_comm _ 2, mul_div_cancel₀ _ hr.ne']
  have h3 : ∫ p in Icc s (s + 1) ×ˢ K, f p ∂(volume.prod (frameVolume (P.field n).frame)) ≤ C := by
    let g (t : ℝ) : ℝ := ∫ y in K, f (t, y) ∂frameVolume (P.field n).frame
    have hg : Continuous g :=
      LargeField.continuous_setIntegral_frameVolume (P.field n).isFrame K ⟨f, hf⟩
    have hg0 (t : ℝ) : 0 ≤ g t := integral_nonneg fun y => mul_nonneg hr.le (abs_nonneg _)
    rw [setIntegral_prod _ hfi, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in s..s + 1, g t ≤ ∫ t in (-1 + s)..(1 + s), g t :=
          intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
            (ae_of_all _ hg0) (hg.intervalIntegrable _ _)
      _ = (P.shift fun _ => s).mass n 1 K := (intervalIntegral.integral_comp_add_right g s).symm
      _ ≤ C := hC s
  rw [← hPF n]
  have hci : IntegrableOn (fun _ => 2 * |κ|) (Icc s (s + 1) ×ˢ K)
    (volume.prod (frameVolume (P.field n).frame)) := integrableOn_const hI.measure_lt_top.ne
  refine (setIntegral_mono_on (h0.continuousOn.integrableOn_compact hI) (hfi.add hci)
    hI.measurableSet h2).trans ?_
  rw [integral_add' hfi hci, setIntegral_const, measureReal_prod_prod, Real.volume_real_Icc,
    add_sub_cancel_left, max_eq_left zero_le_one, one_mul, smul_eq_mul, mul_comm]
  exact add_le_add_left h3 _

end

namespace PlugField

omit [MeasurableSpace M] [BorelSpace M] in
/-- The screen lies off the edges of the pages. -/
theorem screen_subset_inner (F : PlugField o ι a b c thin T L) (hT : 6 < T) (hε : ε < 1 / 4) :
    F.screen ⊆ F.inner ε := by
  intro x hx
  rcases F.screen_subset_middle hT hx with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨p, hp, rfl⟩
  · exact .inl (.inl ⟨q, ⟨hq.1, trivial, by linarith [hq.2.1], by linarith [hq.2.2]⟩, rfl⟩)
  · refine .inl (.inr (F.back.map_source (F.back_source ▸ ?_)))
    exact ⟨⟨by linarith [hq.2.1], hq.2.2⟩, fun h => absurd hq.2.1 h.not_gt⟩
  · exact .inr ⟨p, lt_of_le_of_lt hp (half_lt_self F.short.radius_pos), rfl⟩

namespace FollowDisc

variable [T2Space M] [CompactSpace M] [RiemannSurface S] {d : M → Fin 3 → ℝ} {ε₁ c₀ : ℝ}
  {J : Type*} {E : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
  {q : J → SymmetricProductSpace S g} {C : PageFunction c → ℝ}
  {V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {x y : J × ℕ}

/-- **The lengths of the spinors on some closed pages**, for lines that follow a disc, at all
times. -/
theorem exists_forall_integral_screen_le (h : F.FollowDisc A d ε₁ c₀ D E q C V u x y P)
    (hA : IsClosed A) (hFA : F.handles ⊆ A) (hAF : Disjoint A (F.inner ε))
    (hp : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page q)
    (hD : IsPlugDiagram a b c T) (hε : ε < 1 / 4) (hF : F.IsFine ε₁)
    (hx : q x.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hy : q y.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {R : ℝ}
    (hn : ∀ᶠ n in atTop, ∀ t, (t < -R → IsNearLabel P F ε₁ (q x.1) x.2 n t) ∧
      (R < t → IsNearLabel P F ε₁ (q y.1) y.2 n t)) :
    ∃ E, ∀ᶠ n in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ F.screen,
      P.strength n * |1 - ‖(P.path n p.1).2 p.2‖ ^ 2| ∂(volume.prod (frameVolume F.frame)) ≤ E := by
  have hK := F.screen_subset_inner hD.lt hε
  exact exists_forall_integral_length_le h.field_eq (hAF.mono_left hFA)
    (h.eventually_isPathOn_inner hA hFA hAF) F.isCompact_screen hK (h.exists_forall_mass_le hA hFA
      hAF hp hD (by linarith) hF hx hy hn F.isCompact_screen hK zero_le_one)

end FollowDisc

end PlugField

end SeibergWitten.HeegaardPlug
