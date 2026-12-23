/-
Fibre-preserving maps read on a cover by the plane times the circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Triangle.CoverChart
import Canon.Lemmas.Topology.PlanarRotation

/-!
# Fibre-preserving maps that commute with the deck group

A lift of a fibre-preserving homeomorphism carries circles to circles and so has a map of the
plane. If the lift commutes with the deck group, the map of the plane keeps the fixed point of
each rotation, so each exceptional fibre is kept; if its winding at infinity is one, the map of
the base reverses no exceptional chart.

## Main results

* `NormalSurfaces.SeifertClass.FibreCover.fst_lift_eq`
* `NormalSurfaces.SeifertClass.FibreCover.fibreMk_map_centre`
* `NormalSurfaces.SeifertClass.FibreCover.not_eventually_conj`
-/

open Set Filter Topology Manifold3 Metric
open scoped ComplexConjugate

namespace NormalSurfaces.SeifertClass.FibreCover

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {G : Type*} [Group G]
  [Countable G] {P : FibreCover S G} {u : M ≃ₜ M} {H : ℂ × Circle ≃ₜ ℂ × Circle}

/-- A lift of a fibre-preserving map carries circles to circles. -/
theorem fst_lift_eq (hu : ∀ x y, S.fibres x y ↔ S.fibres (u x) (u y))
    (hproj : ∀ a, P.proj (H a) = u (P.proj a)) (z : ℂ) (w w' : Circle) :
    (H (z, w)).1 = (H (z, w')).1 := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hA : IsPreconnected (range fun v : Circle => (H (z, v)).1) :=
    isPreconnected_range (continuous_fst.comp (H.continuous.comp (by fun_prop)))
  have hsub : range (fun v : Circle => (H (z, v)).1) ⊆
      range fun q : G => P.planeMap q (H (z, w)).1 := by
    rintro _ ⟨v, rfl⟩
    have h : S.fibres (P.proj (H (z, w))) (P.proj (H (z, v))) := by
      rw [hproj, hproj, ← hu]
      exact (P.fibres_iff _ _).2 ⟨1, by
        show (P.deck 1 (z, w)).1 = _
        rw [P.deck_one]⟩
    obtain ⟨q, hq⟩ := (P.fibres_iff _ _).1 h
    exact ⟨q, (P.fst_deck q _).symm.trans hq⟩
  exact ((countable_range _).mono hsub).isTotallyDisconnected _ Subset.rfl hA
    ⟨w, rfl⟩ ⟨w', rfl⟩

/-- The map of the plane of a lift that commutes with the deck group does so too, and is
injective. -/
theorem lift_plane (hu : ∀ x y, S.fibres x y ↔ S.fibres (u x) (u y))
    (hproj : ∀ a, P.proj (H a) = u (P.proj a))
    (hcomm : ∀ q a, H (P.deck q a) = P.deck q (H a)) :
    (Function.Injective fun z : ℂ => (H (z, 1)).1) ∧
      ∀ q z, (H (P.planeMap q z, 1)).1 = P.planeMap q (H (z, 1)).1 := by
  refine ⟨fun z z' hz => ?_, fun q z => ?_⟩
  · have hsymm : ∀ a, P.proj (H.symm a) = u.symm (P.proj a) := fun a => by
      rw [eq_comm, u.symm_apply_eq, ← hproj, H.apply_symm_apply]
    have hu' : ∀ x y, S.fibres x y ↔ S.fibres (u.symm x) (u.symm y) := fun x y => by
      rw [hu (u.symm x) (u.symm y), u.apply_symm_apply, u.apply_symm_apply]
    have h := fst_lift_eq hu' hsymm (H (z, 1)).1 (H (z, 1)).2 (H (z', 1)).2
    rw [Prod.mk.eta, show ((H (z, 1)).1, (H (z', 1)).2) = H (z', 1) from Prod.ext hz rfl,
      H.symm_apply_apply, H.symm_apply_apply] at h
    exact h
  · rw [← P.fst_deck q (H (z, 1)), ← hcomm, fst_lift_eq hu hproj _ 1 (P.deck q (z, 1)).2]
    rfl

variable (hπ : IsFibreCovering S P.projMap) {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
  {j : ℂ → Quotient S.fibres}
include hπ

/-- The chart of an exceptional tube, its centre being kept by the map of the plane. -/
theorem exists_fixedChart (h : S.IsTubeChart p q φ j) (hq : 2 ≤ q)
    (hu : ∀ x y, S.fibres x y ↔ S.fibres (u x) (u y))
    (hproj : ∀ a, P.proj (H a) = u (P.proj a))
    (hcomm : ∀ q a, H (P.deck q a) = P.deck q (H a)) :
    ∃ χ : ℂ → ℂ, IsOpenEmbedding χ ∧ (H (χ 0, 1)).1 = χ 0 ∧
      ∀ x w, S.fibreMk (P.proj (χ x, w)) = j (x ^ q) := by
  obtain ⟨τ, χ, hχ, hτ, hrot, hj⟩ := P.exists_rotationChart hπ h
  refine ⟨χ, hχ, ?_, hj⟩
  have hper : ∀ (k : ℕ) (w : ℂ), (P.planeMap τ)^[k] w = P.planeMap (τ ^ k) w := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', ih, pow_succ', P.planeMap_mul]
  refine Complex.eq_of_isFixedPt_of_rotation (P.continuous_planeMap τ) (n := q) (k := -p)
    (by omega) (fun hd => ?_) (fun w => by rw [hper, hτ, P.planeMap_one]) hχ rfl hrot ?_
  · have h1 := h.isTube.isCoprime.isUnit_of_dvd' (dvd_neg.1 hd) dvd_rfl
    rcases Int.isUnit_iff.1 h1 with e | e <;> omega
  · rw [← (lift_plane hu hproj hcomm).2]
    congr 3
    simpa using hrot 0

/-- **An exceptional fibre is kept.** -/
theorem fibreMk_map_centre (h : S.IsTubeChart p q φ j) (hq : 2 ≤ q)
    (hu : ∀ x y, S.fibres x y ↔ S.fibres (u x) (u y))
    (hproj : ∀ a, P.proj (H a) = u (P.proj a))
    (hcomm : ∀ q a, H (P.deck q a) = P.deck q (H a)) {x : M} (hx : S.fibreMk x = j 0) :
    S.fibreMk (u x) = j 0 := by
  obtain ⟨χ, -, hfix, hj⟩ := exists_fixedChart hπ h hq hu hproj hcomm
  have h0 : ∀ w, S.fibreMk (P.proj (χ 0, w)) = j 0 := fun w => by
    rw [hj, zero_pow (by omega)]
  have hxy : S.fibres x (P.proj (χ 0, 1)) := Quotient.exact (hx.trans (h0 1).symm)
  refine (Quotient.sound ((hu _ _).1 hxy)).trans ?_
  rw [← hproj, show H (χ 0, 1) = (χ 0, (H (χ 0, 1)).2) from Prod.ext hfix rfl]
  exact h0 _

/-- **No exceptional chart is reflected.** -/
theorem not_eventually_conj (h : S.IsTubeChart p q φ j) (hq : 2 ≤ q)
    (hu : ∀ x y, S.fibres x y ↔ S.fibres (u x) (u y))
    (hproj : ∀ a, P.proj (H a) = u (P.proj a))
    (hcomm : ∀ q a, H (P.deck q a) = P.deck q (H a))
    (hwind : ∀ z, (H (z, 1)).1 = z → ∃ R > 0,
      Circle.winding (fun y => Jordan.dir ((H (y, 1)).1 - z)) z R = 1) :
    ¬ ∀ᶠ v in 𝓝 0, ∀ x, S.fibreMk x = j v → S.fibreMk (u x) = j (conj v) := by
  intro hev
  obtain ⟨χ, hχ, hfix, hj⟩ := exists_fixedChart hπ h hq hu hproj hcomm
  set g : ℂ → ℂ := fun y => (H (y, 1)).1 with hg
  have hgc : Continuous g := continuous_fst.comp (H.continuous.comp (by fun_prop))
  obtain ⟨R, hR, hwind⟩ := hwind _ hfix
  -- in the chart the map is a power root of the conjugation
  have hrange : ∀ᶠ x in 𝓝 (0 : ℂ), g (χ x) ∈ range χ ∧
      ∀ y, S.fibreMk y = j (x ^ q) → S.fibreMk (u y) = j (conj (x ^ q)) := by
    refine Eventually.and ?_
      ((continuous_pow q).tendsto' 0 0 (zero_pow (by omega)) |>.eventually hev)
    refine (hgc.comp hχ.continuous).continuousAt.preimage_mem_nhds (x := (0 : ℂ))
      (hχ.isOpen_range.mem_nhds ?_)
    exact ⟨0, hfix.symm⟩
  obtain ⟨ε, hε, hball⟩ := nhds_basis_ball.eventually_iff.1 hrange
  let e := hχ.toOpenPartialHomeomorph χ
  let r : ℂ → ℂ := fun x => e.symm (g (χ x))
  have hr : ∀ x ∈ ball (0 : ℂ) ε, χ (r x) = g (χ x) ∧ r x ^ q = conj x ^ q :=
    fun x hx => by
    obtain ⟨⟨y, hy⟩, hbase⟩ := hball hx
    have hry : r x = y := by
      simp only [r, ← hy, e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    refine ⟨by rw [hry, hy], h.isOpenEmbedding.injective ?_⟩
    rw [hry, ← map_pow, ← hbase _ (hj x 1), ← hproj, ← hj y (H (χ x, 1)).2, hy]
  have hrc : ContinuousOn r (ball 0 ε) := fun x hx => by
    refine (ContinuousAt.comp (e.symm.continuousAt ?_)
      (hgc.comp hχ.continuous).continuousAt).continuousWithinAt
    obtain ⟨⟨y, hy⟩, -⟩ := hball hx
    simpa [e] using ⟨y, hy⟩
  -- the root is constant on the punctured disc
  have hconn : IsPreconnected (ball (0 : ℂ) ε \ {0}) := by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    have e : ball (0 : ℂ) ε \ {0} =
        (fun a : ℝ × Circle => (a.1 : ℂ) * a.2) '' (Ioo 0 ε ×ˢ univ) := by
      ext x
      constructor
      · rintro ⟨hx, hx0⟩
        exact ⟨(‖x‖, Jordan.dir x),
          ⟨⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx⟩, trivial⟩,
          Jordan.norm_mul_dir hx0⟩
      · rintro ⟨⟨s, v⟩, ⟨⟨hs, hs'⟩, -⟩, rfl⟩
        exact ⟨by simpa [abs_of_pos hs, Circle.norm_coe] using hs', by simp [hs.ne']⟩
    rw [e]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
      (Continuous.continuousOn (by fun_prop))
  have hroots : (fun x => r x / conj x) '' (ball (0 : ℂ) ε \ {0}) ⊆ {c | c ^ q = 1} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : conj x ≠ 0 := (map_ne_zero _).2 hx.2
    show (r x / conj x) ^ q = 1
    rw [div_pow, (hr x hx.1).2, div_self (pow_ne_zero _ hx0)]
  have hfin : {c : ℂ | c ^ q = 1}.Finite :=
    (Polynomial.nthRoots q (1 : ℂ)).toFinset.finite_toSet.subset fun c hc => by
      simpa [Polynomial.mem_nthRoots (by omega : 0 < q)] using hc
  have hcont : ContinuousOn (fun x => r x / conj x) (ball (0 : ℂ) ε \ {0}) :=
    (hrc.mono sdiff_subset).div Complex.continuous_conj.continuousOn fun x hx =>
      (map_ne_zero _).2 hx.2
  have hsub := hfin.countable.isTotallyDisconnected _ hroots (hconn.image _ hcont)
  obtain ⟨c, hc, hrx⟩ : ∃ c : ℂ,
      c ^ q = 1 ∧ ∀ x ∈ ball (0 : ℂ) ε, r x = c * conj x := by
    obtain ⟨x₀, hx₀⟩ : (ball (0 : ℂ) ε \ {0}).Nonempty :=
      ⟨(ε / 2 : ℝ), by simp [abs_of_pos hε, hε], by simp [hε.ne']⟩
    refine ⟨_, hroots ⟨x₀, hx₀, rfl⟩, fun x hx => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · have := (hr 0 hx).2
      rw [map_zero, zero_pow (by omega), pow_eq_zero_iff (by omega)] at this
      simp [this]
    · have := hsub (mem_image_of_mem _ (show x ∈ ball (0 : ℂ) ε \ {0} from ⟨hx, hx0⟩))
        (mem_image_of_mem _ hx₀)
      show r x = r x₀ / conj x₀ * conj x
      rw [← this, div_mul_cancel₀ _ ((map_ne_zero _).2 hx0)]
  have hc1 : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hc (by omega)
  refine Complex.not_eventually_reflection hgc (lift_plane hu hproj hcomm).1 hfix hR hwind hχ rfl
    ⟨c, mem_sphere_zero_iff_norm.2 hc1⟩ ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) hε] with x hx
  rw [← (hr x hx).1, hrx x hx]

end NormalSurfaces.SeifertClass.FibreCover
