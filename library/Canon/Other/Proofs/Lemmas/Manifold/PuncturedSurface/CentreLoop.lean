import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CollarComplementGroup
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarPeripheral
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.BandRegion
import Canon.Other.Proofs.Lemmas.Topology.ExtendHom
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops
import Mathlib.Analysis.Complex.Circle

/-!
# The loop round a puncture generates the kernel

Where a surface has its puncture at the centre of an embedded plane, the loops which die in the
surface are the products of conjugates of the unit circle of that plane.

## Main results

* `Canon.tie_mem_normalClosure_circle`
* `Canon.ker_map_compl_centre`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval Real
open Path.Homotopic.Quotient (mk)
open Canon.AxisPunctures (tie tieHom)

namespace Canon

variable {S : Type*} [TopologicalSpace S] {φ : ℂ → S} {x b : ({φ 0}ᶜ : Set S)}

/-- A loop in the punctured plane, tied to the base point, is in the normal closure of the unit
circle. -/
theorem tie_mem_normalClosure_circle (hφ : IsOpenEmbedding φ) (hb : (b : S) = φ 1)
    (w : Path x b) (ℓ : Path b b) (hℓ : ∀ t : I, (ℓ t : S) = φ (Circle.exp (2 * π * t)))
    {a : ({φ 0}ᶜ : Set S)} (c : Path x a) (l : Path a a) (hl : ∀ t, (l t : S) ∈ range φ) :
    FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm)) ∈
      Subgroup.normalClosure {FundamentalGroup.fromPath (mk ((w.trans ℓ).trans w.symm))} := by
  have hκ : IsOpenEmbedding (φ ∘ expPolarPoint) := hφ.comp isOpenEmbedding_expPolarPoint
  have hmem : ∀ p, φ (expPolarPoint p) ∈ ({φ 0}ᶜ : Set S) := fun p e => by
    have h := norm_expPolarPoint p
    rw [hφ.injective (mem_singleton_iff.1 e), norm_zero] at h
    exact (Real.exp_pos _).ne h
  let G : C(ℝ × ℝ, ({φ 0}ᶜ : Set S)) :=
    ⟨fun q => ⟨φ (expPolarPoint (Circle.exp q.1, q.2)), hmem _⟩,
      (hκ.continuous.comp (by fun_prop)).subtype_mk _⟩
  let g : C(ℝ, ({φ 0}ᶜ : Set S)) := ⟨fun t => G (2 * π * t, 0), by fun_prop⟩
  have hper : Periodic g 1 := fun t => Subtype.ext (by
    simp [g, G, mul_add, Circle.exp_add])
  obtain rfl : b = g 0 := Subtype.ext (by simp [hb, g, G, expPolarPoint])
  -- a lift of the loop to the plane of angle and height
  have hP : ∀ t, ∃ p, φ (expPolarPoint p) = l t := fun t => by
    obtain ⟨z, hz⟩ := hl t
    have hz0 : z ≠ 0 := fun e => (l t).2 (by simp [← hz, e])
    exact ⟨circleProdRealHomeomorph.symm ⟨z, hz0⟩, (congrArg φ (congrArg Subtype.val
      (circleProdRealHomeomorph.apply_symm_apply ⟨z, hz0⟩))).trans hz⟩
  choose P hP using hP
  have hPc : Continuous P := hκ.isEmbedding.continuous_iff.2
    (by convert continuous_subtype_val.comp l.continuous using 1; exact funext hP)
  let θ := Circle.isCoveringMap_exp.liftPath ⟨fun t => (P t).1, hPc.fst⟩
    (Complex.arg (P 0).1) (Circle.exp_arg _).symm
  have hθ : ∀ t, Circle.exp (θ t) = (P t).1 := congrFun
    (Circle.isCoveringMap_exp.liftPath_lifts _ _ _)
  have hG : ∀ t, G (θ t, (P t).2) = l t := fun t => Subtype.ext (by
    show φ (expPolarPoint (Circle.exp (θ t), _)) = _
    rw [hθ]; exact hP t)
  have h10 : P 1 = P 0 :=
    hκ.injective ((hP 1).trans ((congrArg Subtype.val (l.target.trans l.source.symm)).trans
      (hP 0).symm))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hθ 1).trans ((congrArg Prod.fst h10).trans (hθ 0).symm))
  let u : ℝ × ℝ := (θ 0, (P 0).2)
  let v : ℝ × ℝ := (2 * π * m, 0)
  have hL1 : ((θ 1, (P 1).2) : ℝ × ℝ) = u + v :=
    Prod.ext (by simp [u, v, hm]; ring) (by simp [u, v, h10])
  let L : Path u (u + v) := ⟨⟨fun t => (θ t, (P t).2), by fun_prop⟩, rfl, hL1⟩
  let A : Path (0 : ℝ × ℝ) u := Path.segment 0 u
  let B : Path v (u + v) := ⟨⟨fun t => A t + v, by fun_prop⟩, by simp, by simp⟩
  let T : Path (0 : ℝ × ℝ) v := Path.segment 0 v
  have hshift : ∀ q : ℝ × ℝ, G (q + v) = G q := fun q => Subtype.ext (by
    show φ (expPolarPoint (Circle.exp (q + v).1, (q + v).2)) = _
    rw [show (q + v).1 = q.1 + m * (2 * π) by simp [v]; ring, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one, show (q + v).2 = q.2 by simp [v]]
    rfl)
  have ha : a = G u := l.source.symm.trans (hG 0).symm
  have h0 : g 0 = G 0 := by simp [g]; rfl
  have hv : g 0 = G v := h0.trans (by simpa using (hshift 0).symm)
  let δ : Path (g 0) a := (A.map G.continuous).cast h0 ha
  have key : (mk (turnsPath g hper m)).trans (mk δ) = (mk δ).trans (mk l) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    have h := ((SimplyConnectedSpace.paths_homotopic (T.trans B) (A.trans L)).map G).pathCast
      h0 (ha.trans (hshift u).symm)
    convert h using 1 <;> ext t : 2 <;> simp only [Path.cast_coe, Path.map_coe, comp_apply,
      Path.trans_apply] <;> split_ifs
    · simp [turnsPath, g, T, v, Path.segment_apply, AffineMap.lineMap_apply_module]
      ring_nf
    · exact (hshift _).symm
    · rfl
    · exact (hG _).symm
  obtain ⟨d, hd⟩ := AxisPunctures.exists_tie_eq_conj (mk w) (mk c) (mk δ) key
  have hw : tie (mk w) (mk (turnsPath g hper m)) ∈
      Subgroup.normalClosure {FundamentalGroup.fromPath (mk ((w.trans ℓ).trans w.symm))} := by
    have hℓ' : ℓ = turnsPath g hper 1 := Path.ext (funext fun t => Subtype.ext (by
      refine (hℓ t).trans ?_
      show _ = φ (expPolarPoint (Circle.exp (2 * π * ((t : ℝ) * ((1 : ℤ) : ℝ))), 0))
      simp [expPolarPoint]))
    rw [← AxisPunctures.tieHom_apply, fromPath_turnsPath, map_zpow, hℓ']
    refine Subgroup.zpow_mem _ (Subgroup.subset_normalClosure ?_) m
    rw [AxisPunctures.tieHom_apply, tie, mem_singleton_iff]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have h2 : tie (mk c) (mk l) = d⁻¹ * tie (mk w) (mk (turnsPath g hper m)) * d := by
    rw [hd]; group
  rw [show FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm)) = tie (mk c) (mk l) by
    simp only [tie, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm], h2]
  simpa using (Subgroup.normalClosure_normal).conj_mem _ hw d⁻¹

variable [T2Space S]

/-- The loops that die when the centre of an embedded plane is put back are in the normal closure
of the unit circle, which dies. -/
theorem ker_map_compl_centre (hS : HasPlaneCharts S) [PathConnectedSpace ({φ 0}ᶜ : Set S)]
    (hφ : IsOpenEmbedding φ) (hb : (b : S) = φ 1) (w : Path x b) (ℓ : Path b b)
    (hℓ : ∀ t : I, (ℓ t : S) = φ (Circle.exp (2 * π * t))) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({φ 0}ᶜ : Set S), S)) x).ker =
      Subgroup.normalClosure {FundamentalGroup.fromPath (mk ((w.trans ℓ).trans w.symm))} := by
  choose e he using hS
  let _ : ChartedSpace ℂ S :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  let U : Set S := {φ 0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  set i : C(U, S) := ⟨Subtype.val, continuous_subtype_val⟩
  refine le_antisymm (fun γ hγ => ?_) (Subgroup.normalClosure_le_normal ?_)
  · set N := Subgroup.normalClosure {FundamentalGroup.fromPath (mk ((w.trans ℓ).trans w.symm))}
    have : N.Normal := Subgroup.normalClosure_normal
    have hbasis : ∀ p ∉ U, ∀ V ∈ 𝓝 p, ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
        IsPathConnected ((↑) ⁻¹' W : Set U) := fun p hp V hV => by
      obtain rfl : p = φ 0 := by simpa [U] using hp
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
        (hφ.continuous.continuousAt.preimage_mem_nhds hV)
      refine ⟨φ '' ball 0 r, hφ.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self hr, rfl⟩,
        image_subset_iff.2 hrV, ?_⟩
      rw [IsInducing.subtypeVal.isPathConnected_iff, image_preimage_eq_inter_range,
        Subtype.range_coe]
      have e : φ '' ball 0 r ∩ U = φ '' (ball 0 r \ {0}) := by
        rw [image_sdiff hφ.injective, image_singleton]; rfl
      rw [e]
      have hc : IsPathConnected (ball (0 : ℂ) r \ {0}) := by
        refine (IsOpen.isConnected_iff_isPathConnected (isOpen_ball.sdiff isClosed_singleton)).1
          ⟨⟨((r / 2 : ℝ) : ℂ), ?_, ?_⟩, isPreconnected_ball_diff_center ?_ 0 r⟩
        · simp [abs_of_pos hr, half_lt_self hr]
        · simp [hr.ne']
        · rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
      exact hc.image hφ.continuous
    obtain ⟨Ψ, hΨ⟩ := exists_perm_extending (QuotientGroup.mk' N) hU hbasis fun p => by
      by_cases hp : p ∈ U
      · obtain ⟨V, hV, hVl⟩ := exists_nhds_loops_nullhomotopic ℂ hU ⟨p, hp⟩
        obtain ⟨V', hV', hVV'⟩ := mem_nhds_subtype U ⟨p, hp⟩ V |>.1 hV
        refine ⟨V', hV', fun a c l hl => ?_⟩
        rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.eq.2 (hVl a l fun t => hVV' (hl t)),
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
        exact map_one _
      · obtain rfl : p = φ 0 := by simpa [U] using hp
        exact ⟨range φ, hφ.isOpen_range.mem_nhds (mem_range_self 0), fun a c l hl =>
          (QuotientGroup.eq_one_iff _).2 (tie_mem_normalClosure_circle hφ hb w ℓ hℓ c l hl)⟩
    have h := congrArg (fun f : Equiv.Perm _ => f 1) (hΨ γ)
    rw [MonoidHom.mem_ker.1 hγ, map_one Ψ] at h
    exact (QuotientGroup.eq_one_iff γ).1 (inv_eq_one.1 (by simpa using h.symm))
  · rw [singleton_subset_iff]
    let c : Path (1 : ℂ) 1 := ⟨⟨fun t => Circle.exp (2 * π * t), by fun_prop⟩, by simp, by simp⟩
    have hnull : mk (ℓ.map i.continuous) = mk (Path.refl (i b)) := by
      rw [Path.Homotopic.Quotient.eq]
      have h := ((SimplyConnectedSpace.paths_homotopic c (Path.refl 1)).map
        ⟨φ, hφ.continuous⟩).pathCast (show i b = φ 1 from hb) (show i b = φ 1 from hb)
      convert h using 1 <;> ext t
      · exact hℓ t
      · exact hb
    show mk (((w.trans ℓ).trans w.symm).map i.continuous) = Path.Homotopic.Quotient.refl (i x)
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, hnull, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm]

end Canon

end
