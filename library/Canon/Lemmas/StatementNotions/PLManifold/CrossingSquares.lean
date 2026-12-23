/-
Two squares that meet in a point are no manifold.
-/
import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold
import Mathlib.Analysis.Convex.PathConnected

/-!
# Two squares that meet in a point

If two opposite quarters are taken away from a square, then two squares remain that meet in a point.
They form no manifold, because a square stays connected if a point is taken away.

## Main results

* `PLBlob.isPathConnected_square_diff`: a square without a point is connected.
* `PLBlob.range_ne_closure_compl_quarters`: the two squares are no manifold.
-/

open Set Function Topology

namespace PLBlob

/-- A square without a point is connected. -/
theorem isPathConnected_square_diff (w : Fin 2 → ℝ) : IsPathConnected (cube 2 \ {w}) := by
  have hstep {x : Fin 2 → ℝ} (hx : x ∈ cube 2) {i : Fin 2} (hi : x i ≠ w i) {y : Fin 2 → ℝ}
      (hy : y ∈ cube 2) (h : y i = x i) : JoinedIn (cube 2 \ {w}) x y := by
    refine .of_segment_subset fun z hz => ⟨(convex_Icc _ _).segment_subset hx hy hz, ?_⟩
    rintro rfl
    obtain ⟨a, b, -, -, hab, rfl⟩ := hz
    exact hi (by simp [h, ← add_mul, hab])
  have hup {x : Fin 2 → ℝ} (hx : x ∈ cube 2) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      update x i t ∈ cube 2 :=
    ⟨le_update_iff.2 ⟨ht.1, fun j _ => hx.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ => hx.2 j⟩⟩
  have key {x y : Fin 2 → ℝ} (hx : x ∈ cube 2 \ {w}) (hy : y ∈ cube 2 \ {w}) :
      JoinedIn (cube 2 \ {w}) x y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.2
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hy.2
    obtain rfl | hij := eq_or_ne i j
    · obtain ⟨l, hl⟩ := exists_ne i
      obtain ⟨t, ht, htw⟩ : ∃ t ∈ Icc (0 : ℝ) 1, t ≠ w l := by
        obtain h | h := eq_or_ne (w l) 0
        exacts [⟨1, by simp, by simp [h]⟩, ⟨0, by simp, h.symm⟩]
      have h1 := hstep hx.1 hi (hup hx.1 l ht) (by simp [hl.symm])
      have h2 := hstep hy.1 hj (hup hy.1 l ht) (by simp [hl.symm])
      exact (h1.trans (hstep (hup hx.1 l ht) (i := l) (by simpa) (hup hy.1 l ht) (by simp))).trans
        h2.symm
    · have h1 := hstep hx.1 hi (hup hx.1 j ⟨hy.1.1 j, hy.1.2 j⟩) (by simp [hij])
      exact h1.trans (hstep hy.1 hj (hup hx.1 j ⟨hy.1.1 j, hy.1.2 j⟩) (by simp)).symm
  obtain ⟨x, hx⟩ : (cube 2 \ {w}).Nonempty := by
    obtain h | h := eq_or_ne w 0
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [h]⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩
  exact ⟨x, hx, fun {_} hy => key hx hy⟩

/-- **Two squares that meet in a point** are no manifold: they are the rest of a square without two
opposite quarters. -/
theorem range_ne_closure_compl_quarters {R : Manifold 2} {r : R → cubeManifold 2}
    (hr : Continuous r) (hinj : Injective r) : range r ≠ closure {p : cube 2 |
      p.1 0 ≤ 1 / 2 ∧ p.1 1 ≤ 1 / 2 ∨ 1 / 2 ≤ p.1 0 ∧ 1 / 2 ≤ p.1 1}ᶜ := by
  intro h
  have hemb := hr.isClosedEmbedding hinj
  have hc (i : Fin 2) : Continuous fun p : cube 2 => p.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  -- a diagonal lies in the two squares
  let z (t : unitInterval) : cube 2 := ⟨![t, 1 - t], Fin.forall_fin_two.2
    ⟨t.2.1, sub_nonneg.2 t.2.2⟩, Fin.forall_fin_two.2 ⟨t.2.2, sub_le_self _ t.2.1⟩⟩
  have hz : Continuous z := by
    refine Continuous.subtype_mk (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) _
    exacts [continuous_subtype_val, continuous_const.sub continuous_subtype_val]
  let c : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hzr (t) : z t ∈ range r := by
    have hd : Dense {t : unitInterval | t ≠ c} := by
      have : (𝓝[≠] c).NeBot := inferInstance
      exact dense_compl_singleton c
    have : z t ∈ closure (z '' {t | t ≠ c}) := hz.range_subset_closure_image_dense hd ⟨t, rfl⟩
    rw [h]
    refine closure_mono ?_ this
    rintro _ ⟨t, ht, rfl⟩ (⟨h0, h1⟩ | ⟨h0, h1⟩)
    all_goals
      refine ht (Subtype.ext (show t.1 = 1 / 2 from ?_))
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      linarith
  obtain ⟨q, hq⟩ := hzr c
  obtain ⟨B, hB, hBq, ⟨e⟩⟩ := R.isLocallyCube q q.2
  let g (w : cube 2) : R := ⟨e.symm w, hB (e.symm w).2⟩
  have hg : Continuous g :=
    (continuous_subtype_val.comp e.symm.toHomeomorph.continuous).subtype_mk _
  let w₀ : cube 2 := e ⟨q, mem_of_mem_nhdsWithin q.2 hBq⟩
  have hgw (w) (h : g w = q) : w = w₀ :=
    (e.apply_symm_apply w).symm.trans (congrArg e (Subtype.ext (Subtype.ext_iff.1 h :)))
  have hconn : IsPreconnected {w : cube 2 | w ≠ w₀} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert (isPathConnected_square_diff w₀.1).isConnected.isPreconnected using 1
    ext w
    simp [Subtype.ext_iff, and_comm]
  -- points on both sides of the centre
  have hN : z ⁻¹' range (r ∘ g) ∈ 𝓝 c := by
    have h1 : range g ∈ 𝓝 q :=
      Filter.mem_of_superset (preimage_coe_mem_nhds_subtype.2 hBq) fun p hp =>
        ⟨e ⟨p, hp⟩, Subtype.ext (Subtype.ext_iff.1 (e.symm_apply_apply ⟨p, hp⟩) :)⟩
    have h2 : r '' range g ∈ 𝓝[range r] (z c) :=
      hq ▸ hemb.isEmbedding.map_nhds_eq q ▸ Filter.image_mem_map h1
    rw [range_comp]
    exact tendsto_nhdsWithin_iff.2 ⟨hz.continuousAt, .of_forall hzr⟩ h2
  have h0 : (0 : unitInterval) < c := show (0 : ℝ) < 1 / 2 by norm_num
  have h1 : c < 1 := show (1 / 2 : ℝ) < 1 by norm_num
  obtain ⟨t, u, ⟨htc, hcu⟩, htu⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, h0⟩ ⟨1, h1⟩).1 hN
  obtain ⟨t', ht, ht'⟩ := exists_between htc
  obtain ⟨u', hu, hu'⟩ := exists_between hcu
  obtain ⟨a, ha : r (g a) = _⟩ := htu ⟨ht, ht'.trans hcu⟩
  obtain ⟨b, hb : r (g b) = _⟩ := htu ⟨htc.trans hu, hu'⟩
  have hf : Continuous fun w => (r (g w)).1 0 - (r (g w)).1 1 :=
    ((hc 0).comp (hr.comp hg)).sub ((hc 1).comp (hr.comp hg))
  have hne {w v} (h : r (g w) = z v) (hv : v ≠ c) : w ≠ w₀ := by
    rintro rfl
    rw [show g w₀ = q from Subtype.ext (Subtype.ext_iff.1 (e.symm_apply_apply _) :), hq] at h
    exact hv (Subtype.ext (congrFun (congrArg Subtype.val h) 0).symm)
  obtain ⟨w, hw, hw'⟩ := hconn.intermediate_value (hne ha ht'.ne) (hne hb hu.ne') hf.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from by
      rw [ha, hb]
      replace ht' : t'.1 < 1 / 2 := ht'
      replace hu : 1 / 2 < u'.1 := hu
      constructor <;> simp [z] <;> linarith)
  have hcl : (r (g w)).1 0 ≤ 1 / 2 ∧ 1 / 2 ≤ (r (g w)).1 1 ∨
      1 / 2 ≤ (r (g w)).1 0 ∧ (r (g w)).1 1 ≤ 1 / 2 := by
    refine closure_minimal (t := {p : cube 2 | p.1 0 ≤ 1 / 2 ∧ 1 / 2 ≤ p.1 1 ∨
      1 / 2 ≤ p.1 0 ∧ p.1 1 ≤ 1 / 2}) (fun p hp => ?_)
      (((isClosed_le (hc 0) continuous_const).inter (isClosed_le continuous_const (hc 1))).union
        ((isClosed_le continuous_const (hc 0)).inter (isClosed_le (hc 1) continuous_const)))
      (h ▸ mem_range_self (g w))
    simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_and_or, not_le] at hp ⊢
    obtain ⟨h | h, h' | h'⟩ := hp
    exacts [(h.not_gt h').elim, .inr ⟨h.le, h'.le⟩, .inl ⟨h'.le, h.le⟩, (h.not_gt h').elim]
  refine hw (hgw w (hinj (hq ▸ Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))))
  all_goals
    simp [z, c]
    obtain h | h := hcl <;> linarith

end PLBlob
