import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BigonPush.InteriorFace
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BigonPush.PushedSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BigonPush.ReturningArc
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Position
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonStraightening
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.TriangleChart

/-!
# Pushing a returning arc across its side

A chain of stages in a 3-manifold meshed by a complex, in which the trace of a stage on a triangle
has a component with both ends on one side, is pushed across this side: the weight drops. The
triangle is straightened so that the arc is a semicircle on the side; the side is then bent to just
outside the semicircle by a push along segments with support away from the other edges and
crossings.

## Main results

* `Canon.Chartwise.IsStageChain.exists_stageWeight_lt_of_returningArc`
-/

noncomputable section

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A closed set of the plane that misses a closed disc of radius `c` misses a larger one. -/
private lemma exists_radius {N : Set ℂ} (hN : IsClosed N) {m : ℂ} {c : ℝ}
    (h : ∀ w ∈ N, c < ‖w - m‖) : ∃ δ > 0, ∀ w ∈ N, c + δ < ‖w - m‖ := by
  have hB : IsCompact (N ∩ closedBall m (c + 1)) := (isCompact_closedBall m (c + 1)).inter_left hN
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ w ∈ N ∩ closedBall m (c + 1), c + δ < ‖w - m‖ := by
    rcases (N ∩ closedBall m (c + 1)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun w hw => absurd hw (he ▸ notMem_empty w)⟩
    obtain ⟨w₀, hw₀, hmin⟩ :=
      hB.exists_isMinOn hne ((continuous_id.sub continuous_const).norm).continuousOn
    exact ⟨(‖w₀ - m‖ - c) / 2, half_pos (sub_pos.2 (h w₀ hw₀.1)), fun w hw => by
      have h' : ‖w₀ - m‖ ≤ ‖w - m‖ := hmin hw
      linarith [h w₀ hw₀.1]⟩
  refine ⟨min δ 1, lt_min hδ one_pos, fun w hw => ?_⟩
  by_cases hb : w ∈ closedBall m (c + 1)
  · linarith [hδ' w ⟨hw, hb⟩, min_le_left δ 1]
  · rw [mem_closedBall, dist_eq_norm, not_le] at hb
    linarith [min_le_right δ 1]

/-- Outside the open region between the two other sides the straightened points are outside the
semicircle. -/
private lemma lt_norm_of_notMem {u : ℝ → ℂ} (hu : PlaneCurves.IsHalfPlaneArc u)
    (huW : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (u t).re ∧ (u t).re + (u t).im < 1) {F : ℂ → ℂ}
    (hF : Continuous F) (hinj : Function.Injective F) (hFax : ∀ z : ℂ, z.im = 0 → F z = z)
    (hFim : ∀ z : ℂ, 0 ≤ (F z).im ↔ 0 ≤ z.im) {m c : ℝ}
    (hm : m = ((u 0).re + (u 1).re) / 2) (hc : c = |(u 0).re - (u 1).re| / 2)
    (hFu : F '' (u '' Icc 0 1) = PlaneCurves.semicircle m c) {z : ℂ} (hz : 0 ≤ z.im)
    (hzW : ¬(0 < z.re ∧ z.re + z.im < 1)) : c < ‖F z - m‖ := by
  have hon : ∀ v : ℂ, 0 ≤ v.im → ‖F v - m‖ = c → 0 < v.re ∧ v.re + v.im < 1 := fun v hv he => by
    obtain ⟨w, ⟨t, ht, rfl⟩, hwv⟩ : F v ∈ F '' (u '' Icc 0 1) := hFu ▸ ⟨(hFim v).2 hv, he⟩
    exact hinj hwv ▸ huW t ht
  have hreal : ∀ a : ℝ, (a ≤ 0 ∨ 1 ≤ a) → c < |a - m| := fun a ha => by
    obtain ⟨h1, h2⟩ : 0 < (u 0).re ∧ (u 0).re < 1 := by
      simpa [hu.im_zero] using huW 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨h3, h4⟩ : 0 < (u 1).re ∧ (u 1).re < 1 := by
      simpa [hu.im_one] using huW 1 (right_mem_Icc.2 zero_le_one)
    rw [hc, hm, lt_abs]
    rcases abs_cases ((u 0).re - (u 1).re) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      rcases ha with ha | ha
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  obtain ⟨a, ha, hseg⟩ : ∃ a : ℝ, (a ≤ 0 ∨ 1 ≤ a) ∧
      ∀ w ∈ segment ℝ z (a : ℂ), ¬(0 < w.re ∧ w.re + w.im < 1) := by
    simp only [not_and_or, not_lt] at hzW ⊢
    rcases hzW with h | h
    · refine ⟨z.re, .inl h, fun w hw => .inl ?_⟩
      exact (convex_halfSpace_re_le 0).segment_subset h (by simpa using h) hw
    · refine ⟨z.re + z.im, .inr h, fun w hw => .inr ?_⟩
      exact (convex_halfSpace_ge (f := fun w : ℂ => w.re + w.im)
        ⟨fun a b => by simp; ring, fun a b => by simp; ring⟩ 1).segment_subset h
          (by simpa using h) hw
  have hup : ∀ w ∈ segment ℝ z (a : ℂ), 0 ≤ w.im := fun w hw =>
    (convex_halfSpace_im_ge 0).segment_subset hz (by simp) hw
  have hS : IsPreconnected (F '' segment ℝ z (a : ℂ)) :=
    (convex_segment z (a : ℂ)).isPreconnected.image F hF.continuousOn
  have hdis : Disjoint (F '' segment ℝ z (a : ℂ)) (PlaneCurves.semicircle m c) :=
    disjoint_left.2 fun w hw hw' => by
      obtain ⟨v, hv, rfl⟩ := hw
      exact hseg v hv (hon v (hup v hv) hw'.2)
  have key := PlaneCurves.norm_lt_iff_of_isPreconnected hS
    (by rintro _ ⟨v, hv, rfl⟩; exact (hFim v).2 (hup v hv)) hdis
    (mem_image_of_mem F (left_mem_segment ℝ z _)) (mem_image_of_mem F (right_mem_segment ℝ z _))
  rw [hFax a (by simp), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  exact lt_of_le_of_ne (not_lt.1 fun h => (hreal a ha).not_gt (key.1 h))
    fun h => hzW (hon z hz h.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type*} [TopologicalSpace N]
  [T2Space N] [ChartedSpace E3 N] {K : SimplicialComplex ℝ E} {φ : E → N} {O : Set N}
  {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ}

/-- A point of a triangle off two of its sides that is on the third or off all of them has image
interior to that of the mesh once one point of the inside of the third side and one inside the
triangle have. -/
private lemma mem_interior_triangle [DecidableEq E] (hK : IsMesh K φ) {p q r : E}
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hs : ({p, q, r} : Finset E) ∈ K.faces) {a b z : ℂ}
    (ha : 0 < a.re ∧ a.re < 1 ∧ a.im = 0) (haK : φ (planeMap p q r a) ∈ interior (φ '' K.space))
    (hb : 0 < b.re ∧ 0 < b.im ∧ b.re + b.im < 1)
    (hbK : φ (planeMap p q r b) ∈ interior (φ '' K.space))
    (hz : 0 ≤ z.im) (hzW : 0 < z.re ∧ z.re + z.im < 1) :
    φ (planeMap p q r z) ∈ interior (φ '' K.space) := by
  classical
  have hinj := planeMap_injective hpq hpr hqr hs
  have hhom : ∀ {f : Finset E}, f ∈ K.faces → ∀ {z₀ : ℂ},
      φ (planeMap p q r z₀) ∈ interior (φ '' K.space) →
      planeMap p q r z₀ ∈ convexHull ℝ (f : Set E) →
      (∀ t ⊂ f, planeMap p q r z₀ ∉ convexHull ℝ (t : Set E)) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), planeMap p q r (z + ε • (z - z₀)) ∈ convexHull ℝ (f : Set E)) →
      φ (planeMap p q r z) ∈ interior (φ '' K.space) := by
    intro f hf z₀ hz₀ hzf hmin hev
    obtain ⟨ε, hεf, hε : (0 : ℝ) < ε⟩ := (hev.and self_mem_nhdsWithin).exists
    have := mem_interior_image_of_homothety (n := 3) hK.finite hK.isSmoothComplex.continuousOn
      hK.injOn hf hz₀ hzf hmin hεf
      (μ := ε / (1 + ε)) (by positivity) ((div_le_one₀ (by linarith)).2 (by linarith))
    convert this using 2
    simp only [planeMap_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.sub_re, Complex.sub_im, smul_eq_mul]
    match_scalars <;> field_simp <;> ring
  have htend : ∀ z₀ : ℂ, Tendsto (fun ε : ℝ => z + ε • (z - z₀)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    intro z₀
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using (by fun_prop : Continuous fun ε : ℝ => z + ε • (z - z₀)).tendsto 0
  rcases hz.eq_or_lt with hz0 | hz0
  · -- on the side
    have hzr : 0 < z.re ∧ z.re < 1 := ⟨hzW.1, by linarith [hzW.2]⟩
    have hmem : ∀ w : ℂ, w.im = 0 → w.re ∈ Icc (0 : ℝ) 1 →
        planeMap p q r w ∈ convexHull ℝ (↑({p, q} : Finset E) : Set E) := fun w hw hw' => by
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image']
      exact ⟨w.re, hw', by simp [planeMap_eq, hw]⟩
    refine hhom (f := {p, q}) (K.down_closed hs (by simp [Finset.insert_subset_iff]) (by simp))
      haK (hmem a ha.2.2 ⟨ha.1.le, ha.2.1.le⟩) (fun t ht hta => ?_) ?_
    · obtain ⟨v, hv, htv⟩ := Finset.exists_of_ssubset ht
      rcases (show v = p ∨ v = q by simpa using hv) with hvp | hvq <;> subst v
      · have h' : planeMap p q r a = planeMap p q r 1 := by
          have h := convexHull_mono (show (t : Set E) ⊆ {q} from fun w hw => by
            have := ht.subset hw
            simp at this
            rcases this with rfl | rfl
            exacts [absurd hw htv, rfl]) hta
          simpa [planeMap_eq] using h
        exact ha.2.1.ne (congrArg Complex.re (hinj h'))
      · have h' : planeMap p q r a = planeMap p q r 0 := by
          have h := convexHull_mono (show (t : Set E) ⊆ {p} from fun w hw => by
            have := ht.subset hw
            simp at this
            rcases this with rfl | rfl
            exacts [rfl, absurd hw htv]) hta
          simpa [planeMap_eq] using h
        exact ha.1.ne' (congrArg Complex.re (hinj h'))
    · filter_upwards [(htend a).eventually
        ((Complex.continuous_re.tendsto z).eventually (Ioo_mem_nhds hzr.1 hzr.2))] with ε hε
      exact hmem _ (by simp [← hz0, ha.2.2]) (Ioo_subset_Icc_self hε)
  · -- inside the triangle
    have hmem : ∀ w : ℂ, w ∈ planeCorner →
        planeMap p q r w ∈ convexHull ℝ (↑({p, q, r} : Finset E) : Set E) := fun w hw => by
      simpa using (image_planeMap (p := p) (q := q) (r := r) ▸ mem_image_of_mem _ hw :
        planeMap p q r w ∈ convexHull ℝ ({p, q, r} : Set E))
    refine hhom (f := {p, q, r}) hs hbK (hmem b ⟨hb.1.le, hb.2.1.le, hb.2.2.le⟩)
      (fun t ht htb => ?_) ?_
    · have hcor : (b.re, b.im) ∈ stdCorner := ⟨hb.1.le, hb.2.1.le, hb.2.2.le⟩
      have hinj' := triangleMap_injective hpq hpr hqr (K.indep hs)
      obtain ⟨v, hv, htv⟩ := Finset.exists_of_ssubset ht
      have hsub : ∀ w₁ w₂ : E, (∀ w ∈ ({p, q, r} : Finset E), w ≠ v → w = w₁ ∨ w = w₂) →
          planeMap p q r b ∈ segment ℝ w₁ w₂ := fun w₁ w₂ h => by
        rw [← convexHull_pair]
        exact convexHull_mono (fun w hw => h w (ht.subset hw) fun e => htv (e ▸ hw)) htb
      rcases (show v = p ∨ v = q ∨ v = r by simpa using hv) with e | e | e <;> subst v
      · exact hb.2.2.ne ((triangleMap_mem_side_sum hinj' hcor).1
          (hsub q r fun w hw hne => by simp [hne] at hw; exact hw))
      · exact hb.1.ne' ((triangleMap_mem_side_fst hinj' hcor).1
          (hsub p r fun w hw hne => by simp [hne] at hw; exact hw))
      · exact hb.2.1.ne' ((triangleMap_mem_side_snd hinj' hcor).1
          (hsub p q fun w hw hne => by simp [hne] at hw; exact hw))
    · filter_upwards [(htend b).eventually
        (((isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
          ).mem_nhds ⟨hzW.1, hz0, hzW.2⟩)] with ε hε
      exact hmem _ ⟨le_of_lt hε.1, le_of_lt hε.2.1, le_of_lt hε.2.2⟩

variable [FiniteDimensional ℝ E]

omit [T2Space N] [FiniteDimensional ℝ E] in
/-- The zeros of a stage on the edges of a mesh in general position are finitely many. -/
private lemma finite_crossings (hm : IsMeshed K φ h n) (hc : IsStageChain O h g n) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 n) :
    {x | h i (φ x) = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.Finite := by
  classical
  have hE : {s : Finset E | s ∈ K.faces ∧ s.card = 2}.Finite := hm.finite.subset fun s hs => hs.1
  refine (hE.biUnion fun s hs => (hm.isTransverseTo i hi).finite_edge
    (hm.isSmoothNear hc (Finset.mem_Icc.1 hi).2) hs.1 hs.2).subset ?_
  rintro x ⟨h0, s, hs, h2, hx⟩
  exact mem_biUnion (show s ∈ {s : Finset E | s ∈ K.faces ∧ s.card = 2} from ⟨hs, h2⟩) ⟨h0, hx⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- **The bigon push.** If the trace of a stage on a triangle of the mesh has a component with two
points on one side, a chain with the same length has a smaller weight in the same mesh. -/
theorem IsStageChain.exists_stageWeight_lt_of_returningArc (hO : IsOpen O)
    (hKO : φ '' K.space ⊆ O) (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n) {s : Finset E}
    (hs : s ∈ K.faces) (hs3 : s.card = 3) {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 n) {x y : E} (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q)
    (hne : x ≠ y) (h0 : h j (φ x) = 0)
    (hxy : y ∈ connectedComponentIn ({z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x) :
    ∃ (h₂ : ℕ → N → ℝ) (g₂ : ℕ → N → Circle), IsStageChain O h₂ g₂ n ∧ IsMeshed K φ h₂ n ∧
      stageWeight K (fun i => h₂ i ∘ φ) n < stageWeight K (fun i => h i ∘ φ) n := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, (s.erase p).erase q = {r} := Finset.card_eq_one.1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hq⟩),
      Finset.card_erase_of_mem hp, hs3])
  obtain ⟨hrq, hrp, hrs⟩ : r ≠ q ∧ r ≠ p ∧ r ∈ s := by
    have := hr.symm ▸ Finset.mem_singleton_self r
    simpa using this
  obtain rfl : s = {p, q, r} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hp, hq, hrs])
    (by simp [hs3, hpq, Ne.symm hrp, Ne.symm hrq])).symm
  have hpr := Ne.symm hrp
  have hqr := Ne.symm hrq
  have hjn : j ≤ n := (Finset.mem_Icc.1 hj).2
  obtain ⟨U, hU, hKU, hφU⟩ := hm.isMesh.contMDiffOn
  have hφc := hφU.continuousOn
  have hsm : ∀ i ∈ Finset.Icc 1 n, Continuous (h i) := fun i hi =>
    (hc.isCompactSide i (Finset.mem_Icc.1 hi).2).contMDiff.continuous
  obtain ⟨u, hu, huW, huZ, hu0, hu1, huR⟩ := (hm.isTransverseTo j hj).exists_returningArc
    (hm.isSmoothNear hc hjn) hpq hpr hqr hs hx hy hne h0 hxy
  obtain ⟨F, G, hF, hG, hGF, hFG, hFax, hFim, hFu⟩ := hu.exists_straightening
  set P := planeMap p q r with hP
  have hPinj : Function.Injective P := planeMap_injective hpq hpr hqr hs
  set m : ℝ := ((u 0).re + (u 1).re) / 2 with hmdef
  set c : ℝ := |(u 0).re - (u 1).re| / 2 with hcdef
  have hre0 : ((u 0).re : ℂ) = u 0 := Complex.ext (by simp) (by simp [hu.im_zero])
  have hre1 : ((u 1).re : ℂ) = u 1 := Complex.ext (by simp) (by simp [hu.im_one])
  have hc0 : 0 < c := half_pos (abs_pos.2 (sub_ne_zero.2 fun e => zero_ne_one
    (hu.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (by rw [← hre0, ← hre1, e]))))
  set A : Set ℂ := u '' Icc 0 1
  set W : Set ℂ := {z | 0 < z.re ∧ z.re + z.im < 1}
  have hWo : IsOpen W := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const)
  have hAW : A ⊆ W := image_subset_iff.2 huW
  have hA0 : u 0 ∈ A := mem_image_of_mem u (left_mem_Icc.2 zero_le_one)
  have hA1 : u 1 ∈ A := mem_image_of_mem u (right_mem_Icc.2 zero_le_one)
  have habs : ∀ t : ℝ, ‖F (t : ℂ) - m‖ = |t - m| := fun t => by
    rw [hFax _ (Complex.ofReal_im t), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hon : ∀ z : ℂ, z ∈ A → ‖F z - m‖ = c := fun z hz =>
    ((hFu ▸ mem_image_of_mem F hz : F z ∈ PlaneCurves.semicircle m c)).2
  have hon' : ∀ z : ℂ, 0 ≤ z.im → ‖F z - m‖ = c → z ∈ A := fun z hz he => by
    obtain ⟨w, hw, hwz⟩ : F z ∈ F '' A := hFu ▸ ⟨(hFim z).2 hz, he⟩
    exact hGF.injective hwz ▸ hw
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, φ (P (u t)) ∈ interior (φ '' K.space) := fun t ht =>
    hm.subset_interior hc hjn (show 0 ≤ h j (φ (P (u t))) from (huZ t ht).ge)
  have hPK : ∀ z ∈ planeCorner, P z ∈ K.space := fun z hz => K.convexHull_subset_space hs (by
    simpa using (image_planeMap (p := p) (q := q) (r := r) ▸ mem_image_of_mem _ hz :
      planeMap p q r z ∈ convexHull ℝ ({p, q, r} : Set E)))
  have hcor : ∀ z : ℂ, 0 ≤ z.im → 0 < z.re ∧ z.re + z.im < 1 → z ∈ planeCorner :=
    fun z hz hzW => ⟨hzW.1.le, hz, hzW.2.le⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint : ∀ z : ℂ, 0 ≤ z.im → z ∈ W → φ (P z) ∈ interior (φ '' K.space) := fun z hz hzW => by
    obtain ⟨h1, h2⟩ := huW 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨h3, h4⟩ := huW _ (Ioo_subset_Icc_self hhalf)
    rw [hu.im_zero, add_zero] at h2
    exact mem_interior_triangle hm.isMesh hpq hpr hqr hs ⟨h1, h2, hu.im_zero⟩
      (hsub 0 (left_mem_Icc.2 zero_le_one)) ⟨h3, hu.im_pos _ hhalf, h4⟩
      (hsub _ (Ioo_subset_Icc_self hhalf)) hz hzW
  -- the zeros of all stages on the triangle off the arc
  set R : Set ℂ := (⋃ i ∈ Finset.Icc 1 n, {z | z ∈ planeCorner ∧ h i (φ (P z)) = 0}) \ A
  have hR : IsClosed R := by
    have : R = ⋃ i ∈ Finset.Icc 1 n, {z | z ∈ planeCorner ∧ h i (φ (P z)) = 0} \ A := by
      simp only [R, iUnion_sdiff]
    rw [this]
    refine isClosed_biUnion_finset fun i hi => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact huR
    · have hdis : {z | z ∈ planeCorner ∧ h i (φ (P z)) = 0} \ A =
          planeCorner ∩ (fun z => h i (φ (P z))) ⁻¹' {0} := by
        ext z
        refine ⟨fun hz => hz.1, fun hz => ⟨hz, fun hzA => ?_⟩⟩
        obtain ⟨t, ht, rfl⟩ := hzA
        have hd : Disjoint {x | h i x = 0} {x | h j x = 0} := by
          rcases lt_or_gt_of_ne hij with h' | h'
          exacts [hc.disjoint_edge h' hjn, (hc.disjoint_edge h' (Finset.mem_Icc.1 hi).2).symm]
        exact disjoint_left.1 hd hz.2 (huZ t ht)
      rw [hdis]
      exact ((hsm i hi).comp_continuousOn (hφc.comp contDiff_planeMap.continuous.continuousOn
        fun z hz => hKU (hPK z hz))).preimage_isClosed_of_isClosed
          isCompact_planeCorner.isClosed isClosed_singleton
  obtain ⟨δ, hδ, hδR, hδW⟩ : ∃ δ > 0,
      (∀ z ∈ R, c ≤ ‖F z - m‖ → c + δ < ‖F z - m‖) ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖F z - m‖ ≤ c + δ → z ∈ W ∧ φ (P z) ∈ interior (φ '' K.space) := by
    set Wi := W ∩ P ⁻¹' (U ∩ φ ⁻¹' interior (φ '' K.space))
    have hWi : IsOpen Wi := hWo.inter
      ((hφc.isOpen_inter_preimage hU isOpen_interior).preimage contDiff_planeMap.continuous)
    have hN : IsClosed ((G ⁻¹' R ∩ {w : ℂ | c ≤ ‖w - m‖}) ∪
        ({w : ℂ | 0 ≤ w.im} ∩ (G ⁻¹' Wi)ᶜ)) :=
      ((hR.preimage hG.continuous).inter (isClosed_le continuous_const
        ((continuous_id.sub continuous_const).norm))).union
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (hWi.preimage hG.continuous).isClosed_compl)
    obtain ⟨δ, hδ, hδN⟩ := exists_radius hN (m := (m : ℂ)) (c := c) fun w hw => by
      rcases hw with ⟨hwR, hwc⟩ | ⟨hw0, hwW⟩
      · refine hwc.lt_of_ne fun he => hwR.2 (hon' (G w) ?_ (by rw [hFG w]; exact he.symm))
        obtain ⟨i, -, hz, -⟩ := mem_iUnion₂.1 hwR.1
        exact hz.2.1
      · have hGw : 0 ≤ (G w).im := by rw [← hFim, hFG w]; exact hw0
        have hWmem : G w ∉ W := fun h => hwW ⟨h, hKU (hPK _ (hcor _ hGw h)), hint _ hGw h⟩
        simpa [hFG w] using lt_norm_of_notMem hu huW hF.continuous hGF.injective hFax hFim
          hmdef hcdef hFu hGw hWmem
    refine ⟨δ, hδ, fun z hz hcz => hδN (F z) (.inl ⟨?_, hcz⟩), fun z hz hle => ?_⟩
    · show G (F z) ∈ R
      rwa [hGF z]
    by_contra hn
    refine (hδN (F z) (.inr ⟨(hFim z).2 hz, fun hW => hn ⟨?_, ?_⟩⟩)).not_ge hle
    · exact (show z ∈ Wi by rwa [mem_preimage, hGF z] at hW).1
    exact (show z ∈ Wi by rwa [mem_preimage, hGF z] at hW).2.2
  -- the push, in a parametrisation that straightens the triangle
  obtain ⟨t₀, ht₀, h4, hst⟩ : ∃ t ∈ K.faces, t.card = 4 ∧ ({p, q, r} : Finset E) ⊆ t := by
    obtain ⟨hre, hlt⟩ := huW _ (Ioo_subset_Icc_self hhalf)
    have him := hu.im_pos _ hhalf
    obtain ⟨t, ht, h4, w, hw, hwz⟩ := hm.isMesh.isSmoothComplex.exists_mem_tetrahedron
      (hsub _ (Ioo_subset_Icc_self hhalf))
    have hzs : P (u (1 / 2)) ∈ convexHull ℝ (↑({p, q, r} : Finset E) : Set E) := by
      simpa using (image_planeMap (p := p) (q := q) (r := r) ▸ mem_image_of_mem _
        (hcor _ him.le ⟨hre, hlt⟩) : planeMap p q r (u (1 / 2)) ∈ convexHull ℝ ({p, q, r} : Set E))
    obtain rfl : w = P (u (1 / 2)) := hm.isMesh.injOn (K.convexHull_subset_space ht hw)
      (K.convexHull_subset_space hs hzs) hwz
    refine ⟨t, ht, h4, fun v hv => by_contra fun hvt => ?_⟩
    have hmem : ∀ a b : E, (∀ w ∈ ({p, q, r} : Finset E), w ∈ t → w = a ∨ w = b) →
        P (u (1 / 2)) ∈ segment ℝ a b := fun a b hab => by
      rw [← convexHull_pair]
      have := K.inter_subset_convexHull hs ht ⟨hzs, hw⟩
      exact convexHull_mono (fun w hw => hab w hw.1 hw.2) this
    have hinj' := triangleMap_injective hpq hpr hqr (K.indep hs)
    have hc' := hcor _ him.le ⟨hre, hlt⟩
    rcases (show v = p ∨ v = q ∨ v = r by simpa using hv) with rfl | rfl | rfl
    · exact hlt.ne ((triangleMap_mem_side_sum hinj' hc').1 (hmem q r fun w hw hwt => by
        simp [show w ≠ v from fun e => hvt (e ▸ hwt)] at hw; exact hw))
    · exact hre.ne' ((triangleMap_mem_side_fst hinj' hc').1 (hmem p r fun w hw hwt => by
        simp [show w ≠ v from fun e => hvt (e ▸ hwt)] at hw; exact hw))
    · exact him.ne' ((triangleMap_mem_side_snd hinj' hc').1 (hmem p q fun w hw hwt => by
        simp [show w ≠ v from fun e => hvt (e ▸ hwt)] at hw; exact hw))
  obtain ⟨ψ, hψ⟩ := hm.isMesh.exists_triangleChart ht₀ h4 (hst hp) (hst hq)
    (hst hrs) hpq hpr hqr
  have hψP : ∀ z ∈ planeCorner, slicePoint z ∈ ψ.source ∧ ψ (slicePoint z) = φ (P z) := fun z hz =>
    hψ (slicePoint z) rfl hz.1 hz.2.1 hz.2.2
  set B : Set E := (⋃ t ∈ {t ∈ K.faces | t.card ≤ 2 ∧ t ≠ {p, q}},
    convexHull ℝ (t : Set E)) ∪ (fun t : ℝ => P t) '' (Icc 0 1 ∩ {t | c + δ ≤ |t - m|})
  have hB : IsCompact B := ((hm.finite.subset fun t ht => ht.1).isCompact_biUnion
    fun t _ => t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).union
      ((isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image
        (contDiff_planeMap.continuous.comp Complex.continuous_ofReal))
  have hBK : B ⊆ K.space := union_subset
    (iUnion₂_subset fun t ht => K.convexHull_subset_space ht.1)
    (image_subset_iff.2 fun t ht => hPK _ ⟨by simpa using ht.1.1, by simp, by simpa using ht.1.2⟩)
  set Xo : Set N := φ '' B
  have hXo : IsClosed Xo := (hB.image_of_continuousOn (hφc.mono (hBK.trans hKU))).isClosed
  have hmemU : ∀ z : ℂ, 0 ≤ z.im → ‖F z - m‖ ≤ c + δ / 2 →
      slicePoint z ∈ ψ.source ∧ ψ (slicePoint z) ∈ interior (φ '' K.space) \ Xo := by
    intro z hzim hle
    obtain ⟨hzW, hzint⟩ := hδW z hzim (by linarith)
    have hcor : z ∈ planeCorner := hcor z hzim hzW
    rw [(hψP z hcor).2]
    refine ⟨(hψP z hcor).1, hzint, ?_⟩
    rintro ⟨w, hwB, hwz⟩
    obtain rfl : w = P z := hm.isMesh.injOn (hBK hwB) (hPK z hcor) hwz
    rcases hwB with hmem | ⟨b, ⟨-, hb⟩, hbz⟩
    · simp only [mem_iUnion] at hmem
      obtain ⟨f, ⟨hf, hf2, hfpq⟩, hzf⟩ := hmem
      have hinj' := triangleMap_injective hpq hpr hqr (K.indep hs)
      have hzS : P z ∈ convexHull ℝ (↑({p, q, r} : Finset E) : Set E) := by
        have := image_planeMap (p := p) (q := q) (r := r) ▸ mem_image_of_mem P hcor
        simpa using this
      have hzt : P z ∈ convexHull ℝ (↑({p, q, r} ∩ f : Finset E) : Set E) := by
        rw [Finset.coe_inter]; exact K.inter_subset_convexHull hs hf ⟨hzS, hzf⟩
      by_cases hpf : p ∈ f
      · have hqf : q ∉ f := fun hqf => hfpq (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hpf (Finset.singleton_subset_iff.2 hqf))
          (by simpa [hpq] using hf2)).symm
        have : P z ∈ segment ℝ p r := by
          rw [← convexHull_pair]
          refine convexHull_mono ?_ hzt
          intro v hv
          simp at hv ⊢
          rcases hv with ⟨rfl | rfl | rfl, hvf⟩
          exacts [.inl rfl, absurd hvf hqf, .inr rfl]
        exact hzW.1.ne' ((triangleMap_mem_side_fst hinj' hcor).1 this)
      · have : P z ∈ segment ℝ q r := by
          rw [← convexHull_pair]
          refine convexHull_mono ?_ hzt
          intro v hv
          simp at hv ⊢
          rcases hv with ⟨rfl | rfl | rfl, hvf⟩
          exacts [absurd hvf hpf, .inl rfl, .inr rfl]
        exact hzW.2.ne ((triangleMap_mem_side_sum hinj' hcor).1 this)
    · obtain rfl : (b : ℂ) = z := hPinj hbz
      rw [habs] at hle
      linarith [show c + δ ≤ |b - m| from hb]
  obtain ⟨Φ, T, hΦ, hΦ', hTc, hTU, hfixT, hΦaxis⟩ := exists_pushed_side ψ hF hG hGF
    hFG hFax hFim hc0 hδ (isOpen_interior.sdiff hXo) hmemU
  have hin : ∀ Y ∈ T, Φ Y ∈ T := fun Y hY => by
    by_contra h
    exact h ((Φ.injective (hfixT _ h)).symm ▸ hY)
  have hTO : T ⊆ O := fun Y hY => hKO (interior_subset (hTU hY).1)
  have hΦO : ∀ Y, Φ Y ∈ O ↔ Y ∈ O := fun Y => by
    by_cases hY : Y ∈ T
    · exact iff_of_true (hTO (hin Y hY)) (hTO hY)
    · rw [hfixT Y hY]
  -- on the side the zeros that are left are far from the half disc
  have hfar : ∀ i ∈ Finset.Icc 1 n, ∀ t ∈ Icc (0 : ℝ) 1, h i (Φ (φ (P t))) = 0 →
      c + δ ≤ |t - m| := by
    intro i hi t ht hzero
    have hR' : ∀ z : ℂ, z ∈ planeCorner → h i (φ (P z)) = 0 → c < ‖F z - m‖ → c + δ < ‖F z - m‖ :=
      fun z hz hz0 hcz => hδR z ⟨mem_biUnion hi ⟨hz, hz0⟩, fun hA => hcz.ne' (hon z hA)⟩ hcz.le
    have htc : (t : ℂ) ∈ planeCorner := ⟨by simpa using ht.1, by simp, by simpa using ht.2⟩
    rw [← (hψP t htc).2] at hzero
    rcases lt_or_ge |t - m| (c + δ / 4) with htm | htm
    · exfalso
      obtain ⟨z, hzim, hgt, hle, hΦz⟩ := (hΦaxis t).1 htm
      obtain ⟨hzW, -⟩ := hδW z hzim (by linarith)
      linarith [hR' z ⟨hzW.1.le, hzim, hzW.2.le⟩
        (by rw [hΦz, (hψP z (hcor z hzim hzW)).2] at hzero; exact hzero) hgt]
    · rw [(hΦaxis t).2 htm (hψP t htc).1, (hψP t htc).2] at hzero
      have := hR' t ⟨by simpa using ht.1, by simp, by simpa using ht.2⟩ hzero
        (by rw [habs]; linarith)
      rw [habs] at this
      exact this.le
  have hleft : ∀ i ∈ Finset.Icc 1 n, ∀ f ∈ K.faces, f.card ≤ 2 →
      ∀ X ∈ convexHull ℝ (f : Set E), h i (Φ (φ X)) = 0 → φ X ∉ T ∧ h i (φ X) = 0 := by
    intro i hi f hf hf2 X hX hzero
    suffices hXT : φ X ∉ T from ⟨hXT, by rwa [hfixT _ hXT] at hzero⟩
    by_cases hfpq : f = {p, q}
    swap
    · exact fun hXT => (hTU hXT).2 ⟨X, .inl (mem_biUnion ⟨hf, hf2, hfpq⟩ hX), rfl⟩
    subst hfpq
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image'] at hX
    obtain ⟨t, ht, hXt⟩ := hX
    have hXP : P (t : ℂ) = X := by simpa [P, planeMap_eq] using hXt
    subst hXP
    exact fun hXT => (hTU hXT).2 ⟨_, .inr ⟨t, ⟨ht, hfar i hi t ht hzero⟩, rfl⟩, rfl⟩
  set h' : ℕ → N → ℝ := fun i => h i ∘ Φ
  have hsub : ∀ i ∈ Finset.Icc 1 n,
      {X | h' i (φ X) = 0 ∧ ∃ f ∈ K.faces, f.card = 2 ∧ X ∈ convexHull ℝ (f : Set E)} ⊆
      {X | h i (φ X) = 0 ∧ ∃ f ∈ K.faces, f.card = 2 ∧ X ∈ convexHull ℝ (f : Set E)} := by
    rintro i hi X ⟨hz, f, hf, hf2, hX⟩
    exact ⟨(hleft i hi f hf hf2.le X hX hz).2, f, hf, hf2, hX⟩
  have hlt : stageWeight K (fun i => h' i ∘ φ) n < stageWeight K (fun i => h i ∘ φ) n := by
    refine Finset.sum_lt_sum (fun i hi => ncard_le_ncard (hsub i hi) (finite_crossings hm hc hi))
      ⟨j, hj, ncard_lt_ncard ((hsub j hj).ssubset_of_ne fun he => ?_) (finite_crossings hm hc hj)⟩
    have hpqf : ({p, q} : Finset E) ∈ K.faces :=
      K.down_closed hs (by simp [Finset.insert_subset_iff]) (by simp)
    have hxe : x ∈ {X | h j (φ X) = 0 ∧ ∃ f ∈ K.faces, f.card = 2 ∧ X ∈ convexHull ℝ (f : Set E)} :=
      ⟨h0, _, hpqf, Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩
    rw [← he] at hxe
    obtain ⟨hxz, -⟩ := hxe
    have hxP : P ((u 0).re : ℂ) = x := by rw [hre0]; exact hu0
    obtain ⟨hx0, hx1⟩ := huW 0 (left_mem_Icc.2 zero_le_one)
    rw [hu.im_zero, add_zero] at hx1
    have := hfar j hj (u 0).re ⟨hx0.le, hx1.le⟩ (by rw [hxP]; exact hxz)
    rw [hmdef, hcdef, show (u 0).re - ((u 0).re + (u 1).re) / 2 =
      ((u 0).re - (u 1).re) / 2 by ring, abs_div, abs_two] at this
    linarith
  have hz : {X | 0 ≤ h' 0 X} ⊆ interior (φ '' K.space) := fun X hX => by
    by_cases hXT : X ∈ T
    · exact (hTU hXT).1
    · exact hm.zero_subset (by simpa [h', hfixT X hXT] using hX)
  have hc' := hc.comp hΦ hΦ' hΦO
  obtain ⟨Φ₂, hΦ₂, hΦ₂', hΦ₂O, hm₂, -, hle⟩ :=
    hc'.exists_isMeshed hO hm.isMesh hKO hz
  refine ⟨_, _, hc'.comp hΦ₂ hΦ₂' hΦ₂O, hm₂, (hle fun i hi f hf hf2 X hX hzero => ?_).trans_lt hlt⟩
  obtain ⟨hXT, hzero'⟩ := hleft i hi f hf hf2 X hX hzero
  obtain ⟨v, hv, hne'⟩ := hm.isTransverseTo i hi f hf X hX hzero'
  refine ⟨v, hv, ?_⟩
  have heq : h' i ∘ φ =ᶠ[𝓝 X] h i ∘ φ := by
    filter_upwards [(hφc.continuousAt (hU.mem_nhds (hKU (K.convexHull_subset_space hf hX))))
      |>.eventually (hTc.isOpen_compl.mem_nhds hXT)] with Y hY
    simp [h', hfixT _ hY]
  rwa [heq.fderiv_eq]

end Canon.Chartwise

end
