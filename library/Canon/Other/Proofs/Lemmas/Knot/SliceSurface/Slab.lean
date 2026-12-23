import Canon.Other.Proofs.Knot.Concordance.SliceGenus
import Canon.Other.Proofs.Lemmas.Knot.SliceSurface.RadialChart
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A slice surface read in space times the time axis

A neat surface in the four-ball, like any smooth surface, is a null set for the third dimension,
so some inner point `c` has the whole line through it and the north pole off the surface. In
radial coordinates about `c` the surface becomes a compact surface in `ℝ³ × (0, 1]`, neat at time
one, where it ends in the knot itself.
-/

noncomputable section

open Set Metric
open scoped ContDiff

namespace Canon

open SphereThree

/-- A neat surface in the ball has Hausdorff dimension at most two, also after a line through `a`
is drawn through each of its points, when one dimension is added. -/
lemma IsNeatSurfaceInBall.exists_not_mem_lines {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : IsNeatSurfaceInBall S) (a : EuclideanSpace ℝ (Fin 4)) :
    ∃ c : EuclideanSpace ℝ (Fin 4), ‖c‖ < 1 ∧ c ≠ a ∧
      ∀ x ∈ S, ∀ s : ℝ, a + s • (x - a) ≠ c := by
  choose φ hφ _ hsymm _ hmem using hS.2.2
  let ι : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun y => !₂[y.1, y.2, 0, 0]
  have hι : ContDiff ℝ ∞ ι := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [ι] <;> fun_prop
  obtain ⟨t, ht⟩ := hS.1.elim_finite_subcover (fun p : S => (φ p.1 p.2).source)
    (fun p => (φ p.1 p.2).open_source) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hφ x hx⟩
  let f : S → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun p z => a + z.1 • ((φ p.1 p.2).symm (ι z.2) - a)
  let Z : S → Set (ℝ × ℝ × ℝ) := fun p => {z | ι z.2 ∈ (φ p.1 p.2).target}
  have hcover : {y | ∃ x ∈ S, ∃ s : ℝ, a + s • (x - a) = y} ⊆ ⋃ p : t, f p.1 '' Z p.1 := by
    rintro y ⟨x, hx, s, rfl⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    obtain ⟨-, h2, h3⟩ := (hmem p.1 p.2 x hxp).1 hx
    have hι' : ι (φ p.1 p.2 x 0, φ p.1 p.2 x 1) = φ p.1 p.2 x := by
      ext i; fin_cases i <;> simp [ι, h2, h3]
    refine mem_iUnion.2 ⟨⟨p, hp⟩, (s, φ p.1 p.2 x 0, φ p.1 p.2 x 1), ?_, ?_⟩
    · show ι _ ∈ (φ p.1 p.2).target
      rw [hι']; exact (φ p.1 p.2).map_source hxp
    · simp only [f, hι', (φ p.1 p.2).left_inv hxp]
  have hdim : dimH (⋃ p : t, f p.1 '' Z p.1) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun p => ?_)
      (show (3 : ENNReal) < _ by rw [finrank_euclideanSpace_fin]; norm_num)
    refine le_trans (dimH_image_le_of_locally_lipschitzOn fun z hz => ?_) ((dimH_mono
      (subset_univ _)).trans (le_of_eq (by rw [Real.dimH_univ_eq_finrank]; simp)))
    have hc : ContDiffAt ℝ ∞ (f p.1) z := contDiffAt_const.add (contDiffAt_fst.smul
      ((((hsymm p.1.1 p.1.2).contDiffAt ((φ p.1.1 p.1.2).open_target.mem_nhds hz)).comp z
        (hι.contDiffAt.comp z contDiffAt_snd)).sub contDiffAt_const))
    obtain ⟨K, u, hu, hL⟩ := (hc.of_le (by simp) : ContDiffAt ℝ 1 _ z).exists_lipschitzOnWith
    exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, hL⟩
  have hdense : Dense ((⋃ p : t, f p.1 '' Z p.1)ᶜ ∩ {a}ᶜ) :=
    (dense_compl_of_dimH_lt_finrank hdim).inter_of_isOpen_right (dense_compl_singleton a)
      isOpen_compl_singleton
  obtain ⟨c, hc1, hc, hca⟩ := hdense.inter_open_nonempty (ball 0 1) isOpen_ball
    ⟨0, mem_ball_self one_pos⟩
  exact ⟨c, mem_ball_zero_iff.1 hc1, hca,
    fun x hx s h => hc (hcover ⟨x, hx, s, h⟩)⟩

/-- A slice surface of a knot becomes, in radial coordinates about a suitable inner point, a
compact surface in `ℝ³ × (0, 1]` that is neat at time one, where it is the knot, and homeomorphic
to the surface. -/
theorem Knot.exists_slab_surface (K : Knot) {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : IsNeatSurfaceInBall S)
    (hK : S ∩ sphere 0 1 = Subtype.val '' K.1.sphereImage) :
    ∃ T : Set SpaceTime, IsCompact T ∧ (∀ p ∈ T, 0 < p.2 ∧ p.2 ≤ 1) ∧
      {x | (x, (1 : ℝ)) ∈ T} = K.1.image ∧ Nonempty (T ≃ₜ S) ∧
      ∀ p ∈ T, ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
        p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
        ∀ x ∈ φ.source, x ∈ T ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  obtain ⟨c, hc, hcN, hlines⟩ := hS.exists_not_mem_lines northPole.1
  set e := centredChart c hc
  have hsub : S ⊆ e.target := fun x hx => by
    have hxc : x ≠ c := fun h => hlines x hx 1 (by rw [one_smul, add_sub_cancel, h])
    refine ⟨hxc, fun h => ?_⟩
    have hu : sphereRay c (x - c) = northPole.1 :=
      congrArg Subtype.val ((eq_northPole_iff
        ⟨_, mem_sphere_zero_iff_norm.2 (norm_sphereRay hc (sub_ne_zero.2 hxc))⟩).2 h)
    -- `c` lies on the line through the pole and `x`
    have hne : 1 - (ballGauge c (x - c))⁻¹ ≠ 0 := fun h0 => by
      rw [sphereRay, ← sub_eq_zero.1 h0, one_smul, add_sub_cancel] at hu
      have hN : northPole.1 ∈ S ∩ sphere 0 1 :=
        ⟨hu ▸ hx, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 northPole.2)⟩
      rw [hK] at hN
      obtain ⟨y, hy, hyx⟩ := hN
      exact K.1.northPole_notMem_sphereImage (Subtype.val_injective hyx ▸ hy)
    refine hlines x hx (-(ballGauge c (x - c))⁻¹ / (1 - (ballGauge c (x - c))⁻¹)) ?_
    rw [← hu, sphereRay]
    set a := (ballGauge c (x - c))⁻¹
    match_scalars <;> field_simp <;> ring
  have hT : ∀ w, w ∈ e.source ∩ e ⁻¹' S → 0 < w.2 ∧ w.2 ≤ 1 := fun w hw =>
    ⟨hw.1, (norm_centredPoint_le_one_iff hc hw.1).1 (mem_closedBall_zero_iff.1 (hS.2.1 hw.2))⟩
  have himage : e.symm '' S = e.source ∩ e ⁻¹' S := e.symm_image_eq_source_inter_preimage hsub
  refine ⟨e.source ∩ e ⁻¹' S,
    himage ▸ hS.1.image_of_continuousOn (e.continuousOn_symm.mono hsub), hT, ?_,
    ⟨e.homeomorphOfImageSubsetSource inter_subset_left
      (himage ▸ e.image_symm_image_of_subset_target hsub)⟩, ?_⟩
  · have h1 : ∀ x, centredPoint c (x, 1) = (toSphereThree x).1 := fun x => by simp [centredPoint]
    ext x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : centredPoint c (x, 1) ∈ S ∩ sphere 0 1 :=
        ⟨h.2, mem_sphere_zero_iff_norm.2 ((norm_centredPoint_eq_one_iff hc one_pos).2 rfl)⟩
      rw [hK, h1] at this
      obtain ⟨u, ⟨y, hy, rfl⟩, hu⟩ := this
      rwa [← toSphereThree_injective (Subtype.val_injective hu)]
    · refine ⟨show (0 : ℝ) < 1 from one_pos, ?_⟩
      have : (toSphereThree x).1 ∈ S ∩ sphere 0 1 :=
        hK ▸ mem_image_of_mem _ (mem_image_of_mem _ h)
      show centredPoint c (x, 1) ∈ S
      rw [h1]; exact this.1
  · rintro p ⟨hp, hpS⟩
    obtain ⟨φ, hφ, hφ1, hφ2, hball, hmem⟩ := hS.2.2 _ hpS
    refine ⟨e.trans φ, ⟨hp, hφ⟩, hφ1.comp ((contDiffOn_centredChart hc).mono inter_subset_left)
      fun x hx => hx.2, (contDiffOn_centredChart_symm hc).comp (hφ2.mono inter_subset_left)
      fun x hx => hx.2, fun x hx => ?_, fun x hx => ?_⟩
    · refine Iff.trans ?_ (hball _ hx.2)
      refine ⟨fun h => ?_, fun h => ⟨le_of_lt hx.1, ?_⟩⟩
      · exact mem_closedBall_zero_iff.2 ((norm_centredPoint_le_one_iff hc hx.1).2 h.2)
      · exact (norm_centredPoint_le_one_iff hc hx.1).1 (mem_closedBall_zero_iff.1 h)
    · exact ⟨fun h => (hmem _ hx.2).1 h.2, fun h => ⟨hx.1, (hmem _ hx.2).2 h⟩⟩

end Canon
