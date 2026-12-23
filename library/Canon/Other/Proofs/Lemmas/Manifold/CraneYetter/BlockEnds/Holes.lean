import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Tubes
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockPictures

/-!
# From the holes of the last waypoint to the model of a block

Space less thin nodes and tubes of the last waypoint is carried onto space less the cones and cut
tubes of the positive block: the tubes are first made conical at the nodes, then the lines along
them go to the lines along the ribbons.

## Main results

* `Canon.CraneYetter.exists_endsMap`: the map, with one chart of the node spheres and one map of
  meridional angles.
-/

open Set Metric

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A thin tube enters the node regions beyond the times of their spheres. -/
private theorem endTube_mem_node (j : Fin 10) {R u : ℝ} (hR : R ≤ 1 / 4)
    (hu : u ∈ Icc 0 endLength) (hu' : u ∉ Icc R (endLength - R)) {w : ℂ} (hw : 3 * ‖w‖ < R) :
    ∃ k, endTube j (u, w) ∈ endNode k '' {x | nodeScale x < R} := by
  have key : ∀ m t, 0 ≤ t → t < R → nodeScale (t • legDir m + legSection m w) < R :=
      fun m t h0 h1 => by
    rcases le_or_gt ‖w‖ t with h | h
    · rwa [nodeScale_leg m h]
    · linarith [nodeScale_leg_le m h0 w]
  rw [mem_Icc, not_and_or, not_le, not_le] at hu'
  rcases hu' with h | h
  · exact ⟨_, _, key _ u hu.1 h, (endTube_of_le j (by linarith) w).symm⟩
  · exact ⟨_, _, key _ _ (by linarith [hu.2]) (by linarith),
      (endTube_of_ge j (by linarith) w).symm⟩

/-- **Onto the model of the positive block.** A homeomorphism of space carries thin holes of the
last waypoint to the cones and cut tubes, the node spheres to the boundaries of the cones by one
chart, and the tubes to the tubes, all meridional circles alike. -/
theorem exists_endsMap : ∀ η > 0, ∃ R₁ > 0, ∀ R ∈ Ioc 0 R₁, ∃ r₁ > 0, ∀ r : Fin 10 → ℝ → ℝ,
    (∀ j, ContinuousOn (r j) (Icc 0 endLength) ∧ ∀ u ∈ Icc 0 endLength, r j u ∈ Ioc 0 r₁) →
    (∃ a b : ℝ, ∀ j, ∀ u ∈ Icc 0 η, r j u = a + b * u ∧ r j (endLength - u) = a + b * u) →
    ∃ (G : E ≃ₜ E) (h : E → ℂ × ℝ) (g : Circle ≃ₜ Circle),
      G '' endHoles R r = (⋃ k, modelCone k) ∪ positiveArcs.cutTubes ∧
      (∀ k, ∀ z ∉ endHoles R r,
          z ∈ endNode k '' {x | nodeScale x = R} ↔ G z ∈ modelConeBoundary k) ∧
      (∀ k x, nodeScale x = R → endNode k x ∉ endHoles R r → G (endNode k x) =
        fingerPoint k (if fingerSign true k then h x else fingerMirror (h x))) ∧
      (∀ j, ∀ z ∉ endHoles R r,
        z ∈ endTube j '' {p | p.1 ∈ Icc 0 endLength ∧ ‖p.2‖ = r j p.1} ↔
          ∃ q : ℝ × ℂ, ‖q.2‖ = 1 ∧ ribbonTube (positiveArcs.arc j) q 1 ≤ 24 - 1 / 16 ∧
            G z = ribbonTube (positiveArcs.arc j) q) ∧
      ∀ j, ∀ u ∈ Icc 0 endLength, ∀ m : Circle, endTube j (u, r j u * m) ∉ endHoles R r →
        ∃ s, G (endTube j (u, r j u * m)) = ribbonTube (positiveArcs.arc j) (s, (g m : ℂ)) := by
  obtain ⟨R₀, hR₀, hR₀', hB⟩ := exists_conicalTubes
  obtain ⟨δ₀, hδ₀, hΩ⟩ := exists_blockEnds
  intro η hη
  refine ⟨min (min R₀ δ₀) η, lt_min (lt_min hR₀ hδ₀) hη, fun R hR => ?_⟩
  set c : ℝ := 1 / 40000 with hc
  have hR0 := hR.1
  have hRR : R ≤ R₀ := hR.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hR4 : R ≤ 1 / 4 := hRR.trans hR₀'
  have hRη : R ≤ η := hR.2.trans (min_le_right _ _)
  refine ⟨c * R / 8, by positivity, fun r hr ⟨a, b₀, hab⟩ => ?_⟩
  obtain ⟨B, b, hBnode, hBb, hb, hBwall, hBtube⟩ := hB R ⟨hR0, hRR⟩ c ⟨by norm_num [hc], le_rfl⟩
    r hr ⟨a + b₀ * R, fun j => hab j R ⟨hR0.le, hRη⟩⟩
  obtain ⟨Ω, H, hΩH, hΩnode, hΩsphere, hΩline⟩ :=
    hΩ R ⟨hR0, hR.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ c
      ⟨by norm_num [hc], by norm_num [hc]⟩
  set g : Circle ≃ₜ Circle :=
    Homeomorph.mulLeft (⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩ : Circle) with hg
  have hrR : ∀ j, ∀ u ∈ Icc 0 endLength, ∀ w : ℂ, ‖w‖ ≤ r j u → 3 * ‖w‖ < R := fun j u hu w hw => by
    have := ((hr j).2 u hu).2
    simp only [hc] at this
    linarith
  -- outside the holes a point of a tube is between the node spheres
  have hmid : ∀ j, ∀ u ∈ Icc 0 endLength, ∀ w : ℂ, ‖w‖ = r j u →
      endTube j (u, w) ∉ endHoles R r → u ∈ Icc R (endLength - R) := fun j u hu w hw hz => by
    by_contra h
    exact hz (.inl (mem_iUnion.2 (endTube_mem_node j hR4 hu h (hrR j u hu w hw.le))))
  -- the holes are the nodes and the tubes between their spheres
  have hA : endHoles R r = (⋃ k, endNode k '' {x | nodeScale x < R}) ∪
      ⋃ j, endTube j '' {p | p.1 ∈ Icc R (endLength - R) ∧ ‖p.2‖ < r j p.1} := by
    refine subset_antisymm (union_subset subset_union_left (iUnion_subset fun j => ?_))
      (union_subset_union_right _ (iUnion_mono fun j => image_mono fun p hp =>
        ⟨⟨hR0.le.trans hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩))
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    by_cases h : u ∈ Icc R (endLength - R)
    · exact .inr (mem_iUnion.2 ⟨j, _, ⟨h, hw⟩, rfl⟩)
    · exact .inl (mem_iUnion.2 (endTube_mem_node j hR4 hu h (hrR j u hu w hw.le)))
  -- a meridional circle goes to one of a ribbon
  have hwall : ∀ j, ∀ u ∈ Icc R (endLength - R), ∀ e : ℂ, ‖e‖ = 1 → ∃ s ∈ Icc (-23 / 16 : ℝ)
      (39 / 16),
      Ω (B (endTube j (u, r j u • e))) = ribbonTube (positiveArcs.arc j) (s, Complex.I * e) :=
    fun j u hu e he => by
      rw [hBwall j u hu e he]
      obtain ⟨s, hs, h⟩ := (hΩline j e he.le).subset
        (mem_image_of_mem Ω (mem_image_of_mem (endLine c j e) hu))
      exact ⟨s, hs, h.symm⟩
  refine ⟨B.trans Ω, H ∘ b, g, ?_, fun k z _ => ?_, fun k x hx _ => ?_, fun j z hz => ?_,
    fun j u hu m hz => ?_⟩
  · rw [hA, show ⇑(B.trans Ω) = Ω ∘ B from rfl, image_comp, image_union, image_union,
        cutTubes_positiveArcs]
    simp only [image_iUnion, hBtube, hBnode (fun s => s < R) (fun s hs => hs.le), hΩnode]
    refine congrArg _ (iUnion_congr fun j => iUnion_congr fun e => iUnion_congr fun he => ?_)
    exact hΩline j e (mem_ball_zero_iff.1 he).le
  · rw [← hΩsphere k, Homeomorph.trans_apply, Ω.injective.mem_set_image]
    conv_rhs => rw [← hBnode (fun s => s = R) (fun s hs => hs.le) k, B.injective.mem_set_image]
  · rw [Homeomorph.trans_apply, hBb k x hx, hΩH k _ (hb x hx)]
    rfl
  · constructor
    · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      have hr0 := ((hr j).2 u hu).1
      have he : ‖(r j u)⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, hw, inv_mul_cancel₀ hr0.ne']
      obtain ⟨s, hs, h⟩ := hwall j u (hmid j u hu w hw hz) _ he
      rw [smul_inv_smul₀ hr0.ne'] at h
      have hq : ‖Complex.I * (r j u)⁻¹ • w‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, he]
      exact ⟨(s, _), hq, (ribbonTube_le_top_iff j s hq.le).2 hs, h⟩
    · rintro ⟨⟨s, v⟩, hv, hs, h⟩
      have hI : Complex.I * (-Complex.I * v) = v := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      have he : ‖-Complex.I * v‖ = 1 := by simpa using hv
      have hline := (hΩline j _ he.le).symm.subset
        (mem_image_of_mem _ ((ribbonTube_le_top_iff j s hv.le).1 hs))
      simp only [hI, ← h, Homeomorph.trans_apply, Ω.injective.mem_set_image] at hline
      obtain ⟨u, hu, hz'⟩ := hline
      have hu0 : u ∈ Icc 0 endLength := ⟨hR0.le.trans hu.1, by linarith [hu.2]⟩
      rw [← hBwall j u hu _ he] at hz'
      refine ⟨_, ⟨hu0, ?_⟩, B.injective hz'⟩
      rw [norm_smul, Real.norm_of_nonneg ((hr j).2 u hu0).1.le, he, mul_one]
  · rw [← Complex.real_smul] at hz ⊢
    have hw : ‖r j u • (m : ℂ)‖ = r j u := by
      rw [norm_smul, Real.norm_of_nonneg ((hr j).2 u hu).1.le, Circle.norm_coe, mul_one]
    obtain ⟨s, -, h⟩ := hwall j u (hmid j u hu _ hw hz) m (Circle.norm_coe m)
    exact ⟨s, h⟩

end Canon.CraneYetter

end
