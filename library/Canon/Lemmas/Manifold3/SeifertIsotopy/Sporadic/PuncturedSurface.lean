/-
The group of a closed surface less finitely many points.
-/
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.Port.Manifold.CompactDomain.FreeGroup
import Canon.Lemmas.Port.Manifold.Punctured.Connected
import Canon.Lemmas.Port.Manifold.Surface.Smoothable

/-!
# A closed surface less finitely many points

A radial push in disjoint discs about finitely many points of a closed surface deforms the rest of
the surface into a compact set, so its fundamental group is free. In a free group an element on
which a homomorphism to the integers takes the value `±1` has only its powers for centraliser.

## Main results

* `Manifold3.SeifertIsotopy.isFreeGroup_compl_finset`
* `IsFreeGroup.eq_zpow_of_commute_of_isUnit`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace IsFreeGroup

/-- What commutes in a free group with an element of value `±1` is a power of it, the exponent
read by the homomorphism. -/
theorem eq_zpow_of_commute_of_isUnit {G : Type*} [Group G] [IsFreeGroup G]
    (f : G →* Multiplicative ℤ) {x c : G} (hc : IsUnit (f c).toAdd) (h : Commute x c) :
    x = c ^ ((f x).toAdd * (f c).toAdd) := by
  obtain ⟨z, hx, hz⟩ := exists_mem_zpowers_of_commute h
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  simp only [map_zpow, toAdd_zpow, smul_eq_mul] at hc ⊢
  rw [← zpow_mul]
  congr 1
  have h1 : j * (f z).toAdd * (j * (f z).toAdd) = 1 := Int.isUnit_mul_self hc
  linear_combination (-i) * h1

end IsFreeGroup

namespace Manifold3.SeifertIsotopy

/-- The model plane of a surface. -/
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- The radial push towards the unit sphere, inside it only. -/
def radialPush (t : ℝ) (z : Plane) : Plane :=
  ((1 - t) + t * max 1 ‖z‖⁻¹) • z

theorem radialPush_of_one_le {t : ℝ} {z : Plane} (h : 1 ≤ ‖z‖) : radialPush t z = z := by
  rw [radialPush, max_eq_left (inv_le_one_of_one_le₀ h)]
  simp

theorem radialPush_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Plane} (hz : z ≠ 0) :
    radialPush t z ≠ 0 :=
  smul_ne_zero (ne_of_gt (lt_of_lt_of_le one_pos (by
    nlinarith [ht.1, ht.2, le_max_left (1 : ℝ) ‖z‖⁻¹]))) hz

theorem one_le_norm_radialPush_one {z : Plane} (hz : z ≠ 0) : 1 ≤ ‖radialPush 1 z‖ := by
  rw [radialPush, norm_smul, sub_self, zero_add, one_mul,
    Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
  calc (1 : ℝ) = ‖z‖⁻¹ * ‖z‖ := (inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)).symm
    _ ≤ max 1 ‖z‖⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Plane S]

omit [CompactSpace S] in
/-- Disjoint open discs about finitely many points. -/
theorem exists_disjoint_discs (P : Finset S) :
    ∃ e : S → Plane → S, (∀ p ∈ P, IsOpenEmbedding (e p) ∧ e p 0 = p) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (range (e p)) (range (e q)) := by
  obtain ⟨U, hU, hd⟩ := P.finite_toSet.t2_separation
  have h : ∀ p : S, ∃ e : Plane → S, IsOpenEmbedding e ∧ e 0 = p ∧ range e ⊆ U p := fun p => by
    set φ := chartAt Plane p
    have hp := mem_chart_source Plane p
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds
      (φ.map_source hp)) ((φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds
        ((hU p).2.mem_nhds (by rw [φ.left_inv hp]; exact (hU p).1))))
    set b := OpenPartialHomeomorph.univBall (φ p) r
    have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have hbt : ∀ z, b z ∈ ball (φ p) r := fun z => by
      rw [← OpenPartialHomeomorph.univBall_target (φ p) hr]
      exact b.map_source (hbs ▸ mem_univ z)
    refine ⟨φ.symm ∘ b, ?_, ?_, ?_⟩
    · exact (b.trans φ.symm).isOpenEmbedding (eq_univ_of_forall fun z =>
        ⟨show z ∈ b.source from hbs.symm ▸ mem_univ z, (hball (hbt z)).1⟩)
    · simp only [comp_apply, b, OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv hp]
    · rintro _ ⟨z, rfl⟩
      exact (hball (hbt z)).2
  choose e he he0 hesub using h
  exact ⟨e, fun p _ => ⟨he p, he0 p⟩, fun p hp q hq hpq =>
    (hd hp hq hpq).mono (hesub p) (hesub q)⟩

/-- **A closed surface less finitely many points deforms into a compact set.** -/
theorem exists_homotopic_isCompact_compl (P : Finset S) :
    ∃ (C : Set ↥((↑P : Set S)ᶜ)) (r : C(↥((↑P : Set S)ᶜ), ↥((↑P : Set S)ᶜ))),
      IsCompact C ∧ range r ⊆ C ∧ (ContinuousMap.id _).Homotopic r := by
  classical
  obtain ⟨e, he, hd⟩ := exists_disjoint_discs P
  set X := (↑P : Set S)ᶜ
  let F : I × S → S := fun q => if h : ∃ p ∈ P, q.2 ∈ range (e p)
    then e h.choose (radialPush q.1 h.choose_spec.2.choose) else q.2
  have hF : ∀ (t : I) p, p ∈ P → ∀ z, F (t, e p z) = e p (radialPush t z) := fun t p hp z => by
    have h : ∃ p' ∈ P, e p z ∈ range (e p') := ⟨p, hp, mem_range_self z⟩
    have h1 : h.choose = p := by_contra fun hne =>
      disjoint_left.1 (hd _ h.choose_spec.1 p hp hne) h.choose_spec.2 (mem_range_self z)
    have h2 := h.choose_spec.2.choose_spec
    simp only [F, dif_pos h]
    have key : ∀ p', p' = p → ∀ z', e p' z' = e p z →
        e p' (radialPush t z') = e p (radialPush t z) := by
      rintro p' rfl z' hz'
      rw [(he p' hp).1.injective hz']
    exact key _ h1 _ h2
  set B := ⋃ p ∈ P, e p '' closedBall 0 1
  have hB : IsClosed B := P.finite_toSet.isClosed_biUnion fun p hp =>
    ((isCompact_closedBall _ _).image (he p hp).1.continuous).isClosed
  have hid : ∀ (t : I), ∀ x ∉ B, F (t, x) = x := fun t x hx => by
    by_cases h : ∃ p ∈ P, x ∈ range (e p)
    · obtain ⟨p, hp, z, rfl⟩ := h
      rw [hF t p hp, radialPush_of_one_le]
      refine le_of_lt (not_le.1 fun hz => hx (mem_biUnion hp ⟨z, ?_, rfl⟩))
      simpa using hz
    · simp only [F, dif_neg h]
  have hmem : ∀ (t : I) (x : X), F (t, x) ∈ X := fun t x hP => by
    by_cases h : ∃ p ∈ P, (x : S) ∈ range (e p)
    · obtain ⟨p, hp, z, hz⟩ := h
      rw [← hz, hF t p hp] at hP
      have hz0 : z ≠ 0 := fun h0 => x.2 (by rw [← hz, h0, (he p hp).2]; exact hp)
      refine radialPush_ne_zero (t := t) t.2 hz0 ((he p hp).1.injective ?_)
      rw [(he p hp).2]
      by_contra hne
      exact disjoint_left.1 (hd p hp _ hP (Ne.symm hne)) (mem_range_self _)
        ⟨0, (he _ hP).2⟩
    · simp only [F, dif_neg h] at hP
      exact x.2 hP
  have hcont : Continuous fun q : I × X => F (q.1, q.2) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : (q.2 : S) ∈ B
    · obtain ⟨p, hp, z, -, hz⟩ := mem_iUnion₂.1 hq
      let ψ := (he p hp).1.toOpenPartialHomeomorph
      have hψ : ∀ y ∈ range (e p), e p (ψ.symm y) = y := fun y hy => by
        have := ψ.right_inv (show y ∈ ψ.target by simpa [ψ] using hy)
        simpa [ψ] using this
      have hev : (fun q : I × X => F (q.1, q.2)) =ᶠ[𝓝 q]
          fun q : I × X => e p (radialPush q.1 (ψ.symm q.2)) := by
        filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
          ((he p hp).1.isOpen_range.mem_nhds ⟨z, hz⟩)] with w (hw : (w.2 : S) ∈ range (e p))
        conv_lhs => rw [← hψ _ hw]
        exact hF _ p hp _
      refine ContinuousAt.congr ?_ hev.symm
      have hw : ContinuousAt (fun q : I × X => ψ.symm q.2) q :=
        (ψ.continuousAt_symm (by simp [ψ, ← hz])).comp'
          (continuous_subtype_val.comp continuous_snd).continuousAt
      have hne : ψ.symm (q.2 : S) ≠ 0 := fun h0 => q.2.2 (by
        rw [← hψ _ ⟨z, hz⟩, h0, (he p hp).2]
        exact hp)
      refine (he p hp).1.continuous.continuousAt.comp ?_
      have ht : ContinuousAt (fun q : I × X => (q.1 : ℝ)) q := by fun_prop
      exact ((continuousAt_const.sub ht).add
        (ht.mul (continuousAt_const.max (hw.norm.inv₀ (norm_ne_zero_iff.2 hne))))).smul hw
    · refine (continuous_subtype_val.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (hB.isOpen_compl.mem_nhds hq)] with w hw
      exact (hid _ _ hw).symm
  set D := ⋃ p ∈ P, e p '' ball 0 1
  have hD : IsOpen D := isOpen_biUnion fun p hp => (he p hp).1.isOpenMap _ isOpen_ball
  have hDX : Dᶜ ⊆ X := fun x hx hP => hx (mem_biUnion hP ⟨0, mem_ball_self one_pos, (he x hP).2⟩)
  let H : C(I × X, X) := ⟨fun q => ⟨F (q.1, q.2), hmem _ _⟩, hcont.subtype_mk _⟩
  refine ⟨Subtype.val ⁻¹' Dᶜ, H.comp ⟨fun x => (1, x), by fun_prop⟩, ?_, ?_, ⟨⟨H, ?_, fun x => rfl⟩⟩⟩
  · rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset (by simpa using hDX)]
    exact hD.isClosed_compl.isCompact
  · rintro _ ⟨x, rfl⟩ hxD
    obtain ⟨p, hp, z, hz, hzx⟩ := mem_iUnion₂.1 hxD
    change e p z = F (1, x) at hzx
    by_cases h : ∃ p' ∈ P, (x : S) ∈ range (e p')
    · obtain ⟨p', hp', w, hw⟩ := h
      rw [← hw, hF 1 p' hp'] at hzx
      have hpp : p = p' := by_contra fun hne =>
        disjoint_left.1 (hd p hp p' hp' hne) (mem_range_self z) ⟨_, hzx.symm⟩
      subst hpp
      obtain rfl := (he p hp).1.injective hzx
      have hw0 : w ≠ 0 := fun h0 => x.2 (by rw [← hw, h0, (he p hp).2]; exact hp)
      simp only [mem_ball_zero_iff, Icc.coe_one] at hz
      exact absurd hz (not_lt.2 (one_le_norm_radialPush_one hw0))
    · simp only [F, dif_neg h] at hzx
      exact h ⟨p, hp, z, hzx⟩
  · intro x
    refine Subtype.ext (show F (0, x) = x from ?_)
    by_cases h : ∃ p ∈ P, (x : S) ∈ range (e p)
    · obtain ⟨p, hp, z, hz⟩ := h
      rw [← hz, hF 0 p hp]
      simp [radialPush]
    · simp only [F, dif_neg h]

/-- **The group of a closed surface less finitely many points is free.** -/
theorem isFreeGroup_compl_finset [ConnectedSpace S] (P : Finset S) (hP : P.Nonempty)
    (x : ↥((↑P : Set S)ᶜ)) : IsFreeGroup (FundamentalGroup ↥((↑P : Set S)ᶜ) x) := by
  have hint : Port.manifoldInterior 2 S = univ := by
    exact eq_univ_of_forall fun y => ⟨chartAt Plane y, mem_chart_source Plane y⟩
  obtain ⟨cs, hcs⟩ := Port.exists_chartedSpace_isManifold_of_surface hint
  let U : TopologicalSpace.Opens S := ⟨(↑P : Set S)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  obtain ⟨C, r, hC, hr, hhom⟩ := exists_homotopic_isCompact_compl P
  let _ : ChartedSpace Plane ↥((↑P : Set S)ᶜ) := (inferInstance : ChartedSpace Plane U)
  have : IsManifold (𝓡 2) ∞ ↥((↑P : Set S)ᶜ) := (inferInstance : IsManifold (𝓡 2) ∞ U)
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact Plane S
  have hcon : IsPreconnected ((↑P : Set S)ᶜ) := by
    rw [compl_eq_univ_sdiff]
    exact Port.isPreconnected_diff_finite (E := Plane) (by simp [← Module.finrank_eq_rank])
      isOpen_univ isPreconnected_univ P.finite_toSet
  have : ConnectedSpace ↥((↑P : Set S)ᶜ) :=
    isConnected_iff_connectedSpace.1 ⟨⟨x, x.2⟩, hcon⟩
  have : NoncompactSpace ↥((↑P : Set S)ᶜ) := by
    refine ⟨fun hc => ?_⟩
    have hcl : IsClopen ((↑P : Set S)) := ⟨P.finite_toSet.isClosed, by
      rw [← isClosed_compl_iff, ← Subtype.range_coe (s := (↑P : Set S)ᶜ), ← image_univ]
      exact (hc.image continuous_subtype_val).isClosed⟩
    rcases isClopen_iff.1 hcl with h | h
    · exact hP.ne_empty (Finset.coe_eq_empty.1 h)
    · exact x.2 (h.symm.subset (mem_univ (x : S)))
  exact Port.isFreeGroup_of_homotopic_isCompact hC hr hhom x

end Manifold3.SeifertIsotopy

end
