import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension

/-!
# Straightening an embedded band on the sphere

An embedded band on the 2-sphere is carried to the standard band about the equator by a
homeomorphism of space that preserves norms: each of its two edges bounds a disc away from the
band, by the Jordan–Schoenflies theorem.
-/

noncomputable section

open Set Metric Function
open scoped Topology

namespace Canon.DiscInBall

variable {a : Plane × ℝ → Space}

/-- An embedded circle on the sphere missing a pole bounds a disc on the sphere with the given
boundary map, whose open part misses the pole and contains or avoids each connected set on the
sphere that avoids the circle. -/
theorem exists_disc {γ : Plane → Space} (hγ : ContinuousOn γ (sphere 0 1))
    (hγi : InjOn γ (sphere 0 1)) (hγn : ∀ u ∈ sphere (0 : Plane) 1, ‖γ u‖ = 1)
    {w : Space} (hw : ‖w‖ = 1) (hwγ : w ∉ γ '' sphere 0 1) :
    ∃ d : Plane → Space, ContinuousOn d (closedBall 0 1) ∧ InjOn d (closedBall 0 1) ∧
      (∀ p ∈ closedBall (0 : Plane) 1, ‖d p‖ = 1) ∧ (∀ u ∈ sphere (0 : Plane) 1, d u = γ u) ∧
      w ∉ d '' ball 0 1 ∧ IsPreconnected (d '' ball 0 1) ∧
      ∀ Y : Set Space, IsPreconnected Y → (∀ y ∈ Y, ‖y‖ = 1) →
        Disjoint Y (γ '' sphere 0 1) → Y ⊆ d '' ball 0 1 ∨ Disjoint Y (d '' ball 0 1) := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] Plane)
  let W : sphere (0 : Space) 1 := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
  let σ := stereographic' 2 W
  have hcirc : ∀ z : Circle, e z ∈ sphere (0 : Plane) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]
  let g : Circle → sphere (0 : Space) 1 := fun z =>
    ⟨γ (e z), mem_sphere_zero_iff_norm.2 (hγn _ (hcirc z))⟩
  have hgs : ∀ z, g z ∈ σ.source := fun z => by
    simp only [σ, stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact fun h => hwγ ⟨_, hcirc z, congrArg Subtype.val h⟩
  have hgc : Continuous g :=
    (hγ.comp_continuous (e.continuous.comp continuous_subtype_val) hcirc).subtype_mk _
  have hgi : Injective g := fun z z' h =>
    Subtype.ext (e.injective (hγi (hcirc z) (hcirc z') (congrArg Subtype.val h)))
  obtain ⟨F, hFc, hFi, hFS, hFo, -, -, -⟩ := exists_jordan_disc (γ := fun z => e.symm (σ (g z)))
    (e.symm.continuous.comp (σ.continuousOn.comp_continuous hgc hgs))
    (e.symm.injective.comp fun z z' h => hgi (σ.injOn (hgs z) (hgs z') h))
  have hsymm : Continuous σ.symm := continuousOn_univ.1 (by simpa [σ] using σ.continuousOn_symm)
  let d₀ : Plane → Space := fun p => (σ.symm (e (F (e.symm p))) : sphere (0 : Space) 1)
  have hmem : ∀ p ∈ closedBall (0 : Plane) 1, e.symm p ∈ closedBall (0 : ℂ) 1 := fun p hp => by
    rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
  have hd₀ : ContinuousOn d₀ (closedBall 0 1) :=
    continuous_subtype_val.comp_continuousOn (hsymm.comp_continuousOn
      (e.continuous.comp_continuousOn
      (hFc.comp e.symm.continuous.continuousOn hmem)))
  have hsymminj : Injective σ.symm := fun x y h => by simpa [σ] using congrArg σ h
  have hd₀i : InjOn d₀ (closedBall 0 1) := fun p hp q hq h =>
    e.symm.injective (hFi (hmem p hp) (hmem q hq)
      (e.injective (hsymminj (Subtype.ext h))))
  have hd₀s : d₀ '' sphere 0 1 = γ '' sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : e.symm p ∈ sphere (0 : ℂ) 1 := by
        rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
      obtain ⟨z, hz⟩ : F (e.symm p) ∈ range fun z => e.symm (σ (g z)) :=
        hFS ▸ mem_image_of_mem F hp'
      refine ⟨e z, hcirc z, ?_⟩
      simp only [d₀, ← hz, e.apply_symm_apply]
      rw [σ.left_inv (hgs z)]
    · rintro _ ⟨u, hu, rfl⟩
      let z : Circle := ⟨e.symm u, mem_sphere_zero_iff_norm.2
        ((LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 hu))⟩
      obtain ⟨c, hc, hcz⟩ : e.symm (σ (g z)) ∈ F '' sphere 0 1 :=
        hFS.symm ▸ mem_range_self (f := fun z => e.symm (σ (g z))) z
      refine ⟨e c, by simpa using hc, ?_⟩
      simp only [d₀, e.symm_apply_apply, hcz, e.apply_symm_apply]
      rw [σ.left_inv (hgs z)]
      simp [g, z]
  have hpole : ∀ p, d₀ p ≠ w := fun p hp => by
    have : σ.symm (e (F (e.symm p))) ∈ σ.source := σ.map_target (by simp [σ])
    rw [show σ.symm (e (F (e.symm p))) = W from Subtype.ext hp] at this
    simp [σ] at this
  -- match the boundary map
  have hs : sphere (0 : Plane) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hbij : ∀ f : Plane → Space, ContinuousOn f (sphere 0 1) → InjOn f (sphere 0 1) →
      f '' sphere 0 1 = γ '' sphere 0 1 →
      ∃ φ : sphere (0 : Plane) 1 ≃ₜ (γ '' sphere 0 1), ∀ u, (φ u : Space) = f u := by
    intro f hf hfi him
    have : CompactSpace (sphere (0 : Plane) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    let φ : sphere (0 : Plane) 1 → γ '' sphere 0 1 := fun u =>
      ⟨f u, him ▸ mem_image_of_mem f u.2⟩
    have hφ : Bijective φ := ⟨fun u v h => Subtype.ext (hfi u.2 v.2 (congrArg Subtype.val h)),
      fun ⟨y, hy⟩ => by
        obtain ⟨u, hu, rfl⟩ := him.symm ▸ hy
        exact ⟨⟨u, hu⟩, rfl⟩⟩
    exact ⟨((hf.comp_continuous continuous_subtype_val fun u => u.2).subtype_mk
      _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ), fun u => rfl⟩
  obtain ⟨φ, hφ⟩ := hbij γ hγ hγi rfl
  obtain ⟨ψ, hψ⟩ := hbij d₀ (hd₀.mono hs) (hd₀i.mono hs) hd₀s
  let R := radialHomeomorph (φ.trans ψ.symm)
  have hR : ∀ p, p ∈ closedBall (0 : Plane) 1 → R p ∈ closedBall (0 : Plane) 1 := fun p hp => by
    rwa [mem_closedBall_zero_iff, norm_radialHomeomorph, ← mem_closedBall_zero_iff]
  refine ⟨d₀ ∘ R, hd₀.comp R.continuous.continuousOn hR,
    hd₀i.comp R.injective.injOn hR,
    fun p _ => mem_sphere_zero_iff_norm.1 (σ.symm _).2, fun u hu => ?_, ?_, ?_, ?_⟩
  · have h : R u = (φ.trans ψ.symm ⟨u, hu⟩ : Plane) := radialHomeomorph_coe _ ⟨u, hu⟩
    rw [comp_apply, h, ← hψ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hφ]
  · rintro ⟨p, -, hp⟩
    exact hpole _ hp
  · exact (convex_ball _ _).isPreconnected.image _
      ((hd₀.comp R.continuous.continuousOn hR).mono ball_subset_closedBall)
  · intro Y hY hYn hYγ
    rw [or_iff_not_imp_right, not_disjoint_iff]
    rintro ⟨_, hy, p, hp, rfl⟩ z hz
    by_contra hzD
    let D := d₀ ∘ R
    have hclosed : IsClosed (D '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (hd₀.comp R.continuous.continuousOn hR)).isClosed
    -- the open part is relatively open in the sphere
    obtain ⟨O, hO, hOD⟩ : ∃ O : Set Space, IsOpen O ∧
        ∀ x, ‖x‖ = 1 → (x ∈ O ↔ x ∈ D '' ball 0 1) := by
      have hopen : IsOpen (σ.symm '' (e '' (F '' ball 0 1))) := by
        refine σ.symm.isOpen_image_of_subset_source ?_ (by simp [σ])
        exact e.toHomeomorph.isOpenMap _ hFo
      obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hopen
      refine ⟨O, hO, fun x hx => ?_⟩
      have hxU := Set.ext_iff.1 hOU ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
      rw [mem_preimage] at hxU
      rw [hxU]
      constructor
      · rintro ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, hx'⟩
        refine ⟨R.symm (e c), ?_, ?_⟩
        · have := norm_radialHomeomorph (φ.trans ψ.symm) (R.symm (e c))
          rw [R.apply_symm_apply, LinearIsometryEquiv.norm_map] at this
          rwa [mem_ball_zero_iff, ← this, ← mem_ball_zero_iff]
        · simp only [D, comp_apply, R.apply_symm_apply, d₀, e.symm_apply_apply, hx']
      · rintro ⟨q, hq, hqx⟩
        refine ⟨_, mem_image_of_mem e (mem_image_of_mem F (x := e.symm (R q)) ?_), ?_⟩
        · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_radialHomeomorph]
          exact mem_ball_zero_iff.1 hq
        · exact Subtype.ext hqx
    have hsub : Y ⊆ O ∪ (D '' closedBall 0 1)ᶜ := fun x hx => by
      by_cases h : x ∈ D '' closedBall 0 1
      · obtain ⟨q, hq, rfl⟩ := h
        rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h' | h'
        · exact Or.inl ((hOD _ (hYn _ hx)).2 ⟨q, mem_ball_zero_iff.2 h', rfl⟩)
        · refine absurd ?_ (disjoint_left.1 hYγ hx)
          rw [← hd₀s]
          exact ⟨R q, by simpa [R] using h', rfl⟩
      · exact Or.inr h
    obtain ⟨x, hx, hxO, hxc⟩ := hY O _ hO hclosed.isOpen_compl hsub
      ⟨_, hy, (hOD _ (hYn _ hy)).2 ⟨p, hp, rfl⟩⟩ ⟨z, hz, fun ⟨q, hq, hqz⟩ => by
        rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h' | h'
        · exact hzD ⟨q, mem_ball_zero_iff.2 h', hqz⟩
        · exact disjoint_left.1 hYγ hz (hd₀s ▸ ⟨R q, by simpa [R] using h', hqz⟩)⟩
    exact hxc (image_mono ball_subset_closedBall ((hOD x (hYn x hx)).1 hxO))

/-- A continuous injection of the unit sphere into itself extends to a homeomorphism of space
that preserves norms. -/
theorem exists_homeomorph_of_injOn_sphere {f : Space → Space} (hf : ContinuousOn f (sphere 0 1))
    (hfi : InjOn f (sphere 0 1)) (hfn : ∀ x : Space, ‖x‖ = 1 → ‖f x‖ = 1) :
    ∃ e : Space ≃ₜ Space, (∀ x, ‖e x‖ = ‖x‖) ∧ ∀ x : Space, ‖x‖ = 1 → e x = f x := by
  let φ : sphere (0 : Space) 1 → sphere (0 : Space) 1 := fun x =>
    ⟨f x, mem_sphere_zero_iff_norm.2 (hfn _ (mem_sphere_zero_iff_norm.1 x.2))⟩
  have hφ : Continuous φ :=
    (hf.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  have hφi : Injective φ := fun x y h => Subtype.ext (hfi x.2 y.2 (congrArg Subtype.val h))
  set g := radialMap φ
  have hgc : Continuous g := continuous_radialMap hφ
  have hgi : Injective g := by
    intro x y h
    have hn : ‖x‖ = ‖y‖ := by rw [← norm_radialMap φ x, ← norm_radialMap φ y]; exact congrArg _ h
    by_cases hx : x = 0
    · rw [hx] at hn ⊢
      exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
    · have hy : y ≠ 0 := fun hy => hx (norm_eq_zero.1 (by rw [hn, hy, norm_zero]))
      simp only [g, radialMap, dif_neg hx, dif_neg hy, ← hn] at h
      have := congrArg Subtype.val (hφi (Subtype.ext (smul_right_injective Space
        (norm_ne_zero_iff.2 hx) h)))
      exact smul_right_injective Space (inv_ne_zero (norm_ne_zero_iff.2 hx)) this
  have hopen : IsOpen (range g) := by
    rw [← image_univ]
    exact isOpen_image_of_continuousOn_injOn isOpen_univ hgc.continuousOn hgi.injOn
  have hclosed : IsClosed (range g) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hmem : y ∈ closure (g '' closedBall 0 (‖y‖ + 1)) := by
      refine mem_closure_iff.2 fun O hO hyO => ?_
      obtain ⟨z, ⟨hzO, hzb⟩, x, rfl⟩ := mem_closure_iff.1 hy (O ∩ ball 0 (‖y‖ + 1))
        (hO.inter isOpen_ball) ⟨hyO, by simp⟩
      exact ⟨g x, hzO, x, mem_closedBall_zero_iff.2 (by
        rw [← norm_radialMap φ x]; exact (mem_ball_zero_iff.1 hzb).le), rfl⟩
    rw [((isCompact_closedBall _ _).image hgc).isClosed.closure_eq] at hmem
    exact image_subset_range _ _ hmem
  have hsurj : range g = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, 0, rfl⟩
  have hφs : Surjective φ := fun y => by
    obtain ⟨x, hx⟩ := hsurj.symm.subset (mem_univ (y : Space))
    have hx1 : ‖x‖ = 1 := by
      rw [← norm_radialMap φ x]
      exact (congrArg _ hx).trans (mem_sphere_zero_iff_norm.1 y.2)
    refine ⟨⟨x, mem_sphere_zero_iff_norm.2 hx1⟩, Subtype.ext ?_⟩
    rw [← hx]
    exact (radialMap_coe φ ⟨x, _⟩).symm
  have : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let e := radialHomeomorph
    (hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩))
  exact ⟨e, norm_radialHomeomorph _, fun x hx =>
    radialHomeomorph_coe _ ⟨x, mem_sphere_zero_iff_norm.2 hx⟩⟩

/-- An embedded band on the unit sphere is the image of the standard band about the equator under
a homeomorphism of space that preserves norms. -/
theorem exists_band_straightening
    (ha : ContinuousOn a (sphere (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : InjOn a (sphere (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (han : ∀ q ∈ sphere (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1, ‖a q‖ = 1) :
    ∃ e : Space ≃ₜ Space, (∀ x, ‖e x‖ = ‖x‖) ∧
      ∀ u : Plane, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ 1 / 2 → e (band u s) = a (u, s) := by
  classical
  set u₀ : Plane := EuclideanSpace.single 0 1
  have hu₀ : u₀ ∈ sphere (0 : Plane) 1 := by simp [u₀]
  have hmem : ∀ {u : Plane} {s : ℝ}, u ∈ sphere (0 : Plane) 1 → |s| ≤ 1 / 2 →
      (u, s) ∈ sphere (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hu hs =>
    ⟨hu, by rw [abs_le] at hs; constructor <;> linarith⟩
  have h0 : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
  have hedge : ∀ ε : ℝ, |ε| = 1 / 2 → ∃ d : Plane → Space,
      ContinuousOn d (closedBall 0 1) ∧ InjOn d (closedBall 0 1) ∧
      (∀ p ∈ closedBall (0 : Plane) 1, ‖d p‖ = 1) ∧
      (∀ u ∈ sphere (0 : Plane) 1, d u = a (u, ε)) ∧
      a (u₀, 0) ∉ d '' ball 0 1 ∧ IsPreconnected (d '' ball 0 1) ∧
      ∀ Y : Set Space, IsPreconnected Y → (∀ y ∈ Y, ‖y‖ = 1) →
        Disjoint Y ((fun u => a (u, ε)) '' sphere 0 1) →
          Y ⊆ d '' ball 0 1 ∨ Disjoint Y (d '' ball 0 1) := by
    intro ε hε
    refine exists_disc (ha.comp (by fun_prop) fun u hu => hmem hu hε.le)
      (fun u hu v hv h => congrArg Prod.fst (hai (hmem hu hε.le) (hmem hv hε.le) h))
      (fun u hu => han _ (hmem hu hε.le)) (han _ (hmem hu₀ h0)) ?_
    rintro ⟨u, hu, h⟩
    have := congrArg Prod.snd (hai (hmem hu hε.le) (hmem hu₀ h0) h)
    rw [show ε = 0 from this] at hε
    norm_num at hε
  -- the band without one of its edges stays off the disc at that edge
  have hoff : ∀ (ε : ℝ) (J : Set ℝ), IsPreconnected J → (∀ t ∈ J, |t| ≤ 1 / 2) → 0 ∈ J → ε ∉ J →
      |ε| = 1 / 2 → ∀ d : Plane → Space, a (u₀, 0) ∉ d '' ball 0 1 →
      (∀ Y : Set Space, IsPreconnected Y → (∀ y ∈ Y, ‖y‖ = 1) →
        Disjoint Y ((fun u => a (u, ε)) '' sphere 0 1) →
          Y ⊆ d '' ball 0 1 ∨ Disjoint Y (d '' ball 0 1)) →
      ∀ u ∈ sphere (0 : Plane) 1, ∀ t ∈ J, a (u, t) ∉ d '' ball 0 1 := by
    intro ε J hJ hJb h0J hεJ hε d hd hY u hu t ht
    have hsub : sphere (0 : Plane) 1 ×ˢ J ⊆ sphere (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      fun q hq => hmem hq.1 (hJb _ hq.2)
    have hpre : IsPreconnected (a '' (sphere (0 : Plane) 1 ×ˢ J)) :=
      ((isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])) 0 1).prod
        hJ).image a (ha.mono hsub)
    rcases hY _ hpre (fun y ⟨q, hq, hqy⟩ => hqy ▸ han _ (hsub hq)) (disjoint_left.2
      fun y ⟨q, hq, hqy⟩ ⟨v, hv, hvy⟩ => hεJ (by
        have h' : q.2 = ε := congrArg Prod.snd (hai (hsub hq) (hmem hv hε.le)
          (hqy.trans hvy.symm))
        exact h' ▸ hq.2)) with h | h
    · exact absurd (h ⟨(u₀, 0), ⟨hu₀, h0J⟩, rfl⟩) hd
    · exact disjoint_left.1 h ⟨(u, t), ⟨hu, ht⟩, rfl⟩
  obtain ⟨p, hpc, hpi, hpn, hps, hp0, hpp, hpY⟩ := hedge (1 / 2) (abs_of_pos (by norm_num))
  obtain ⟨n, hnc, hni, hnn, hns, hn0, hnp, hnY⟩ := hedge (-1 / 2) (by norm_num [abs_of_neg])
  have hpoff : ∀ u ∈ sphere (0 : Plane) 1, ∀ t, |t| ≤ 1 / 2 → a (u, t) ∉ p '' ball 0 1 := by
    intro u hu t ht
    rcases (abs_le.1 ht).2.lt_or_eq with h | h
    · exact hoff (1 / 2) (Ico (-(1 / 2)) (1 / 2)) isPreconnected_Ico
        (fun s hs => abs_le.2 ⟨hs.1, hs.2.le⟩) (by norm_num) (by simp) (abs_of_pos (by norm_num))
        p hp0 hpY u hu t ⟨(abs_le.1 ht).1, h⟩
    · rintro ⟨q, hq, hqa⟩
      subst h
      rw [← hps u hu] at hqa
      have := hpi (ball_subset_closedBall hq) (sphere_subset_closedBall hu) hqa
      rw [mem_ball_zero_iff, this, mem_sphere_zero_iff_norm.1 hu] at hq
      exact lt_irrefl _ hq
  have hnoff : ∀ u ∈ sphere (0 : Plane) 1, ∀ t, |t| ≤ 1 / 2 → a (u, t) ∉ n '' ball 0 1 := by
    intro u hu t ht
    rcases (abs_le.1 ht).1.lt_or_eq with h | h
    · exact hoff (-1 / 2) (Ioc (-1 / 2) (1 / 2)) isPreconnected_Ioc
        (fun s hs => abs_le.2 ⟨by linarith [hs.1], hs.2⟩) (by norm_num) (by simp)
        (by norm_num [abs_of_neg]) n hn0 hnY u hu t ⟨by linarith, (abs_le.1 ht).2⟩
    · rintro ⟨q, hq, hqa⟩
      have ht' : t = -1 / 2 := by linarith
      subst ht'
      rw [← hns u hu] at hqa
      have := hni (ball_subset_closedBall hq) (sphere_subset_closedBall hu) hqa
      rw [mem_ball_zero_iff, this, mem_sphere_zero_iff_norm.1 hu] at hq
      exact lt_irrefl _ hq
  have hpn' : Disjoint (p '' ball 0 1) (n '' ball 0 1) := by
    by_contra hne
    have hedgeoff : ∀ (d : Plane → Space), (∀ u ∈ sphere (0 : Plane) 1, ∀ t, |t| ≤ 1 / 2 →
        a (u, t) ∉ d '' ball 0 1) → ∀ ε : ℝ, |ε| = 1 / 2 →
        Disjoint (d '' ball 0 1) ((fun u => a (u, ε)) '' sphere 0 1) := fun d hd ε hε =>
      disjoint_left.2 fun y hy ⟨u, hu, huy⟩ =>
        hd u hu ε hε.le ((show a (u, ε) = y from huy).symm ▸ hy)
    have h₁ := (hnY _ hpp (fun y ⟨q, hq, hqy⟩ => hqy ▸ hpn q (ball_subset_closedBall hq))
      (hedgeoff p hpoff _ (by norm_num [abs_of_neg]))).resolve_right hne
    have h₂ := (hpY _ hnp (fun y ⟨q, hq, hqy⟩ => hqy ▸ hnn q (ball_subset_closedBall hq))
      (hedgeoff n hnoff _ (abs_of_pos (by norm_num)))).resolve_right fun h => hne h.symm
    have hcl : a (u₀, 1 / 2) ∈ closure (p '' ball 0 1) := by
      rw [← hps u₀ hu₀]
      refine ((hpc u₀ (sphere_subset_closedBall hu₀)).mono ball_subset_closedBall).mem_closure_image
        ?_
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall hu₀
    obtain ⟨q, hq, hqa⟩ := closure_minimal (h₁.trans (image_mono ball_subset_closedBall))
      ((isCompact_closedBall (0 : Plane) 1).image_of_continuousOn hnc).isClosed hcl
    rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h | h
    · exact hnoff u₀ hu₀ _ (abs_of_pos (by norm_num)).le ⟨q, mem_ball_zero_iff.2 h, hqa⟩
    · rw [hns q (mem_sphere_zero_iff_norm.2 h)] at hqa
      have := congrArg Prod.snd
        (hai (hmem (mem_sphere_zero_iff_norm.2 h) (by norm_num [abs_of_neg]))
        (hmem hu₀ (abs_of_pos (by norm_num)).le) hqa)
      norm_num at this
  -- the map on the sphere
  set k : ℝ := (√(3 / 4))⁻¹ with hk
  have hk0 : (0 : ℝ) < √(3 / 4) := by positivity
  let ψ : Space → Space := fun x =>
    if |height x| ≤ 1 / 2 then a (equator x, height x)
    else if 0 ≤ height x then p (k • flat x) else n (k • flat x)
  have hcap : ∀ x : Space, ‖x‖ = 1 → 1 / 2 ≤ |height x| → ‖k • flat x‖ ≤ 1 ∧
      (‖k • flat x‖ = 1 → |height x| = 1 / 2) := fun x hx hz => by
    have h := norm_sq_eq x
    rw [hx] at h
    have hs : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    have hz2 : 1 / 4 ≤ height x ^ 2 := by rw [← sq_abs]; nlinarith
    rw [norm_smul, hk, Real.norm_eq_abs, abs_inv, abs_of_pos hk0]
    refine ⟨?_, fun h' => ?_⟩
    · rw [inv_mul_le_iff₀ hk0, mul_one]
      nlinarith [norm_nonneg (flat x)]
    · rw [inv_mul_eq_iff_eq_mul₀ hk0.ne', mul_one] at h'
      rw [h', hs] at h
      nlinarith [sq_abs (height x), abs_nonneg (height x)]
  have heq : ∀ x : Space, |height x| = 1 / 2 → equator x = k • flat x := fun x hz => by
    rw [equator, hk, ← sq_abs, hz]
    norm_num
  have hband : ∀ x : Space, ‖x‖ = 1 → |height x| ≤ 1 / 2 →
      (equator x, height x) ∈ sphere (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 := fun x hx hz =>
    hmem (mem_sphere_zero_iff_norm.2 (band_equator hx (by linarith)).1) hz
  have hψn : ∀ x : Space, ‖x‖ = 1 → ‖ψ x‖ = 1 := fun x hx => by
    simp only [ψ]
    split_ifs with h1 h2
    · exact han _ (hband x hx h1)
    · exact hpn _ (mem_closedBall_zero_iff.2 (hcap x hx (by linarith)).1)
    · exact hnn _ (mem_closedBall_zero_iff.2 (hcap x hx (by linarith)).1)
  let Z₀ : Set Space := sphere 0 1 ∩ {x | |height x| ≤ 1 / 2}
  let Z₁ : Set Space := sphere 0 1 ∩ {x | 1 / 2 ≤ height x}
  let Z₂ : Set Space := sphere 0 1 ∩ {x | height x ≤ -1 / 2}
  have hc₀ : ContinuousOn ψ Z₀ := by
    refine ContinuousOn.congr ?_ fun x hx => if_pos hx.2
    refine ha.comp (ContinuousOn.prodMk ?_ continuous_height.continuousOn) fun x hx =>
      hband x (mem_sphere_zero_iff_norm.1 hx.1) hx.2
    refine ContinuousOn.smul (ContinuousOn.inv₀
      (continuous_const.sub (continuous_height.pow 2)).sqrt.continuousOn fun x hx => ?_)
      continuous_flat.continuousOn
    have : |height x| ≤ 1 / 2 := hx.2
    refine (Real.sqrt_pos.2 ?_).ne'
    simp only [Pi.sub_apply, Pi.pow_apply]
    nlinarith [sq_abs (height x), abs_nonneg (height x)]
  have hc₁ : ContinuousOn ψ Z₁ := by
    refine ContinuousOn.congr (f := fun x => p (k • flat x))
      (hpc.comp (by fun_prop) fun x hx => mem_closedBall_zero_iff.2
        (hcap x (mem_sphere_zero_iff_norm.1 hx.1) (le_abs.2 (Or.inl hx.2))).1) fun x hx => ?_
    have hz : (1 / 2 : ℝ) ≤ height x := hx.2
    simp only [ψ]
    split_ifs with h1 h2
    · have h : |height x| = 1 / 2 := le_antisymm h1 (hz.trans (le_abs_self _))
      rw [heq x h, show height x = 1 / 2 by linarith [le_abs_self (height x)]]
      exact (hps _ (mem_sphere_zero_iff_norm.2
        (heq x h ▸ (band_equator (mem_sphere_zero_iff_norm.1 hx.1) (by linarith)).1))).symm
    · rfl
    · exact absurd (by linarith) h2
  have hc₂ : ContinuousOn ψ Z₂ := by
    refine ContinuousOn.congr (f := fun x => n (k • flat x))
      (hnc.comp (by fun_prop) fun x hx => mem_closedBall_zero_iff.2
        (hcap x (mem_sphere_zero_iff_norm.1 hx.1)
          (le_abs.2 (Or.inr (by linarith [show height x ≤ -1 / 2 from hx.2])))).1) fun x hx => ?_
    have hz : height x ≤ -1 / 2 := hx.2
    simp only [ψ]
    split_ifs with h1 h2
    · have h : |height x| = 1 / 2 := le_antisymm h1 (by linarith [neg_le_abs (height x)])
      rw [heq x h, show height x = -1 / 2 by linarith [(abs_le.1 h1).1]]
      exact (hns _ (mem_sphere_zero_iff_norm.2
        (heq x h ▸ (band_equator (mem_sphere_zero_iff_norm.1 hx.1) (by linarith)).1))).symm
    · linarith
    · rfl
  have hcont : ContinuousOn ψ (sphere 0 1) := by
    have h₀ : IsClosed Z₀ :=
      isClosed_sphere.inter (isClosed_le continuous_height.abs continuous_const)
    have h₁ : IsClosed Z₁ := isClosed_sphere.inter (isClosed_le continuous_const continuous_height)
    have h₂ : IsClosed Z₂ := isClosed_sphere.inter (isClosed_le continuous_height continuous_const)
    refine ((hc₀.union_of_isClosed hc₁ h₀ h₁).union_of_isClosed hc₂ (h₀.union h₁) h₂).mono
      fun x hx => ?_
    by_cases h : |height x| ≤ 1 / 2
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · rcases lt_abs.1 (not_le.1 h) with h' | h'
      · exact Or.inl (Or.inr ⟨hx, h'.le⟩)
      · exact Or.inr ⟨hx, show height x ≤ -1 / 2 by linarith⟩
  -- the three parts of the sphere go to disjoint sets
  have hinj : InjOn ψ (sphere 0 1) := by
    intro x hx y hy h
    rw [mem_sphere_zero_iff_norm] at hx hy
    have hball : ∀ z : Space, ‖z‖ = 1 → ¬|height z| ≤ 1 / 2 → k • flat z ∈ ball (0 : Plane) 1 :=
      fun z hz hb => mem_ball_zero_iff.2 ((hcap z hz (by linarith)).1.lt_of_ne fun h' =>
        hb ((hcap z hz (by linarith)).2 h').le)
    have hback : ∀ w z : Space, ‖w‖ = 1 → ‖z‖ = 1 → k • flat w = k • flat z →
        (0 ≤ height w ↔ 0 ≤ height z) → w = z := by
      intro w z hw hz hf hs
      have hf' : flat w = flat z := smul_right_injective Plane (inv_ne_zero hk0.ne') hf
      have h2 : height w ^ 2 = height z ^ 2 := by
        have := norm_sq_eq w; have := norm_sq_eq z
        rw [hw, hz, hf'] at *
        linarith
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ h2 with h' | h'
      · rw [← pt_flat_height w, hf', h', pt_flat_height]
      · have : height w = height z := by
          rcases le_total 0 (height w) with h3 | h3
          · linarith [hs.1 h3]
          · by_cases h4 : 0 ≤ height w
            · linarith [hs.1 h4]
            · linarith [not_le.1 fun h5 => h4 (hs.2 h5)]
        rw [← pt_flat_height w, hf', this, pt_flat_height]
    have hclash : ∀ {w z : Space} {d : Plane → Space}, ‖w‖ = 1 → |height w| ≤ 1 / 2 →
        ‖z‖ = 1 → ¬|height z| ≤ 1 / 2 →
        (∀ u ∈ sphere (0 : Plane) 1, ∀ t, |t| ≤ 1 / 2 → a (u, t) ∉ d '' ball 0 1) →
        a (equator w, height w) ≠ d (k • flat z) := fun {w z d} hw hwb hz hzb hd e =>
      hd _ (hband w hw hwb).1 _ hwb ⟨_, hball z hz hzb, e.symm⟩
    simp only [ψ] at h
    by_cases hxb : |height x| ≤ 1 / 2
    · rw [if_pos hxb] at h
      by_cases hyb : |height y| ≤ 1 / 2
      · rw [if_pos hyb] at h
        have h' := Prod.mk.inj (hai (hband x hx hxb) (hband y hy hyb) h)
        rw [← (band_equator hx (by linarith)).2, ← (band_equator hy (by linarith)).2, h'.1, h'.2]
      · rw [if_neg hyb] at h
        split_ifs at h
        exacts [absurd h (hclash hx hxb hy hyb hpoff), absurd h (hclash hx hxb hy hyb hnoff)]
    · rw [if_neg hxb] at h
      by_cases hyb : |height y| ≤ 1 / 2
      · rw [if_pos hyb] at h
        split_ifs at h
        exacts [absurd h.symm (hclash hy hyb hx hxb hpoff),
          absurd h.symm (hclash hy hyb hx hxb hnoff)]
      · rw [if_neg hyb] at h
        by_cases hxp : 0 ≤ height x
        · rw [if_pos hxp] at h
          by_cases hyp : 0 ≤ height y
          · rw [if_pos hyp] at h
            exact hback x y hx hy (hpi (ball_subset_closedBall (hball x hx hxb))
              (ball_subset_closedBall (hball y hy hyb)) h) (iff_of_true hxp hyp)
          · rw [if_neg hyp] at h
            exact absurd ⟨_, hball y hy hyb, h.symm⟩
              (disjoint_left.1 hpn' ⟨_, hball x hx hxb, rfl⟩)
        · rw [if_neg hxp] at h
          by_cases hyp : 0 ≤ height y
          · rw [if_pos hyp] at h
            exact absurd ⟨_, hball x hx hxb, h⟩
              (disjoint_left.1 hpn' ⟨_, hball y hy hyb, rfl⟩)
          · rw [if_neg hyp] at h
            exact hback x y hx hy (hni (ball_subset_closedBall (hball x hx hxb))
              (ball_subset_closedBall (hball y hy hyb)) h) (iff_of_false hxp hyp)
  obtain ⟨e, he, heψ⟩ := exists_homeomorph_of_injOn_sphere hcont hinj hψn
  refine ⟨e, he, fun u hu s hs => ?_⟩
  have hbn : ‖band u s‖ = 1 := (norm_band (by linarith)).trans hu
  obtain ⟨h1, h2⟩ := equator_band hu (s := s) (by linarith)
  rw [heψ _ hbn]
  simp only [ψ, h1, h2, if_pos hs]


end Canon.DiscInBall
