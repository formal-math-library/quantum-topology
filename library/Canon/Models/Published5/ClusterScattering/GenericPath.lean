import Canon.Cluster.Scattering.Consistent
import Canon.Models.Published5.ClusterScattering.RationalHyperplanes

/-!
# Generic paths for scattering diagrams

The generic paths for the supports of the walls of a scattering diagram are the admissible paths of
the diagram.  A general point of `M_ℝ` lies on no joint of a scattering diagram, because near such a
point every wall that contains it is its whole hyperplane.  So the path-ordered product of every
scattering diagram is defined along a path that is generic for all rational hyperplanes.
-/

open Filter Topology Cluster

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι]

variable {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

omit [Fintype ι] in
/-- The covector of a non-zero element of `N⁺` is not zero. -/
theorem wallNormal_ne_zero {n : ex →₀ ℕ} (hn : n ≠ 0) : wallNormal n ≠ 0 := by
  intro h
  refine hn (Finsupp.ext fun j => ?_)
  have h1 := congrFun h j
  rw [wallNormal, Subtype.val_injective.extend_apply] at h1
  simpa using h1

/-- The normal of a wall is not zero. -/
theorem wall_normal_ne_zero (W : Wall B k) : W.normal ≠ 0 := fun h =>
  one_ne_zero (W.normal_primitive.symm.trans
    (Finset.gcd_eq_zero_iff.2 fun j _ => DFunLike.congr_fun h j))

/-- Near a general point of a hyperplane, a cone of integral covectors that contains this point
contains the whole hyperplane. -/
theorem IsGeneral.eventually_nonneg {x : ι → ℝ} (hx : IsGeneral x) {n : ex →₀ ℕ} (hn : n ≠ 0)
    (hnx : x ∈ wallHyperplane n) {S : Finset (ι → ℤ)} (hS : ∀ a ∈ S, 0 ≤ intPairing a x) :
    ∀ᶠ y in 𝓝 x, y ∈ wallHyperplane n → ∀ a ∈ S, 0 ≤ intPairing a y := by
  have key : ∀ a ∈ S, ∀ᶠ y in 𝓝 x, y ∈ wallHyperplane n → 0 ≤ intPairing a y := by
    intro a ha
    rcases (hS a ha).lt_or_eq with h1 | h1
    · filter_upwards [(continuous_intPairing a).continuousAt.eventually_const_lt h1] with y hy _
      exact hy.le
    · rcases eq_or_ne a 0 with rfl | h2
      · exact Eventually.of_forall fun y _ => (intPairing_zero_left y).ge
      · have h3 := isGeneral_iff.1 hx _ a (wallNormal_ne_zero hn) h2 hnx h1.symm
        exact Eventually.of_forall fun y hy => ((Set.ext_iff.1 h3 y).1 hy).ge
  filter_upwards [(eventually_all_finset S).2 key] with y hy hyH a ha
  exact hy a ha hyH

/-- Near a general point, the support of a wall is its whole hyperplane. -/
theorem IsGeneral.eventually_mem_support {x : ι → ℝ} (hx : IsGeneral x) {W : Wall B k}
    (hW : x ∈ W.support) : ∀ᶠ y in 𝓝 x, y ∈ wallHyperplane W.normal → y ∈ W.support := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS] at hW
  filter_upwards [hx.eventually_nonneg (wall_normal_ne_zero W) hW.1 (Set.mem_iInter₂.1 hW.2)]
    with y hy hyH
  rw [hS]
  exact ⟨hyH, Set.mem_iInter₂.2 (hy hyH)⟩

/-- The hyperplane of a vector of `N⁺`, as a subspace. -/
noncomputable def wallSubspace (n : ex →₀ ℕ) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (pairingMap (wallNormal n))

/-- The points of the subspace `wallSubspace n` are those of the hyperplane of `n`. -/
theorem coe_wallSubspace (n : ex →₀ ℕ) : (wallSubspace n : Set (ι → ℝ)) = wallHyperplane n :=
  rfl

/-- A set that contains a neighbourhood of a point in a hyperplane spans the hyperplane. -/
theorem wallSubspace_le_span {n : ex →₀ ℕ} {x : ι → ℝ} {U : Set (ι → ℝ)} (hxU : x ∈ U)
    (hx : x ∈ wallHyperplane n) (h : ∀ᶠ y in 𝓝 x, y ∈ wallHyperplane n → y ∈ U) :
    wallSubspace n ≤ Submodule.span ℝ U := by
  intro v hv
  have hc : Tendsto (fun r : ℝ => x + r • v) (𝓝[>] 0) (𝓝 x) := by
    have h3 : Continuous fun r : ℝ => x + r • v := by fun_prop
    have h4 := h3.tendsto 0
    rw [zero_smul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
  have h5 := Submodule.sub_mem _ (Submodule.subset_span
    (hr ((wallSubspace n).add_mem hx ((wallSubspace n).smul_mem r hv))) :
      x + r • v ∈ Submodule.span ℝ U) (Submodule.subset_span hxU)
  rw [add_sub_cancel_left] at h5
  exact (Submodule.smul_mem_iff _ (ne_of_gt hr0)).1 h5

/-- A wall lies in the hyperplane of its normal. -/
theorem support_subset_wallHyperplane (W : Wall B k) : W.support ⊆ wallHyperplane W.normal := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS]
  exact Set.inter_subset_left

/-- A wall is closed. -/
theorem isClosed_support (W : Wall B k) : IsClosed W.support := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS]
  exact (isClosed_eq (continuous_intPairing _) continuous_const).inter
    (isClosed_biInter fun a _ => isClosed_Ici.preimage (continuous_intPairing a))

/-- A general point does not lie on the relative boundary of a wall. -/
theorem IsGeneral.notMem_intrinsicFrontier {x : ι → ℝ} (hx : IsGeneral x) (W : Wall B k) :
    x ∉ intrinsicFrontier ℝ W.support := by
  intro h
  have hW := intrinsicFrontier_subset (isClosed_support W) h
  refine (notMem_intrinsicFrontier_iff hW).2 ?_ h
  filter_upwards [hx.eventually_mem_support hW] with y hy hyW
  exact hy ((Submodule.span_le (p := wallSubspace W.normal)).2 (support_subset_wallHyperplane W)
    (affineSpan_subset_span hyW))

/-- The hyperplane of a non-zero vector of `N⁺` has codimension one. -/
theorem finrank_wallSubspace {n : ex →₀ ℕ} (hn : n ≠ 0) :
    Module.finrank ℝ (wallSubspace n) + 1 = Fintype.card ι :=
  finrank_ker_pairingMap (wallNormal_ne_zero hn)

/-- A wall spans the hyperplane of its normal. -/
theorem span_support (W : Wall B k) : Submodule.span ℝ W.support = wallSubspace W.normal := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (support_subset_wallHyperplane W)) ?_
  have h1 := W.support_dim
  have h2 := finrank_wallSubspace (wall_normal_ne_zero W)
  omega

/-- **Generic paths of a scattering diagram.**  The generic paths for the supports of the walls of a
scattering diagram are its admissible paths. -/
theorem isGenericPath_supports_iff {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ} :
    IsGenericPath (Wall.support '' 𝔇.walls) γ ↔ 𝔇.IsAdmissiblePath γ := by
  have hspan : ∀ (W : Wall B k) (v : ι → ℝ), v ∈ Submodule.span ℝ W.support ↔
      intPairing (wallNormal W.normal) v = 0 := fun W v => by
    rw [span_support]
    rfl
  constructor
  · intro h
    refine ⟨h.contDiff, h.deriv_ne_zero, fun t ht => ?_, ?_, ?_, fun t ht W hW hmem => ?_⟩
    · rintro (hf | hf)
      · obtain ⟨W, hW, hf⟩ := Set.mem_iUnion₂.1 hf
        exact h.notMem_intrinsicFrontier t ht _ ⟨W, hW, rfl⟩ hf
      · obtain ⟨W₁, hW₁, hf⟩ := Set.mem_iUnion₂.1 hf
        obtain ⟨W₂, hW₂, hf, hdim⟩ := Set.mem_iUnion₂.1 hf
        exact h.notMem_inter t ht _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ hdim hf
    · rw [ScatteringDiagram.support, Set.mem_iUnion₂]
      rintro ⟨W, hW, hmem⟩
      exact h.source_notMem _ ⟨W, hW, rfl⟩ hmem
    · rw [ScatteringDiagram.support, Set.mem_iUnion₂]
      rintro ⟨W, hW, hmem⟩
      exact h.target_notMem _ ⟨W, hW, rfl⟩ hmem
    · exact fun h0 => h.transversal t ht _ ⟨W, hW, rfl⟩ hmem ((hspan W _).2 h0)
  · rintro ⟨hs, hi, hsing, h0, h1, ht⟩
    refine ⟨hs, hi, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨W, hW, rfl⟩ hmem
      exact h0 (Set.mem_biUnion hW hmem)
    · rintro _ ⟨W, hW, rfl⟩ hmem
      exact h1 (Set.mem_biUnion hW hmem)
    · rintro t ht' _ ⟨W, hW, rfl⟩ hmem
      exact hsing t ht' (Or.inl (Set.mem_biUnion hW hmem))
    · rintro t ht' _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ hdim hmem
      exact hsing t ht' (Or.inr (Set.mem_biUnion hW₁ (Set.mem_biUnion hW₂ ⟨hmem, hdim⟩)))
    · rintro t ht' _ ⟨W, hW, rfl⟩ hmem h0
      exact ht t ht' W hW hmem ((hspan W _).1 h0)

/-- A general point does not lie on a joint of a scattering diagram. -/
theorem IsGeneral.notMem_singularLocus {x : ι → ℝ} (hx : IsGeneral x)
    (𝔇 : ScatteringDiagram B k) : x ∉ 𝔇.singularLocus := by
  rintro (h | h)
  · obtain ⟨W, -, hW⟩ := Set.mem_iUnion₂.1 h
    exact hx.notMem_intrinsicFrontier W hW
  · obtain ⟨W₁, -, h⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨W₂, -, ⟨h₁, h₂⟩, hdim⟩ := Set.mem_iUnion₂.1 h
    have hn : wallHyperplane W₁.normal = wallHyperplane W₂.normal :=
      isGeneral_iff.1 hx _ _ (wallNormal_ne_zero (wall_normal_ne_zero W₁))
        (wallNormal_ne_zero (wall_normal_ne_zero W₂)) (support_subset_wallHyperplane W₁ h₁)
        (support_subset_wallHyperplane W₂ h₂)
    have hle : wallSubspace W₁.normal ≤ Submodule.span ℝ (W₁.support ∩ W₂.support) := by
      refine wallSubspace_le_span ⟨h₁, h₂⟩ (support_subset_wallHyperplane W₁ h₁) ?_
      filter_upwards [hx.eventually_mem_support h₁, hx.eventually_mem_support h₂] with y hy₁ hy₂ hy
      exact ⟨hy₁ hy, hy₂ (hn ▸ hy)⟩
    have h6 := Submodule.finrank_mono hle
    have h7 := finrank_wallSubspace (wall_normal_ne_zero W₁)
    omega

/-- A path that is generic for all rational hyperplanes is admissible for every scattering diagram:
its path-ordered product is defined. -/
theorem IsGenericPath.isAdmissiblePath {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath (rationalHyperplanes ι) γ) (𝔇 : ScatteringDiagram B k) :
    𝔇.IsAdmissiblePath γ := by
  have hmem : ∀ W : Wall B k, wallHyperplane W.normal ∈ rationalHyperplanes ι := fun W =>
    ⟨_, wallNormal_ne_zero (wall_normal_ne_zero W), rfl⟩
  refine ⟨hγ.contDiff, hγ.deriv_ne_zero, fun t ht => (hγ.isGeneral t ht).notMem_singularLocus 𝔇,
    fun h => ?_, fun h => ?_, fun t ht W _ hW => ?_⟩
  · obtain ⟨W, -, hW⟩ := Set.mem_iUnion₂.1 h
    exact hγ.source_notMem _ (hmem W) (support_subset_wallHyperplane W hW)
  · obtain ⟨W, -, hW⟩ := Set.mem_iUnion₂.1 h
    exact hγ.target_notMem _ (hmem W) (support_subset_wallHyperplane W hW)
  · exact hγ.intPairing_deriv_ne_zero t ht _ (wallNormal_ne_zero (wall_normal_ne_zero W))
      (support_subset_wallHyperplane W hW)

end Published5.Scattering
