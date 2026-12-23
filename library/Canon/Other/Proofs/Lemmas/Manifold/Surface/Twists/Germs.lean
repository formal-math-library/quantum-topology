import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The disc theorem for finitely many discs

In a connected oriented manifold of dimension at least two, germs at finitely many distinct points
of orientation-preserving parametrisations are carried to any others by one diffeomorphism
isotopic to the identity with compact support.

## Main results

* `exists_isIsotopicToIdIn_apply_eq`: pushing a point inside a connected open set;
* `exists_isIsotopicToIdIn_germ`: the disc theorem at one point, supported in any neighbourhood;
* `exists_isCompactlyIsotopicToId_germs`: the disc theorem for finitely many discs.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

/-- The end of an isotopy with compact support preserves orientations. -/
theorem IsCompactlyIsotopicToId.isOrientationPreserving {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] {o : ManifoldOrientation I F} {h : F → F}
    (hh : IsCompactlyIsotopicToId I h) : IsOrientationPreserving o o h := by
  obtain ⟨Φ, hΦ, -, h0, h1, -⟩ := hh
  intro w
  have : IsManifold I 1 F := IsManifold.of_le (n := ∞) (by simp)
  rw [← h1]
  refine preservesOrientation_family (f := fun z : ℝ × F => Φ z.1 z.2)
    (fun t => (hΦ.of_le (by simp)).contMDiffAt) (fun t => ?_) _ o ?_
  · exact bijective_differential_of_leftInverse ((Φ t).contMDiff.mdifferentiableAt (by simp))
      ((Φ t).symm.contMDiff.mdifferentiableAt (by simp)) (Φ t).symm_apply_apply
  · rw [show (fun v => Φ 0 v) = id from funext h0, h0]
    exact isOrientationPreserving_id o w

variable {n : ℕ}

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) F] {U : Set F}

/-- An injective immersion of a vector space which is the identity outside a compact set is
surjective. -/
theorem surjective_of_eq_id_outside {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ q, Injective (fderiv ℝ g q)) (hC : IsCompact C) (hout : ∀ q ∉ C, g q = q) :
    Surjective g := by
  have hopen : IsOpen (range g) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro - ⟨q, rfl⟩
    let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ g q).toLinearMap (hd q)).toContinuousLinearEquiv
    have he : HasStrictFDerivAt g
        (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) q :=
      (hg.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    rw [← he.map_nhds_eq_of_equiv]
    exact mem_map.2 (univ_mem' mem_range_self)
  have heq : range g = g '' C ∪ closure Cᶜ := by
    have hfix : ∀ q ∈ closure Cᶜ, g q = q :=
      closure_minimal hout (isClosed_eq hg.continuous continuous_id)
    refine Subset.antisymm (range_subset_iff.2 fun q => ?_) (union_subset (image_subset_range _ _)
      fun q hq => ⟨q, hfix q hq⟩)
    by_cases hq : q ∈ C
    · exact .inl ⟨q, hq, rfl⟩
    · exact .inr ((hout q hq).symm ▸ subset_closure hq)
  have hclosed : IsClosed (range g) := by
    rw [heq]
    exact (hC.image hg.continuous).isClosed.union isClosed_closure
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty g))

/-- A supported diffeotopy of the model space, read in a copy of it inside a set, is isotopic to
the identity inside the set. -/
theorem isIsotopicToIdIn_extendById_of_supported {e : EuclideanSpace ℝ (Fin n) → F}
    (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (hinj : Injective e) (hU : range e ⊆ U)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hG : IsSupportedDiffeotopic G) :
    IsIsotopicToIdIn (𝓡 n) U (extendById e G) := by
  obtain ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd⟩ := hG
  have hgt : ∀ t, ContDiff ℝ ∞ (g t) := fun t => hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ψ, hψ, hψg, hgψ⟩ := exists_inverse_family hg
    (fun t => ⟨hgi t, surjective_of_eq_id_outside (hgt t) (hgd t) hC (hgC t)⟩) hgd
  exact isIsotopicToIdIn_extendById he (hC.image he.contMDiff.continuous) hg hψ hψg hgψ hg0
    (fun t a b h => by rw [hinj h]) (fun t a b h => by rw [hinj h]) hgC
    ((image_subset_range _ _).trans hU)

variable [IsManifold (𝓡 n) ∞ F]

/-- Every point of an open set can be pushed inside it onto each nearby point, and back. -/
theorem eventually_exists_isIsotopicToIdIn_apply_eq (hU : IsOpen U) {x : F} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∃ g, IsIsotopicToIdIn (𝓡 n) U g ∧ g x = y := by
  obtain ⟨e, he, hemb, heU, h0⟩ := exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin n)) hU hx
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [← h0, ← hemb.map_nhds_eq, eventually_map]
  filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
    (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity)] with v hv
  rw [mem_closedBall_zero_iff] at hv
  have hX : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin n) => χ q • v :=
    χ.contDiff.smul contDiff_const
  have hsmall : ∀ q : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) => χ q • v) q‖₊ ≤ 1 / 2 := fun q => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const (χ.contDiffAt (n := ⊤)
      |>.differentiableAt (by simp)), ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ χ q‖ * ‖v‖ ≤ (C + 1) * (1 / (2 * (C + 1))) :=
          mul_le_mul ((hC q).trans (by linarith)) hv (norm_nonneg _) (by positivity)
      _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp
  refine ⟨_, isIsotopicToIdIn_extendById_of_supported he hemb.injective heU
    (isSupportedDiffeotopic_add hX hsmall χ.hasCompactSupport.smul_right), ?_⟩
  rw [extendById_apply hemb.injective]
  simp [χ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]

/-- In a connected open set each point can be pushed to each other one by an isotopy inside it. -/
theorem exists_isIsotopicToIdIn_apply_eq (hU : IsOpen U) (hc : IsPreconnected U) {x y : F}
    (hx : x ∈ U) (hy : y ∈ U) : ∃ g, IsIsotopicToIdIn (𝓡 n) U g ∧ g x = y := by
  refine hc.induction₂' (fun a b => ∃ g, IsIsotopicToIdIn (𝓡 n) U g ∧ g a = b) (fun a ha => ?_)
    (fun a b c _ _ _ ⟨g, hg, hab⟩ ⟨g', hg', hbc⟩ => ⟨g' ∘ g, hg'.comp hg, by simp [hab, hbc]⟩)
    hx hy
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_exists_isIsotopicToIdIn_apply_eq (n := n) hU ha)] with b hb
  obtain ⟨g, hg, rfl⟩ := hb
  obtain ⟨g', hg', hl, -⟩ := hg.exists_inverse
  exact ⟨⟨g, hg, rfl⟩, g', hg', hl a⟩

/-- The disc theorem at one point: two orientation-preserving parametrisations centred at one
point are carried to one another, near their centre, by an isotopy inside any neighbourhood of
it. -/
theorem exists_isIsotopicToIdIn_germ {o : ManifoldOrientation (𝓡 n) F}
    {p : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    {j j' : EuclideanSpace ℝ (Fin n) → F}
    (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j 0) (hj' : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j' 0)
    (hjo : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o j 0)
    (hjo' : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o j' 0)
    (hjj' : j 0 = j' 0) (hU : IsOpen U) (hxU : j 0 ∈ U) :
    ∃ g, IsIsotopicToIdIn (𝓡 n) U g ∧ g ∘ j =ᶠ[𝓝 0] j' := by
  have : IsManifold (𝓡 n) 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨e, he, hemb, heU, he0⟩ := exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin n)) hU hxU
  have hd : ∀ {f : EuclideanSpace ℝ (Fin n) → F} {q : EuclideanSpace ℝ (Fin n)},
      IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f q → MDifferentiableAt (𝓡 n) (𝓡 n) f q :=
    fun h => h.contMDiffAt.mdifferentiableAt (by simp)
  -- the change between the two germs, read in the small copy
  set a := (he 0).localInverse
  set b := hj.localInverse
  have ha : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ a (e 0) := (he 0).localInverse_isLocalDiffeomorphAt
  have hb : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ b (j 0) := hj.localInverse_isLocalDiffeomorphAt
  have hb0 : b (e 0) = 0 := by rw [he0]; exact hj.localInverse_left_inv hj.localInverse_mem_target
  have ha0 : a (e 0) = 0 := (he 0).localInverse_left_inv (he 0).localInverse_mem_target
  have hbe : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (b ∘ e) 0 :=
    (he 0).comp (g := b) (hg := by rw [he0]; exact hb)
  set k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => a (j' (b (e x))) with hk
  have hk0 : k 0 = 0 := by
    change a (j' (b (e 0))) = 0
    rw [hb0, ← hjj', ← he0, ha0]
  have hkl : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ k 0 := by
    have h1 : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (j' ∘ (b ∘ e)) 0 :=
      hbe.comp (g := j') (hg := by rw [comp_apply, hb0]; exact hj')
    exact h1.comp (g := a) (hg := by
      change IsLocalDiffeomorphAt _ _ _ _ (j' (b (e 0)))
      rw [hb0, ← hjj', ← he0]; exact ha)
  have hbo : ∀ {oe : ManifoldOrientation (𝓡 n) (EuclideanSpace ℝ (Fin n))},
      PreservesOrientationAt oe o e 0 → PreservesOrientationAt oe
        (ManifoldOrientation.ofVectorSpace p) (b ∘ e) 0 := by
    intro oe heo
    refine PreservesOrientationAt.comp ?_ heo ?_ (hd (he 0))
    · have hb' : (b ∘ j) =ᶠ[𝓝 0] id := hj.localInverse_eventuallyEq_left
      rw [he0]
      exact hjo.of_comp_right ((preservesOrientationAt_id 0).congr hb')
        (hb.contMDiffAt.mdifferentiableAt (by simp)) (hd hj)
    · rw [he0]; exact hb.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨q, hq⟩ : ∃ q : Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))),
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace q) o e 0 := by
    rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace p) (o' := o)
      (bijective_differential (he 0) (by simp)) with h | h
    · exact ⟨p, h⟩
    · refine ⟨-p, ?_⟩
      have : ManifoldOrientation.ofVectorSpace (-p) = -ManifoldOrientation.ofVectorSpace p := by
        ext x; rfl
      rw [this]
      exact preservesOrientationAt_neg_left_iff.2 h
  set oP := ManifoldOrientation.ofVectorSpace q
  have hko : PreservesOrientationAt oP oP k 0 := by
    have h1 : PreservesOrientationAt oP o (j' ∘ (b ∘ e)) 0 :=
      PreservesOrientationAt.comp (by rw [comp_apply, hb0]; exact hjo') (hbo hq)
        (by rw [comp_apply, hb0]; exact hd hj') (hbe.contMDiffAt.mdifferentiableAt (by simp))
    have hao : PreservesOrientationAt o oP a (e 0) :=
      hq.of_comp_right ((preservesOrientationAt_id 0).congr (he 0).localInverse_eventuallyEq_left)
        (ha.contMDiffAt.mdifferentiableAt (by simp)) (hd (he 0))
    have hpt : (j' ∘ (b ∘ e)) 0 = e 0 := by rw [comp_apply, comp_apply, hb0, ← hjj', he0]
    exact PreservesOrientationAt.comp (g := a)
      (show PreservesOrientationAt o oP a ((j' ∘ (b ∘ e)) 0) by rw [hpt]; exact hao) h1
      (show MDifferentiableAt (𝓡 n) (𝓡 n) a ((j' ∘ (b ∘ e)) 0) by
        rw [hpt]; exact ha.contMDiffAt.mdifferentiableAt (by simp))
      ((hbe.comp (g := j') (hg := by rw [comp_apply, hb0]; exact hj')).contMDiffAt.mdifferentiableAt
        (by simp))
  have hdet : 0 < LinearMap.det (fderiv ℝ k 0).toLinearMap := by
    have h := hko
    unfold PreservesOrientationAt differential at h
    rw [mfderiv_eq_fderiv] at h
    exact (preservesOrientation_self_iff_det_pos _ q).1 h
  -- a smooth neighbourhood, and the supported diffeotopy
  obtain ⟨W, hW, hWo, h0W⟩ : ∃ W, ContDiffOn ℝ ∞ k W ∧ IsOpen W ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ W := by
    obtain ⟨Φ, h0, hΦ⟩ := hkl
    exact ⟨Φ.source, contMDiffOn_iff_contDiffOn.1 (Φ.contMDiffOn_toFun.congr hΦ), Φ.open_source, h0⟩
  obtain ⟨δ, ⟨G, hG, hGk⟩, hδ : 0 < δ⟩ := ((LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hWo
    h0W hW hk0 hdet one_pos).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL, hLe⟩ : ∃ L, IsSupportedDiffeotopic L ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) δ, L x = δ⁻¹ • x := by
    obtain ⟨L, hL, hLe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
      (A := δ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (by
        rw [show (δ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap =
          δ⁻¹ • LinearMap.id from rfl,
          LinearMap.det_smul, LinearMap.det_id, mul_one]
        exact pow_pos (inv_pos.2 hδ) _) δ
    exact ⟨L, hL, fun x hx => by simpa using hLe x hx⟩
  refine ⟨_, isIsotopicToIdIn_extendById_of_supported he hemb.injective heU (hG.comp hL), ?_⟩
  have hmem : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ‖a (j x)‖ ≤ δ ∧ e (a (j x)) = j x ∧
      b (j x) = x ∧ e (a (j' x)) = j' x := by
    have hcj : ContinuousAt j 0 := hj.contMDiffAt.continuousAt
    have hcj' : ContinuousAt j' 0 := hj'.contMDiffAt.continuousAt
    have t1 : Tendsto (fun x => a (j x)) (𝓝 0) (𝓝 0) := by
      have hac : ContinuousAt a (j 0) := by rw [← he0]; exact ha.contMDiffAt.continuousAt
      have := hac.tendsto.comp hcj.tendsto
      rwa [show a (j 0) = 0 by rw [← he0, ha0]] at this
    have t2 : ∀ᶠ y in 𝓝 (j 0), e (a y) = y := by
      rw [← he0]; exact (he 0).localInverse_eventuallyEq_right
    filter_upwards [t1.eventually (closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ),
      hcj.tendsto.eventually t2, hj.localInverse_eventuallyEq_left,
      hcj'.tendsto.eventually (hjj' ▸ t2)] with x h1 h2 h3 h4
    exact ⟨mem_closedBall_zero_iff.1 h1, h2, h3, h4⟩
  filter_upwards [hmem] with x hx
  obtain ⟨hxδ, hxe, hxb, hxe'⟩ := hx
  change extendById e (G ∘ L) (j x) = j' x
  conv_lhs => rw [← hxe]
  rw [extendById_apply hemb.injective, comp_apply, hLe _ (mem_closedBall_zero_iff.2 hxδ), hGk _
    (mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ, mul_one]
      exact hxδ)), smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  change e (a (j' (b (e (a (j x)))))) = j' x
  rw [hxe, hxb, hxe']

/-- The disc theorem for finitely many discs: in a connected oriented manifold of dimension at
least two, orientation-preserving parametrisations centred at finitely many distinct points are
carried near their centres to any others by one diffeomorphism isotopic to the identity with
compact support. -/
theorem exists_isCompactlyIsotopicToId_germs [ConnectedSpace F] (hn : 2 ≤ n)
    {o : ManifoldOrientation (𝓡 n) F}
    {p : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    {ι : Type*}
    [Finite ι] {j j' : ι → EuclideanSpace ℝ (Fin n) → F}
    (hj : ∀ i, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (j i) 0)
    (hj' : ∀ i, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (j' i) 0)
    (hjo : ∀ i, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (j i) 0)
    (hjo' : ∀ i, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (j' i) 0)
    (hd : Injective fun i => j i 0) (hd' : Injective fun i => j' i 0) :
    ∃ g, IsCompactlyIsotopicToId (𝓡 n) g ∧ ∀ i, g ∘ j i =ᶠ[𝓝 0] j' i := by
  classical
  have := Fintype.ofFinite ι
  have : IsManifold (𝓡 n) 1 F := IsManifold.of_le (n := ∞) (by simp)
  suffices h : ∀ s : Finset ι, ∃ g, IsIsotopicToIdIn (𝓡 n) univ g ∧
      ∀ i ∈ s, g ∘ j i =ᶠ[𝓝 0] j' i by
    obtain ⟨g, hg, hgs⟩ := h Finset.univ
    exact ⟨g, hg.isCompactlyIsotopicToId, fun i => hgs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, .id, by simp⟩
  | insert i s hi ih =>
    obtain ⟨g, hg, hgs⟩ := ih
    set S : Set F := (fun k => j' k 0) '' (s : Set ι)
    have hS : S.Finite := s.finite_toSet.image _
    have hg0 : ∀ k ∈ s, g (j k 0) = j' k 0 := fun k hk => (hgs k hk).self_of_nhds
    have hxi : g (j i 0) ∈ Sᶜ := by
      rintro ⟨k, hk, h⟩
      exact hi (hd (hg.bijective.1 ((hg0 k hk).trans h)) ▸ hk)
    have hyi : j' i 0 ∈ Sᶜ := by
      rintro ⟨k, hk, h⟩
      exact hi (hd' h ▸ hk)
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hn
    obtain ⟨g₁, hg₁, hg₁x⟩ := exists_isIsotopicToIdIn_apply_eq (n := n) hS.isClosed.isOpen_compl
      (isPreconnected_compl_finite (E := EuclideanSpace ℝ (Fin n)) hrank hS) hxi hyi
    have hg₁g := (hg₁.mono (subset_univ _)).comp hg
    obtain ⟨φ, hφ⟩ := hg₁g.exists_diffeomorph
    have hjl : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (g₁ ∘ g ∘ j i) 0 := by
      have := (hj i).comp (g := φ) (hg := φ.isLocalDiffeomorph _)
      rwa [hφ] at this
    have hjor : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (g₁ ∘ g ∘ j i) 0 :=
      PreservesOrientationAt.comp (g := g₁ ∘ g)
        (hg₁g.isCompactlyIsotopicToId.isOrientationPreserving _) (hjo i)
        (hg₁g.contMDiff.mdifferentiableAt (by simp))
        ((hj i).contMDiffAt.mdifferentiableAt (by simp))
    obtain ⟨g₂, hg₂, hg₂g⟩ := exists_isIsotopicToIdIn_germ hjl (hj' i) hjor (hjo' i)
      (show g₁ (g (j i 0)) = j' i 0 from hg₁x) hS.isClosed.isOpen_compl
      (show g₁ (g (j i 0)) ∈ Sᶜ from hg₁x.symm ▸ hyi)
    refine ⟨g₂ ∘ (g₁ ∘ g), (hg₂.mono (subset_univ _)).comp hg₁g, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hg₂g
    · have hkS : j' k 0 ∉ Sᶜ := fun h => h ⟨k, hk, rfl⟩
      have h1 := hg₁.eventually_eq_self hkS
      have h2 := hg₂.eventually_eq_self hkS
      have hc : Tendsto (g ∘ j k) (𝓝 0) (𝓝 (j' k 0)) := by
        rw [← hg0 k hk]
        exact (hg.contMDiff.continuous.continuousAt.comp (hj k).contMDiffAt.continuousAt).tendsto
      filter_upwards [hc.eventually h1, hc.eventually h2, hgs k hk] with x e1 e2 e3
      simp only [comp_apply] at e1 e2 e3 ⊢
      rw [e1, e2, e3]

end Canon
