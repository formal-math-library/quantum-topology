import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Merge
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Perturb
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending a smooth complex over a chart

A smooth complex is moved so that it is affine in the next chart where the two overlap; faded cube
coordinates of the complex and of the chart then merge it with the cube of the chart.
-/

open Set Filter Geometry Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- A cube is a convex polyhedron. -/
theorem exists_halfSpaceInter_eq_closedBall {ι : Type*} [Fintype ι] (a : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : ∃ Q : Finset ((ι → ℝ) →ᴬ[ℝ] ℝ), halfSpaceInter Q = closedBall a r := by
  classical
  let p : ι → (ι → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).toContinuousAffineMap
  refine ⟨(Finset.univ.image fun j ↦ ContinuousAffineMap.const ℝ _ (a j + r) - p j) ∪
    Finset.univ.image fun j ↦ p j - ContinuousAffineMap.const ℝ _ (a j - r), ?_⟩
  ext z
  simp only [halfSpaceInter, mem_ofPred_eq, mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, abs_le,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hz j
    have h₁ := hz _ (.inl ⟨j, rfl⟩)
    have h₂ := hz _ (.inr ⟨j, rfl⟩)
    simp [p] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · rintro hz ℓ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> simp [p] <;> linarith [(hz j).1, (hz j).2]

/-- A compact set is covered by finitely many equal cubes with doubles in a given neighbourhood. -/
theorem exists_finset_closedBall {X : Type*} [MetricSpace X] [ProperSpace X] {s U : Set X}
    (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U) :
    ∃ r > 0, ∃ t : Finset X, (∀ a ∈ t, closedBall a (2 * r) ⊆ U) ∧ s ⊆ ⋃ a ∈ t, closedBall a r := by
  obtain ⟨δ, hδ, hδU⟩ := hs.exists_cthickening_subset_open hU hsU
  obtain ⟨t, hts, ht⟩ := hs.elim_nhds_subcover (fun a ↦ closedBall a (δ / 2))
    fun a _ ↦ closedBall_mem_nhds a (half_pos hδ)
  refine ⟨δ / 2, half_pos hδ, t, fun a ha ↦ ?_, ht⟩
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact (closedBall_subset_cthickening (hts a ha) δ).trans hδU

/-- A function continuous on an open set which vanishes there off a compact subset extends by zero
to a continuous function. -/
theorem continuous_indicator_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X] {V S : Set X}
    {f : X → ℝ} (hV : IsOpen V) (hS : IsCompact S) (hSV : S ⊆ V) (hf : ContinuousOn f V)
    (h0 : ∀ z ∈ V, z ∉ S → f z = 0) : Continuous (V.indicator f) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : z ∈ V
  · exact (hf.continuousAt (hV.mem_nhds hz)).congr
      (eventually_of_mem (hV.mem_nhds hz) fun w hw ↦ (indicator_of_mem hw f).symm)
  · refine continuousAt_const.congr (eventually_of_mem
      (hS.isClosed.isOpen_compl.mem_nhds fun h ↦ hz (hSV h)) fun w hw ↦ (?_ : (0 : ℝ) = _))
    by_cases hwV : w ∈ V
    · rw [indicator_of_mem hwV, h0 w hwV hw]
    · rw [indicator_of_notMem hwV]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {φ : OpenPartialHomeomorph M (Fin 3 → ℝ)}

omit [T2Space M] in
/-- The unit cube of a smooth chart is a smooth complex. -/
theorem exists_isSmoothComplex_cube (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target)
    (hball : closedBall 0 1 ⊆ φ.target) :
    ∃ K : SimplicialComplex ℝ (Fin 3 → ℝ),
      IsSmoothComplex K φ.symm ∧ K.space = closedBall 0 1 := by
  obtain ⟨Q, hQ⟩ := exists_halfSpaceInter_eq_closedBall (0 : Fin 3 → ℝ) zero_le_one
  have hU : IsSignClosed Q (closedBall (0 : Fin 3 → ℝ) 1) :=
    hQ ▸ isSignClosed_halfSpaceInter subset_rfl
  have hsp := hU.space_signComplex isBounded_closedBall
  refine ⟨signComplex Q (closedBall 0 1), ⟨finite_faces_signComplex _ _, ?_, fun s hs ↦
    ⟨φ.symm, φ.target, φ.open_target, fun x hx ↦ hball (hsp.subset
      ((signComplex Q _).convexHull_subset_space hs hx)), hφ', fun _ _ ↦ rfl,
      fun x hx w _ h0 ↦ ?_⟩⟩, hsp⟩
  · rw [hsp]
    exact φ.symm.injOn.mono hball
  · have hφd : φ.MDifferentiable (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) :=
      ⟨hφ.mdifferentiableOn (by simp), hφ'.mdifferentiableOn (by simp)⟩
    exact hφd.symm.mfderiv_injective
      (hball (hsp.subset ((signComplex Q _).convexHull_subset_space hs hx)))
      (h0.trans (map_zero (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) φ.symm x)).symm)

/-- A compact set covered by the interior of a smooth complex, together with a cube of a smooth
chart, is covered by the interior of one. -/
theorem IsSmoothComplex.exists_extend {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)}
    {h : (Fin m → ℝ) → M} (hh : IsSmoothComplex K h) {C : Set M} (hC : IsCompact C)
    (hCK : C ⊆ interior (h '' K.space))
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target)
    (hball : closedBall 0 3 ⊆ φ.target) :
    ∃ (m' : ℕ) (K' : SimplicialComplex ℝ (Fin m' → ℝ)) (h' : (Fin m' → ℝ) → M),
      IsSmoothComplex K' h' ∧ C ∪ φ.symm '' closedBall 0 (1 / 2) ⊆ interior (h' '' K'.space) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have : Nonempty M := ⟨φ.symm 0⟩
  set Ω := interior (h '' K.space)
  obtain ⟨D, hD, hCD, hDΩ⟩ := exists_compact_between hC isOpen_interior hCK
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hh.continuousOn Ω isOpen_interior
  have hclosed : ∀ {S : Set M}, IsClosed S → IsClosed (K.space ∩ h ⁻¹' S) := fun hS ↦
    hh.continuousOn.preimage_isClosed_of_isClosed hh.isCompact_space.isClosed hS
  obtain ⟨r, hr, t, htU, hXt⟩ := exists_finset_closedBall
    (hh.isCompact_space.of_isClosed_subset (hclosed hD.isClosed) inter_subset_left) hU
    fun x hx ↦ (hUeq.subset ⟨hDΩ hx.2, hx.1⟩).1
  set A := K.space ∩ ⋃ a ∈ t, closedBall a (2 * r)
  have hA : ∀ x ∈ A, h x ∈ Ω := fun x hx ↦ by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx.2
    exact (hUeq.superset ⟨htU a ha hxa, hx.1⟩).1
  -- the part of the complex which must be affine in the chart
  have hball' : closedBall (0 : Fin 3 → ℝ) (5 / 2) ⊆ φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  set T₀ := A ∩ h ⁻¹' (φ.symm '' closedBall 0 (5 / 2))
  have hT₀ : IsCompact T₀ := by
    have h1 : IsClosed (K.space ∩ h ⁻¹' (φ.symm '' closedBall 0 (5 / 2))) :=
      hclosed ((isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono hball')).isClosed
    have h2 : IsClosed (⋃ a ∈ t, closedBall a (2 * r)) :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
    refine hh.isCompact_space.of_isClosed_subset ?_ (inter_subset_left.trans inter_subset_left)
    have hT₀eq : T₀ = K.space ∩ h ⁻¹' (φ.symm '' closedBall 0 (5 / 2)) ∩
        ⋃ a ∈ t, closedBall a (2 * r) := inter_right_comm _ _ _
    exact hT₀eq ▸ h1.inter h2
  have hT₀s : ∀ x ∈ T₀, h x ∈ φ.source ∩ Ω := fun x hx ↦ by
    obtain ⟨q, hq, hqx⟩ := hx.2
    exact ⟨hqx ▸ φ.map_target (hball' hq), hA x hx.1⟩
  set Q := φ '' (φ.source ∩ Ω)
  have hQ : IsOpen Q :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left
  have hST : IsCompact (φ '' (h '' T₀)) :=
    (hT₀.image_of_continuousOn (hh.continuousOn.mono fun x hx ↦ hx.1.1)).image_of_continuousOn
      (φ.continuousOn.mono (image_subset_iff.2 fun x hx ↦ (hT₀s x hx).1))
  obtain ⟨L, hL, hSTL, hLQ⟩ := exists_compact_between hST hQ
    (image_mono (image_subset_iff.2 hT₀s))
  obtain ⟨β, hβ1, hβ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, Fin 3 → ℝ) (n := ⊤) hST.isClosed hSTL
  have hβd : ContDiff ℝ ∞ β := β.contMDiff.contDiff
  have hβL : tsupport β ⊆ L :=
    closure_minimal (fun q hq ↦ by_contra fun h ↦ hq (hβ0 q h)) hL.isClosed
  have hβc : HasCompactSupport β := hL.of_isClosed_subset (isClosed_tsupport _) hβL
  obtain ⟨V, hV, hSTV, hV1⟩ := eventually_nhdsSet_iff_exists.1 hβ1
  obtain ⟨U₂, hU₂, hU₂eq⟩ := continuousOn_iff'.1 hh.continuousOn (φ.source ∩ φ ⁻¹' V ∩ Ω)
    ((φ.continuousOn.isOpen_inter_preimage φ.open_source hV).inter isOpen_interior)
  obtain ⟨r₂, hr₂, t₂, ht₂U, hTt₂⟩ := exists_finset_closedBall hT₀ hU₂ fun x hx ↦
    (hU₂eq.subset ⟨⟨⟨(hT₀s x hx).1, hSTV ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩, (hT₀s x hx).2⟩, hx.1.1⟩).1
  -- the perturbation
  have hsuppT : tsupport β ⊆ φ.target := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := hLQ (hβL hq)
    exact φ.map_source hp.1
  have hCs : IsCompact (φ '' (C ∩ φ.symm '' tsupport β)) := by
    refine (hC.inter_right (hβc.image_of_continuousOn
      (φ.continuousOn_symm.mono hsuppT)).isClosed).image_of_continuousOn
      (φ.continuousOn.mono fun p hp ↦ ?_)
    obtain ⟨q, hq, rfl⟩ := hp.2
    exact φ.map_target (hsuppT hq)
  obtain ⟨δ₀, hδ₀, hδ₀D⟩ := hCs.exists_cthickening_subset_open
    (φ.isOpen_image_of_subset_source (φ.open_source.inter (isOpen_interior (s := D)))
      inter_subset_left) (image_mono fun p ⟨hpC, q, hq, hqp⟩ ↦
        ⟨hqp ▸ φ.map_target (hsuppT hq), hCD hpC⟩)
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hh.finite
  obtain ⟨n, Ψ, hΨid, hΨ, hΨK⟩ := (hh.eventually_exists_perturbation hφ hφ' he hβd hβc
    (hβL.trans hLQ) (lt_min hδ₀ (by norm_num : (0 : ℝ) < 1 / 4))).exists
  set su := secantMap K e n (φ ∘ h)
  have hsu := isPiecewiseAffineOn_secantMap (n := n) he hh.finite (φ ∘ h)
  obtain ⟨K₀, hK₀, hsub, haff⟩ := exists_isSubdivision_eqOn_vertexMap hh.finite hsu
  have hh₀ := hΨK K₀ hK₀ hsub haff
  set h₀ := Ψ ∘ h
  have hinj₀ : InjOn h₀ K.space := hsub.space_eq ▸ hh₀.injOn
  have hcont₀ : ContinuousOn h₀ K.space := Ψ.continuous.comp_continuousOn hh.continuousOn
  have hsrc : ∀ p, Ψ p ∈ φ.source → p ∈ φ.source ∧ ‖φ (Ψ p) - φ p‖ ≤ min δ₀ (1 / 4) := by
    intro p hp
    have hps : p ∈ φ.source := by
      by_contra hps
      rw [hΨid p fun ⟨q, hq, hqp⟩ ↦ hps (hqp ▸ φ.map_target (hsuppT hq))] at hp
      exact hps hp
    exact ⟨hps, (hΨ p hps).2.2⟩
  set W := K.space ∩ ⋃ a ∈ t₂, closedBall a r₂
  have hW : ∀ x ∈ W, h₀ x ∈ φ.source ∧ φ (h₀ x) = su x := fun x hx ↦ by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx.2
    have hx' := (hU₂eq.superset
      ⟨ht₂U a ha (closedBall_subset_closedBall (by linarith) hxa), hx.1⟩).1
    refine ⟨(hΨ _ hx'.1.1).1, ?_⟩
    change φ (Ψ (h x)) = su x
    rw [(hΨ _ hx'.1.1).2.1, hV1 _ hx'.1.2,
      hh.injOn.leftInvOn_invFunOn hx.1, one_smul, add_sub_cancel]
  have hTW : ∀ x ∈ A, h₀ x ∈ φ.source → ‖φ (h₀ x)‖ ≤ 2 → x ∈ W := fun x hx hxs hx2 ↦ by
    obtain ⟨hps, hd⟩ := hsrc (h x) hxs
    refine ⟨hx.1, hTt₂ ⟨hx, ⟨φ (h x), ?_, φ.left_inv hps⟩⟩⟩
    rw [mem_closedBall_zero_iff]
    have hd' := hd.trans (min_le_right _ _)
    rw [norm_sub_rev] at hd'
    have hx2' : ‖φ (Ψ (h x))‖ ≤ 2 := hx2
    linarith [norm_le_norm_add_norm_sub' (φ (h x)) (φ (Ψ (h x)))]
  -- the coordinates
  set Ω₀ := Ψ '' Ω
  have hΩ₀ : IsOpen Ω₀ := Ψ.isOpenMap _ isOpen_interior
  have hΩ₀im : Ω₀ ⊆ h₀ '' K.space := by
    rw [show h₀ '' K.space = Ψ '' (h '' K.space) from image_comp _ _ _]
    exact image_mono interior_subset
  let σ : (Fin m → ℝ) → (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) := fun a ↦
    r⁻¹ • (ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ a)
  have hσ : ∀ a x, ‖σ a x‖ = r⁻¹ * dist x a := fun a x ↦ by
    simp [σ, norm_smul, dist_eq_norm, abs_of_pos hr]
  let fA : t → Option (Fin m) → M → ℝ := fun a o ↦
    Ω₀.indicator fun z ↦ cubeChart o (σ a (Function.invFunOn h₀ K.space z))
  let fB : Option (Fin 3) → M → ℝ := fun o ↦ φ.source.indicator fun z ↦ cubeChart o (φ z)
  have hfA : ∀ a o, ∀ x ∈ K.space, fA a o (h₀ x) = cubeChart o (σ a x) := fun a o x hx ↦ by
    by_cases hxΩ : h₀ x ∈ Ω₀
    · simp only [fA, indicator_of_mem hxΩ, hinj₀.leftInvOn_invFunOn hx]
    · simp only [fA, indicator_of_notMem hxΩ]
      refine (cubeChart_of_two_le o ?_).symm
      by_contra hlt
      refine hxΩ (mem_image_of_mem Ψ (hA x ⟨hx, mem_iUnion₂.2 ⟨a, a.2, ?_⟩⟩))
      rw [hσ, not_le, inv_mul_lt_iff₀ hr] at hlt
      exact mem_closedBall.2 (by linarith)
  have hAsupp : ∀ (a : t) (x : Fin m → ℝ), x ∈ K.space → ∀ o, cubeChart o (σ a x) ≠ 0 →
      x ∈ A := fun a x hx o ho ↦ by
    refine ⟨hx, mem_iUnion₂.2 ⟨a, a.2, ?_⟩⟩
    by_contra hlt
    refine ho (cubeChart_of_two_le o ?_)
    rw [hσ, le_inv_mul_iff₀ hr]
    rw [mem_closedBall, not_le] at hlt
    linarith
  have hfAc : ∀ a o, Continuous (fA a o) := fun a o ↦ by
    refine continuous_indicator_of_isCompact hΩ₀
      ((hh.isCompact_space.inter_right (isClosed_closedBall (x := (a : Fin m → ℝ))
        (ε := 2 * r))).image_of_continuousOn (hcont₀.mono inter_subset_left)) ?_
      ((isPiecewiseAffineOn_cubeChart o univ).1.comp ((σ a).continuous.comp_continuousOn
        ((continuousOn_invFunOn hh.isCompact_space hcont₀ hinj₀).mono hΩ₀im))
          (mapsTo_univ _ _)) fun z hz hzS ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_image_of_mem Ψ (hA x ⟨hx.1, mem_iUnion₂.2 ⟨a, a.2, hx.2⟩⟩)
    · obtain ⟨x, hx, rfl⟩ := hΩ₀im hz
      rw [hinj₀.leftInvOn_invFunOn hx]
      refine cubeChart_of_two_le o ?_
      rw [hσ, le_inv_mul_iff₀ hr]
      by_contra hlt
      exact hzS (mem_image_of_mem h₀ ⟨hx, mem_closedBall.2 (by linarith)⟩)
  have hfBc : ∀ o, Continuous (fB o) := fun o ↦ by
    refine continuous_indicator_of_isCompact φ.open_source
      ((isCompact_closedBall (0 : Fin 3 → ℝ) 2).image_of_continuousOn
        (φ.continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans hball))) ?_
      ((isPiecewiseAffineOn_cubeChart o univ).1.comp φ.continuousOn (mapsTo_univ _ _))
      fun z hz hzS ↦ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact φ.map_target (hball (closedBall_subset_closedBall (by norm_num) hq))
    · refine cubeChart_of_two_le o ?_
      by_contra hlt
      exact hzS ⟨φ z, mem_closedBall_zero_iff.2 (le_of_not_ge hlt), φ.left_inv hz⟩
  -- the complexes
  choose P hP using fun a : t ↦ exists_halfSpaceInter_eq_closedBall (a : Fin m → ℝ) hr.le
  obtain ⟨K₁, hK₁, hK₁s, hK₁f⟩ := exists_complex_inter hK₀ P
  have hK₁s' : K₁.space = K.space ∩ ⋃ a : t, closedBall (a : Fin m → ℝ) r := by
    simp only [hK₁s, hsub.space_eq, hP]
  choose P₂ hP₂ using fun a : t₂ ↦ exists_halfSpaceInter_eq_closedBall (a : Fin m → ℝ) hr₂.le
  obtain ⟨K₂, hK₂, hK₂s, -⟩ := exists_complex_inter hh.finite P₂
  have hK₂s' : K₂.space = W := by simp [hK₂s, hP₂, W, iUnion_subtype]
  have hWK : W ⊆ K.space := inter_subset_left
  obtain ⟨K₂', g, hK₂', hK₂'s, hg, hginv⟩ := exists_inverse_of_injOn hK₂
    (f := su) (hsu.mono (hK₂s' ▸ hWK)) (by
      rw [hK₂s']
      intro x hx y hy hxy
      refine hinj₀ hx.1 hy.1 (φ.injOn (hW x hx).1 (hW y hy).1 ?_)
      rw [(hW x hx).2, (hW y hy).2, hxy])
  rw [hK₂s'] at hK₂'s hg hginv
  have hWc : IsClosed W := hh.isCompact_space.isClosed.inter
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)
  have hsuW : IsClosed (su '' W) :=
    ((hh.isCompact_space.of_isClosed_subset hWc hWK).image_of_continuousOn
      (hsu.1.mono hWK)).isClosed
  obtain ⟨B, hB, hBs⟩ := exists_isSmoothComplex_cube hφ hφ'
    ((closedBall_subset_closedBall (by norm_num)).trans hball)
  have hBt : ∀ q ∈ B.space, q ∈ φ.target ∧ ‖q‖ ≤ 1 := fun q hq ↦ by
    rw [hBs] at hq
    exact ⟨hball (closedBall_subset_closedBall (by norm_num) hq), mem_closedBall_zero_iff.1 hq⟩
  have hh₁ := hh₀.of_exists_face hK₁ hK₁f
  let ι := (t × Option (Fin m)) ⊕ Option (Fin 3)
  let F : ι → M → ℝ := Sum.elim (fun i ↦ fA i.1 i.2) fB
  let ν := (Fintype.equivFin ι).symm
  let Φ : M → Fin (Fintype.card ι) → ℝ := fun z i ↦ F (ν i) z
  have hPA₁ : ∀ i, IsPiecewiseAffineOn (fun x ↦ F i (h₀ x)) K₁.space := by
    rintro (⟨a, o⟩ | o)
    · refine ((isPiecewiseAffineOn_cubeChart o univ).comp
        (isPiecewiseAffineOn_continuousAffineMap (σ a) K₁.space) (mapsTo_univ _ _)).congr
        fun x hx ↦ ?_
      exact hfA a o x (hK₁s'.subset hx).1
    · refine isPiecewiseAffineOn_of_finite_cover
        (s := fun b : Bool ↦ bif b then W else K₁.space ∩ h₀ ⁻¹' {z | fB o z = 0}) ?_ ?_ ?_
      · rintro (_ | _)
        · exact ((hcont₀.mono (hK₁s'.trans_subset inter_subset_left))).preimage_isClosed_of_isClosed
            (hh₁.isCompact_space.isClosed) (isClosed_eq (hfBc o) continuous_const)
        · exact hWc
      · intro x hx
        by_cases h0 : fB o (h₀ x) = 0
        · exact mem_iUnion.2 ⟨false, hx, h0⟩
        have hxs : h₀ x ∈ φ.source := by
          by_contra hxs
          exact h0 (indicator_of_notMem hxs _)
        have hx2 : ‖φ (h₀ x)‖ ≤ 2 := by
          by_contra hx2
          exact h0 ((indicator_of_mem hxs _).trans (cubeChart_of_two_le o (le_of_not_ge hx2)))
        obtain ⟨hxK, hxb⟩ := hK₁s'.subset hx
        obtain ⟨a, ha⟩ := mem_iUnion.1 hxb
        refine mem_iUnion.2 ⟨true, hTW x ⟨hxK, mem_iUnion₂.2 ⟨a, a.2, ?_⟩⟩ hxs hx2⟩
        exact closedBall_subset_closedBall (by linarith) ha
      · rintro (_ | _)
        · exact (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun x hx ↦ hx.2.2
        · refine (((isPiecewiseAffineOn_cubeChart o univ).comp hsu (mapsTo_univ _ _)).mono
            fun x hx ↦ hx.2.1).congr fun x hx ↦ ?_
          simp only [F, Sum.elim_inr, fB, indicator_of_mem (hW x hx.2).1, (hW x hx.2).2]
          rfl
  have hPA₂ : ∀ i, IsPiecewiseAffineOn (fun q ↦ F i (φ.symm q)) B.space := by
    rintro (⟨a, o⟩ | o)
    · refine isPiecewiseAffineOn_of_finite_cover
        (s := fun b : Bool ↦ bif b then su '' W else B.space ∩ φ.symm ⁻¹' {z | fA a o z = 0})
        ?_ ?_ ?_
      · rintro (_ | _)
        · exact (φ.continuousOn_symm.mono fun q hq ↦ (hBt q hq).1).preimage_isClosed_of_isClosed
            hB.isCompact_space.isClosed (isClosed_eq (hfAc a o) continuous_const)
        · exact hsuW
      · intro q hq
        by_cases h0 : fA a o (φ.symm q) = 0
        · exact mem_iUnion.2 ⟨false, hq, h0⟩
        have hqΩ : φ.symm q ∈ Ω₀ := by
          by_contra hqΩ
          exact h0 (indicator_of_notMem hqΩ _)
        obtain ⟨x, hx, hxq⟩ := hΩ₀im hqΩ
        rw [← hxq, hfA a o x hx] at h0
        have hxs : h₀ x ∈ φ.source := hxq ▸ φ.map_target (hBt q hq).1
        have hval : φ (h₀ x) = q := by rw [hxq, φ.right_inv (hBt q hq).1]
        have hxW := hTW x (hAsupp a x hx o h0) hxs (hval.symm ▸ (hBt q hq).2.trans one_le_two)
        exact mem_iUnion.2 ⟨true, x, hxW, (hW x hxW).2.symm.trans hval⟩
      · rintro (_ | _)
        · exact (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun x hx ↦ hx.2.2
        · refine ((isPiecewiseAffineOn_cubeChart o univ).comp
            ((isPiecewiseAffineOn_continuousAffineMap (σ a) univ).comp hg (mapsTo_univ _ _))
              (mapsTo_univ _ _) |>.mono inter_subset_right).congr ?_
          rintro q ⟨-, x, hx, rfl⟩
          have hval : φ.symm (su x) = h₀ x := by rw [← (hW x hx).2, φ.left_inv (hW x hx).1]
          simp only [F, Sum.elim_inl, hval, hfA a o x hx.1, Function.comp_apply, hginv hx]
    · refine (isPiecewiseAffineOn_cubeChart o B.space).congr fun q hq ↦ ?_
      simp only [F, Sum.elim_inr, fB, indicator_of_mem (φ.map_target (hBt q hq).1),
        φ.right_inv (hBt q hq).1]
  have hinjΦ : InjOn Φ (h₀ '' K₁.space ∪ φ.symm '' B.space) := by
    intro z hz z' _ hzz
    have hF : ∀ i, F i z = F i z' := fun i ↦ by
      have := congrFun hzz (ν.symm i)
      simpa [Φ] using this
    rcases hz with ⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨hxK, hxb⟩ := hK₁s'.subset hx
      obtain ⟨a, ha⟩ := mem_iUnion.1 hxb
      have hx1 : ‖σ a x‖ ≤ 1 := by
        rw [hσ, inv_mul_le_iff₀ hr, mul_one]; exact mem_closedBall.1 ha
      have h1 : fA a none z' = 1 := by
        rw [← cubeChart_none hx1, ← hfA a none x hxK]; exact (hF (.inl (a, none))).symm
      have hz' : z' ∈ Ω₀ := by
        by_contra hz'
        rw [show fA a none z' = 0 from indicator_of_notMem hz' _] at h1
        exact zero_ne_one h1
      obtain ⟨x', hx', rfl⟩ := hΩ₀im hz'
      rw [hfA a none x' hx'] at h1
      have hxx : σ a x = σ a x' := funext fun j ↦ by
        rw [← cubeChart_some j hx1, ← cubeChart_some j (norm_le_one_of_cubeChart_none h1),
          ← hfA a _ x hxK, ← hfA a _ x' hx']
        exact hF (.inl (a, some j))
      have : x = x' := by
        simpa [σ, smul_right_injective _ (inv_ne_zero hr.ne') |>.eq_iff] using hxx
      rw [this]
    · obtain ⟨hqt, hq1⟩ := hBt q hq
      have hval : ∀ o, fB o (φ.symm q) = cubeChart o q := fun o ↦ by
        simp only [fB, indicator_of_mem (φ.map_target hqt), φ.right_inv hqt]
      have h1 : fB none z' = 1 := by
        rw [← cubeChart_none hq1, ← hval none]; exact (hF (.inr none)).symm
      have hz' : z' ∈ φ.source := by
        by_contra hz'
        rw [show fB none z' = 0 from indicator_of_notMem hz' _] at h1
        exact zero_ne_one h1
      have hval' : ∀ o, fB o z' = cubeChart o (φ z') := fun o ↦ indicator_of_mem hz' _
      rw [hval'] at h1
      have : q = φ z' := funext fun j ↦ by
        rw [← cubeChart_some j hq1, ← cubeChart_some j (norm_le_one_of_cubeChart_none h1),
          ← hval, ← hval']
        exact hF (.inr (some j))
      rw [this, φ.left_inv hz']
  obtain ⟨K₃, h₃, hh₃, himg⟩ := hh₁.exists_merge hB (Φ := Φ)
    (isPiecewiseAffineOn_pi fun i ↦ hPA₁ (ν i)) (isPiecewiseAffineOn_pi fun i ↦ hPA₂ (ν i)) hinjΦ
  refine ⟨_, K₃, h₃, hh₃, ?_⟩
  rw [himg]
  refine union_subset (fun z hz ↦ ?_) ?_
  · have hDimg : Ψ '' interior D ⊆ h₀ '' K₁.space := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset (hDΩ (interior_subset hp))
      refine ⟨x, hK₁s'.symm ▸ ⟨hx, ?_⟩, rfl⟩
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hXt ⟨hx, (interior_subset hp : h x ∈ D)⟩)
      exact mem_iUnion.2 ⟨⟨a, ha⟩, hxa⟩
    refine interior_maximal (hDimg.trans subset_union_left) (Ψ.isOpenMap _ isOpen_interior)
      ⟨Ψ.symm z, ?_, Ψ.apply_symm_apply z⟩
    by_cases hzs : z ∈ φ.symm '' tsupport β
    · obtain ⟨q, hq, hqz⟩ := hzs
      have hzsrc : z ∈ φ.source := hqz ▸ φ.map_target (hsuppT hq)
      obtain ⟨hps, hd⟩ := hsrc (Ψ.symm z) (by rwa [Ψ.apply_symm_apply])
      obtain ⟨p, hp, hpe⟩ := hδ₀D (mem_cthickening_of_dist_le (φ (Ψ.symm z)) (φ z) δ₀ _
        ⟨z, ⟨hz, ⟨q, hq, hqz⟩⟩, rfl⟩ (by
          rw [dist_eq_norm, norm_sub_rev]
          rw [Ψ.apply_symm_apply] at hd
          exact hd.trans (min_le_left _ _)))
      exact φ.injOn hp.1 hps hpe ▸ hp.2
    · have : Ψ.symm z = z := by
        conv_lhs => rw [← hΨid z hzs]
        exact Ψ.symm_apply_apply z
      exact this.symm ▸ hCD hz
  · refine interior_maximal (subset_union_right.trans' (image_mono (hBs ▸ ball_subset_closedBall)))
      (φ.symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))).trans hball)) |>.trans' ?_
    exact image_mono (closedBall_subset_ball (by norm_num))

end Canon
