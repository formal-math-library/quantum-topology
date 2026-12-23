import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifertPiece

/-!
# The geometric decomposition of a satellite

Let a closed pattern in the open solid torus have a hyperbolic complement of finite volume, and
let the companion have a Seifert fibred complement with π₁-injective boundary torus and a
non-abelian group with a central element other than `1`. Then the boundary torus of the tube
about the companion is the minimal geometric decomposition of the complement of the satellite,
whose volume is that of the pattern.

## Main results

* `Canon.IsTube.exists_isMinimalGeometricDecomposition_satellite`
* `Canon.IsTube.hasJSJVolume_satellite`
-/

noncomputable section

open Function Set Topology Filter Metric

namespace Canon

/-- Every neighbourhood of the core of a tube contains a thinner tube about the same core. -/
theorem IsTube.exists_range_subset {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}
    (hτ : IsTube τ) {U : Set X} (hU : IsOpen U) (hcore : tubeCore τ ⊆ U) :
    ∃ σ : SolidTorus → X, IsTube σ ∧ tubeCore σ = tubeCore τ ∧ range σ ⊆ U := by
  obtain ⟨f, hf, hτf⟩ := hτ
  obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hU.preimage hf.continuous) (by
      rintro ⟨z, x⟩ ⟨-, rfl : x = 0⟩
      exact hcore ⟨z, hτf _⟩)
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.1 hw 0 (hw0 rfl)
  have hs2 : (((s / 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  refine ⟨fun p => f (p.1, ((s / 2 : ℝ) : ℂ) * p.2),
    ⟨_, hf.comp (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ _ hs2).isOpenEmbedding),
      fun _ => rfl⟩, ?_, range_subset_iff.2 fun p => huw ⟨hu (mem_univ _), hball ?_⟩⟩
  · exact congrArg range (funext fun z => by
      simp only [comp_apply, hτf, SolidTorus.core, mul_zero])
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hs)]
    exact (mul_le_of_le_one_right (half_pos hs).le (mem_closedBall_zero_iff.1 p.2.2)).trans_lt
      (half_lt_self hs)

namespace IsTube

variable {τ ρ : SolidTorus → SphereThree}

/-- One torus is a minimal geometric decomposition of the complement of a satellite: it cuts off
a Seifert fibred piece, that of the companion, from a hyperbolic one with the volume of the
pattern. -/
theorem exists_isMinimalGeometricDecomposition_satellite (hτ : IsTube τ) {P : Set SolidTorus} (hP : IsClosed P)
    (hPo : P ⊆ SolidTorus.openPart) (hρ : IsTube ρ) (hPρ : tubeCore ρ = τ '' P) {v : ℝ}
    (hv : HasHyperbolicVolume ↥(SolidTorus.openPart \ P) v)
    (hS : IsSeifertFibred ↥(tubeCore τ)ᶜ)
    (hinj : ∀ p, Injective (FundamentalGroup.map hτ.torusInCompl p)) {x₀ : ↥(tubeCore τ)ᶜ}
    {z g h : FundamentalGroup ↥(tubeCore τ)ᶜ x₀} (hz : z ≠ 1) (hzg : Commute z g)
    (hzh : Commute z h) (hgh : ¬Commute g h) :
    ∃ T C Q : Set ↥(tubeCore ρ)ᶜ, IsMinimalGeometricDecomposition {T} ∧
      decompositionPieces {T} = {C, Q} ∧ IsSeifertFibred C ∧ ¬IsSeifertFibred Q ∧
      HasHyperbolicVolume (manifoldInterior 3 Q) v := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  have hPcore : ∀ y, y ∈ tubeCore ρ ↔ y ∈ τ '' P := fun y => by rw [hPρ]
  -- the pattern lies within a radius less than one
  obtain ⟨r, hr0, hr1, hPr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ q ∈ P, ‖(q.2 : ℂ)‖ ≤ r := by
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, fun q hq => hq.elim⟩
    obtain ⟨q₀, hq₀, hmax⟩ := hP.isCompact.exists_isMaxOn hne
      (f := fun q : SolidTorus => ‖(q.2 : ℂ)‖) (by fun_prop)
    exact ⟨_, norm_nonneg _, hPo hq₀, fun q hq => hmax hq⟩
  set c : ℝ := (r + 1) / 2 with hc
  have hrc : r < c := by rw [hc]; linarith
  have hc1 : c < 1 := by rw [hc]; linarith
  have hc0 : 0 < c := hr0.trans_lt hrc
  -- what lies off the pattern
  have hoff : ∀ q : Circle × ℂ, r < ‖q.2‖ → f q ∉ tubeCore ρ := fun q hq hmem => by
    obtain ⟨q', hq', he⟩ := (hPcore _).1 hmem
    rw [hτf] at he
    have := hPr q' hq'
    rw [show (q'.2 : ℂ) = q.2 from congrArg Prod.snd (hf.injective he)] at this
    linarith
  have hrange : ∀ q : Circle × ℂ, f q ∈ range τ ↔ ‖q.2‖ ≤ 1 := fun q => by
    refine ⟨fun ⟨q', hq'⟩ => ?_, fun h => ⟨(q.1, ⟨q.2, mem_closedBall_zero_iff.2 h⟩), hτf _⟩⟩
    rw [hτf] at hq'
    rw [← congrArg Prod.snd (hf.injective hq')]
    exact mem_closedBall_zero_iff.1 q'.2.2
  have himOpen : τ '' SolidTorus.openPart = f '' {q | ‖q.2‖ < 1} := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, (hτf q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, ⟨q.2, mem_closedBall_zero_iff.2 (le_of_lt hq)⟩), hq, hτf _⟩
  have hopen : IsOpen (τ '' SolidTorus.openPart) :=
    himOpen ▸ hf.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  -- the manifold
  have hM : manifoldInterior 3 ↥(tubeCore ρ)ᶜ = univ := hρ.manifoldInterior_compl_tubeCore
  have hMt : IsTopologicalManifoldWithBoundary 3 ↥(tubeCore ρ)ᶜ :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have hMo : IsOrientableManifold 3 ↥(tubeCore ρ)ᶜ := hρ.isOrientableManifold_compl_tubeCore
  -- the torus, the companion side and the pattern side
  let T : Set ↥(tubeCore ρ)ᶜ := Subtype.val ⁻¹' range (τ ∘ SolidTorus.boundaryMap)
  let C : Set ↥(tubeCore ρ)ᶜ := Subtype.val ⁻¹' (range τ)ᶜ
  let Q : Set ↥(tubeCore ρ)ᶜ := Subtype.val ⁻¹' (τ '' SolidTorus.openPart)
  have hCo : IsOpen C :=
    (isCompact_range hτ.isEmbedding.continuous).isClosed.isOpen_compl.preimage
      continuous_subtype_val
  have hQo : IsOpen Q := hopen.preimage continuous_subtype_val
  have hCQ : Disjoint C Q := disjoint_left.2 fun y hy hy' => hy (image_subset_range _ _ hy')
  have hTQ : Disjoint T Q := disjoint_left.2 fun y ⟨p, hp⟩ ⟨q, hq, hqy⟩ =>
    SolidTorus.boundaryMap_notMem_openPart p (hτ.isEmbedding.injective (hqy.trans hp.symm) ▸ hq)
  have hTC : Disjoint T C := disjoint_left.2 fun y ⟨p, hp⟩ hy => hy ⟨_, hp⟩
  have hall : C ∪ Q = Tᶜ := by
    refine subset_antisymm (union_subset (subset_compl_iff_disjoint_left.2 hTC)
      (subset_compl_iff_disjoint_left.2 hTQ)) fun y hy => ?_
    by_cases hyr : (y : SphereThree) ∈ range τ
    · obtain ⟨q, hq⟩ := hyr
      rcases (openPart_union_range_boundaryMap ▸ mem_univ q :
        q ∈ SolidTorus.openPart ∪ range SolidTorus.boundaryMap) with h | ⟨p, hp⟩
      · exact Or.inr ⟨q, h, hq⟩
      · exact absurd ⟨p, by rw [comp_apply, hp, hq]⟩ hy
    · exact Or.inl hyr
  -- the bicollar of the torus
  let rad : Ioo (-1 : ℝ) 1 → ℝ := fun t => 1 + (1 - c) * t
  have hrad : ∀ t, c < rad t := fun t => by
    show c < 1 + (1 - c) * (t : ℝ)
    linarith [mul_pos (sub_pos.2 hc1) (show (0 : ℝ) < 1 + t by linarith [t.2.1])]
  have hnorm : ∀ (p : Torus) t, ‖((rad t : ℝ) : ℂ) * p.2‖ = rad t := fun p t => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hc0.trans (hrad t))]
  have hΦmem : ∀ x : Torus × Ioo (-1 : ℝ) 1,
      f (x.1.1, ((rad x.2 : ℝ) : ℂ) * x.1.2) ∈ (tubeCore ρ)ᶜ := fun x =>
    hoff _ (by rw [hnorm]; exact hrc.trans (hrad x.2))
  let Φ : C(Torus × Ioo (-1 : ℝ) 1, ↥(tubeCore ρ)ᶜ) :=
    ⟨fun x => ⟨f (x.1.1, ((rad x.2 : ℝ) : ℂ) * x.1.2), hΦmem x⟩,
      (hf.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hΦ : IsOpenEmbedding Φ := by
    refine isOpenEmbedding_of_injective_torusInterval hMt Φ.continuous fun x y h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective (congrArg Subtype.val h))
    have h3 : rad x.2 = rad y.2 := (hnorm x.1 x.2).symm.trans ((congrArg norm h2).trans
      (hnorm y.1 y.2))
    refine Prod.ext (Prod.ext h1 (Subtype.ext ?_)) (Subtype.ext ?_)
    · rw [h3] at h2
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hc0.trans (hrad y.2)).ne') h2
    · exact mul_left_cancel₀ (sub_pos.2 hc1).ne' (add_left_cancel h3)
  let zero : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hΦ0 : ∀ p, (Φ (p, zero) : SphereThree) = τ (SolidTorus.boundaryMap p) := fun p => by
    simp [Φ, zero, rad, hτf, SolidTorus.boundaryMap]
  have hΦT : ∀ p, Φ (p, zero) ∈ T := fun p => ⟨p, (hΦ0 p).symm⟩
  have hTΦ : T ⊆ range Φ := by
    rintro y ⟨p, hp⟩
    exact ⟨(p, zero), Subtype.ext ((hΦ0 p).trans hp)⟩
  have hΦC : ∀ x, (0 : ℝ) < x.2 → Φ x ∈ C := fun x hx h => by
    have := (hrange _).1 h
    rw [hnorm] at this
    linarith [mul_pos (sub_pos.2 hc1) hx,
      show 1 + (1 - c) * (x.2 : ℝ) ≤ 1 from this]
  have hΦQ : ∀ x, (x.2 : ℝ) < 0 → Φ x ∈ Q := fun x hx => by
    show f _ ∈ τ '' SolidTorus.openPart
    rw [himOpen]
    refine ⟨_, ?_, rfl⟩
    show ‖_‖ < (1 : ℝ)
    rw [hnorm]
    show 1 + (1 - c) * (x.2 : ℝ) < 1
    linarith [mul_neg_of_pos_of_neg (sub_pos.2 hc1) hx]
  have hclos : T ⊆ closure C ∩ closure Q := by
    rintro y ⟨p, hp⟩
    obtain rfl : Φ (p, zero) = y := Subtype.ext ((hΦ0 p).trans hp)
    constructor
    · have h0 : zero ∈ closure {t : Ioo (-1 : ℝ) 1 | (0 : ℝ) < t} := by
        rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image, mem_preimage,
          show Subtype.val '' {t : Ioo (-1 : ℝ) 1 | (0 : ℝ) < t} = Ioo 0 1 from ?_,
          closure_Ioo (by norm_num)]
        · exact ⟨le_rfl, zero_le_one⟩
        ext x
        exact ⟨fun ⟨t, ht, e⟩ => e ▸ ⟨ht, t.2.2⟩,
          fun hx => ⟨⟨x, by linarith [hx.1], hx.2⟩, hx.1, rfl⟩⟩
      refine closure_mono ?_ (image_closure_subset_closure_image (f := fun t => Φ (p, t))
        (by fun_prop) ⟨zero, h0, rfl⟩)
      rintro _ ⟨t, ht, rfl⟩
      exact hΦC (p, t) ht
    · have h0 : zero ∈ closure {t : Ioo (-1 : ℝ) 1 | (t : ℝ) < 0} := by
        rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image, mem_preimage,
          show Subtype.val '' {t : Ioo (-1 : ℝ) 1 | (t : ℝ) < 0} = Ioo (-1) 0 from ?_,
          closure_Ioo (by norm_num)]
        · exact ⟨by norm_num [zero], le_rfl⟩
        ext x
        exact ⟨fun ⟨t, ht, e⟩ => e ▸ ⟨t.2.1, ht⟩,
          fun hx => ⟨⟨x, hx.1, by linarith [hx.2]⟩, hx.2, rfl⟩⟩
      refine closure_mono ?_ (image_closure_subset_closure_image (f := fun t => Φ (p, t))
        (by fun_prop) ⟨zero, h0, rfl⟩)
      rintro _ ⟨t, ht, rfl⟩
      exact hΦQ (p, t) ht
  -- the sides, up to homeomorphism
  obtain ⟨φC⟩ := hτ.nonempty_homeomorph_compl_range
  have hCmem : ∀ y : ↥(range τ)ᶜ, (y : SphereThree) ∈ (tubeCore ρ)ᶜ := fun y h => by
    obtain ⟨q, -, hq⟩ := (hPcore _).1 h
    exact y.2 ⟨q, hq⟩
  let eC : ↥(range τ)ᶜ ≃ₜ C :=
    { toFun := fun y => ⟨⟨y.1, hCmem y⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hCS : IsSeifertFibred C := hS.of_homeomorph (φC.trans eC)
  have hQmem : ∀ q : ↥(SolidTorus.openPart \ P), τ q.1 ∈ (tubeCore ρ)ᶜ := fun q h => by
    obtain ⟨q', hq', he⟩ := (hPcore _).1 h
    exact q.2.2 (hτ.isEmbedding.injective he ▸ hq')
  let qQ : C(↥(SolidTorus.openPart \ P), Q) :=
    ⟨fun q => ⟨⟨τ q.1, hQmem q⟩, q.1, q.2.1, rfl⟩,
      ((hτ.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hqQ : IsEmbedding qQ := IsEmbedding.of_comp qQ.continuous
    (continuous_subtype_val.comp continuous_subtype_val)
    (hτ.isEmbedding.comp IsEmbedding.subtypeVal)
  have hqQs : Surjective qQ := fun ⟨⟨y, hy⟩, q, hq, hqy⟩ =>
    ⟨⟨q, hq, fun hqP => hy ((hPcore y).2 ⟨q, hqP, hqy⟩)⟩, Subtype.ext (Subtype.ext hqy)⟩
  let eQ := hqQ.toHomeomorphOfSurjective hqQs
  have hQv : HasHyperbolicVolume Q v := hv.congr eQ
  have hQM : manifoldInterior 3 Q = univ := manifoldInterior_eq_univ_of_isOpen hM hQo
  have hQv' : HasHyperbolicVolume (manifoldInterior 3 Q) v :=
    hQv.congr ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hQM.symm))
  have hQc : IsConnected Q := by
    obtain ⟨Γ, hΓ⟩ := hQv.isHyperbolicThreeManifold
    exact isConnected_iff_connectedSpace.2 hΓ.connectedSpace
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : PreconnectedSpace SphereThree := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  have := hτ.pathConnectedSpace_knotExterior
  have hCc : IsConnected C := by
    have h := isPathConnected_iff_pathConnectedSpace.1 hτ.isPathConnected_compl_tubeCore
    exact isConnected_iff_connectedSpace.2
      ((φC.trans eC).surjective.connectedSpace (φC.trans eC).continuous)
  -- the two open sets of van Kampen
  let A : Set ↥(tubeCore ρ)ᶜ := C ∪ range Φ
  let B : Set ↥(tubeCore ρ)ᶜ := Q ∪ range Φ
  let U : Set ↥(tubeCore ρ)ᶜ := range Φ
  have hAB : A ∩ B = U := by
    rw [← inter_union_distrib_right, hCQ.inter_eq, empty_union]
  have hABu : A ∪ B = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ T
    · exact Or.inl (Or.inr (hTΦ hy))
    · rcases (hall ▸ hy : y ∈ C ∪ Q) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  have hAcore : ∀ y : A, (y.1 : SphereThree) ∈ (tubeCore τ)ᶜ := fun y h => by
    obtain ⟨w, hw⟩ := h
    rcases y.2 with hy | ⟨x, hx⟩
    · exact hy ⟨_, hw⟩
    · rw [← hx] at hw
      have h2 := congrArg Prod.snd (hf.injective ((hτf _).symm.trans hw))
      have h3 := hnorm x.1 x.2
      simp only [SolidTorus.core] at h2
      rw [← h2, norm_zero] at h3
      linarith [hrad x.2]
  let rA : C(A, ↥(tubeCore τ)ᶜ) :=
    ⟨fun y => ⟨y.1.1, hAcore y⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  -- squeezing the pattern side into the open solid torus
  let sq : ℝ → ℂ → ℂ := fun s w => (((1 - s) + s * (c / max ‖w‖ c) : ℝ) : ℂ) * w
  have hsqc : Continuous fun x : ℝ × ℂ => sq x.1 x.2 := by
    have : ∀ x : ℝ × ℂ, max ‖x.2‖ c ≠ 0 := fun x => (hc0.trans_le (le_max_right _ _)).ne'
    fun_prop (disch := assumption)
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, (‖w‖ ≤ c → sq s w = w) ∧
      (c ≤ ‖w‖ → c ≤ ‖sq s w‖ ∧ ‖sq s w‖ = (1 - s) * ‖w‖ + s * c) := by
    intro s hs w
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show (((1 - s) + s * (c / max ‖w‖ c) : ℝ) : ℂ) * w = w
      rw [max_eq_right h, div_self hc0.ne']
      simp
    have hw := hc0.trans_le h
    have hn : ‖sq s w‖ = (1 - s) * ‖w‖ + s * c := by
      simp only [sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, max_eq_left h]
      rw [abs_of_nonneg (add_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hs.1 (by positivity))),
        add_mul, mul_assoc, div_mul_cancel₀ _ hw.ne']
    refine ⟨?_, hn⟩
    rw [hn]
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hs.2)]
  have hBrep : ∀ y : B, ∃ q : Circle × ℂ, f q = y.1.1 ∧ q ∉ (fun p => (p.1, (p.2 : ℂ))) '' P := by
    have key : ∀ (q : Circle × ℂ) (y : ↥(tubeCore ρ)ᶜ), f q = y.1 →
        q ∉ (fun p : SolidTorus => (p.1, (p.2 : ℂ))) '' P := by
      rintro q y hq ⟨p, hp, rfl⟩
      exact y.2 ((hPcore _).2 ⟨p, hp, (hτf p).trans hq⟩)
    intro y
    rcases y.2 with ⟨p, -, hp⟩ | ⟨x, hx⟩
    · exact ⟨_, (hτf p).symm.trans hp, key _ y.1 ((hτf p).symm.trans hp)⟩
    · exact ⟨_, congrArg Subtype.val hx, key _ y.1 (congrArg Subtype.val hx)⟩
  choose co hco hcoP using hBrep
  have hcoc : Continuous co := hf.isInducing.continuous_iff.2 (by
    rw [show f ∘ co = fun y : B => y.1.1 from funext hco]
    fun_prop)
  have hclamp : ∀ q : Circle × ℂ, q ∉ (fun p => (p.1, (p.2 : ℂ))) '' P → ∀ s ∈ Icc (0 : ℝ) 1,
      (s = 1 ∨ ‖q.2‖ < 1) → ∃ h : ‖sq s q.2‖ < 1,
        ((q.1, ⟨sq s q.2, mem_closedBall_zero_iff.2 h.le⟩) : SolidTorus) ∉ P := by
    intro q hq s hs h1
    rcases le_total ‖q.2‖ c with h | h
    · have e := (hsq s hs q.2).1 h
      refine ⟨e.symm ▸ h.trans_lt hc1, fun hP' => hq ⟨_, hP', Prod.ext rfl e⟩⟩
    · obtain ⟨hlo, hn⟩ := (hsq s hs q.2).2 h
      refine ⟨?_, fun hP' => ?_⟩
      · rw [hn]
        rcases h1 with rfl | h1
        · linarith
        · nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.2 hc1.le)]
      · have := hPr _ hP'
        have : ‖sq s q.2‖ ≤ r := this
        linarith
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let rB : C(B, ↥(SolidTorus.openPart \ P)) :=
    ⟨fun y => ⟨((co y).1, ⟨sq 1 (co y).2, mem_closedBall_zero_iff.2
      (hclamp _ (hcoP y) 1 h1I (Or.inl rfl)).fst.le⟩),
        (hclamp _ (hcoP y) 1 h1I (Or.inl rfl)).fst,
        (hclamp _ (hcoP y) 1 h1I (Or.inl rfl)).snd⟩,
      (((continuous_fst.comp hcoc).prodMk ((hsqc.comp (continuous_const.prodMk
        (continuous_snd.comp hcoc))).subtype_mk _))).subtype_mk _⟩
  -- the middle torus in the pattern side
  have hcmem : ∀ (p : Torus) (t : Ioc (0 : ℝ) 1), ‖(((1 - (1 - c) * t : ℝ)) : ℂ) * p.2‖ =
      1 - (1 - c) * t ∧ c ≤ 1 - (1 - c) * (t : ℝ) ∧ 1 - (1 - c) * (t : ℝ) < 1 := fun p t => by
    have h1 : c ≤ 1 - (1 - c) * (t : ℝ) := by
      linarith [mul_le_of_le_one_right (sub_pos.2 hc1).le t.2.2]
    refine ⟨?_, h1, by linarith [mul_pos (sub_pos.2 hc1) t.2.1]⟩
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hc0.trans_le h1)]
  let e₁ : C(Torus × Ioc (0 : ℝ) 1, ↥(SolidTorus.openPart \ P)) :=
    ⟨fun x => ⟨(x.1.1, ⟨((1 - (1 - c) * x.2 : ℝ) : ℂ) * x.1.2, mem_closedBall_zero_iff.2
        ((hcmem x.1 x.2).1.trans_le (hcmem x.1 x.2).2.2.le)⟩),
      (hcmem x.1 x.2).1.trans_lt (hcmem x.1 x.2).2.2, fun hP' => by
        have := hPr _ hP'
        rw [(hcmem x.1 x.2).1] at this
        linarith [(hcmem x.1 x.2).2.1]⟩, by fun_prop⟩
  have hdir : ∀ q : ↥(SolidTorus.openPart \ P), c ≤ ‖(q.1.2 : ℂ)‖ →
      ∃ x, e₁ x = q ∧ (x.2 : ℝ) * (1 - c) = 1 - ‖(q.1.2 : ℂ)‖ := fun q hq => by
    have hpos : 0 < ‖(q.1.2 : ℂ)‖ := hc0.trans_le hq
    refine ⟨((q.1.1, ⟨(q.1.2 : ℂ) / ‖(q.1.2 : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hpos.ne'])⟩),
      ⟨(1 - ‖(q.1.2 : ℂ)‖) / (1 - c), div_pos (sub_pos.2 q.2.1) (sub_pos.2 hc1),
        (div_le_one (sub_pos.2 hc1)).2 (by linarith)⟩), Subtype.ext (Prod.ext rfl (Subtype.ext ?_)),
      div_mul_cancel₀ _ (sub_pos.2 hc1).ne'⟩
    show ((1 - (1 - c) * ((1 - ‖(q.1.2 : ℂ)‖) / (1 - c)) : ℝ) : ℂ) *
      ((q.1.2 : ℂ) / ‖(q.1.2 : ℂ)‖) = q.1.2
    rw [mul_div_cancel₀ _ (sub_pos.2 hc1).ne', sub_sub_cancel,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
  have he₁ : IsClosedEmbedding e₁ := by
    have hi : Injective e₁ := fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      have h3 := congrArg Subtype.val h2
      have h4 : 1 - (1 - c) * (x.2 : ℝ) = 1 - (1 - c) * y.2 :=
        (hcmem x.1 x.2).1.symm.trans ((congrArg norm h3).trans (hcmem y.1 y.2).1)
      refine Prod.ext (Prod.ext h1 (Subtype.ext ?_)) (Subtype.ext
        (mul_left_cancel₀ (sub_pos.2 hc1).ne' (sub_right_inj.1 h4)))
      simp only [e₁, ContinuousMap.coe_mk] at h3
      rw [h4] at h3
      exact mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (hc0.trans_le (hcmem y.1 y.2).2.1).ne') h3
    let back : {q : ↥(SolidTorus.openPart \ P) // c ≤ ‖(q.1.2 : ℂ)‖} → Torus × Ioc (0 : ℝ) 1 :=
      fun q => ((q.1.1.1, ⟨(q.1.1.2 : ℂ) / ‖(q.1.1.2 : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (hc0.trans_le q.2).ne'])⟩),
        ⟨(1 - ‖(q.1.1.2 : ℂ)‖) / (1 - c), div_pos (sub_pos.2 q.1.2.1) (sub_pos.2 hc1),
          (div_le_one (sub_pos.2 hc1)).2 (by linarith [q.2])⟩)
    have hback : Continuous back := by
      refine Continuous.prodMk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
        (Continuous.subtype_mk (by fun_prop) _)
      refine Continuous.div (by fun_prop) (by fun_prop) fun q => ?_
      exact Complex.ofReal_ne_zero.2 (hc0.trans_le q.2).ne'
    let into : Torus × Ioc (0 : ℝ) 1 → {q : ↥(SolidTorus.openPart \ P) // c ≤ ‖(q.1.2 : ℂ)‖} :=
      fun x => ⟨e₁ x, (hcmem x.1 x.2).2.1.trans_eq (hcmem x.1 x.2).1.symm⟩
    have hbi : ∀ x, back (into x) = x := fun x => hi <| by
      refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
      show ((1 - (1 - c) * ((1 - ‖((e₁ x).1.2 : ℂ)‖) / (1 - c)) : ℝ) : ℂ) *
        (((e₁ x).1.2 : ℂ) / ‖((e₁ x).1.2 : ℂ)‖) = (e₁ x).1.2
      rw [mul_div_cancel₀ _ (sub_pos.2 hc1).ne', sub_sub_cancel,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hc0.trans_le (into x).2).ne')]
    refine ⟨IsEmbedding.subtypeVal.comp (.of_leftInverse (f := back) (g := into) hbi
      hback (e₁.continuous.subtype_mk _)), ?_⟩
    rw [show range e₁ = {q | c ≤ ‖(q.1.2 : ℂ)‖} from ?_]
    · exact isClosed_le continuous_const (by fun_prop)
    exact subset_antisymm (range_subset_iff.2 fun x => (into x).2)
      fun q hq => let ⟨x, hx, _⟩ := hdir q hq; ⟨x, hx⟩
  have ho₁ : IsOpen (e₁ '' {x | (x.2 : ℝ) < 1}) := by
    rw [show e₁ '' {x | (x.2 : ℝ) < 1} = {q | c < ‖(q.1.2 : ℂ)‖} from ?_]
    · exact isOpen_lt continuous_const (by fun_prop)
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      show c < _
      rw [show ‖((e₁ x).1.2 : ℂ)‖ = _ from (hcmem x.1 x.2).1]
      linarith [mul_lt_of_lt_one_right (sub_pos.2 hc1) hx]
    · intro hq
      obtain ⟨x, hx, hx2⟩ := hdir q (le_of_lt hq)
      refine ⟨x, show (x.2 : ℝ) < 1 from lt_of_not_ge fun h1 => ?_, hx⟩
      have hq' : c < ‖(q.1.2 : ℂ)‖ := hq
      linarith [mul_le_mul_of_nonneg_right h1 (sub_pos.2 hc1).le]
  -- the collar is injective into both sides
  let pr : C(U, Torus) := ⟨fun y => (hΦ.isEmbedding.toHomeomorph.symm y).1,
    continuous_fst.comp hΦ.isEmbedding.toHomeomorph.symm.continuous⟩
  have hΦsymm : ∀ y : U, Φ (hΦ.isEmbedding.toHomeomorph.symm y) = y.1 := fun y =>
    congrArg Subtype.val (hΦ.isEmbedding.toHomeomorph.apply_symm_apply y)
  let mid : C(Torus, U) :=
    ⟨fun p => ⟨Φ (p, zero), mem_range_self _⟩, (Φ.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hretr : (mid.comp pr).Homotopic (ContinuousMap.id U) := by
    refine ⟨{
      toFun := fun x => ⟨Φ ((hΦ.isEmbedding.toHomeomorph.symm x.2).1,
        ⟨(x.1 : ℝ) * ((hΦ.isEmbedding.toHomeomorph.symm x.2).2 : ℝ), abs_lt.1 ?_⟩),
          mem_range_self _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun y => Subtype.ext (congrArg Φ (Prod.ext rfl (Subtype.ext (by simp [zero]))))
      map_one_left := fun y => Subtype.ext
        (Eq.trans (congrArg Φ (Prod.ext (y := hΦ.isEmbedding.toHomeomorph.symm y) rfl
          (Subtype.ext (one_mul _)))) (hΦsymm y)) }⟩
    rw [abs_mul, abs_of_nonneg x.1.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) x.1.2.2).trans_lt (abs_lt.2 (hΦ.isEmbedding.toHomeomorph.symm x.2).2.2)
  have hprinj : ∀ y, Injective (FundamentalGroup.map pr y) := fun y =>
    fundamentalGroup_map_injective_of_comp (g := mid)
      (fundamentalGroup_map_injective_of_homotopic hretr.symm (fundamentalGroup_map_id_injective y))
  let jA : C(U, A) := ⟨Set.inclusion subset_union_right, continuous_inclusion _⟩
  let jB : C(U, B) := ⟨Set.inclusion subset_union_right, continuous_inclusion _⟩
  have hUA : ∀ y, Injective (FundamentalGroup.map jA y) := fun y => by
    refine fundamentalGroup_map_injective_of_comp (g := rA)
      (fundamentalGroup_map_injective_of_homotopic ?_
        (fundamentalGroup_map_injective_comp (g := hτ.torusInCompl) (f := pr) (hinj _) (hprinj y)))
    rw [show hτ.torusInCompl.comp pr = (rA.comp jA).comp (mid.comp pr) from
      ContinuousMap.ext fun y => Subtype.ext (hΦ0 _).symm]
    exact (ContinuousMap.Homotopic.refl (rA.comp jA)).comp hretr
  have hUB : ∀ y, Injective (FundamentalGroup.map jB y) := fun y => by
    let top : C(Torus, Torus × Ioc (0 : ℝ) 1) := ⟨fun p => (p, ⟨1, by norm_num⟩), by fun_prop⟩
    have htop : ∀ p, Injective (FundamentalGroup.map top p) := fun p =>
      fundamentalGroup_map_injective_of_comp (g := ⟨Prod.fst, continuous_fst⟩)
        (fundamentalGroup_map_id_injective p)
    refine fundamentalGroup_map_injective_of_comp (g := rB)
      (fundamentalGroup_map_injective_of_homotopic ?_
        (fundamentalGroup_map_injective_comp (g := e₁.comp top) (f := pr)
          (fundamentalGroup_map_injective_comp
            (hv.injective_fundamentalGroupMap_torusEnd he₁ ho₁ _) (htop _)) (hprinj y)))
    rw [show (e₁.comp top).comp pr = (rB.comp jB).comp (mid.comp pr) from
      ContinuousMap.ext fun y => Subtype.ext ?_]
    · exact (ContinuousMap.Homotopic.refl (rB.comp jB)).comp hretr
    set p := pr y
    have hco' : co (jB (mid p)) = (p.1, (p.2 : ℂ)) := hf.injective ((hco _).trans (by
      show f (p.1, ((rad zero : ℝ) : ℂ) * p.2) = _
      simp [rad, zero]))
    refine Prod.ext (congrArg Prod.fst hco').symm (Subtype.ext ?_)
    show ((1 - (1 - c) * 1 : ℝ) : ℂ) * p.2 = sq 1 (co (jB (mid p))).2
    rw [hco']
    simp [sq, Circle.norm_coe, max_eq_left hc1.le]
  -- van Kampen
  have hnice := exists_simplyConnected_nhds_of_manifoldInterior hM
  have hAo : IsOpen A := hCo.union hΦ.isOpen_range
  have hBo : IsOpen B := hQo.union hΦ.isOpen_range
  have incl_inj : ∀ {S S' V : Set ↥(tubeCore ρ)ᶜ} (h : S ⊆ V) (h' : S' ⊆ V) (e : S = S'),
      (∀ y, Injective (FundamentalGroup.map
        (⟨Set.inclusion h, continuous_inclusion h⟩ : C(S, V)) y)) → ∀ y,
      Injective (FundamentalGroup.map
        (⟨Set.inclusion h', continuous_inclusion h'⟩ : C(S', V)) y) := by
    rintro S _ V h h' rfl hyp
    exact hyp
  have hAinj : ∀ a : A, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, ↥(tubeCore ρ)ᶜ)) a) :=
    fundamentalGroup_map_injective_of_union hAo hBo hABu (fun x O => hnice x)
      (incl_inj subset_union_right inter_subset_left hAB.symm hUA)
      (incl_inj subset_union_right inter_subset_right hAB.symm hUB)
  have hBinj : ∀ b : B, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, ↥(tubeCore ρ)ᶜ)) b) :=
    fundamentalGroup_map_injective_of_union hBo hAo (by rw [union_comm, hABu]) (fun x O => hnice x)
      (incl_inj subset_union_right inter_subset_left (by rw [inter_comm, hAB]) hUB)
      (incl_inj subset_union_right inter_subset_right (by rw [inter_comm, hAB]) hUA)
  -- the pattern side is injective
  let jQ : C(Q, B) := ⟨Set.inclusion subset_union_left, continuous_inclusion _⟩
  have hQinj : ∀ y, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, ↥(tubeCore ρ)ᶜ)) y) := fun y => by
    refine fundamentalGroup_map_injective_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(B, ↥(tubeCore ρ)ᶜ))) (f := jQ) (hBinj _) ?_
    let eQs : C(Q, ↥(SolidTorus.openPart \ P)) := ⟨eQ.symm, eQ.symm.continuous⟩
    refine fundamentalGroup_map_injective_of_comp (g := rB)
      (fundamentalGroup_map_injective_of_homotopic (f := eQs) ?_
        (fundamentalGroup_map_injective_of_leftInverse (f := eQs) ⟨eQ, eQ.continuous⟩
          (ContinuousMap.ext fun y => eQ.apply_symm_apply y) y))
    have hcoQ : ∀ y : Q, co (jQ y) = ((eQs y).1.1, ((eQs y).1.2 : ℂ)) := fun y =>
      hf.injective ((hco _).trans (Eq.trans
        (congrArg (fun y : Q => (y.1 : SphereThree)) (eQ.apply_symm_apply y)).symm (hτf _)))
    have hok : ∀ x : unitInterval × Q, ∃ h : ‖sq x.1 ((eQs x.2).1.2 : ℂ)‖ < 1,
        (((eQs x.2).1.1, ⟨sq x.1 ((eQs x.2).1.2 : ℂ), mem_closedBall_zero_iff.2 h.le⟩) :
          SolidTorus) ∉ P := fun x => by
      refine hclamp ((eQs x.2).1.1, ((eQs x.2).1.2 : ℂ)) ?_ x.1 x.1.2 (Or.inr (eQs x.2).2.1)
      rintro ⟨p, hp, hpe⟩
      have h : p = (eQs x.2).1 := Prod.ext (Prod.ext_iff.1 hpe).1 (Subtype.ext (Prod.ext_iff.1 hpe).2)
      exact (eQs x.2).2.2 (h ▸ hp)
    refine ⟨{
      toFun := fun x => ⟨((eQs x.2).1.1, ⟨sq x.1 ((eQs x.2).1.2 : ℂ),
          mem_closedBall_zero_iff.2 (hok x).fst.le⟩), (hok x).fst, (hok x).snd⟩
      continuous_toFun := ((continuous_fst.comp (continuous_subtype_val.comp
          (eQs.continuous.comp continuous_snd))).prodMk
        ((hsqc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
            (eQs.continuous.comp continuous_snd)))))).subtype_mk _)).subtype_mk _
      map_zero_left := fun y => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [sq])))
      map_one_left := fun y => Subtype.ext (Prod.ext (congrArg Prod.fst (hcoQ y)).symm
        (Subtype.ext (show sq 1 _ = sq 1 _ by rw [hcoQ y]))) }⟩
  -- the companion side carries the group of the companion
  have hXA : ∀ y : knotExterior τ, (y : SphereThree) ∈ (tubeCore ρ)ᶜ := fun y h => by
    obtain ⟨q, hq, he⟩ := (hPcore _).1 h
    have := y.2
    simp only [tubeExterior, iUnion_const, mem_compl_iff] at this
    exact this ⟨q, hPo hq, he⟩
  have hjX : ∀ y : knotExterior τ, (⟨y.1, hXA y⟩ : ↥(tubeCore ρ)ᶜ) ∈ A := fun y => by
    by_cases hy : (y : SphereThree) ∈ range τ
    · obtain ⟨p, hp⟩ : (y : SphereThree) ∈ τ '' SolidTorus.boundary :=
        hτ.knotExterior_inter_range ▸ ⟨y.2, hy⟩
      obtain ⟨t, rfl⟩ := hp.1
      exact Or.inr ⟨(t, zero), Subtype.ext ((hΦ0 t).trans hp.2)⟩
    · exact Or.inl hy
  let jX : C(knotExterior τ, A) :=
    ⟨fun y => ⟨⟨y.1, hXA y⟩, hjX y⟩, (continuous_subtype_val.subtype_mk hXA).subtype_mk hjX⟩
  have hXinj : ∀ y, Injective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, ↥(tubeCore ρ)ᶜ)).comp jX) y) := fun y =>
    fundamentalGroup_map_injective_comp (hAinj _) (fundamentalGroup_map_injective_of_comp
      (g := rA) (hτ.bijective_map_knotExteriorToCompl y).1)
  -- the torus
  let g₀ : C(Torus, ↥(tubeCore ρ)ᶜ) := ⟨fun p => Φ (p, zero), Φ.continuous.comp (by fun_prop)⟩
  have hg₀ : IsEmbedding g₀ :=
    (g₀.continuous.isClosedEmbedding fun p q h => (Prod.ext_iff.1 (hΦ.injective h)).1).isEmbedding
  have hgT : range g₀ = T := subset_antisymm (range_subset_iff.2 hΦT) fun y ⟨p, hp⟩ =>
    ⟨p, Subtype.ext ((hΦ0 p).trans hp)⟩
  let eT : T ≃ₜ Torus := (hg₀.toHomeomorph.trans (Homeomorph.setCongr hgT)).symm
  have heT : ∀ y : T, Φ (eT y, zero) = y.1 := fun y =>
    congrArg Subtype.val (eT.symm_apply_apply y)
  have hTinc : IsIncompressibleTorus T := by
    refine ⟨⟨eT⟩, hM ▸ subset_univ _, ⟨_, hΦ.comp (eT.isOpenEmbedding.prodMap .id),
      fun y => heT y⟩, fun y => ?_⟩
    let eTc : C(T, Torus) := ⟨eT, eT.continuous⟩
    rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(T, ↥(tubeCore ρ)ᶜ)) =
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, ↥(tubeCore ρ)ᶜ)).comp (jA.comp mid)).comp eTc from
      ContinuousMap.ext fun y => (heT y).symm]
    refine fundamentalGroup_map_injective_comp ?_ (fundamentalGroup_map_injective_of_leftInverse
      (f := eTc) ⟨eT.symm, eT.symm.continuous⟩
      (ContinuousMap.ext fun y => eT.symm_apply_apply y) y)
    refine fundamentalGroup_map_injective_comp (hAinj _)
      (fundamentalGroup_map_injective_of_comp (g := rA) ?_)
    rw [show rA.comp (jA.comp mid) = hτ.torusInCompl from
      ContinuousMap.ext fun p => Subtype.ext (hΦ0 p)]
    exact hinj _
  have huniv : C ∪ T ∪ Q = univ := by
    rw [union_right_comm, hall, compl_union_self]
  have hMc : ConnectedSpace ↥(tubeCore ρ)ᶜ := by
    refine connectedSpace_iff_univ.2 (huniv ▸ ?_)
    have ha : IsPreconnected (C ∪ T) := hCc.isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure fun y hy => (hclos hy).1)
    have hb : IsPreconnected (Q ∪ T) := hQc.isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure fun y hy => (hclos hy).2)
    obtain ⟨y, hy⟩ : T.Nonempty := ⟨_, hΦT (1, 1)⟩
    refine ⟨⟨y, Or.inl (Or.inr hy)⟩, ?_⟩
    rw [show C ∪ T ∪ Q = (C ∪ T) ∪ (Q ∪ T) by ext; simp only [mem_union]; tauto]
    exact ha.union y (Or.inr hy) (Or.inr hy) hb
  -- the whole is not Seifert fibred
  have hnS : ¬IsSeifertFibred ↥(tubeCore ρ)ᶜ := by
    obtain ⟨σ, hσ, hσρ, hσU⟩ := hρ.exists_range_subset hopen (by
      rw [hPρ]; exact image_mono hPo)
    obtain ⟨e, he, ho, -, hrσ, -⟩ := hσ.exists_torusEnd
    let ψ : ↥(tubeCore σ)ᶜ ≃ₜ ↥(tubeCore ρ)ᶜ := Homeomorph.setCongr (congrArg compl hσρ)
    have hmem : ∀ x, ψ (e x) ∈ Q := fun x => hσU (hrσ x)
    let e' : C(Torus × Ioc (0 : ℝ) 1, Q) :=
      ⟨fun x => ⟨ψ (e x), hmem x⟩, (ψ.continuous.comp e.continuous).subtype_mk _⟩
    refine not_isSeifertFibred_of_hyperbolicPiece hM hQv ⟨Subtype.val, continuous_subtype_val⟩
      hQo.isOpenEmbedding_subtypeVal hQinj e' (ψ.isClosedEmbedding.comp he) ?_
    rw [show ((⟨Subtype.val, continuous_subtype_val⟩ : C(Q, ↥(tubeCore ρ)ᶜ)).comp e') ''
      {x | (x.2 : ℝ) < 1} = ψ '' (e '' {x | (x.2 : ℝ) < 1}) from (image_image ψ e _).symm]
    exact ψ.isOpenMap _ ho
  -- the whole is not hyperbolic
  have hnH : ¬IsHyperbolicThreeManifold ↥(tubeCore ρ)ᶜ := by
    rintro ⟨Γ, hΓ⟩
    obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
    have := hΓ.properlyDiscontinuous
    have := UpperHalfSpace3.simplyConnectedSpace
    have : IsCancelSMul Γ UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
    have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
    obtain ⟨y₀⟩ := (inferInstance : Nonempty (knotExterior τ))
    have := isPathConnected_iff_pathConnectedSpace.1 hτ.isPathConnected_compl_tubeCore
    let μ := FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x₀ (knotExteriorToCompl τ y₀))
    let ν : FundamentalGroup ↥(tubeCore τ)ᶜ x₀ →* FundamentalGroup (knotExterior τ) y₀ :=
      (MulEquiv.ofBijective _ (hτ.bijective_map_knotExteriorToCompl y₀)).symm.toMonoidHom.comp
        μ.toMonoidHom
    set y₁ := (⟨Subtype.val, continuous_subtype_val⟩ : C(A, ↥(tubeCore ρ)ᶜ)).comp jX y₀
    obtain ⟨p, hp⟩ := hq.surjective y₁
    let Θ := ((hq.fundamentalGroupToMulOpposite ⟨p, hp⟩).comp
      (FundamentalGroup.map ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, ↥(tubeCore ρ)ᶜ)).comp jX) y₀)).comp ν
    have hΘ : Injective Θ := (hq.fundamentalGroupToMulOpposite_injective _).comp
      ((hXinj y₀).comp
        (((MulEquiv.ofBijective _ (hτ.bijective_map_knotExteriorToCompl y₀)).symm.injective).comp
          μ.injective))
    have hne : (Θ z).unop ≠ 1 := fun h1 =>
      hz (hΘ ((MulOpposite.unop_injective (h1.trans MulOpposite.unop_one.symm)).trans
        (map_one Θ).symm))
    have hcomm := hΓ.commute_trans hMo (Θ g).unop (Θ z).unop (Θ h).unop hne
      (hzg.symm.map Θ).unop (hzh.symm.map Θ).unop
    exact hgh (hΘ (by rw [map_mul, map_mul]; exact hcomm.op.eq))
  -- the decomposition
  have hQh := hQv'.isHyperbolicThreeManifold
  obtain ⟨hmin, hpieces⟩ := isMinimalGeometricDecomposition_of_central_piece (fun _ : Unit => T) (fun _ => Q) C (fun _ => hTinc)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hQo) (fun _ => hQc)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hCo hCc (fun _ => hCQ)
    (by rw [iUnion_const, iUnion_const]; exact hall) (fun _ => hclos)
    (fun _ => huniv ▸ isOpen_univ) hCS (fun _ => hQh)
    fun J hJ => by
      obtain ⟨⟨⟩, hJ⟩ := hJ
      rw [show C ∪ ⋃ i ∈ J, (T ∪ Q) = univ by
        rw [biUnion_const ⟨_, hJ⟩, ← union_assoc, huniv]]
      refine ⟨fun h => hnS (h.of_homeomorph (Homeomorph.Set.univ _)), fun h => hnH ?_⟩
      exact h.congr (((manifoldInteriorHomeomorph 3 (Homeomorph.Set.univ ↥(tubeCore ρ)ᶜ)).trans
        (Homeomorph.setCongr hM)).trans (Homeomorph.Set.univ _))
  rw [range_const] at hmin hpieces
  rw [range_const] at hpieces
  exact ⟨T, C, Q, hmin, hpieces, hCS, hQv.not_isSeifertFibred, hQv'⟩

/-- The volume along the geometric decomposition of a satellite is that of its pattern. -/
theorem hasJSJVolume_satellite (hτ : IsTube τ) {P : Set SolidTorus} (hP : IsClosed P)
    (hPo : P ⊆ SolidTorus.openPart) (hρ : IsTube ρ) (hPρ : tubeCore ρ = τ '' P) {v : ℝ}
    (hv : HasHyperbolicVolume ↥(SolidTorus.openPart \ P) v)
    (hS : IsSeifertFibred ↥(tubeCore τ)ᶜ)
    (hinj : ∀ p, Injective (FundamentalGroup.map hτ.torusInCompl p)) {x₀ : ↥(tubeCore τ)ᶜ}
    {z g h : FundamentalGroup ↥(tubeCore τ)ᶜ x₀} (hz : z ≠ 1) (hzg : Commute z g)
    (hzh : Commute z h) (hgh : ¬Commute g h) : HasJSJVolume ↥(tubeCore ρ)ᶜ v := by
  classical
  obtain ⟨T, C, Q, hmin, hpieces, hC, hQ, hQv⟩ :=
    hτ.exists_isMinimalGeometricDecomposition_satellite hP hPo hρ hPρ hv hS hinj hz hzg hzh hgh
  have hne : C ≠ Q := fun h => hQ (h ▸ hC)
  refine ⟨{T}, hmin, {C, Q}, fun R => if R = Q then v else 0, by simp [hpieces], ?_, ?_, ?_⟩
  · exact fun R _ hR => if_neg (fun h : R = Q => hQ (h ▸ hR))
  · intro R hR hns
    obtain rfl : R = Q := (Finset.mem_insert.1 hR).elim (fun h => absurd hC (h ▸ hns))
      Finset.mem_singleton.1
    simpa using hQv
  · simp [Finset.sum_pair hne, hne]

end IsTube

end Canon

end
