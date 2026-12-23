import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscFilling
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Surfaces whose complementary faces are planes

If every face of a closed subset of a closed oriented surface is a smooth plane, and likewise for
a second surface, an orientation-preserving embedding of a neighbourhood of the first subset that
carries it onto the second one pairs the faces: near the end of each plane it is a map of an
exterior of a disc, proper at infinity. Such a map agrees near infinity with a diffeomorphism of
the plane, so the embedding extends to an orientation-preserving diffeomorphism of the surfaces.

## Main result

* `Canon.exists_diffeomorph_eqOn_of_planeFaces`.
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Manifold Topology ContDiff

namespace Canon

/-- The exterior of a disc in the plane is preconnected. -/
theorem isPreconnected_norm_gt (r : ℝ) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖} := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [eq_univ_of_forall fun z : EuclideanSpace ℝ (Fin 2) =>
      show z ∈ {z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖} from hr.trans_le (norm_nonneg z)]
    exact isPreconnected_univ
  have h := (isPreconnected_Ioi (a := r)).prod (isPreconnected_sphere
    (by rw [← finrank_eq_rank]; simp : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2))) 0 1)
  refine (congrArg IsPreconnected ?_).mp (h.image _ continuous_smul.continuousOn)
  ext z
  constructor
  · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    show r < ‖s • u‖
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs]
    exact hs.trans_le (le_abs_self s)
  · intro hz
    have hz0 : 0 < ‖z‖ := hr.trans_lt hz
    exact ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, by simp [norm_smul, hz0.ne']⟩,
      by simp [smul_smul, hz0.ne']⟩

/-- An open map of an exterior of a disc that is proper at infinity covers an exterior of a disc,
and the whole plane if it is defined on the whole plane. -/
theorem exists_norm_gt_subset_image {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hg : ∀ z, r < ‖z‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g z)
    (htop : Tendsto g (cocompact _) (cocompact _)) :
    ∃ R, {w | R < ‖w‖} ⊆ g '' {z | r < ‖z‖} ∧ (r < 0 → g '' {z | r < ‖z‖} = univ) := by
  obtain ⟨r₁, hr₁, hr₀⟩ : ∃ r₁, r < r₁ ∧ (r < 0 → r₁ < 0) := by
    rcases lt_or_ge r 0 with h | h
    · exact ⟨r / 2, by linarith, fun _ => by linarith⟩
    · exact ⟨r + 1, by linarith, fun h' => absurd h' (not_lt.2 h)⟩
  set T := g '' {z | r₁ < ‖z‖}
  have hmem : ∀ z, r₁ ≤ ‖z‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g z := fun z hz =>
    hg z (hr₁.trans_le hz)
  have hT : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨Φ, hzΦ, he⟩ := hmem z hz.le
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      ((isOpen_lt continuous_const continuous_norm).inter Φ.open_source) inter_subset_right
      ).mem_nhds ⟨z, ⟨hz, hzΦ⟩, (he hzΦ).symm⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, he hy.2⟩
  have hsphere : IsCompact (g '' sphere 0 r₁) := (isCompact_sphere _ _).image_of_continuousOn
    fun z hz => (hmem z
      (mem_sphere_zero_iff_norm.1 hz).ge).contMDiffAt.continuousAt.continuousWithinAt
  have hclosure : closure T \ g '' sphere 0 r₁ ⊆ T := by
    rintro w ⟨hw, hws⟩
    obtain ⟨s, hs, hsg⟩ : ∃ s, IsCompact s ∧ ∀ z ∉ s, ‖w‖ + 1 < ‖g z‖ := by
      obtain ⟨s, hs, hsub⟩ := mem_cocompact.1
        (htop ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (‖w‖ + 1)).compl_mem_cocompact))
      exact ⟨s, hs, fun z hz => by simpa using hsub hz⟩
    have hK : IsCompact (g '' (s ∩ {z | r₁ ≤ ‖z‖})) :=
      (hs.inter_right (isClosed_le continuous_const continuous_norm)).image_of_continuousOn
        fun z hz => (hmem z hz.2).contMDiffAt.continuousAt.continuousWithinAt
    have hwK : w ∈ g '' (s ∩ {z | r₁ ≤ ‖z‖}) := by
      by_contra hwK
      obtain ⟨-, ⟨hbK, hball⟩, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hw _
        (inter_mem (hK.isClosed.isOpen_compl.mem_nhds hwK) (ball_mem_nhds w one_pos))
      have hzs : z ∉ s := fun h => hbK ⟨z, ⟨h, (le_of_lt (show r₁ < ‖z‖ from hz))⟩, rfl⟩
      have h1 := hsg z hzs
      rw [mem_ball, dist_eq_norm] at hball
      linarith [norm_le_norm_add_norm_sub' (g z) w]
    obtain ⟨z, ⟨-, hz⟩, rfl⟩ := hwK
    rcases (show r₁ ≤ ‖z‖ from hz).lt_or_eq with h | h
    · exact ⟨z, h, rfl⟩
    · exact absurd ⟨z, mem_sphere_zero_iff_norm.2 h.symm, rfl⟩ hws
  obtain ⟨b, hb⟩ := hsphere.isBounded.subset_closedBall 0
  have key : ∀ X : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected X →
      (∃ R, {w | R < ‖w‖} ⊆ X) → Disjoint X (g '' sphere 0 r₁) → X ⊆ T := by
    rintro X hX ⟨R, hR⟩ hd
    refine hX.subset_of_closure_inter_subset hT ?_ fun w hw =>
      hclosure ⟨hw.1, fun h => hd.notMem_of_mem_left hw.2 h⟩
    obtain ⟨z, hz, hz'⟩ := ((htop.eventually ((isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin 2)) R).compl_mem_cocompact)).and ((isCompact_closedBall
        (0 : EuclideanSpace ℝ (Fin 2)) r₁).compl_mem_cocompact)).exists
    simp only [mem_closedBall, dist_zero_right, not_le] at hz hz'
    exact ⟨g z, hR hz, z, hz', rfl⟩
  have hsub : T ⊆ g '' {z | r < ‖z‖} :=
    image_mono fun z hz => hr₁.trans (show r₁ < ‖z‖ from hz)
  refine ⟨b, (key _ (isPreconnected_norm_gt b) ⟨b, subset_rfl⟩ ?_).trans hsub, fun hr => ?_⟩
  · exact Set.disjoint_left.2 fun w hw hws => by
      have := hb hws
      rw [mem_closedBall, dist_zero_right] at this
      exact absurd hw (not_lt.2 this)
  · refine eq_univ_of_univ_subset ((key univ isPreconnected_univ ⟨0, subset_univ _⟩ ?_).trans hsub)
    rw [sphere_eq_empty_of_neg (hr₀ hr), image_empty]
    exact disjoint_empty _

variable {S S' : ClosedOrientedManifold 2}

/-- The end of a plane face of a closed set tends to that set. -/
theorem eventually_mem_of_planeFace {A W : Set S.carrier} (hA : IsClosed A)
    {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {x : S.carrier} (hinj : Injective φ)
    (hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ) (hrange : range φ = connectedComponentIn Aᶜ x)
    (hW : IsOpen W) (hAW : A ⊆ W) : ∀ᶠ z in cocompact _, φ z ∈ W := by
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hclosed : IsClosed (range φ ∪ A) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    simp only [compl_union, mem_inter_iff, mem_compl_iff] at hy
    refine mem_of_superset ((hA.isOpen_compl.connectedComponentIn (x := y)).mem_nhds
      (mem_connectedComponentIn hy.2)) fun z hz => ?_
    refine fun h => h.elim (fun hzφ => hy.1 ?_) (connectedComponentIn_subset _ _ hz)
    rw [hrange] at hzφ ⊢
    rw [connectedComponentIn_eq hzφ, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy.2
  have hc : IsCompact ((range φ ∪ A) ∩ Wᶜ) := (hclosed.inter hW.isClosed_compl).isCompact
  refine mem_cocompact.2 ⟨φ ⁻¹' ((range φ ∪ A) ∩ Wᶜ),
    (hφ.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).isInducing.isCompact_preimage' hc
      fun y hy => hy.1.resolve_right fun h => hy.2 (hAW h), fun z hz => ?_⟩
  exact not_not.1 fun h => hz ⟨.inl ⟨z, rfl⟩, h⟩

/-- An orientation-preserving embedding of a neighbourhood of a closed set, all faces of which
are planes, onto a neighbourhood of another such set extends to an orientation-preserving
diffeomorphism. -/
theorem exists_diffeomorph_eqOn_of_planeFaces {A : Set S.carrier} {A' : Set S'.carrier}
    (hA : IsClosed A) (hA' : IsClosed A')
    (hface : ∀ x ∉ A, ∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, Injective φ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ range φ = connectedComponentIn Aᶜ x)
    (hface' : ∀ x ∉ A', ∃ φ : EuclideanSpace ℝ (Fin 2) → S'.carrier, Injective φ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ range φ = connectedComponentIn A'ᶜ x)
    (hmeet : ∀ x : S'.carrier, ∃ a ∈ A', a ∈ connectedComponent x)
    {O : Set S.carrier} (hO : IsOpen O) (hAO : A ⊆ O) {Φ : S.carrier → S'.carrier}
    (hΦ : ContMDiffOn (𝓡 2) (𝓡 2) ∞ Φ O) (hinj : InjOn Φ O)
    (hor : ∀ x ∈ O, PreservesOrientationAt S.orientation S'.orientation Φ x)
    (himage : Φ '' A = A') :
    ∃ Ψ : Diffeomorph (𝓡 2) (𝓡 2) S.carrier S'.carrier ∞,
      IsOrientationPreserving S.orientation S'.orientation Ψ ∧ EqOn Ψ Φ A := by
  classical
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : LocallyConnectedSpace S'.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S'.carrier
  let face : S.carrier → Set S.carrier := connectedComponentIn Aᶜ
  let face' : S'.carrier → Set S'.carrier := connectedComponentIn A'ᶜ
  choose φ₀ hφi hφd hφr using hface
  choose φ₀' hφi' hφd' hφr' using hface'
  -- one parametrisation for each face
  let 𝓕 : Type := {C : Set S.carrier // ∃ x ∉ A, face x = C}
  let 𝓕' : Type := {C : Set S'.carrier // ∃ x ∉ A', face' x = C}
  choose rep hrep hrepC using fun C : 𝓕 => C.2
  choose rep' hrep' hrepC' using fun C : 𝓕' => C.2
  let φ : 𝓕 → EuclideanSpace ℝ (Fin 2) → S.carrier := fun C => φ₀ (rep C) (hrep C)
  let φ' : 𝓕' → EuclideanSpace ℝ (Fin 2) → S'.carrier := fun C => φ₀' (rep' C) (hrep' C)
  have hφC : ∀ C : 𝓕, range (φ C) = C.1 := fun C => (hφr _ _).trans (hrepC C)
  have hφC' : ∀ C : 𝓕', range (φ' C) = C.1 := fun C => (hφr' _ _).trans (hrepC' C)
  have hsubA : ∀ C : 𝓕, ∀ y ∈ C.1, y ∉ A := fun C y hy =>
    connectedComponentIn_subset _ _ ((hrepC C).symm ▸ hy : y ∈ face (rep C))
  have huniq : ∀ (C : 𝓕) y, y ∈ C.1 → face y = C.1 := fun C y hy =>
    (hrepC C) ▸ (connectedComponentIn_eq ((hrepC C).symm ▸ hy : y ∈ face (rep C))).symm
  have huniq' : ∀ (C : 𝓕') y, y ∈ C.1 → face' y = C.1 := fun C y hy =>
    (hrepC' C) ▸ (connectedComponentIn_eq ((hrepC' C).symm ▸ hy : y ∈ face' (rep' C))).symm
  -- the finitely many faces that leave the neighbourhood
  have hfin : {C : 𝓕 | ¬ C.1 ⊆ O}.Finite := by
    obtain ⟨t, ht⟩ := hO.isClosed_compl.isCompact.elim_finite_subcover (fun C : 𝓕 => C.1)
      (fun C => hrepC C ▸ hA.isOpen_compl.connectedComponentIn)
      (fun y hy => mem_iUnion.2 ⟨⟨face y, y, fun h => hy (hAO h), rfl⟩,
        mem_connectedComponentIn fun h => hy (hAO h)⟩)
    refine t.finite_toSet.subset fun C hC => ?_
    obtain ⟨y, hy, hyO⟩ := not_subset.1 hC
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 (ht hyO)
    rwa [show C = D from Subtype.ext ((huniq C y hy).symm.trans (huniq D y hyD))]
  have hr : ∀ C : 𝓕, ∃ r : ℝ, (∀ z, r < ‖z‖ → φ C z ∈ O) ∧ (C.1 ⊆ O → r < 0) := fun C => by
    by_cases hC : C.1 ⊆ O
    · exact ⟨-1, fun z _ => hC (hφC C ▸ mem_range_self z), fun _ => by norm_num⟩
    obtain ⟨r, hr⟩ := (hasBasis_cocompact.eventually_iff.1
      (eventually_mem_of_planeFace hA (hφi _ _) (hφd _ _) (hφr (rep C) (hrep C)) hO hAO))
    obtain ⟨b, hb⟩ := hr.1.isBounded.subset_closedBall 0
    refine ⟨b, fun z hz => hr.2 fun h => ?_, fun h => absurd h hC⟩
    have := hb h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  choose r hrO hr0 using hr
  have hend : ∀ C : 𝓕, ∃ z, r C < ‖z‖ := fun C => by
    obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin 2)) (r C)
    exact ⟨z, hz⟩
  have hΦA : ∀ x ∈ O, Φ x ∈ A' → x ∈ A := fun x hx h => by
    rw [← himage] at h
    obtain ⟨a, ha, hax⟩ := h
    exact hinj (hAO ha) hx hax ▸ ha
  have hloc : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Φ x := fun x hx =>
    have : Nonempty S.carrier := ⟨x⟩
    isLocalDiffeomorphAt_of_injOn hO hΦ hinj (fun y hy => (hor y hy).bijective) hx
  -- the face into which each end is carried
  have htarget : ∀ C : 𝓕, ∃ C' : 𝓕', ∀ z, r C < ‖z‖ → Φ (φ C z) ∈ C'.1 := fun C => by
    obtain ⟨z₀, hz₀⟩ := hend C
    have hnot : Φ (φ C z₀) ∉ A' := fun h =>
      hsubA C _ (hφC C ▸ mem_range_self z₀) (hΦA _ (hrO C z₀ hz₀) h)
    refine ⟨⟨face' _, _, hnot, rfl⟩, fun z hz => ?_⟩
    have hpre : IsPreconnected (Φ '' (φ C '' {z | r C < ‖z‖})) :=
      ((isPreconnected_norm_gt _).image _ (hφd _ _).contMDiff.continuous.continuousOn).image _
        (hΦ.continuousOn.mono (image_subset_iff.2 fun z hz => hrO C z hz))
    refine hpre.subset_connectedComponentIn ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩ ?_ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ h
    exact hsubA C _ (hφC C ▸ mem_range_self w) (hΦA _ (hrO C w hw) h)
  choose tgt htgt using htarget
  let g : 𝓕 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun C z =>
    invFun (φ' (tgt C)) (Φ (φ C z))
  have hgeq : ∀ C z, r C < ‖z‖ → φ' (tgt C) (g C z) = Φ (φ C z) := fun C z hz =>
    invFun_eq (hφC' (tgt C) ▸ htgt C z hz : Φ (φ C z) ∈ range (φ' (tgt C)))
  have hgd : ∀ C z, r C < ‖z‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (g C) z := fun C z hz => by
    have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Φ ∘ φ C) z :=
      (hφd _ _ z).comp (K := 𝓡 2) (P := S'.carrier) (hloc _ (hrO C z hz))
    refine IsLocalDiffeomorphAt.of_comp (f := φ' (tgt C)) (hφd' _ _ _) ?_
      (h1.congr_of_eventuallyEq ?_)
    · have hc := ((hφd' _ (hrep' (tgt C))).isLocalHomeomorph.isOpenEmbedding_of_injective
        (hφi' _ _)).isInducing
      refine hc.continuousAt_iff.2 (h1.contMDiffAt.continuousAt.congr ?_)
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      exact (hgeq C y hy).symm
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      exact hgeq C y hy
  have hginj : ∀ C, InjOn (g C) {z | r C < ‖z‖} := fun C z hz w hw h => by
    refine hφi _ _ (hinj (hrO C z hz) (hrO C w hw) ?_)
    rw [← hgeq C z hz, ← hgeq C w hw, h]
  have hgtop : ∀ C, Tendsto (g C) (cocompact _) (cocompact _) := fun C => by
    refine hasBasis_cocompact.tendsto_right_iff.2 fun s hs => ?_
    obtain ⟨L, hL, hAL, hLO⟩ := exists_compact_between hA.isCompact hO hAO
    set B := L ∩ Φ ⁻¹' (φ' (tgt C) '' s)
    have hB : IsClosed B := (hΦ.continuousOn.mono hLO).preimage_isClosed_of_isClosed hL.isClosed
      (hs.image (hφd' _ _).contMDiff.continuous).isClosed
    have hAB : A ⊆ interior L ∩ Bᶜ := fun a ha => ⟨hAL ha, fun h => by
      obtain ⟨-, w, -, hw⟩ := h
      have : Φ a ∈ A' := himage ▸ mem_image_of_mem Φ ha
      rw [← hw] at this
      exact connectedComponentIn_subset A'ᶜ _
        ((hφr' (rep' (tgt C)) (hrep' (tgt C))) ▸ mem_range_self w) this⟩
    filter_upwards [eventually_mem_of_planeFace hA (hφi _ _) (hφd _ _)
      (hφr (rep C) (hrep C)) (isOpen_interior.inter hB.isOpen_compl) hAB,
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r C)).compl_mem_cocompact] with z hz hz'
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz'
    exact fun h => hz.2 ⟨interior_subset hz.1, g C z, h, hgeq C z hz'⟩
  -- extensions over the faces
  have hext : ∀ C : 𝓕, ∃ (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      r C ≤ R ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ h ∧ Bijective h ∧
        (∀ z, R < ‖z‖ → h z = g C z) ∧ (C.1 ⊆ O → R < 0) := fun C => by
    by_cases hC : C.1 ⊆ O
    · have hall : ∀ z : EuclideanSpace ℝ (Fin 2), r C < ‖z‖ := fun z =>
        (hr0 C hC).trans_le (norm_nonneg z)
      refine ⟨g C, r C, le_rfl, fun z => hgd C z (hall z),
        ⟨fun z w => hginj C (hall z) (hall w), fun w => ?_⟩, fun z _ => rfl, hr0 C⟩
      obtain ⟨-, -, huniv⟩ := exists_norm_gt_subset_image (hgd C) (hgtop C)
      obtain ⟨z, -, hz⟩ : w ∈ g C '' {z | r C < ‖z‖} := (huniv (hr0 C hC)).symm ▸ mem_univ w
      exact ⟨z, hz⟩
    · obtain ⟨h, R, hR, hh⟩ := exists_diffeomorph_eqOn_exterior (hgd C) (hginj C) (hgtop C)
      exact ⟨h, R, hR, h.isLocalDiffeomorph, h.bijective, hh, fun hC' => absurd hC' hC⟩
  choose h R hRr hhd hhb hheq hR0 using hext
  let Ψ : S.carrier → S'.carrier := fun x => if hx : x ∈ A then Φ x else
    let C : 𝓕 := ⟨face x, x, hx, rfl⟩
    φ' (tgt C) (h C (invFun (φ C) x))
  have hΨφ : ∀ C z, Ψ (φ C z) = φ' (tgt C) (h C z) := fun C z => by
    have hy : φ C z ∈ C.1 := hφC C ▸ mem_range_self z
    have he : (⟨face (φ C z), _, hsubA C _ hy, rfl⟩ : 𝓕) = C := Subtype.ext (huniq C _ hy)
    simp only [Ψ, dif_neg (hsubA C _ hy), he]
    exact congrArg (fun w => φ' (tgt C) (h C w)) (leftInverse_invFun (hφi _ _) z)
  have hface : ∀ x ∉ A, ∃ C z, φ C z = x := fun x hx =>
    ⟨⟨face x, x, hx, rfl⟩, mem_range.1 (hφC ⟨face x, x, hx, rfl⟩ ▸ mem_connectedComponentIn hx :
      x ∈ range (φ ⟨face x, x, hx, rfl⟩))⟩
  -- near the first set the extension is the given map
  set O₂ := O \ ⋃ C ∈ {C : 𝓕 | ¬C.1 ⊆ O}, φ C '' closedBall 0 (R C)
  have hO₂ : IsOpen O₂ := hO.sdiff (hfin.isClosed_biUnion fun C _ =>
    ((isCompact_closedBall _ _).image (hφd _ _).contMDiff.continuous).isClosed)
  have hAO₂ : A ⊆ O₂ := fun a ha => ⟨hAO ha, fun hu => by
    obtain ⟨C, -, w, -, hw⟩ := mem_iUnion₂.1 hu
    exact hsubA C _ (hφC C ▸ mem_range_self w) (hw ▸ ha)⟩
  have hfar : ∀ C z, φ C z ∈ O₂ → R C < ‖z‖ := fun C z hz => by
    by_cases hC : C.1 ⊆ O
    · exact (hR0 C hC).trans_le (norm_nonneg z)
    · exact not_le.1 fun hle => hz.2
        (mem_iUnion₂.2 ⟨C, hC, z, mem_closedBall_zero_iff.2 hle, rfl⟩)
  have hΨO : EqOn Ψ Φ O₂ := fun x hx => by
    by_cases hxA : x ∈ A
    · exact dif_pos hxA
    obtain ⟨C, z, rfl⟩ := hface x hxA
    rw [hΨφ, hheq C z (hfar C z hx)]
    exact hgeq C z ((hRr C).trans_lt (hfar C z hx))
  have hΨA : ∀ x ∈ A, Ψ x ∈ A' := fun x hx => by
    rw [hΨO (hAO₂ hx)]; exact himage ▸ mem_image_of_mem Φ hx
  have hΨnot : ∀ C z, Ψ (φ C z) ∉ A' := fun C z hmem => by
    rw [hΨφ] at hmem
    exact connectedComponentIn_subset A'ᶜ _
      ((hφr' (rep' (tgt C)) (hrep' (tgt C))) ▸ mem_range_self (h C z)) hmem
  have hΨld : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Ψ := fun x => by
    by_cases hxA : x ∈ A
    · exact (hloc x (hAO hxA)).congr_of_eventuallyEq
        (hΨO.eventuallyEq_of_mem (hO₂.mem_nhds (hAO₂ hxA)))
    obtain ⟨C, z, rfl⟩ := hface x hxA
    refine IsLocalDiffeomorphAt.of_comp_right (f := φ C) (hφd _ _ z)
      (((hhd C z).comp (K := 𝓡 2) (P := S'.carrier) (hφd' _ _ (h C z))).congr_of_eventuallyEq
        (.of_forall fun w => hΨφ C w))
  have hinjective : Injective Ψ := fun x y hxy => by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [hΨO (hAO₂ hx), hΨO (hAO₂ hy)] at hxy
      exact hinj (hAO hx) (hAO hy) hxy
    · obtain ⟨C, z, rfl⟩ := hface y hy
      exact absurd (hxy ▸ hΨA x hx) (hΨnot C z)
    · obtain ⟨C, z, rfl⟩ := hface x hx
      exact absurd (hxy.symm ▸ hΨA y hy) (hΨnot C z)
    obtain ⟨C, z, rfl⟩ := hface x hx
    obtain ⟨D, w, rfl⟩ := hface y hy
    rw [hΨφ, hΨφ] at hxy
    have htt : tgt C = tgt D := Subtype.ext <|
      (huniq' (tgt C) _ (hφC' (tgt C) ▸ mem_range_self (h C z))).symm.trans
        (hxy.symm ▸ huniq' (tgt D) _ (hφC' (tgt D) ▸ mem_range_self (h D w)))
    -- the two ends cover a common exterior, so they meet
    obtain ⟨a, ha, -⟩ := exists_norm_gt_subset_image (hgd C) (hgtop C)
    obtain ⟨b, hb, -⟩ := exists_norm_gt_subset_image (hgd D) (hgtop D)
    obtain ⟨u, hu⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin 2)) (max a b)
    obtain ⟨u₁, hu₁, hg₁⟩ := ha (show a < ‖u‖ from (le_max_left _ _).trans_lt hu)
    obtain ⟨u₂, hu₂, hg₂⟩ := hb (show b < ‖u‖ from (le_max_right _ _).trans_lt hu)
    have hmeetCD : φ C u₁ = φ D u₂ := hinj (hrO C u₁ hu₁) (hrO D u₂ hu₂) <| by
      rw [← hgeq C u₁ hu₁, ← hgeq D u₂ hu₂, hg₁, hg₂, htt]
    obtain rfl : C = D := Subtype.ext <| (huniq C _ (hφC C ▸ mem_range_self u₁)).symm.trans
      (hmeetCD ▸ huniq D _ (hφC D ▸ mem_range_self u₂))
    exact congrArg (φ C) ((hhb C).1 (hφi' _ _ hxy))
  have hsurjective : Surjective Ψ := fun y => by
    by_cases hy : y ∈ A'
    · obtain ⟨a, ha, rfl⟩ := himage.symm ▸ hy
      exact ⟨a, hΨO (hAO₂ ha)⟩
    have hopen : IsOpen (Φ '' O₂) := isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨x, hx, rfl⟩
      have : Nonempty S.carrier := ⟨x⟩
      rw [← (map_nhds_and_contMDiffAt_invFunOn hO hΦ hinj hx.1 (hor x hx.1).bijective).1]
      exact image_mem_map (hO₂.mem_nhds hx)
    obtain ⟨p, hp, hpO⟩ : ∃ p ∈ face' y, p ∈ Φ '' O₂ := by
      by_contra! hno
      obtain ⟨a, ha, hay⟩ := hmeet y
      have hclosed : IsClosed (face' y) := by
        rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro q hq
        by_cases hqA : q ∈ A'
        · exact mem_of_superset (hopen.mem_nhds (image_mono hAO₂ (himage.symm ▸ hqA)))
            fun w hw hwy => hno w hwy hw
        · refine mem_of_superset ((hA'.isOpen_compl.connectedComponentIn (x := q)).mem_nhds
            (mem_connectedComponentIn hqA)) fun w hw hwy => hq ?_
          show q ∈ connectedComponentIn A'ᶜ y
          rw [connectedComponentIn_eq hwy, ← connectedComponentIn_eq hw]
          exact mem_connectedComponentIn hqA
      exact connectedComponentIn_subset A'ᶜ y
        ((IsClopen.connectedComponent_subset ⟨hclosed, hA'.isOpen_compl.connectedComponentIn⟩
          (mem_connectedComponentIn hy)) hay) ha
    obtain ⟨x, hx, rfl⟩ := hpO
    have hxA : x ∉ A := fun h => connectedComponentIn_subset A'ᶜ y hp
      (himage ▸ mem_image_of_mem Φ h)
    obtain ⟨C, z, rfl⟩ := hface x hxA
    have hC' : tgt C = ⟨face' y, y, hy, rfl⟩ := Subtype.ext <|
      (huniq' (tgt C) _ (htgt C z ((hRr C).trans_lt (hfar C z hx)))).symm.trans
        (connectedComponentIn_eq hp).symm
    obtain ⟨w, hw⟩ : y ∈ range (φ' (tgt C)) := by
      rw [hφC', hC']
      exact mem_connectedComponentIn hy
    obtain ⟨z', rfl⟩ := (hhb C).2 w
    exact ⟨φ C z', (hΨφ C z').trans hw⟩
  refine ⟨hΨld.diffeomorphOfBijective ⟨hinjective, hsurjective⟩, fun x => ?_,
    fun a ha => hΨO (hAO₂ ha)⟩
  show PreservesOrientationAt S.orientation S'.orientation Ψ x
  have hnear : ∀ y ∈ O₂, PreservesOrientationAt S.orientation S'.orientation Ψ y := fun y hy =>
    (hor y hy.1).congr (hΨO.eventuallyEq_of_mem (hO₂.mem_nhds hy))
  by_cases hxA : x ∈ A
  · exact hnear x (hAO₂ hxA)
  obtain ⟨C, z, rfl⟩ := hface x hxA
  obtain ⟨z₀, hz₀⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin 2)) (R C)
  have hz₀' : φ C z₀ ∈ O₂ := by
    refine ⟨hrO C z₀ ((hRr C).trans_lt hz₀), fun hu => ?_⟩
    obtain ⟨D, -, w, hw, hDw⟩ := mem_iUnion₂.1 hu
    obtain rfl : C = D := Subtype.ext <| (huniq C _ (hφC C ▸ mem_range_self z₀)).symm.trans
      (hDw ▸ huniq D _ (hφC D ▸ mem_range_self w))
    obtain rfl : w = z₀ := hφi _ _ hDw
    exact absurd (mem_closedBall_zero_iff.1 hw) (not_le.2 hz₀)
  exact (hnear _ hz₀').of_isPreconnected
    (isPreconnected_range (hφd _ _).contMDiff.continuous)
    (fun y _ => (hΨld y).contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential (hΨld y) (by simp)) (mem_range_self z₀) (mem_range_self z)

end Canon

end
