import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.ReplaceCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CrossingCoords
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Groove

/-!
# Bands of curves crossing the rims of slabs once

Let slabs cut a side of a collared surface into balls, and let disjoint curves of the surface each
cross one middle rim once and miss the others. Then the curves are the cores of disjoint bands,
and the slab of each crossed rim may be traded for one whose rim band is made, where it meets the
band of the curve, of the fibres of that band. If the middle rims left the surface connected,
the complement of the new slabs is one ball.

## Main results

* `Canon.SurgeryDiagram.exists_crossingBands`.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon.SurgeryDiagram

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- A point of the circle as a point of the plane of the slabs. -/
private def planePoint (z : Circle) : E2 := Complex.orthonormalBasisOneI.repr (z : ℂ)

private theorem norm_planePoint (z : Circle) : ‖planePoint z‖ = 1 := by
  rw [planePoint, LinearIsometryEquiv.norm_map, Circle.norm_coe]

private theorem continuous_planePoint : Continuous planePoint :=
  Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val

private theorem injective_planePoint : Injective planePoint := fun _ _ h =>
  Subtype.ext (Complex.orthonormalBasisOneI.repr.injective h)

private theorem exists_planeAngle : ∃ f : E2 → Circle, ContinuousOn f (sphere (0 : E2) 1) ∧
    (∀ z, f (planePoint z) = z) ∧ ∀ u ∈ sphere (0 : E2) 1, planePoint (f u) = u := by
  classical
  have hmem : ∀ u : sphere (0 : E2) 1, Complex.orthonormalBasisOneI.repr.symm (u : E2) ∈
      Submonoid.unitSphere ℂ := fun u => by
    rw [Submonoid.unitSphere]
    exact mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 u.2))
  let g : sphere (0 : E2) 1 → Circle := fun u => ⟨_, hmem u⟩
  refine ⟨fun u => if hu : u ∈ sphere (0 : E2) 1 then g ⟨u, hu⟩ else 1, ?_, fun z => ?_,
    fun u hu => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.subtype_mk (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      continuous_subtype_val) hmem).congr fun u => ?_
    rw [Set.domRestrict_apply, dif_pos u.2]
    rfl
  · simp only [dif_pos (mem_sphere_zero_iff_norm.2 (norm_planePoint z))]
    exact Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _)
  · simp only [dif_pos hu]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F]

/-- **Bands of curves crossing middle rims once.** The time of each band starts beside the
crossing; within `η` of it lie the points of the band on the traded slab. -/
theorem exists_crossingBands [Nonempty F] (o : ManifoldOrientation (𝓡 2) F) (c : LayerCollar F)
    {W : Set SphereThree} {g m : ℕ} {e : Fin g → Slab → SphereThree}
    (he : SlabsInBody e W (middle c))
    (hball : ∀ z ∈ slabComplement e W,
      Nonempty (connectedComponentIn (slabComplement e W) z ≃ₜ closedBall (0 : E3) 1))
    {r : Fin g → SimpleClosedCurve (𝓡 2) F}
    (hrim : ∀ j, e j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun p => sphereCollar c (p, 0)) '' (r j).range)
    (hconn : IsPreconnected (⋃ j, (r j).range)ᶜ)
    {σ : Fin m → Fin g} (hσ : Injective σ) {γ : Fin m → SimpleClosedCurve (𝓡 2) F}
    (hγ : Pairwise (Disjoint on fun i => (γ i).range))
    (hmiss : ∀ i j, j ≠ σ i → Disjoint (γ i).range (r j).range)
    (htr : ∀ i, (γ i).IsTransverse (r (σ i)))
    (hone : ∀ i, ((γ i).range ∩ (r (σ i)).range).ncard = 1) :
    ∃ (b : Fin m → SignedBand F) (t₀ : Fin m → ℝ) (η : ℝ) (ρ : Fin m → ℝ → closedBall (0 : E2) 1)
      (e' : Fin g → Slab → SphereThree),
      (∀ i t, (b i).band (t, 0) = γ i (t + t₀ i)) ∧
      Pairwise (Disjoint on fun i => range (b i).band) ∧
      SlabsInBody e' W (middle c) ∧
      Nonempty (slabComplement e' W ≃ₜ closedBall (0 : E3) 1) ∧
      (∀ j, j ∉ range σ → e' j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
        (fun p => sphereCollar c (p, 0)) '' (r j).range) ∧
      η ∈ Ioo (0 : ℝ) (1 / 2) ∧
      (∀ i, Continuous (ρ i) ∧ Periodic (ρ i) 4 ∧
        (∀ s t, ρ i s = ρ i t → ∃ k : ℤ, t = s + 4 * k) ∧
        range (ρ i) = {u : closedBall (0 : E2) 1 | ‖(u : E2)‖ = 1}) ∧
      (∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t : Icc (-1 : ℝ) 1,
        sphereCollar c ((b i).band (η * t, s), 0) = e' (σ i) (ρ i s, t)) ∧
      ∀ i t, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ j, sphereCollar c ((b i).band (t, s), 0) ∈ range (e' j) →
        j = σ i ∧ ∃ k : ℤ, |t - k| ≤ η := by
  classical
  set L : F → SphereThree := fun p => sphereCollar c (p, 0)
  have hLi : Injective L := fun p q h =>
    congrArg Prod.fst ((isOpenEmbedding_sphereCollar c).injective h)
  have hLc : Continuous L :=
    (isOpenEmbedding_sphereCollar c).continuous.comp (continuous_id.prodMk continuous_const)
  have hLF : ∀ p, L p ∈ middle c := mem_range_self
  have hr : Pairwise (Disjoint on fun j => (r j).range) := fun j k hjk => by
    rw [onFun, ← disjoint_image_iff hLi, ← hrim, ← hrim]
    exact (he.disjoint hjk).mono (image_subset_range _ _) (image_subset_range _ _)
  have hrc : ∀ (i : Fin m), IsCompact (⋃ j ∈ ({σ i}ᶜ : Set (Fin g)), (r j).range) := fun i =>
    (Set.toFinite _).isCompact_biUnion fun j _ => (r j).isCompact_range
  have C := fun i => (exists_crossingCoords o (htr i) (hone i)).some
  have hw : ∀ i, 0 < (C i).width := fun i => (C i).window_pos.trans_le (C i).window_le.1
  have h0 : ∀ i, (0 : ℝ) ∈ Ioo (-(C i).width) (C i).width := fun i => ⟨by linarith [hw i], hw i⟩
  have hcoreγ : ∀ i z, (C i).along (z, 0) ∈ (γ i).range := fun i z =>
    (C i).range_along ▸ ⟨z, rfl⟩
  have hcorer : ∀ i z, (C i).side (z, 0) ∈ (r (σ i)).range := fun i z =>
    (C i).range_side ▸ ⟨z, rfl⟩
  -- the part of the second circle away from the crossing
  set Z : Fin m → Set Circle := fun i =>
    (circlePoint '' Ioo (-((C i).window / 2)) ((C i).window / 2))ᶜ
  have hZ : ∀ i, IsCompact (Z i) := fun i =>
    (isOpen_image_circlePoint isOpen_Ioo).isClosed_compl.isCompact
  have hZ1 : ∀ i, (1 : Circle) ∉ Z i := fun i h =>
    h ⟨0, ⟨by linarith [(C i).window_pos], by linarith [(C i).window_pos]⟩, circlePoint_zero⟩
  have hmid : ∀ i, IsClosed ((C i).side '' (Z i ×ˢ {0})) := fun i =>
    (((hZ i).prod isCompact_singleton).image_of_continuousOn ((C i).continuousOn_side.mono
      (prod_mono (subset_univ _) (singleton_subset_iff.2 (h0 i))))).isClosed
  -- the widths of the bands
  have hκ : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ i, κ < (C i).window ∧
      MapsTo (C i).along (univ ×ˢ Icc (-κ) κ)
        ((⋃ j ∈ ({σ i}ᶜ : Set (Fin g)), (r j).range) ∪ (C i).side '' (Z i ×ˢ {0}))ᶜ ∧
      ∀ l, i ≠ l → Disjoint ((C i).along '' (univ ×ˢ Icc (-κ) κ))
        ((C l).along '' (univ ×ˢ Icc (-κ) κ)) := by
    refine eventually_all.2 fun i =>
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (C i).window_pos)).and
        (Eventually.and ?_ ?_)
    · refine eventually_image_subset (hw i) (C i).continuousOn_along isCompact_univ
        ((hrc i).isClosed.union (hmid i)).isOpen_compl fun z _ => ?_
      rintro (h | ⟨⟨z', -⟩, ⟨hz', rfl : _ = (0 : ℝ)⟩, h⟩)
      · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hmiss i j hj) (hcoreγ i z) hm
      · exact hZ1 i (((C i).meet z' z h).1 ▸ hz')
    · refine eventually_all.2 fun l => ?_
      rcases eq_or_ne i l with rfl | hil
      · exact .of_forall fun κ h => absurd rfl h
      obtain ⟨U, V, hU, hV, hγU, hγV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
        (γ i).isCompact_range (γ l).isCompact_range (hγ hil)
      filter_upwards [eventually_image_subset (hw i) (C i).continuousOn_along isCompact_univ hU
          fun z _ => hγU (hcoreγ i z),
        eventually_image_subset (hw l) (C l).continuousOn_along isCompact_univ hV
          fun z _ => hγV (hcoreγ l z)] with κ h₁ h₂ _
      exact hUV.mono h₁.image_subset h₂.image_subset
  obtain ⟨κ, hκ0, hκ⟩ := (eventually_mem_nhdsWithin.and hκ).exists
  replace hκ0 : 0 < κ := hκ0
  choose hκw hκr hκd using hκ
  have hκW : ∀ i, Icc (-κ) κ ⊆ Ioo (-(C i).width) (C i).width := fun i y hy => by
    constructor <;> linarith [hy.1, hy.2, hκw i, (C i).window_le.1]
  set S : Fin m → Set F := fun i => (C i).along '' (univ ×ˢ Icc (-κ) κ)
  have hS : ∀ i, IsCompact (S i) := fun i =>
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    ((C i).continuousOn_along.mono (prod_mono Subset.rfl (hκW i)))
  have hSc : ∀ i, IsCompact (⋃ l ∈ ({i}ᶜ : Set (Fin m)), S l) := fun i =>
    (Set.toFinite _).isCompact_biUnion fun l _ => hS l
  -- the widths of the rim bands
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 / 2 ∧ ∀ i, η < (C i).window ∧
      MapsTo (C i).side (univ ×ˢ Icc (-η) η)
        ((⋃ j ∈ ({σ i}ᶜ : Set (Fin g)), (r j).range) ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin m)), S l)ᶜ ∧
      MapsTo (C i).side (Z i ×ˢ Icc (-η) η) (S i)ᶜ ∧
      ∀ l, i ≠ l → Disjoint ((C i).side '' (univ ×ˢ Icc (-η) η))
        ((C l).side '' (univ ×ˢ Icc (-η) η)) := by
    refine (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and (eventually_all.2 fun i =>
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (C i).window_pos)).and
          (Eventually.and ?_ (Eventually.and ?_ ?_)))
    · refine eventually_image_subset (hw i) (C i).continuousOn_side isCompact_univ
        ((hrc i).isClosed.union (hSc i).isClosed).isOpen_compl fun z _ => ?_
      rintro (h | h)
      · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hr (Ne.symm hj)) (hcorer i z) hm
      · obtain ⟨l, hl, q, hq, hql⟩ := mem_iUnion₂.1 h
        exact hκr l hq (.inl (mem_iUnion₂.2
          ⟨σ i, fun e => hl (hσ e).symm, hql ▸ hcorer i z⟩))
    · refine eventually_image_subset (hw i) (C i).continuousOn_side (hZ i)
        (hS i).isClosed.isOpen_compl fun z hz => ?_
      rintro ⟨q, hq, hqz⟩
      exact hκr i hq (.inr ⟨(z, 0), ⟨hz, rfl⟩, hqz.symm⟩)
    · refine eventually_all.2 fun l => ?_
      rcases eq_or_ne i l with rfl | hil
      · exact .of_forall fun η h => absurd rfl h
      obtain ⟨U, V, hU, hV, hrU, hrV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
        (r (σ i)).isCompact_range (r (σ l)).isCompact_range (hr (hσ.ne hil))
      filter_upwards [eventually_image_subset (hw i) (C i).continuousOn_side isCompact_univ hU
          fun z _ => hrU (hcorer i z),
        eventually_image_subset (hw l) (C l).continuousOn_side isCompact_univ hV
          fun z _ => hrV (hcorer l z)] with η h₁ h₂ _
      exact hUV.mono h₁.image_subset h₂.image_subset
  obtain ⟨ε, hε0, hε2, hε⟩ := (eventually_mem_nhdsWithin.and hη).exists
  replace hε0 : 0 < ε := hε0
  choose hεw hεA hεZ hεd using hε
  obtain ⟨η, hη, rfl⟩ : ∃ η : ℝ, 0 < η ∧ ε = 6 * η := ⟨ε / 6, by linarith, by ring⟩
  have hεW : ∀ i, Icc (-(6 * η)) (6 * η) ⊆ Ioo (-(C i).width) (C i).width := fun i y hy => by
    constructor <;> linarith [hy.1, hy.2, hεw i, (C i).window_le.1]
  -- the bands
  have hBand := fun i => ((C i).isBandOn.mono hκ0
    ((hκw i).le.trans (C i).window_le.1)).isBand_squeezeLine.1
  let b : Fin m → SignedBand F := fun i =>
    { band := (fun q : ℝ × ℝ => (C i).band (q.1, squeezeLine κ q.2)) ∘
        Prod.map (fun t => t + 3 * η) id
      isAnnularBand := Band.isAnnularBand_comp_prod (hBand i) (contDiff_id.add contDiff_const)
        (fun x => by ring) (fun x => by simp) contDiff_id (fun y => by simp)
      sign := 1 }
  have hψ : ∀ s : ℝ, squeezeLine κ s ∈ Icc (-κ) κ := fun s =>
    abs_le.1 (abs_squeezeLine_lt hκ0 s).le
  have hb : ∀ i q, (b i).band q = (C i).along (circlePoint (q.1 + 3 * η), squeezeLine κ q.2) :=
    fun i q => ((C i).along_apply _ _ ((abs_squeezeLine_lt hκ0 q.2).trans_le
      ((hκw i).le.trans (C i).window_le.1))).symm
  have hbS : ∀ i q, (b i).band q ∈ S i := fun i q => hb i q ▸
    mem_image_of_mem _ ⟨trivial, hψ _⟩
  -- the loops round the rims
  have hloop : ∀ i : Fin m, squeezeLine κ 1 < squeezeLine κ (-1) + 1 := fun i => by
    have h₁ := abs_lt.1 (abs_squeezeLine_lt hκ0 1)
    have h₂ := abs_lt.1 (abs_squeezeLine_lt hκ0 (-1))
    linarith [hκw i, (C i).window_le.2]
  choose R hRc hRp hRi hRs hR using fun i => exists_rimLoop (contDiff_squeezeLine κ).continuous
    (strictMono_squeezeLine hκ0) (hloop i)
  obtain ⟨angle, hac, hap, hpa⟩ := exists_planeAngle
  let ρ : Fin m → ℝ → closedBall (0 : E2) 1 := fun i s =>
    ⟨planePoint (R i s), mem_closedBall_zero_iff.2 (norm_planePoint _).le⟩
  -- the rim bands
  set A : Fin m → Set F := fun i => (C i).side '' (univ ×ˢ Icc η (5 * η))
  set a : Fin m → E2 × ℝ → SphereThree := fun i q =>
    L ((C i).side (angle q.1, η * (3 + 2 * q.2)))
  have hIcc : Icc η (5 * η) ⊆ Icc (-(6 * η)) (6 * η) := Icc_subset_Icc (by linarith) (by linarith)
  set dom := sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1
  have hady : ∀ q ∈ dom, η * (3 + 2 * q.2) ∈ Icc η (5 * η) := fun q hq => by
    constructor <;> nlinarith [hq.2.1, hq.2.2]
  have hA : ∀ i, ∀ q ∈ dom, a i q ∈ L '' A i := fun i q hq =>
    mem_image_of_mem L (mem_image_of_mem _ ⟨trivial, hady q hq⟩)
  have hAc : ∀ i, IsCompact (A i) := fun i =>
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    ((C i).continuousOn_side.mono (prod_mono Subset.rfl (hIcc.trans (hεW i))))
  have hac' : ∀ i, ContinuousOn (a i) dom := fun i =>
    hLc.comp_continuousOn ((C i).continuousOn_side.comp
      ((hac.comp continuousOn_fst fun q hq => hq.1).prodMk (by fun_prop)) fun q hq =>
        ⟨trivial, hεW i (hIcc (hady q hq))⟩)
  have hai : ∀ i, InjOn (a i) dom := fun i p hp q hq h => by
    have := (C i).injOn_side ⟨trivial, hεW i (hIcc (hady p hp))⟩
      ⟨trivial, hεW i (hIcc (hady q hq))⟩ (hLi h)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj this
    refine Prod.ext (by rw [← hpa _ hp.1, ← hpa _ hq.1, h₁]) ?_
    nlinarith [mul_left_cancel₀ hη.ne' h₂]
  have hAr : ∀ i j, Disjoint (A i) (r j).range := fun i j => disjoint_left.2 <| by
    rintro _ ⟨⟨z, y⟩, ⟨-, hy⟩, rfl⟩ hm
    rcases eq_or_ne j (σ i) with rfl | hj
    · obtain ⟨z', hz'⟩ := (C i).range_side ▸ hm
      have := (Prod.mk.inj ((C i).injOn_side ⟨trivial, h0 i⟩
        ⟨trivial, hεW i (hIcc hy)⟩ hz')).2
      linarith [hy.1]
    · exact hεA i ⟨trivial, hIcc hy⟩ (.inl (mem_iUnion₂.2 ⟨j, hj, hm⟩))
  have hγA : ∀ i, (fun u => a i (u, 0)) '' sphere (0 : E2) 1 =
      L '' ((C i).side '' (univ ×ˢ {3 * η})) := fun i => by
    ext x
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨_, ⟨(angle u, 3 * η), ⟨trivial, rfl⟩, rfl⟩, by simp [a, mul_comm]⟩
    · rintro ⟨_, ⟨⟨z, y⟩, ⟨-, rfl : y = 3 * η⟩, rfl⟩, rfl⟩
      exact ⟨planePoint z, mem_sphere_zero_iff_norm.2 (norm_planePoint z),
        by simp [a, hap, mul_comm]⟩
  -- thin slabs
  obtain ⟨e₁, he₁, hball₁, hrim₁, hthin₁, -⟩ := he.exists_thin_on hball hrim (range σ)ᶜ
    (K := L '' ((⋃ i, S i) ∪ ⋃ i, A i))
    (((isCompact_iUnion hS).union (isCompact_iUnion hAc)).image hLc) fun j hj =>
      (disjoint_image_iff hLi).2 <| disjoint_union_left.2
        ⟨disjoint_iUnion_left.2 fun i => disjoint_left.2 fun x hx hm => by
          obtain ⟨q, hq, rfl⟩ := hx
          exact hκr i hq (.inl (mem_iUnion₂.2 ⟨j, fun e => hj ⟨i, e.symm⟩, hm⟩)),
        disjoint_iUnion_left.2 fun i => hAr i j⟩
  obtain ⟨e₂, he₂, hball₂, hrim₂, hthin₂, hkeep₂⟩ := he₁.exists_thin_on hball₁ hrim₁ (range σ)
    (K := L '' ⋃ i, A i) ((isCompact_iUnion hAc).image hLc) fun j _ =>
      (disjoint_image_iff hLi).2 (disjoint_iUnion_left.2 fun i => hAr i j)
  have hoffA : ∀ j (w : Slab), ‖(w.1 : E2)‖ = 1 → ∀ i, e₂ j w ∉ L '' A i := fun j w hw i hm => by
    by_cases hj : j ∈ range σ
    · exact hthin₂ j hj w hw (image_mono (subset_iUnion A i) hm)
    · rw [hkeep₂ j hj] at hm
      exact hthin₁ j hj w hw (image_mono ((subset_iUnion A i).trans subset_union_right) hm)
  -- the slabs of the crossed rims traded one at a time
  have hmain : ∀ T : Finset (Fin m), ∃ e' : Fin g → Slab → SphereThree,
      SlabsInBody e' W (middle c) ∧
      (∀ z ∈ slabComplement e' W,
        Nonempty (connectedComponentIn (slabComplement e' W) z ≃ₜ closedBall (0 : E3) 1)) ∧
      (∀ j, (∀ l ∈ T, j ≠ σ l) → e' j = e₂ j) ∧
      ∀ l ∈ T, ∀ w : Slab, ‖(w.1 : E2)‖ = 1 →
        e' (σ l) w = a l ((w.1 : E2), (w.2 : ℝ) / 2) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨e₂, he₂, hball₂, fun _ _ => rfl, by simp⟩
    | insert i T hiT ih =>
      obtain ⟨e', he', hball', hkeep, hband⟩ := ih
      have hei : e' (σ i) = e₂ (σ i) := hkeep _ fun l hl h => hiT (hσ h ▸ hl)
      have hband' : ∀ l ∈ T, ∀ w : Slab, ‖(w.1 : E2)‖ = 1 → e' (σ l) w ∈ L '' A l :=
        fun l hl w hw => hband l hl w hw ▸ hA l _ ⟨mem_sphere_zero_iff_norm.2 hw,
          by constructor <;> linarith [w.2.2.1, w.2.2.2]⟩
      have hdA : ∀ l, i ≠ l → Disjoint (L '' A i) (L '' A l) := fun l hl =>
        (disjoint_image_iff hLi).2 ((hεd i l hl).mono
          (image_mono (prod_mono Subset.rfl hIcc)) (image_mono (prod_mono Subset.rfl hIcc)))
      -- the middle rims stay off the open band between the rim and its parallel
      have hoffO : ∀ k (w : Slab), ‖(w.1 : E2)‖ = 1 → (w.2 : ℝ) = 0 →
          e' k w ∉ L '' ((C i).side '' (univ ×ˢ Ioo 0 (3 * η))) := by
        rintro k w hw hw0 ⟨_, ⟨⟨z, y⟩, ⟨-, hy⟩, rfl⟩, hm⟩
        have hy' : y ∈ Icc (-(6 * η)) (6 * η) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        by_cases hk : ∃ l ∈ T, k = σ l
        · obtain ⟨l, hl, rfl⟩ := hk
          obtain ⟨_, ⟨q, hq, rfl⟩, hp⟩ := hband' l hl w hw
          exact disjoint_left.1 (hεd i l fun h => hiT (h ▸ hl)) ⟨_, ⟨trivial, hy'⟩, rfl⟩
            ⟨q, prod_mono Subset.rfl hIcc hq, hLi (hp.trans hm.symm)⟩
        · push Not at hk
          obtain ⟨p, hp, hpe⟩ : e' k w ∈ L '' (r k).range := by
            rw [hkeep k hk, ← hrim₂ k]
            exact mem_image_of_mem _ ⟨hw, hw0⟩
          obtain rfl := hLi (hpe.trans hm.symm)
          rcases eq_or_ne k (σ i) with rfl | hki
          · obtain ⟨z', hz'⟩ := (C i).range_side ▸ hp
            linarith [(Prod.mk.inj ((C i).injOn_side ⟨trivial, h0 i⟩
              ⟨trivial, hεW i hy'⟩ hz')).2, hy.1]
          · exact hεA i ⟨trivial, hy'⟩ (.inl (mem_iUnion₂.2 ⟨k, hki, hp⟩))
      have hWI : Icc 0 (3 * η) ⊆ Ioo (-(C i).width) (C i).width :=
        (Icc_subset_Icc (by linarith) (by linarith)).trans (hεW i)
      have hV : IsOpen ((C i).side '' (univ ×ˢ Ioo 0 (3 * η))) :=
        (C i).isOpen_side _ _ (by linarith [hw i]) (hWI (right_mem_Icc.2 (by linarith))).2.le
      set P := L '' ((C i).side '' (univ ×ˢ Icc 0 (3 * η)))
      have hc' : e' (σ i) '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = L '' (r (σ i)).range := by
        rw [hei, hrim₂]
      have hrP : ∀ z, L ((C i).side (z, 0)) ∈ L '' (r (σ i)).range := fun z =>
        mem_image_of_mem L (hcorer i z)
      have hlim : ∀ (sgn : ℝ), Tendsto (fun y => L ((C i).side (1, sgn * y))) (𝓝[>] 0)
          (𝓝 (L ((C i).side (1, 0)))) := fun sgn => by
        have h1 : ContinuousAt (fun y => (C i).side (1, sgn * y)) 0 :=
          ContinuousAt.comp (x := (0 : ℝ)) (f := fun y : ℝ => ((1 : Circle), sgn * y))
            ((C i).continuousOn_side.continuousAt (prod_mem_nhds univ_mem
              (Ioo_mem_nhds (by simp [hw i]) (by simp [hw i])))) (by fun_prop)
        have h2 := (hLc.continuousAt.comp h1).tendsto
        simp only [comp_apply, mul_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have hsmall : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 (3 * η) := Ioo_mem_nhdsGT (by linarith)
      obtain ⟨s, he'', hball'', hs⟩ := he'.exists_replace_band hball' (c := fun k =>
          e' k '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}) (fun _ => rfl) (hac' i) (hai i)
        (fun q hq => hLF _)
        (fun q hq k w hw heq => by
          have hm := heq ▸ hA i q hq
          by_cases hk : ∃ l ∈ T, k = σ l
          · obtain ⟨l, hl, rfl⟩ := hk
            exact disjoint_left.1 (hdA l fun h => hiT (h ▸ hl)) hm (hband' l hl w hw)
          · push Not at hk
            rw [hkeep k hk] at hm
            exact hoffA k w hw i hm)
        (P := P) (O := (L '' ((C i).side '' (univ ×ˢ Ioo 0 (3 * η)))ᶜ)ᶜ)
        ((((isCompact_univ.prod isCompact_Icc).image_of_continuousOn ((C i).continuousOn_side.mono
          (prod_mono Subset.rfl hWI))).image hLc).isClosed)
        ((hV.isClosed_compl.isCompact.image hLc).isClosed.isOpen_compl)
        (by
          ext x
          constructor
          · rintro ⟨hx, p, rfl⟩
            have hp : p ∈ (C i).side '' (univ ×ˢ Ioo 0 (3 * η)) := by
              by_contra h
              exact hx ⟨p, h, rfl⟩
            refine ⟨image_mono (image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self))
              (mem_image_of_mem L hp), ?_⟩
            rintro (h | h)
            · obtain ⟨_, ⟨⟨z', y'⟩, ⟨-, rfl : y' = 3 * η⟩, rfl⟩, hp'⟩ := hγA i ▸ h
              obtain ⟨⟨z, y⟩, ⟨-, hy⟩, rfl⟩ := hp
              linarith [(Prod.mk.inj ((C i).injOn_side ⟨trivial, hWI ⟨by linarith, le_rfl⟩⟩
                ⟨trivial, hWI (Ioo_subset_Icc_self hy)⟩ (hLi hp'))).2, hy.2]
            · obtain ⟨k, w, ⟨hw, hw0⟩, hwe⟩ := mem_iUnion.1 h
              exact hoffO k w hw hw0 (hwe ▸ mem_image_of_mem L hp)
          · rintro ⟨⟨p, ⟨⟨z, y⟩, ⟨-, hy⟩, rfl⟩, rfl⟩, hx⟩
            refine ⟨?_, hLF _⟩
            rintro ⟨p', hp', hpe⟩
            obtain rfl := hLi hpe
            refine hp' ⟨(z, y), ⟨trivial, ?_, ?_⟩, rfl⟩
            · refine lt_of_le_of_ne hy.1 fun h => hx (.inr (mem_iUnion.2 ⟨σ i, ?_⟩))
              subst h
              exact hc'.symm ▸ hrP z
            · refine lt_of_le_of_ne hy.2 fun h => hx (.inl ?_)
              subst h
              exact (hγA i).symm ▸ ⟨_, ⟨(z, 3 * η), ⟨trivial, rfl⟩, rfl⟩, rfl⟩)
        (j := σ i)
        (by
          show e' (σ i) '' _ ⊆ P
          rw [hc', ← (C i).range_side]
          rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨_, ⟨(z, 0), ⟨trivial, le_rfl, by linarith⟩, rfl⟩, rfl⟩)
        ⟨_, hc'.symm ▸ hrP 1, mem_closure_of_tendsto (hlim 1) <| hsmall.mono fun y hy => by
          refine ⟨⟨_, ⟨(1, 1 * y), ⟨trivial, by simpa using Ioo_subset_Icc_self hy⟩, rfl⟩, rfl⟩,
            fun h => ?_⟩
          obtain ⟨w, ⟨hw, hw0⟩, hwe⟩ := h
          refine hoffO (σ i) w hw hw0 ?_
          rw [hwe]
          exact ⟨_, ⟨((1 : Circle), 1 * y), ⟨trivial, by simpa using hy⟩, rfl⟩, rfl⟩⟩
        ⟨_, hc'.symm ▸ hrP 1, mem_closure_of_tendsto (hlim (-1)) <| hsmall.mono fun y hy => by
          refine ⟨hLF _, ?_⟩
          rintro ⟨_, ⟨⟨z', y'⟩, ⟨-, hy'⟩, rfl⟩, hp⟩
          have := (Prod.mk.inj ((C i).injOn_side ⟨trivial, hWI hy'⟩ ⟨trivial, hεW i
            (by constructor <;> linarith [hy.1, hy.2])⟩ (hLi hp))).2
          linarith [hy.1, hy'.1]⟩
      refine ⟨_, he'', hball'', fun k hk => ?_, fun l hl w hw => ?_⟩
      · rw [update_of_ne (hk i (Finset.mem_insert_self _ _))]
        exact hkeep k fun l hl => hk l (Finset.mem_insert_of_mem hl)
      · rcases eq_or_ne l i with rfl | hli
        · rw [update_self]
          exact hs w hw
        · rw [update_of_ne (hσ.ne hli)]
          exact hband l ((Finset.mem_insert.1 hl).resolve_left hli) w hw
  obtain ⟨e', he', hball', hkeep, hband⟩ := hmain Finset.univ
  have hnew : ∀ i, e' (σ i) '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      L '' ((C i).side '' (univ ×ˢ {3 * η})) := fun i =>
    (image_middleRim_eq (hband i (Finset.mem_univ _))).trans (hγA i)
  have hold : ∀ j ∉ range σ, e' j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      L '' (r j).range := fun j hj => by
    rw [hkeep j fun l _ h => hj ⟨l, h.symm⟩, hrim₂]
  -- the middle rims of the new slabs leave the middle connected
  set T := (⋃ j ∈ (range σ)ᶜ, (r j).range) ∪ ⋃ i, (C i).side '' (univ ×ˢ {3 * η})
  have hconn' : IsPreconnected Tᶜ := by
    refine isPreconnected_compl_shift (w := 6 * η) (fun i => (C i).continuousOn_side.mono
      (prod_mono Subset.rfl (hεW i))) (fun i => (C i).injOn_side.mono
      (prod_mono Subset.rfl (hεW i))) (fun i x y hx hy => (C i).isOpen_side x y
        (by linarith [hεw i, (C i).window_le.1]) (by linarith [hεw i, (C i).window_le.1]))
      (fun i l hil => hεd i l hil) (fun i => disjoint_left.2 ?_) (by linarith) (by linarith) ?_
    · rintro x hx ⟨q, hq, rfl⟩
      obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hx
      exact hεA i hq (.inl (mem_iUnion₂.2 ⟨j, fun e => hj ⟨i, e.symm⟩, hm⟩))
    · convert hconn using 2
      refine Subset.antisymm (union_subset (iUnion₂_subset fun j _ => subset_iUnion_of_subset j
        Subset.rfl) (iUnion_subset fun i => ?_)) (iUnion_subset fun j => ?_)
      · rintro _ ⟨⟨z, y⟩, ⟨-, rfl : y = 0⟩, rfl⟩
        exact mem_iUnion.2 ⟨σ i, hcorer i z⟩
      · rintro x hx
        by_cases hj : j ∈ range σ
        · obtain ⟨i, rfl⟩ := hj
          obtain ⟨z, rfl⟩ := (C i).range_side ▸ hx
          exact .inr (mem_iUnion.2 ⟨i, (z, 0), ⟨trivial, rfl⟩, rfl⟩)
        · exact .inl (mem_iUnion₂.2 ⟨j, hj, hx⟩)
  have hwhole : Nonempty (slabComplement e' W ≃ₜ closedBall (0 : E3) 1) := by
    have hrims : ⋃ j, e' j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = L '' T := by
      refine Subset.antisymm (iUnion_subset fun j => ?_) (image_subset_iff.2 (union_subset
        (iUnion₂_subset fun j hj p hp => mem_iUnion.2 ⟨j, hold j hj ▸ mem_image_of_mem L hp⟩)
        (iUnion_subset fun i p hp => mem_iUnion.2 ⟨σ i, hnew i ▸ mem_image_of_mem L hp⟩)))
      by_cases hj : j ∈ range σ
      · obtain ⟨i, rfl⟩ := hj
        exact (hnew i).subset.trans (image_mono fun p hp => .inr (mem_iUnion.2 ⟨i, hp⟩))
      · exact (hold j hj).subset.trans (image_mono fun p hp => .inl (mem_iUnion₂.2 ⟨j, hj, hp⟩))
    have hmid : IsPreconnected
        (middle c \ ⋃ j, e' j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}) := by
      rw [hrims, show middle c = L '' univ from image_univ.symm, ← image_sdiff hLi,
        ← compl_eq_univ_sdiff]
      exact hconn'.image L hLc.continuousOn
    obtain ⟨p⟩ := ‹Nonempty F›
    obtain ⟨x₀, hx₀, ⟨φ⟩⟩ := he'.nonempty_homeomorph_slabComplement ⟨L p, he'.subset (hLF p)⟩
      hball' hmid fun _ => rfl
    exact ⟨(Homeomorph.setCongr hx₀.symm).trans φ⟩
  refine ⟨b, fun i => 3 * η + (C i).time, η, ρ, e', fun i t => ?_, fun i l hil => ?_, he', hwhole,
    fun j hj => ?_, ⟨hη, by linarith⟩, fun i => ?_, fun i s hs t => ?_, fun i t s hs j hm => ?_⟩
  · show (C i).band (t + 3 * η, squeezeLine κ 0) = _
    rw [squeezeLine_zero, (C i).band_core, add_assoc]
  · exact (hκd i l hil).mono (range_subset_iff.2 (hbS i)) (range_subset_iff.2 (hbS l))
  · rw [hkeep j fun l _ h => hj ⟨l, h.symm⟩, hrim₂]
  · refine ⟨(continuous_planePoint.comp (hRc i)).subtype_mk _, fun s => ?_,
      fun s t h => hRi i s t (injective_planePoint (congrArg Subtype.val h)), ?_⟩
    · exact Subtype.ext (congrArg planePoint (hRp i s))
    · ext u
      refine ⟨by rintro ⟨s, rfl⟩; exact norm_planePoint _, fun hu => ?_⟩
      obtain ⟨s, hs⟩ := hRs i (angle u)
      exact ⟨s, Subtype.ext ((congrArg planePoint hs).trans
        (hpa _ (mem_sphere_zero_iff_norm.2 hu)))⟩
  · rw [hband i (Finset.mem_univ _) (ρ i s, t) (norm_planePoint _)]
    refine congrArg L ?_
    show _ = (C i).side (angle (planePoint (R i s)), η * (3 + 2 * ((t : ℝ) / 2)))
    rw [hap, hR i s hs, hb, (C i).agree _ _ ((abs_squeezeLine_lt hκ0 s).trans (hκw i))]
    · refine congrArg (C i).along (Prod.ext (congrArg circlePoint ?_) rfl)
      ring
    · rw [abs_lt]
      constructor <;> nlinarith [t.2.1, t.2.2, hεw i]
  · obtain ⟨w, hwe⟩ := hm
    have hw : ‖(w.1 : E2)‖ = 1 := (he'.mem_iff j w).1 (hwe ▸ hLF _)
    by_cases hj : j ∈ range σ
    · obtain ⟨l, rfl⟩ := hj
      have hd : ((w.1 : E2), (w.2 : ℝ) / 2) ∈ dom :=
        ⟨mem_sphere_zero_iff_norm.2 hw, by constructor <;> linarith [w.2.2.1, w.2.2.2]⟩
      rw [hband l (Finset.mem_univ _) w hw] at hwe
      have hp := hLi hwe
      set z := angle (w.1 : E2)
      set y := η * (3 + 2 * ((w.2 : ℝ) / 2)) with hy
      have hyI : y ∈ Icc (-(6 * η)) (6 * η) := hIcc (hady _ hd)
      obtain rfl : l = i := by
        by_contra hli
        exact hεA l ⟨trivial, hyI⟩ (.inr (mem_iUnion₂.2 ⟨i, Ne.symm hli, hp ▸ hbS i _⟩))
      refine ⟨rfl, ?_⟩
      obtain ⟨x, hx, hxz⟩ : z ∈ circlePoint ''
          Ioo (-((C l).window / 2)) ((C l).window / 2) := by
        by_contra hzZ
        exact hεZ l (show (z, y) ∈ Z l ×ˢ Icc (-(6 * η)) (6 * η) from ⟨hzZ, hyI⟩) (hp ▸ hbS l _)
      have hxw : |x| < (C l).window := abs_lt.2 ⟨by linarith [hx.1, (C l).window_pos],
        by linarith [hx.2, (C l).window_pos]⟩
      have hyw : |y| < (C l).window := abs_lt.2 ⟨by linarith [hyI.1, hεw l],
        by linarith [hyI.2, hεw l]⟩
      have hxW : x ∈ Ioo (-(C l).width) (C l).width := abs_lt.1
        (hxw.trans_le (C l).window_le.1)
      rw [← hxz, (C l).agree x y hxw hyw, hb] at hp
      obtain ⟨hp₁, -⟩ := Prod.mk.inj
        ((C l).injOn_along ⟨trivial, hxW⟩ ⟨trivial, hκW l (hψ _)⟩ hp)
      obtain ⟨k, hk⟩ := circlePoint_eq_iff.1 hp₁
      refine ⟨k, ?_⟩
      rw [show t - k = η * (w.2 : ℝ) by simp only at hk; linarith, abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.2 w.2.2)
    · rw [hkeep j fun l _ h => hj ⟨l, h.symm⟩, hkeep₂ j hj] at hwe
      exact absurd (hwe ▸ mem_image_of_mem L
        (.inl (mem_iUnion.2 ⟨i, hbS i (t, s)⟩))) (hthin₁ j hj w hw)

end Canon.SurgeryDiagram
