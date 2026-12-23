import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves
import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.CoreEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCharts
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CriticalOnLevel
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Discs about a compact part of an incompressible sheet

Let the open sheet be incompressible in the open piece, and let every connected part of it that is
near a compact connected part, but misses it, lie in a simply connected set of the open piece. Then
the part lies in a disc of the open sheet: it has a neighbourhood with circles for frontier, each
bounds a disc there, and if all these discs were outside they would close the component of the
sheet, which meets the edge.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_disc_superset`
-/

noncomputable section

open Set Metric Filter Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- About a compact part of the sheet in an open set there is a compact neighbourhood in it whose
frontier cuts the sheet transversally. -/
private theorem exists_regular_cutoff (hφ : P.IsSheet φ) {Z U : Set N} (hZ : IsCompact Z)
    (hU : IsOpen U) (hZU : Z ⊆ U) :
    ∃ q : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧ (∀ z ∈ Z, 0 < q z) ∧
      (∃ K, IsCompact K ∧ K ⊆ U ∧ {x | 0 ≤ q x} ⊆ K) ∧
      ∀ x, 0 ≤ P.height x → φ x = 1 → q x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, q y)) x) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have := Manifold.metrizableSpace (𝓡 3) N
  obtain ⟨K, hK, hZK, hKU⟩ := exists_compact_between hZ hU hZU
  obtain ⟨b, hb0, hb1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    isOpen_interior.isClosed_compl hZ.isClosed (disjoint_compl_left_iff_subset.2 hZK)
  set S : Set N := {x | x ∈ univ ∧ (φ x).im = 0 ∧ (∃ z : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z ≠ (0 : ℝ)) ∧
    ∀ z : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z = (0 : ℝ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x z = (0 : ℝ)}
  have hS : volume (b '' S) = 0 := volume_image_critical_onLevel_space_eq_zero isOpen_univ
    b.contMDiff.contMDiffOn hφ.contMDiff_im
  obtain ⟨t, ht, htS⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, t ∉ b '' S := by
    by_contra! h
    simpa using measure_mono_null h hS
  refine ⟨fun x => b x - t, b.contMDiff.sub contMDiff_const, fun z hz => ?_,
    ⟨K, hK, hKU, fun x hx => ?_⟩, fun x h0 hx hq => ?_⟩
  · show 0 < b z - t
    rw [hb1.self_of_nhdsSet z hz]
    linarith [ht.2]
  · by_contra hxK
    have := hb0.self_of_nhdsSet x fun h => hxK (interior_subset h)
    have hx' : 0 ≤ b x - t := hx
    linarith [ht.1]
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x
  obtain ⟨u, hu⟩ : ∃ u, A u = 1 := exists_mfderiv_single (hφ.regular x h0 hx) 1
  obtain ⟨v, hv, hv'⟩ : ∃ v, A v = 0 ∧ B v ≠ 0 := by
    by_contra! h
    exact htS ⟨x, ⟨mem_univ x, by simp [hx], ⟨u, fun h0 => one_ne_zero (hu.symm.trans h0)⟩, h⟩,
      sub_eq_zero.1 hq⟩
  have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, b y - t)) x (A.prod B) := by
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => b y - t) x B := by
      have h := ((b.contMDiff x).mdifferentiableAt (by simp :
        (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓡 3) t x)
      refine h.congr_mfderiv (ContinuousLinearMap.ext fun w => ?_)
      show B w - 0 = B w
      exact sub_zero _
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x A :=
      ((hφ.contMDiff_im x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  rw [hd.mfderiv]
  intro p
  refine ⟨p.1 • u + ((p.2 - p.1 * B u) / B v) • v, Prod.ext ?_ ?_⟩
  · show A _ = p.1
    simp [hu, hv]
  · show B _ = p.2
    simp [hv']

/-- A compact connected part of an incompressible sheet off the edge lies in a disc of it, if
connected parts of the sheet near it and off it lie in simply connected sets of the open piece. -/
theorem Piece.IsSheet.exists_disc_superset (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    {Z U : Set N} (hZ : IsCompact Z) (hZp : IsConnected Z) (hZφ : Z ⊆ φ ⁻¹' {1})
    (hU : IsOpen U) (hZU : Z ⊆ U) (hUh : U ⊆ {y | 0 < P.height y})
    (hthin : ∀ C ⊆ (U ∩ φ ⁻¹' {1}) \ Z, IsConnected C →
      ∃ R : Set N, C ⊆ R ∧ R ⊆ {y | 0 < P.height y} ∧ SimplyConnectedSpace R) :
    ∃ G : ℂ → N, IsDiscMap G ∧ MapsTo G (closedBall 0 1) {y | 0 < P.height y ∧ φ y = 1} ∧
      Z ⊆ G '' ball 0 1 := by
  classical
  obtain ⟨q, hq, hqZ, ⟨K, hK, hKU, hqK⟩, hreg⟩ := exists_regular_cutoff hφ hZ hU hZU
  set Y : Set N := {y | 0 < P.height y ∧ φ y = 1}
  have hY : HasPlaneCharts Y := by
    have h := hφ.hasPlaneCharts_sheet
    rwa [show {x | x ∈ P.sheet φ ∧ 0 < P.height x} = Y from
      ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩] at h
  have him := hφ.contMDiff_im
  set L : Set N := {x | x ∈ K ∧ φ x = 1 ∧ q x = 0}
  have hLY : L ⊆ Y := fun x hx => ⟨hUh (hKU hx.1), hx.2.1⟩
  have hLc : IsCompact L := hK.inter_right
    ((isClosed_eq hφ.contMDiff.continuous continuous_const).inter
      (isClosed_eq hq.continuous continuous_const))
  let O : Set N := U ∩ {x | 0 < (φ x).re}
  have hO : IsOpen O := hU.inter (isOpen_lt continuous_const
    (Complex.continuous_re.comp hφ.contMDiff.continuous))
  have hLe : L = {x | x ∈ O ∧ (φ x).im = 0 ∧ q x = 0 ∧ 0 ≤ (1 : ℝ)} := by
    ext x
    refine ⟨fun h => ⟨⟨hKU h.1, by simp [h.2.1]⟩, by simp [h.2.1], h.2.2, zero_le_one⟩,
      fun ⟨⟨hxU, hre⟩, h1, h2, _⟩ => ⟨hqK h2.ge,
        hφ.eq_one_of_im_eq_zero (hUh hxU : (0 : ℝ) < _).le h1
          (show (0 : ℝ) < (φ x).re from hre).le, h2⟩⟩
  have hone := oneManifoldBoundary_pairLevel him hq
    (contMDiff_const : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : N => (1 : ℝ)) hO hLe
    (fun x hx => hreg x (hLY hx).1.le hx.2.1 hx.2.2) fun x _ h => absurd h one_ne_zero
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  -- each circle bounds a disc in the sheet
  have hdisc : ∀ x : L, ∃ G : ℂ → N, IsDiscMap G ∧ MapsTo G (closedBall 0 1) Y ∧
      G '' sphere 0 1 = Subtype.val '' connectedComponent x := by
    intro x
    obtain ⟨ψ⟩ := ((hone.arc_or_circle x).resolve_left fun ⟨e, he⟩ =>
      one_ne_zero ((he ⟨0, by simp⟩).2 (.inl rfl))).1
    set C : Set N := Subtype.val '' connectedComponent x
    have hCsub : C ⊆ (U ∩ φ ⁻¹' {1}) \ Z := by
      rintro _ ⟨y, -, rfl⟩
      exact ⟨⟨hKU y.2.1, y.2.2.1⟩, fun h => (hqZ _ h).ne' y.2.2.2⟩
    obtain ⟨R, hCR, hR, hRs⟩ := hthin C hCsub
      (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
    let γ : C(Circle, R) := ⟨fun u => ⟨((ψ.symm u).1 : N), hCR ⟨_, (ψ.symm u).2, rfl⟩⟩, by fun_prop⟩
    let γY : C(Circle, Y) :=
      ⟨fun u => ⟨((ψ.symm u).1 : N), hLY (ψ.symm u).1.2⟩, by fun_prop⟩
    have hnull : γY.Nullhomotopic := by
      refine nullhomotopic_of_injective _ γY (hinc _) ?_
      obtain ⟨c, hc⟩ := (nullhomotopic_of_simplyConnectedSpace γ).comp_right
        (⟨inclusion hR, continuous_inclusion _⟩ : C(R, {y | 0 < P.height y}))
      exact ⟨c, hc⟩
    obtain ⟨f, hf, hfY, hfe⟩ := Chartwise.exists_disc_of_nullhomotopic γY hnull
    have : Nonempty Y := ⟨γY 1⟩
    let f' : ℂ → Y := fun z => if h : f z ∈ Y then ⟨f z, h⟩ else γY 1
    have hf' : ∀ z ∈ closedBall (0 : ℂ) 1, (f' z : N) = f z := fun z hz => by
      simp only [f', dif_pos (hfY hz)]
    have hcir : ∀ z ∈ sphere (0 : ℂ) 1, ∃ u : Circle, (u : ℂ) = z := fun z hz =>
      ⟨⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩, rfl⟩
    have hfs : ∀ u : Circle, (f' u : N) = ((ψ.symm u).1 : N) := fun u => by
      rw [hf' _ (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le), hfe]
      rfl
    obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hY
      (IsInducing.subtypeVal.continuousOn_iff.2 (hf.congr hf')) fun a ha b hb h => by
        obtain ⟨u, rfl⟩ := hcir a ha
        obtain ⟨v, rfl⟩ := hcir b hb
        have h' := congrArg (Subtype.val : Y → N) h
        rw [hfs, hfs] at h'
        rw [ψ.symm.injective (Subtype.ext (Subtype.ext h'))]
    refine ⟨Subtype.val ∘ G, ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
      Subtype.val_injective.comp_injOn hG.injOn⟩, fun z _ => (G z).2, ?_⟩
    rw [image_comp, hGs, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, rfl⟩ := hcir z hz
      exact ⟨_, (ψ.symm u).2, (hfs u).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨ψ ⟨y, hy⟩, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), ?_⟩
      show (f' _ : N) = _
      rw [hfs, ψ.symm_apply_apply]
  choose G₀ hG₀ hGY₀ hGs₀ using hdisc
  -- one disc for each circle
  obtain ⟨rep, hrep, hrepfin⟩ : ∃ rep : L → L,
      (∀ x, connectedComponent (rep x) = connectedComponent x) ∧ (range rep).Finite := by
    rcases isEmpty_or_nonempty L with h | h
    · exact ⟨id, fun _ => rfl, toFinite _⟩
    · refine ⟨invFun connectedComponent ∘ connectedComponent, fun x => invFun_eq ⟨x, rfl⟩, ?_⟩
      rw [range_comp]
      exact hone.finite_components.image _
  let G : L → ℂ → N := fun x => G₀ (rep x)
  have hG : ∀ x, IsDiscMap (G x) := fun x => hG₀ _
  have hGY : ∀ x, MapsTo (G x) (closedBall 0 1) Y := fun x => hGY₀ _
  have hGs : ∀ x, G x '' sphere 0 1 = Subtype.val '' connectedComponent x := fun x => by
    rw [← hrep x]
    exact hGs₀ _
  obtain ⟨z₀, hz₀⟩ := hZp.nonempty
  set V : Set N := {x | x ∈ Y ∧ 0 < q x}
  set X := connectedComponentIn V z₀
  have hXV : X ⊆ V := connectedComponentIn_subset _ _
  have hZX : Z ⊆ X := hZp.2.subset_connectedComponentIn hz₀
    fun z hz => ⟨⟨hUh (hZU hz), hZφ hz⟩, hqZ z hz⟩
  by_contra! hnone
  have hout : ∀ x : L, Disjoint X (G x '' closedBall 0 1) := fun x => by
    refine ((hG x).subset_or_disjoint_of_disjoint_rim hY (hGY x)
      isPreconnected_connectedComponentIn (fun y hy => (hXV hy).1)
      (disjoint_left.2 fun y hy hy' => ?_)).resolve_left fun h =>
        hnone (G x) (hG x) (hGY x) (hZX.trans h)
    obtain ⟨w, -, rfl⟩ := (hGs x).le hy'
    exact (hXV hy).2.ne' w.2.2.2
  -- the closure of the part above the level and what it takes
  have hclose : closure X ⊆ K ∩ φ ⁻¹' {1} ∩ {x | 0 ≤ q x} := closure_minimal
    (fun y hy => ⟨⟨hqK (hXV hy).2.le, (hXV hy).1.2⟩, (hXV hy).2.le⟩)
    ((hK.isClosed.inter (isClosed_singleton.preimage hφ.contMDiff.continuous)).inter
      (isClosed_le continuous_const hq.continuous))
  have hcloseY : closure X ⊆ Y := fun y hy => ⟨hUh (hKU (hclose hy).1.1), (hclose hy).1.2⟩
  -- boxes at the points of the circles
  have hbox : ∀ x : L, x.1 ∈ closure X → ∃ W, IsOpen W ∧ x.1 ∈ W ∧
      (W ∩ L ⊆ Subtype.val '' connectedComponent x ∩ closure X) ∧
      W ∩ Y ⊆ closure X ∪ G x '' closedBall 0 1 := by
    intro x hx
    obtain ⟨W, hW, hxW, hWO, -, -, hconv⟩ := exists_submersion_box (him.prodMk_space hq)
      (hreg x.1 (hLY x.2).1.le x.2.2.1 x.2.2.2) (hO.mem_nhds (hLe.le x.2).1)
    have hWY : ∀ y ∈ W, (φ y).im = 0 → y ∈ Y := fun y hy h => ⟨hUh (hWO hy).1,
      hφ.eq_one_of_im_eq_zero (hUh (hWO hy).1 : (0 : ℝ) < _).le h
        (show (0 : ℝ) < (φ y).re from (hWO hy).2).le⟩
    set plus := W ∩ (fun y => ((φ y).im, q y)) ⁻¹' ({0} ×ˢ Ioi 0)
    set minus := W ∩ (fun y => ((φ y).im, q y)) ⁻¹' ({0} ×ˢ Iio 0)
    have hplus : plus ⊆ X := by
      obtain ⟨y, hyW, hyX⟩ := mem_closure_iff.1 hx W hW hxW
      have hyp : y ∈ plus := ⟨hyW, by simp [(hXV hyX).1.2], (hXV hyX).2⟩
      rw [show X = connectedComponentIn V y from connectedComponentIn_eq hyX]
      exact (hconv _ ((convex_singleton 0).prod (convex_Ioi 0))).1.subset_connectedComponentIn hyp
        fun w hw => ⟨hWY w hw.1 hw.2.1, hw.2.2⟩
    have hLW : W ∩ L ⊆ Subtype.val '' connectedComponent x ∩ closure X := by
      refine subset_inter ?_ fun y hy => closure_mono hplus ((hconv _ ((convex_singleton 0).prod
        (convex_Ioi 0))).2 y hy.1 (by simp [closure_prod_eq, hy.2.2.1, hy.2.2.2]))
      rintro y ⟨hy, hyL⟩
      have h0 := (hconv ({0} ×ˢ {0}) ((convex_singleton 0).prod (convex_singleton 0))).1
      have hsub : W ∩ (fun y => ((φ y).im, q y)) ⁻¹' ({0} ×ˢ {0}) ⊆ L := fun w hw =>
        hLe.ge ⟨hWO hw.1, hw.2.1, hw.2.2, zero_le_one⟩
      exact (connectedComponentIn_eq_image x.2) ▸ h0.subset_connectedComponentIn
        ⟨hxW, by simp [x.2.2.1], x.2.2.2⟩ hsub ⟨hy, by simp [hyL.2.1], hyL.2.2⟩
    refine ⟨W, hW, hxW, hLW, fun y hy => ?_⟩
    rcases lt_trichotomy (q y) 0 with h | h | h
    · -- the other side is in the disc
      obtain ⟨z, hz, hzx⟩ := (hGs x).ge ⟨x, mem_connectedComponent, rfl⟩
      obtain ⟨w, hwW, v, hv, hvw⟩ := mem_closure_iff.1
        ((hG x).mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le) W hW (hzx ▸ hxW)
      have hwY : w ∈ Y := hvw ▸ hGY x (ball_subset_closedBall hv)
      have hrim : w ∉ G x '' sphere 0 1 := by
        rintro ⟨s, hs, hsw⟩
        have := (hG x).injOn (sphere_subset_closedBall hs) (ball_subset_closedBall hv)
          (hsw.trans hvw.symm)
        exact (mem_ball_zero_iff.1 hv).ne (this ▸ mem_sphere_zero_iff_norm.1 hs)
      have hwm : w ∈ minus := by
        refine ⟨hwW, by simp [hwY.2], show q w < 0 from not_le.1 fun hw0 => ?_⟩
        rcases (show 0 ≤ q w from hw0).eq_or_lt with h' | h'
        · exact hrim (hGs x ▸ (hLW ⟨hwW, ⟨hqK h'.le, hwY.2, h'.symm⟩⟩).1)
        · exact disjoint_left.1 (hout x) (hplus ⟨hwW, by simp [hwY.2], h'⟩)
            ⟨v, ball_subset_closedBall hv, hvw⟩
      refine .inr (image_mono ball_subset_closedBall (((hG x).subset_or_disjoint_of_disjoint_rim hY
        (hGY x) (hconv _ ((convex_singleton 0).prod (convex_Iio 0))).1
        (fun w hw => hWY w hw.1 hw.2.1) (disjoint_left.2 fun w hw hw' => ?_)).resolve_right
          (fun hd => disjoint_left.1 hd hwm ⟨v, ball_subset_closedBall hv, hvw⟩)
          ⟨hy.1, by simp [hy.2.2], h⟩))
      obtain ⟨l, -, rfl⟩ := (hGs x).le hw'
      exact hw.2.2.ne l.2.2.2
    · exact .inl (hLW ⟨hy.1, hqK h.ge, hy.2.2, h⟩).2
    · exact .inl (subset_closure (hplus ⟨hy.1, by simp [hy.2.2], h⟩))
  choose! W hW hxW hWL hWY using hbox
  have hcirc : ∀ x : L, x.1 ∈ closure X → ∀ y ∈ connectedComponent x, (y : N) ∈ closure X := by
    intro x hx
    by_contra! h
    obtain ⟨y, hy, hy'⟩ := h
    let C := connectedComponent x
    obtain ⟨w, -, hw, hw'⟩ := (isPreconnected_connectedComponent (x := x))
      (⋃ z ∈ {z : L | (z : N) ∈ closure X}, Subtype.val ⁻¹' W z)
      (Subtype.val ⁻¹' (closure X))ᶜ
      (isOpen_biUnion fun z hz => (hW z hz).preimage continuous_subtype_val)
      (isClosed_closure.preimage continuous_subtype_val).isOpen_compl
      (fun z _ => (em ((z : N) ∈ closure X)).imp (fun h => mem_biUnion h (hxW z h)) id)
      ⟨x, mem_connectedComponent, mem_biUnion hx (hxW x hx)⟩ ⟨y, hy, hy'⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
    exact hw' (hWL z hz ⟨hwz, w.2⟩).2
  set I := {x : L | (x : N) ∈ closure X}
  set A := closure X ∪ ⋃ x ∈ I, G x '' closedBall 0 1
  have hAY : A ⊆ Y := union_subset hcloseY (iUnion₂_subset fun x _ => (hGY x).image_subset)
  have hAc : IsClosed A := by
    refine isClosed_closure.union ?_
    rw [show ⋃ x ∈ I, G x '' closedBall 0 1 = ⋃ y ∈ rep '' I, G₀ y '' closedBall 0 1 by
      rw [biUnion_image]]
    exact (hrepfin.subset (image_subset_range _ _)).isClosed_biUnion fun y _ =>
      (hG₀ y).isCompact_image.isClosed
  have hopen : ∀ a ∈ A, ∃ W : Set N, IsOpen W ∧ a ∈ W ∧ W ∩ Y ⊆ A := by
    intro a ha
    by_cases haX : a ∈ closure X
    · rcases (show 0 ≤ q a from (hclose haX).2).eq_or_lt with h | h
      · let x : L := ⟨a, (hclose haX).1.1, (hclose haX).1.2, h.symm⟩
        exact ⟨W x, hW x haX, hxW x haX, (hWY x haX).trans (union_subset_union_right _
          (subset_biUnion_of_mem (u := fun x => G x '' closedBall 0 1) (show x ∈ I from haX)))⟩
      · obtain ⟨W, hW, haW, hWY', hconn⟩ := exists_preconnected_zeros him
          (hφ.regular a (hcloseY haX).1.le (hcloseY haX).2)
          ((hO.inter (isOpen_lt continuous_const hq.continuous)).mem_nhds
            ⟨⟨hKU (hclose haX).1.1, by simp [(hcloseY haX).2]⟩, h⟩)
        refine ⟨W, hW, haW, fun z hz => .inl (subset_closure ?_)⟩
        obtain ⟨w, hwW, hwX⟩ := mem_closure_iff.1 haX W hW haW
        rw [show X = connectedComponentIn V w from connectedComponentIn_eq hwX]
        exact hconn.subset_connectedComponentIn ⟨hwW, by simp [(hXV hwX).1.2]⟩
          (show W ∩ {y | (φ y).im = 0} ⊆ V from fun u hu =>
            ⟨⟨hUh (hWY' hu.1).1.1, hφ.eq_one_of_im_eq_zero
              (hUh (hWY' hu.1).1.1 : (0 : ℝ) < _).le hu.2
              (show (0 : ℝ) < (φ u).re from (hWY' hu.1).1.2).le⟩, (hWY' hu.1).2⟩)
          ⟨hz.1, by simp [hz.2.2]⟩
    · obtain ⟨y, hy, v, hv, rfl⟩ : ∃ y ∈ I, a ∈ G y '' closedBall 0 1 := by
        simpa using ha.resolve_left haX
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hv' | hv'
      swap
      · obtain ⟨l, hl, hly⟩ := (hGs y).le
          (mem_image_of_mem (G y) (mem_sphere_zero_iff_norm.2 hv'))
        exact absurd (hly ▸ hcirc y hy l hl) haX
      obtain ⟨W, hW, hWe⟩ := (hG y).exists_isOpen_inter_eq hY (hGY y)
      refine ⟨W, hW, (hWe.ge (mem_image_of_mem _ (mem_ball_zero_iff.2 hv'))).2, fun z hz => ?_⟩
      exact .inr (mem_biUnion hy (image_mono ball_subset_closedBall (hWe.le ⟨hz.2, hz.1⟩)))
  choose! Ω hΩ haΩ hΩY using hopen
  have hz₀A : z₀ ∈ A := .inl (subset_closure (hZX hz₀))
  have hz₀S : z₀ ∈ P.sheet φ := ⟨(hAY hz₀A).1.le, (hAY hz₀A).2⟩
  obtain ⟨e, heQ, he0⟩ := hm z₀ hz₀S
  have hQS : connectedComponentIn (P.sheet φ) z₀ ⊆ P.sheet φ := connectedComponentIn_subset _ _
  obtain ⟨w, hw, hw1, hw2⟩ := (isPreconnected_connectedComponentIn (x := z₀) (F := P.sheet φ))
    ((⋃ a ∈ A, Ω a) ∩ {y | 0 < P.height y}) Aᶜ
    ((isOpen_biUnion hΩ).inter (isOpen_lt continuous_const P.continuous_height))
    hAc.isOpen_compl
    (fun y _ => (em (y ∈ A)).imp (fun h => ⟨mem_biUnion h (haΩ y h), (hAY h).1⟩) id)
    ⟨z₀, mem_connectedComponentIn hz₀S, mem_biUnion hz₀A (haΩ z₀ hz₀A), (hAY hz₀A).1⟩
    ⟨e, heQ, fun h => (hAY h).1.ne' he0⟩
  obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.1 hw1.1
  exact hw2 (hΩY a ha ⟨hwa, hw1.2, (hQS hw).2⟩)

end Canon.Sutured

end
