/-
Spin structures on an oriented surface and mod 2 classes on its oriented frame bundle.
-/
import Canon.Surface.SpinStructure
import Canon.Manifold.SpinStructure
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Mathlib.Topology.PartitionOfUnity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The vectors of the frames of an oriented surface

On an oriented surface the map from the oriented frame bundle to the bundle of nonzero tangent
vectors that keeps one vector of a frame has half planes as fibres.  So every map from a compact
Hausdorff space lifts along it, by a partition of unity, and two lifts of one map are homotopic
through straight segments.  Hence the map is bijective on fundamental groups, and composition with
it is a bijection from the spin structures on the bundle of nonzero tangent vectors,
`Surface.SpinStructureB`, to those on the oriented frame bundle, `Manifold.SpinStructureB`.

## Main definitions and results

* `Surface.frameVector o i`: the map sending a frame to its `i`-th vector.
* `Surface.exists_lift_frameVector`: maps from compact Hausdorff spaces lift to frames.
* `Surface.bijective_map_frameVector`: the map is bijective on fundamental groups.
* `Surface.exists_rotationLoop_frameVector_eq`: every fibre circle is, up to its direction, the
  image of a rotation loop.
* `Surface.SpinStructureB.existsUnique_comp_frameVector`: the bijection of spin structures.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- In a real vector bundle, a finite linear combination over a continuous base map, with
continuous coefficients, of maps into the fibres that are continuous wherever their coefficient
is not locally zero, is continuous into the total space. -/
theorem continuous_totalSpace_sum_smul_of_tsupport {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    (s : Finset ι) {f : Y → B} (hf : Continuous f) {c : ι → Y → ℝ} {v : ι → ∀ y, E (f y)}
    (hc : ∀ i ∈ s, Continuous (c i))
    (hv : ∀ i ∈ s, ∀ y ∈ tsupport (c i),
      ContinuousAt (fun y => (⟨f y, v i y⟩ : TotalSpace F E)) y) :
    Continuous (fun y => (⟨f y, ∑ i ∈ s, c i y • v i y⟩ : TotalSpace F E)) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hf.continuousAt, ?_⟩
  set e := trivializationAt F E (f y₀) with he
  have hmem : ∀ᶠ y in nhds y₀, f y ∈ e.baseSet :=
    hf.continuousAt.eventually
      ((trivializationAt F E (f y₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F E (f y₀)))
  have hsum : ContinuousAt (fun y => ∑ i ∈ s, c i y • (e ⟨f y, v i y⟩).2) y₀ := by
    refine tendsto_finsetSum s (fun i hi => ?_)
    by_cases hy : y₀ ∈ tsupport (c i)
    · exact (hc i hi).continuousAt.smul ((FiberBundle.continuousAt_totalSpace F
        (fun y => (⟨f y, v i y⟩ : TotalSpace F E)) (x₀ := y₀)).mp (hv i hi y₀ hy)).2
    · have h0 := notMem_tsupport_iff_eventuallyEq.1 hy
      refine (continuousAt_const (y := (0 : F))).congr ?_ |>.tendsto
      filter_upwards [h0] with y hy'
      rw [hy']
      exact (zero_smul ℝ _).symm
  refine hsum.congr ?_
  filter_upwards [hmem] with y hy
  have hlin := e.linear ℝ hy
  have h := map_sum (IsLinearMap.mk' _ hlin) (fun i => c i y • v i y) s
  simp only [IsLinearMap.mk'_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => (hlin.map_smul _ _).symm

end Bundle

namespace Surface

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] {o : Manifold.Orientation I S}

variable (o) in
/-- The map from the oriented frame bundle to the bundle of nonzero tangent vectors that sends a
frame to its `i`-th vector. -/
def frameVector (i : Fin (finrank ℝ E)) :
    C(OrientedFrameBundle o, PuncturedTangentBundle I S) where
  toFun p := ⟨⟨p.1.1, OrientedFrameBundle.vec p i⟩, by
    obtain ⟨b, -, hb⟩ := p.2
    change (p.1.2 i).2 ≠ 0
    rw [hb i]
    exact b.ne_zero i⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h1 : Continuous fun p : OrientedFrameBundle o => p.1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    exact h1.congr fun p => (OrientedFrameBundle.totalSpaceMk_vec p i).symm

/-- The entry of a frame at the index of its kept vector is that vector. -/
theorem frameVector_coe (i : Fin (finrank ℝ E)) (p : OrientedFrameBundle o) :
    (frameVector o i p).1 = p.1.2 i :=
  OrientedFrameBundle.totalSpaceMk_vec p i

/-- For a positively oriented basis `b` of a tangent space, a tuple of vectors at the point is a
positively oriented frame exactly when its determinant in `b` is positive. -/
theorem isOrientedFrame_mk_iff_det_pos {x : S}
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x)
    (t : Fin (finrank ℝ E) → TangentSpace I x) :
    IsOrientedFrame o (x, fun i => (⟨x, t i⟩ : TangentBundle I S)) ↔ 0 < b.det t := by
  constructor
  · rintro ⟨c, hc, ht⟩
    have hct : t = ⇑c := funext fun i => Bundle.TotalSpace.mk_inj.1 (ht i)
    rw [hct]
    exact (Basis.orientation_eq_iff_det_pos b c).1 (hb.trans hc.symm)
  · intro ht
    obtain ⟨hli, hsp⟩ := (b.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 ht.ne')
    refine ⟨Basis.mk hli hsp.ge, ?_, fun i => by rw [Basis.mk_apply]⟩
    rw [← hb, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
    exact ht

variable {i₀ k : Fin (finrank ℝ E)}

/-- With `k` the only index other than `i₀`, two linearly independent vectors, placed at `k` and
elsewhere, have nonzero determinant in every basis. -/
theorem det_update_ne_zero (hk : ∀ i, i ≠ i₀ → i = k) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Basis (Fin (finrank ℝ E)) ℝ W) {w e : W} (he : LinearIndependent ℝ ![w, e]) :
    b.det (Function.update (fun _ => w) k e) ≠ 0 := by
  have : FiniteDimensional ℝ W := b.finiteDimensional_of_finite
  refine isUnit_iff_ne_zero.1 ((b.is_basis_iff_det).1 ?_)
  have hinj : Function.Injective fun i : Fin (finrank ℝ E) =>
      if i = k then (1 : Fin 2) else 0 := by
    intro i j hij
    dsimp only at hij
    have h' : ∀ m, m ≠ k → m = i₀ := fun m hm => by
      by_contra hne
      exact hm (hk m hne)
    split_ifs at hij with hi hj hj
    · exact hi.trans hj.symm
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact (h' i hi).trans (h' j hj).symm
  have heq : Function.update (fun _ => w) k e =
      ![w, e] ∘ fun i : Fin (finrank ℝ E) => if i = k then (1 : Fin 2) else 0 := by
    funext i
    rcases eq_or_ne i k with rfl | h
    · simp
    · simp [h]
  have hli : LinearIndependent ℝ (Function.update (fun _ => w) k e) := by
    rw [heq]
    exact he.comp _ hinj
  exact ⟨hli, hli.span_eq_top_of_card_eq_finrank'
    ((Fintype.card_fin _).trans (by simpa using (finrank_eq_card_basis b).symm))⟩

/-- Near a nonzero tangent vector there is a second vector field that completes the nearby vectors
to positively oriented frames: a constant vector in the chart at the foot point. -/
theorem exists_isOpen_secondVector (hik : i₀ ≠ k) (hk : ∀ i, i ≠ i₀ → i = k)
    (v₁ : PuncturedTangentBundle I S) :
    ∃ U : Set (PuncturedTangentBundle I S), IsOpen U ∧ v₁ ∈ U ∧
      ∃ e : ∀ v : PuncturedTangentBundle I S, TangentSpace I v.1.1,
        ContinuousOn (fun v => (⟨v.1.1, e v⟩ : TangentBundle I S)) U ∧
        ∀ v ∈ U, IsOrientedFrame o (v.1.1, fun i =>
          (⟨v.1.1, Function.update (fun _ => v.1.2) k (e v) i⟩ : TangentBundle I S)) := by
  have hpos : 0 < finrank ℝ E := Nat.zero_lt_of_lt i₀.isLt
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hpos
  obtain ⟨⟨x₁, w⟩, hw⟩ := v₁
  obtain ⟨⟨⟨y, F⟩, b, hb, _⟩, hp⟩ := OrientedFrameBundle.exists_proj_eq o hpos x₁
  change y = x₁ at hp
  subst hp
  change b.orientation = o.toFun y at hb
  change w ≠ 0 at hw
  -- the basis and the vector, read in the model vector space
  let bE : Basis (Fin (finrank ℝ E)) ℝ E := b
  let wE : E := w
  -- a second vector at the point
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : E, 0 < bE.det (Function.update (fun _ => wE) k e₁) := by
    suffices h : ∃ e, bE.det (Function.update (fun _ => wE) k e) ≠ 0 by
      obtain ⟨e, he⟩ := h
      refine ⟨bE.det (Function.update (fun _ => wE) k e) • e, ?_⟩
      rw [AlternatingMap.map_update_smul, smul_eq_mul]
      exact mul_self_pos.2 he
    have h1 : 1 < finrank ℝ E := by
      have := i₀.isLt
      have := k.isLt
      have : (i₀ : ℕ) ≠ k := fun h => hik (Fin.ext h)
      omega
    obtain ⟨e, he⟩ := exists_linearIndependent_pair_of_one_lt_finrank
      (R := ℝ) (M := E) h1 (x := wE) hw
    exact ⟨e, det_update_ne_zero hk bE he⟩
  obtain ⟨V, hVsub, hVo, hxV⟩ := eventually_nhds_iff.1 (o.locally_const y)
  have hVsub' : ∀ z, ∃ A : TangentSpace I z ≃ₗ[ℝ] TangentSpace I y, z ∈ V →
      (∀ u, A u = tangentCoordChange I z y z u) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun z) = o.toFun y := by
    intro z
    by_cases hz : z ∈ V
    · obtain ⟨A, h1, h2⟩ := hVsub z hz
      exact ⟨A, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨LinearEquiv.refl ℝ E, fun h => absurd h hz⟩
  choose A hA' using hVsub'
  set T := trivializationAt E (TangentSpace I : S → Type _) y
  -- the vectors near `(y, w)` that make a positive frame with `e₁` in the chart at `y`
  set D : PuncturedTangentBundle I S → ℝ := fun v =>
    bE.det (Function.update (fun _ => (T v.1).2) k e₁) with hD
  set W : Set (PuncturedTangentBundle I S) :=
    PuncturedTangentBundle.proj ⁻¹' (V ∩ (chartAt H y).source) with hW
  have hWo : IsOpen W :=
    (hVo.inter (chartAt H y).open_source).preimage PuncturedTangentBundle.proj.continuous
  have hsrc : ∀ v ∈ W, v.1.1 ∈ (extChartAt I y).source := fun v hv => by
    rw [extChartAt_source]
    exact hv.2
  have hbd : Continuous fun u : Fin (finrank ℝ E) → E => bE.det u := by
    have h : (fun u : Fin (finrank ℝ E) → E => bE.det u) =
        fun u => (Matrix.of fun i j => bE.repr (u j) i).det := by
      funext u
      rw [Basis.det_apply]
      rfl
    rw [h]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    exact (LinearMap.continuous_of_finiteDimensional (bE.coord i)).comp (continuous_apply j)
  have hTc : ContinuousOn (fun v : PuncturedTangentBundle I S => (T v.1).2) W :=
    continuous_snd.comp_continuousOn (T.continuousOn.comp continuous_subtype_val.continuousOn
      fun v hv => (T.mem_source).2 hv.2)
  have hDc : ContinuousOn D W := by
    refine hbd.comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    rcases eq_or_ne i k with rfl | h
    · simp only [Function.update_self]
      exact continuousOn_const
    · simp only [Function.update_of_ne h]
      exact hTc
  refine ⟨W ∩ D ⁻¹' Set.Ioi 0, hDc.isOpen_inter_preimage hWo isOpen_Ioi, ?_,
    fun v => tangentCoordChange I y v.1.1 v.1.1 e₁, ?_, ?_⟩
  · refine ⟨⟨hxV, mem_chart_source H y⟩, ?_⟩
    show (0 : ℝ) < bE.det (Function.update (fun _ => tangentCoordChange I y y y wE) k e₁)
    rw [tangentCoordChange_self (mem_extChartAt_source y)]
    exact he₁
  · refine ContinuousOn.mono ?_ Set.inter_subset_left
    intro v₂ hv₂
    refine ContinuousAt.continuousWithinAt ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨PuncturedTangentBundle.proj.continuous.continuousAt, ?_⟩
    set x₂ : S := PuncturedTangentBundle.proj v₂
    have hpc : Continuous fun v : PuncturedTangentBundle I S => v.1.1 :=
      PuncturedTangentBundle.proj.continuous
    have hev : ∀ᶠ v in 𝓝 v₂, ((trivializationAt E (TangentSpace I) v₂.1.1)
        (⟨v.1.1, tangentCoordChange I y v.1.1 v.1.1 e₁⟩ : TangentBundle I S)).2 =
          tangentCoordChange I y v₂.1.1 v.1.1 e₁ := by
      filter_upwards [hpc.continuousAt (chart_source_mem_nhds H v₂.1.1), hWo.mem_nhds hv₂]
        with v hv hvW
      change tangentCoordChange I v.1.1 v₂.1.1 v.1.1
        (tangentCoordChange I y v.1.1 v.1.1 e₁) = _
      exact tangentCoordChange_comp
        ⟨⟨hsrc v hvW, mem_extChartAt_source _⟩, by rwa [extChartAt_source]⟩
    refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
    have hopen : IsOpen ((extChartAt I y).source ∩ (extChartAt I v₂.1.1).source) :=
      (isOpen_extChartAt_source y).inter (isOpen_extChartAt_source v₂.1.1)
    have hat : ContinuousAt (tangentCoordChange I y v₂.1.1) v₂.1.1 :=
      (continuousOn_tangentCoordChange y v₂.1.1).continuousAt
        (hopen.mem_nhds ⟨hsrc v₂ hv₂, mem_extChartAt_source _⟩)
    exact (ContinuousAt.comp (g := tangentCoordChange I y v₂.1.1)
      (f := fun v : PuncturedTangentBundle I S => v.1.1) hat
      hpc.continuousAt).clm_apply continuousAt_const
  · intro v hv
    obtain ⟨hAv, hAo⟩ := hA' v.1.1 hv.1.1
    have hsymm : (A v.1.1).symm e₁ = tangentCoordChange I y v.1.1 v.1.1 e₁ :=
      (LinearEquiv.symm_apply_eq (A v.1.1)).2 ((hAv _).trans
        ((tangentCoordChange_comp ⟨⟨hsrc v hv.1, mem_extChartAt_source _⟩, hsrc v hv.1⟩).trans
          (tangentCoordChange_self (hsrc v hv.1)))).symm
    have hb' : (b.map (A v.1.1).symm).orientation = o.toFun v.1.1 := by
      rw [Basis.orientation_map, hb, ← hAo, ← Orientation.map_symm, Equiv.symm_apply_apply]
    rw [isOrientedFrame_mk_iff_det_pos _ hb', Basis.det_map, LinearEquiv.symm_symm]
    have ht : ⇑(A v.1.1) ∘ Function.update (fun _ => v.1.2) k
        (tangentCoordChange I y v.1.1 v.1.1 e₁) =
        Function.update (fun _ => (T v.1).2) k e₁ := by
      refine (Function.comp_update _ _ _ _).trans (congrArg₂
        (fun (c : Fin (finrank ℝ E) → E) (a : E) => Function.update c k a) ?_ ?_)
      · exact funext fun i => hAv v.1.2
      · exact (congrArg (A v.1.1) hsymm.symm).trans ((A v.1.1).apply_symm_apply e₁)
    rw [ht]
    exact hv.2

/-- Maps from a compact Hausdorff space to the bundle of nonzero tangent vectors lift along
`frameVector`: second vectors chosen locally are added with a partition of unity. -/
theorem exists_lift_frameVector (hik : i₀ ≠ k) (hk : ∀ i, i ≠ i₀ → i = k) {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] (f : C(X, PuncturedTangentBundle I S)) :
    ∃ L : C(X, OrientedFrameBundle o), ∀ x, frameVector o i₀ (L x) = f x := by
  choose U hUo hvU e hec hpos using fun v => exists_isOpen_secondVector (o := o) hik hk v
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => f ⁻¹' U (f x))
    (fun x => (hUo _).preimage f.continuous) fun x _ => Set.mem_iUnion.2 ⟨x, hvU _⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun x : s => f ⁻¹' U (f x.1)) (fun x => (hUo _).preimage f.continuous) (fun y _ => by
      obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ y))
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hy⟩)
  let E' : ∀ y : X, TangentSpace I (f y).1.1 := fun y =>
    ∑ i, ρ i y • e (f i.1) (f y)
  have hmem : ∀ y, IsOrientedFrame o ((f y).1.1, fun j =>
      (⟨(f y).1.1, Function.update (fun _ => (f y).1.2) k (E' y) j⟩ : TangentBundle I S)) := by
    intro y
    obtain ⟨⟨⟨z, F⟩, b, hb, _⟩, hp⟩ := OrientedFrameBundle.exists_proj_eq o
      (Nat.zero_lt_of_lt i₀.isLt) (f y).1.1
    change z = (f y).1.1 at hp
    subst hp
    change b.orientation = o.toFun (f y).1.1 at hb
    rw [isOrientedFrame_mk_iff_det_pos b hb]
    have hsum : b.det (Function.update (fun _ => (f y).1.2) k (E' y)) =
        ∑ i, ρ i y * b.det (Function.update (fun _ => (f y).1.2) k (e (f i.1) (f y))) := by
      show (b.det.toMultilinearMap.toLinearMap (fun _ => (f y).1.2) k) (E' y) = _
      simp only [E', map_sum, map_smul, smul_eq_mul]
      rfl
    have hone : ∑ i, ρ i y = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (Set.mem_univ y)
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset s), ρ i y ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hone]; exact one_ne_zero)
    have hterm : ∀ j, ρ j y ≠ 0 →
        0 < b.det (Function.update (fun _ => (f y).1.2) k (e (f j.1) (f y))) := fun j hj =>
      (isOrientedFrame_mk_iff_det_pos b hb _).1
        (hpos _ _ (hρ j (subset_tsupport _ (Function.mem_support.2 hj))))
    rw [hsum]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i,
      mul_pos ((ρ.nonneg i y).lt_of_ne' hi) (hterm i hi)⟩
    rcases eq_or_ne (ρ j y) 0 with h0 | h0
    · rw [h0, zero_mul]
    · exact mul_nonneg (ρ.nonneg j y) (hterm j h0).le
  have hcont : Continuous fun y => (⟨((f y).1.1, fun j =>
      (⟨(f y).1.1, Function.update (fun _ => (f y).1.2) k (E' y) j⟩ : TangentBundle I S)),
      hmem y⟩ : OrientedFrameBundle o) := by
    have hproj : Continuous fun y => (f y).1.1 :=
      PuncturedTangentBundle.proj.continuous.comp f.continuous
    refine Continuous.subtype_mk (hproj.prodMk (continuous_pi fun j => ?_)) _
    rcases eq_or_ne j k with rfl | h
    · simp only [Function.update_self]
      refine Bundle.continuous_totalSpace_sum_smul_of_tsupport (F := E)
        (E := (TangentSpace I : S → Type _)) Finset.univ hproj (fun i _ => (ρ i).continuous)
        fun i _ y hy => ?_
      exact ((hec (f i.1)).continuousAt ((hUo _).mem_nhds (hρ i hy))).comp
        (g := fun v : PuncturedTangentBundle I S => (⟨v.1.1, e (f i.1) v⟩ : TangentBundle I S))
        f.continuous.continuousAt
    · simp only [Function.update_of_ne h]
      exact continuous_subtype_val.comp f.continuous
  refine ⟨⟨_, hcont⟩, fun y => Subtype.ext ?_⟩
  rw [frameVector_coe]
  show (⟨(f y).1.1, Function.update (fun _ => (f y).1.2) k (E' y) i₀⟩ : TangentBundle I S) = _
  rw [Function.update_of_ne hik]

/-- Two maps into the oriented frame bundle whose frames have the same `i₀`-th vectors are
homotopic. -/
theorem homotopic_of_frameVector_eq (hik : i₀ ≠ k) (hk : ∀ i, i ≠ i₀ → i = k) {P : Type*}
    [TopologicalSpace P] (a b : C(P, OrientedFrameBundle o))
    (h : ∀ p, frameVector o i₀ (a p) = frameVector o i₀ (b p)) : a.Homotopic b := by
  refine OrientedFrameBundle.homotopic_of_eq_off a b k (fun p => ?_) fun p i hi => ?_
  · exact congrArg (fun v : PuncturedTangentBundle I S => v.1.1) (h p)
  · obtain rfl : i = i₀ := by
      by_contra hne
      exact hi (hk i hne)
    rw [← frameVector_coe, ← frameVector_coe, h p]

/-- Two frames with the same `i₀`-th vector are joined by a path of frames with that vector. -/
theorem exists_path_frameVector_eq (hik : i₀ ≠ k) (hk : ∀ i, i ≠ i₀ → i = k)
    (a b : OrientedFrameBundle o) (h : frameVector o i₀ a = frameVector o i₀ b) :
    ∃ q : Path a b, ∀ t, frameVector o i₀ (q t) = frameVector o i₀ a := by
  have hvec : ∀ i, i ≠ k → a.1.2 i = b.1.2 i := fun i hi => by
    obtain rfl : i = i₀ := by
      by_contra hne
      exact hi (hk i hne)
    rw [← frameVector_coe, ← frameVector_coe, h]
  have hbase : a.1.1 = b.1.1 := congrArg (fun v : PuncturedTangentBundle I S => v.1.1) h
  let w : TangentSpace I a.1.1 :=
    cast (congrArg (TangentSpace I) hbase.symm) (OrientedFrameBundle.vec b k)
  have hw : (⟨a.1.1, w⟩ : TangentBundle I S) = b.1.2 k :=
    (Bundle.TotalSpace.mk_cast hbase.symm (OrientedFrameBundle.vec b k)).trans
      (OrientedFrameBundle.totalSpaceMk_vec b k)
  let γ : unitInterval → OrientedFrameBundle o := fun t =>
    ⟨(a.1.1, Function.update a.1.2 k
      ⟨a.1.1, (1 - (t : ℝ)) • OrientedFrameBundle.vec a k + (t : ℝ) • w⟩),
      OrientedFrameBundle.isOrientedFrame_update_segment a b k hvec hw t.2.1 t.2.2⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun i => ?_)) _
    rcases eq_or_ne i k with rfl | hi
    · simp only [Function.update_self]
      refine (FiberBundle.continuous_totalSpaceMk E (TangentSpace I : S → Type _) a.1.1).comp ?_
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    · simp only [Function.update_of_ne hi]
      exact continuous_const
  refine ⟨⟨⟨γ, hγ⟩, ?_, ?_⟩, fun t => Subtype.ext ?_⟩
  · refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    change Function.update a.1.2 k _ i = a.1.2 i
    rcases eq_or_ne i k with rfl | hi
    · rw [Function.update_self]
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact OrientedFrameBundle.totalSpaceMk_vec a _
    · rw [Function.update_of_ne hi]
  · refine Subtype.ext (Prod.ext hbase (funext fun i => ?_))
    change Function.update a.1.2 k _ i = b.1.2 i
    rcases eq_or_ne i k with rfl | hi
    · rw [Function.update_self]
      simp only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
      exact hw
    · rw [Function.update_of_ne hi]
      exact hvec i hi
  · rw [frameVector_coe, frameVector_coe]
    exact Function.update_of_ne hik _ _

/-- The map sending a frame to its `i₀`-th vector is bijective on fundamental groups. -/
theorem bijective_map_frameVector (hik : i₀ ≠ k) (hk : ∀ i, i ≠ i₀ → i = k)
    (p₀ : OrientedFrameBundle o) :
    Function.Bijective (FundamentalGroup.map (frameVector o i₀) p₀) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap γ
    have hrep := FundamentalGroup.representsLoop_fromPath γ c hc
    obtain ⟨v₁, ⟨F⟩⟩ := (hrep.map (frameVector o i₀)).eq_one_iff_nullhomotopic.1 hg
    obtain ⟨L, hL⟩ := exists_lift_frameVector (o := o) hik hk F.toContinuousMap
    have h0 : c.Homotopic (L.comp ((ContinuousMap.const Circle 0).prodMk (.id Circle))) :=
      homotopic_of_frameVector_eq hik hk _ _ fun z =>
        ((hL (0, z)).trans (F.apply_zero z)).symm
    have h1 : (L.comp ((ContinuousMap.const Circle 1).prodMk (.id Circle))).Homotopic
        (ContinuousMap.const Circle (L (1, 1))) :=
      homotopic_of_frameVector_eq hik hk _ _ fun z =>
        ((hL (1, z)).trans (F.apply_one z)).trans ((hL (1, 1)).trans (F.apply_one 1)).symm
    have h01 : (L.comp ((ContinuousMap.const Circle 0).prodMk (.id Circle))).Homotopic
        (L.comp ((ContinuousMap.const Circle 1).prodMk (.id Circle))) :=
      ⟨{ toContinuousMap := L, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
    exact hrep.eq_one_iff_nullhomotopic.2 ⟨_, (h0.trans h01).trans h1⟩
  · intro β
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath β)
    obtain ⟨L, hL⟩ := exists_lift_frameVector (o := o) hik hk γ.toContinuousMap
    have e0 : frameVector o i₀ (L 0) = frameVector o i₀ p₀ := (hL 0).trans γ.source
    have e1 : frameVector o i₀ (L 1) = frameVector o i₀ p₀ := (hL 1).trans γ.target
    obtain ⟨q₀, hq₀⟩ := exists_path_frameVector_eq hik hk p₀ (L 0) e0.symm
    obtain ⟨q₁, hq₁⟩ := exists_path_frameVector_eq hik hk (L 1) p₀ e1
    let l : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
    refine ⟨Path.Homotopic.Quotient.mk ((q₀.trans l).trans q₁), ?_⟩
    have hpath : ((q₀.trans l).trans q₁).map (frameVector o i₀).continuous =
        ((Path.refl _).trans γ).trans (Path.refl _) := by
      refine Path.ext (funext fun u => ?_)
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs with h h'
      · exact hq₀ _
      · exact hL _
      · exact (hq₁ _).trans e1
    change Path.Homotopic.Quotient.mk (((q₀.trans l).trans q₁).map (frameVector o i₀).continuous) =
      Path.Homotopic.Quotient.mk γ
    rw [hpath]
    exact Path.Homotopic.Quotient.eq.2
      (Path.Homotopic.trans ⟨Path.Homotopy.transRefl _⟩ ⟨Path.Homotopy.reflTrans γ⟩)

/-- Every fibre circle is the image of a rotation loop or is one run backwards: a nonzero vector
`v` and a second vector, or its opposite, make a positively oriented frame. -/
theorem exists_rotationLoop_frameVector_eq (hik : i₀ ≠ k) (hk : ∀ i, i ≠ i₀ → i = k)
    (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) :
    ∃ p : OrientedFrameBundle o,
      (∀ z, (frameVector o i₀).comp (OrientedFrameBundle.rotationLoop p i₀ k hik) z =
        fibreCircle v e h z) ∨
      (∀ z, (frameVector o i₀).comp (OrientedFrameBundle.rotationLoop p i₀ k hik) z =
        fibreCircle v e h z⁻¹) := by
  have hpos : 0 < finrank ℝ E := Nat.zero_lt_of_lt i₀.isLt
  obtain ⟨⟨x, w⟩, hw⟩ := v
  change TangentSpace I x at e
  change LinearIndependent ℝ ![w, e] at h
  obtain ⟨⟨⟨y, F⟩, b, hb, _⟩, hp⟩ := OrientedFrameBundle.exists_proj_eq o hpos x
  change y = x at hp
  subst hp
  change b.orientation = o.toFun y at hb
  have hne : b.det (Function.update (fun _ => w) k e) ≠ 0 := det_update_ne_zero hk b h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : 0 < b.det (Function.update (fun _ => w) k (-e)) := by
      rw [← neg_one_smul ℝ e, AlternatingMap.map_update_smul, smul_eq_mul]
      linarith
    refine ⟨⟨(y, fun i => ⟨y, Function.update (fun _ => w) k (-e) i⟩),
      (isOrientedFrame_mk_iff_det_pos b hb _).2 hmem⟩, Or.inr fun z => Subtype.ext ?_⟩
    show (⟨y, OrientedFrameBundle.rotatedVec _ i₀ k z i₀⟩ : TangentBundle I S) =
      ⟨y, ((z⁻¹ : Circle) : ℂ).re • w + ((z⁻¹ : Circle) : ℂ).im • e⟩
    unfold OrientedFrameBundle.rotatedVec
    rw [if_pos rfl]
    simp only [OrientedFrameBundle.vec, Function.update_of_ne hik, Function.update_self,
      Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, smul_neg, neg_smul]
  · refine ⟨⟨(y, fun i => ⟨y, Function.update (fun _ => w) k e i⟩),
      (isOrientedFrame_mk_iff_det_pos b hb _).2 hgt⟩, Or.inl fun z => Subtype.ext ?_⟩
    show (⟨y, OrientedFrameBundle.rotatedVec _ i₀ k z i₀⟩ : TangentBundle I S) =
      ⟨y, (z : ℂ).re • w + (z : ℂ).im • e⟩
    unfold OrientedFrameBundle.rotatedVec
    rw [if_pos rfl]
    simp only [OrientedFrameBundle.vec, Function.update_of_ne hik, Function.update_self]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- On a connected oriented surface composition with `frameVector` is a bijection from spin
structures on the nonzero tangent vectors to spin structures on the oriented frames: every one of
the latter is the composition of exactly one of the former. -/
theorem SpinStructureB.existsUnique_comp_frameVector [hdim : Fact (finrank ℝ E = 2)]
    [ConnectedSpace S] (i₀ : Fin (finrank ℝ E)) (p₀ : OrientedFrameBundle o)
    (η : Manifold.SpinStructureB o p₀) :
    ∃! ξ : SpinStructureB I S (frameVector o i₀ p₀),
      ξ.1.comp (FundamentalGroup.map (frameVector o i₀) p₀) = η.1 := by
  obtain ⟨k, hik, hk⟩ : ∃ k, i₀ ≠ k ∧ ∀ i, i ≠ i₀ → i = k := by
    have hd : finrank ℝ E = 2 := hdim.out
    have hi := i₀.isLt
    refine ⟨⟨1 - (i₀ : ℕ), by omega⟩, fun h => ?_, fun i h => Fin.ext ?_⟩
    · have := congrArg Fin.val h
      simp only at this
      omega
    · have h' : (i : ℕ) ≠ i₀ := fun he => h (Fin.ext he)
      have := i.isLt
      show (i : ℕ) = 1 - (i₀ : ℕ)
      omega
  have hbij := bijective_map_frameVector (o := o) hik hk p₀
  let Φ := MulEquiv.ofBijective (FundamentalGroup.map (frameVector o i₀) p₀) hbij
  refine ⟨⟨η.1.comp Φ.symm.toMonoidHom, fun v e h g hg => ?_, ⟨o⟩⟩, ?_, fun ξ hξ => ?_⟩
  · obtain ⟨p, hp⟩ := exists_rotationLoop_frameVector_eq (o := o) hik hk v e h
    obtain ⟨q⟩ := OrientedFrameBundle.joined p₀ p
    let q' := q.cast rfl (OrientedFrameBundle.rotationLoop_one p i₀ k hik)
    have hg' := FundamentalGroup.representsLoop_symm_circleClass q'
    set g' := (FundamentalGroup.fundamentalGroupMulEquivOfPath q').symm
      (FundamentalGroup.circleClass (OrientedFrameBundle.rotationLoop p i₀ k hik))
    have hη : η.1 g' = -1 := η.2 p i₀ k hik g' hg'
    have hconj : IsConj g (Φ g') ∨ IsConj g (Φ g'⁻¹) := by
      rcases hp with hp | hp
      · refine Or.inl (hg.isConj ?_)
        rw [← show (frameVector o i₀).comp (OrientedFrameBundle.rotationLoop p i₀ k hik) =
          fibreCircle v e h from ContinuousMap.ext hp]
        exact hg'.map _
      · refine Or.inr (hg.isConj ?_)
        rw [map_inv]
        exact (hg'.map _).inv fun z => by rw [hp, inv_inv]
    have hval : ∀ x, IsConj g (Φ x) → η.1 (Φ.symm g) = η.1 x := fun x hx => by
      have := (η.1.comp Φ.symm.toMonoidHom).map_isConj hx
      simpa using (isConj_iff_eq.1 this)
    show η.1 (Φ.symm g) = -1
    rcases hconj with hx | hx
    · rw [hval _ hx, hη]
    · rw [hval _ hx, map_inv, hη, inv_neg, inv_one]
  · refine MonoidHom.ext fun g => ?_
    exact congrArg η.1 (Φ.symm_apply_apply g)
  · refine SpinStructureB.ext (MonoidHom.ext fun g => ?_)
    show ξ.1 g = η.1 (Φ.symm g)
    rw [← DFunLike.congr_fun hξ (Φ.symm g), MonoidHom.comp_apply]
    exact congrArg ξ.1 (Φ.apply_symm_apply g).symm

end Surface
