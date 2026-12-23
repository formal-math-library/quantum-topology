/-
A parallel of a sphere pinched at a crossing goes round a meridian of the other sphere.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.Count
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.Families
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.PinchedLinear

/-!
# A pinched parallel at a crossing

At a crossing of the core of `F i` with that of `G j` along a fibre of `F i`, the parallel of
`G j` at a height which is a small multiple of the distance to the crossing avoids both families
off the crossing.  A small circle of it about the crossing is, in the coordinates of `F i`, close
to a constant off the second sphere times the image of the circle under the derivative of the
normal coordinate, so its value in a commutative group is that of the meridian of `F i` to the
sign of this derivative.

## Main definitions

* `SimplyConnectedFour.normalPoint`: a point of a tube with normal coordinate in `ℂ`.
* `SimplyConnectedFour.HasMeridianValue`: all meridians of a sphere have one value.

## Main results

* `SimplyConnectedFour.exists_crossingData`: the pinched parallel at a crossing.
-/

open Set Function Filter Topology Metric HandleCalculus.Wall Canon.Skein
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {M : ClosedFour}

/-- The point of a tube over `x` with the normal coordinate `w`. -/
def normalPoint (F : SphereModel → M.carrier) (q : S2 × ℂ) : M.carrier :=
  F (q.1, Complex.orthonormalBasisOneI.repr q.2)

/-- Points given by coordinates are normal points. -/
theorem chartTube_eq_normalPoint (F : SphereModel → M.carrier) (o : S2) (z w : ℂ) :
    chartTube F o (z, w) = normalPoint F (planeChart o z, w) := rfl

/-- A normal point is on the core exactly over the zero coordinate. -/
theorem normalPoint_mem_core_iff {F : SphereModel → M.carrier} (hF : IsSphereTube M F) {x : S2}
    {w : ℂ} : normalPoint F (x, w) ∈ sphereCore F ↔ w = 0 :=
  hF.mem_core_iff.trans Complex.orthonormalBasisOneI.repr.map_eq_zero_iff

/-- The normal point over zero is on the core. -/
theorem normalPoint_zero (F : SphereModel → M.carrier) (x : S2) :
    normalPoint F (x, 0) = F (x, 0) := by
  rw [normalPoint, map_zero]

/-- Normal points depend continuously on the coordinates. -/
theorem continuous_normalPoint {F : SphereModel → M.carrier} (hF : IsSphereTube M F) :
    Continuous (normalPoint F) :=
  hF.isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_snd))

variable {S : Set M.carrier} [PathConnectedSpace ↥S] {x₀ : ↥S} {A : Type*} [CommGroup A]

/-- Every meridian of `F` about a point off `B`, of a radius for which the punctured disc lies in
`S`, has the value `m`. -/
def HasMeridianValue (ρ : FundamentalGroup ↥S x₀ →* A) (F : SphereModel → M.carrier)
    (B : Set M.carrier) (m : A) : Prop :=
  ∀ (x : S2) (r : ℝ) (c : C(ℝ, ↥S)), F (x, 0) ∉ B → IsGoodRadius S (normalPoint F) x r →
    (∀ t, (c t : M.carrier) = normalPoint F (x, r * turn t)) → transport ρ c 0 1 = m

/-- **The pinched parallel at a crossing.** -/
theorem exists_crossingData {ι κ : Type*} [Finite ι] [Finite κ]
    {F : ι → SphereModel → M.carrier} {G : κ → SphereModel → M.carrier}
    (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j)))
    (hcr : ∀ i j, ∃ s, IsCrossed (F i) (G j) s) {O : Set M.carrier} (hO : IsOpen O)
    (hFO : ∀ i, sphereCore (F i) ⊆ O)
    (hS : S = O \ ((⋃ i, sphereCore (F i)) ∪ ⋃ j, sphereCore (G j)))
    {ρ : FundamentalGroup ↥S x₀ →* A} {i : ι} {j : κ} {m : A}
    (hm : HasMeridianValue ρ (F i) (⋃ j, sphereCore (G j)) m) {o o' : S2} {u : ℂ}
    (hu : chartTube (G j) o (u, 0) ∈ sphereCore (F i))
    (ho' : F i (-o', 0) ∉ sphereCore (G j)) :
    chartTube (G j) o (u, 0) ∈ range (chartTube (F i) o') ∧
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => crossingNormal (G j) (F i) o o' (w, 0)) D u ∧
      D.det ≠ 0 ∧ ∃ δ₀ > 0, ∃ η > 0,
        (∀ x w : ℂ, ‖x - u‖ < η → w ≠ 0 → ‖w‖ ≤ δ₀ * ‖x - u‖ → chartTube (G j) o (x, w) ∈ S) ∧
        ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ h : ℂ → ℝ, Continuous h → 0 < h u → h u ≤ 1 →
          ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ c : C(ℝ, ↥S),
            (∀ t, (c t : M.carrier) = chartTube (G j) o
              (u + (r : ℂ) * turn t, ((δ * (r * h (u + (r : ℂ) * turn t)) : ℝ) : ℂ))) →
            transport ρ c 0 1 = m ^ planeSign D := by
  -- the crossing
  obtain ⟨s, hs, hloc⟩ := hcr i j
  have hy₀G : chartTube (G j) o (u, 0) ∈ sphereCore (G j) :=
    ((hG j).chartTube_mem_core_iff o).2 rfl
  obtain ⟨p, hp, hpy⟩ := hs.subset ⟨hu, hy₀G⟩
  have hpo : p ≠ -o' := fun h => ho' (by
    rw [← h, show F i (p, 0) = _ from hpy]
    exact hy₀G)
  set z₀ := planeCoord o' p
  have hz₀ : planeChart o' z₀ = p := planeChart_planeCoord hpo
  have hy₀ : chartTube (F i) o' (z₀, 0) = chartTube (G j) o (u, 0) := by
    rw [chartTube_zero, hz₀]
    exact hpy
  have hr : chartTube (G j) o (u, 0) ∈ range (chartTube (F i) o') := hy₀ ▸ mem_range_self _
  refine ⟨hr, ?_⟩
  obtain ⟨U, hU, hpU, hUe⟩ := hloc p hp
  -- the neighbourhood in which the cores are the two axes
  set U' : Set M.carrier := (U ∩ O ∩ range (chartTube (F i) o')) \
    ((⋃ i' : {i' // i' ≠ i}, sphereCore (F i')) ∪ ⋃ j' : {j' // j' ≠ j}, sphereCore (G j'))
  have hU' : IsOpen U' := ((hU.inter hO).inter ((hF i).isOpen_range_chartTube o')).sdiff
    ((isClosed_iUnion_of_finite fun i' : {i' // i' ≠ i} => (hF i').isClosed_core).union
      (isClosed_iUnion_of_finite fun j' : {j' // j' ≠ j} => (hG j').isClosed_core))
  have hy₀U : chartTube (F i) o' (z₀, 0) ∈ U' := by
    refine ⟨⟨⟨?_, hy₀ ▸ hFO i hu⟩, mem_range_self _⟩, ?_⟩
    · rw [hy₀, ← show F i (p, 0) = _ from hpy]
      exact hpU
    rw [hy₀]
    rintro (h | h)
    · obtain ⟨⟨i', hi⟩, hy⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hFd hi) hy hu
    · obtain ⟨⟨j', hj⟩, hy⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hGd hj) hy hy₀G
  have hcoreG : ∀ z w : ℂ, chartTube (F i) o' (z, w) ∈ U' →
      (chartTube (F i) o' (z, w) ∈ sphereCore (G j) ↔ z = z₀) := fun z w hzU => by
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, ⟨ha, -⟩, hab⟩ := (hUe.subset ⟨h, hzU.1.1.1⟩).1
      have h1 := (Prod.ext_iff.1 ((hF i).injective hab)).1
      exact injective_planeChart o' ((h1.symm.trans ha).trans hz₀.symm)
    · rintro rfl
      exact (hUe.symm.subset ⟨⟨_, ⟨mem_singleton_iff.2 hz₀, trivial⟩, rfl⟩, hzU.1.1.1⟩).1
  have hmemS : ∀ z w : ℂ, chartTube (F i) o' (z, w) ∈ U' → z ≠ z₀ → w ≠ 0 →
      chartTube (F i) o' (z, w) ∈ S := fun z w hzU hz hw => by
    rw [hS]
    refine ⟨hzU.1.1.2, ?_⟩
    rintro (h | h)
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 h
      by_cases hi : i' = i
      · exact hw (((hF i).chartTube_mem_core_iff o').1 (hi ▸ hi'))
      · exact hzU.2 (Or.inl (mem_iUnion.2 ⟨⟨i', hi⟩, hi'⟩))
    · obtain ⟨j', hj'⟩ := mem_iUnion.1 h
      by_cases hj : j' = j
      · exact hz ((hcoreG z w hzU).1 (hj ▸ hj'))
      · exact hzU.2 (Or.inr (mem_iUnion.2 ⟨⟨j', hj⟩, hj'⟩))
  -- the change of coordinates and its derivative
  let τ := tubeCoords (F i) o' ∘ chartTube (G j) o
  have hτ0 : τ (u, 0) = (z₀, 0) := by
    simp only [τ, comp_apply, ← hy₀, (hF i).tubeCoords_chartTube]
  let T := fderiv ℝ τ (u, 0)
  have hd : HasFDerivAt τ T (u, 0) :=
    ((contDiffAt_tubeCoords_chartTube (hG j) (hF i) hr).differentiableAt (by simp)).hasFDerivAt
  have hrev : chartTube (F i) o' (z₀, 0) ∈ range (chartTube (G j) o) := hy₀ ▸ mem_range_self _
  have hd' : HasFDerivAt (tubeCoords (G j) o ∘ chartTube (F i) o')
      (fderiv ℝ (tubeCoords (G j) o ∘ chartTube (F i) o') (z₀, 0)) (z₀, 0) :=
    ((contDiffAt_tubeCoords_chartTube (hF i) (hG j) hrev).differentiableAt (by simp)).hasFDerivAt
  have hTinj : Injective T := by
    have hc := HasFDerivAt.comp (u, (0 : ℂ)) (hτ0.symm ▸ hd') hd
    have hid : (tubeCoords (G j) o ∘ chartTube (F i) o') ∘ τ =ᶠ[𝓝 (u, 0)] id := by
      filter_upwards [(((hF i).isOpen_range_chartTube o').preimage
        ((hG j).isLocalDiffeomorph_chartTube o).contMDiff.continuous).mem_nhds hr] with x hx
      simp only [τ, comp_apply, (hF i).chartTube_tubeCoords hx, (hG j).tubeCoords_chartTube, id]
    have he := (hc.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
    rw [hτ0] at he
    exact LeftInverse.injective (g := fderiv ℝ (tubeCoords (G j) o ∘ chartTube (F i) o') (z₀, 0))
      fun x => congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L x) he
  let il : ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.inl ℝ ℂ ℂ
  let D : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (T.comp il)
  have hil : HasFDerivAt (fun w : ℂ => (w, (0 : ℂ))) il u :=
    ((hasFDerivAt_id u).prodMk (hasFDerivAt_const (0 : ℂ) u)).congr_fderiv rfl
  have hDd : HasFDerivAt (fun w => crossingNormal (G j) (F i) o o' (w, 0)) D u :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp (f := fun w : ℂ => (w, (0 : ℂ)))
      u hil
  -- the first coordinate is constant along the core of `G j`
  have hnear : ∀ᶠ x in 𝓝 ((u, 0) : ℂ × ℂ), chartTube (G j) o x ∈ U' :=
    ((hG j).isLocalDiffeomorph_chartTube o).contMDiff.continuous.continuousAt.eventually_mem
      (hU'.mem_nhds (hy₀ ▸ hy₀U))
  have hback : ∀ x, chartTube (G j) o x ∈ U' →
      chartTube (F i) o' (τ x) = chartTube (G j) o x := fun x hx =>
    (hF i).chartTube_tubeCoords hx.1.2
  have hT1 : ∀ a, (T (a, 0)).1 = 0 := fun a => by
    have h1 : HasFDerivAt (fun w : ℂ => (τ (w, 0)).1)
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (T.comp il)) u :=
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp
        (f := fun w : ℂ => (w, (0 : ℂ))) u hil
    have h0 : (fun w : ℂ => (τ (w, 0)).1) =ᶠ[𝓝 u] fun _ => z₀ := by
      have hc : ContinuousAt (fun w : ℂ => (w, (0 : ℂ))) u := by fun_prop
      filter_upwards [hc.eventually hnear] with w hw
      refine (hcoreG (τ (w, 0)).1 (τ (w, 0)).2 (by rwa [Prod.mk.eta, hback _ hw])).1 ?_
      rw [Prod.mk.eta, hback _ hw]
      exact ((hG j).chartTube_mem_core_iff o).2 rfl
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L a)
      ((h1.congr_of_eventuallyEq h0.symm).unique (hasFDerivAt_const z₀ u))
  have hDdet : D.det ≠ 0 := fun h0 => by
    obtain ⟨a, ha, ha0⟩ : ∃ a, D a = 0 ∧ a ≠ 0 := by
      by_contra! hcon
      have hinj : Injective (D : ℂ →ₗ[ℝ] ℂ) := (injective_iff_map_eq_zero _).2 hcon
      exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (D : ℂ →ₗ[ℝ] ℂ)
        ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩)).ne_zero h0
    refine ha0 (congrArg Prod.fst (hTinj (a₁ := (a, 0)) (a₂ := 0) ?_))
    rw [map_zero]
    exact Prod.ext (hT1 a) ha
  have he₁ : (T (0, 1)).1 ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ : ∃ a, D a = -(T (0, 1)).2 :=
      ⟨(LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) hDdet).symm (-(T (0, 1)).2),
        (LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) hDdet).apply_symm_apply (-(T (0, 1)).2)⟩
    have h1 : T (a, 1) = 0 := by
      rw [show ((a, 1) : ℂ × ℂ) = (a, 0) + (0, 1) by simp, map_add]
      refine Prod.ext (by simp [hT1, show (T (0, 1)).1 = 0 from h]) ?_
      show D a + (T (0, 1)).2 = 0
      rw [ha, neg_add_cancel]
    exact one_ne_zero (congrArg Prod.snd (hTinj (h1.trans (map_zero T).symm)))
  obtain ⟨δ₀, hδ₀, hδ₁, η₁, hη₁, hoff, hcirc⟩ :=
    exists_pinched_bound hd hτ0 hT1 (D := D) (fun _ => rfl) hDdet he₁
  obtain ⟨η₂, hη₂, hin⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨D, hDd, hDdet, δ₀, hδ₀, min η₁ η₂, lt_min hη₁ hη₂, fun x w hx hw hwx => ?_,
    fun δ hδ hδ' h hh hpos hle => ?_⟩
  · have hxU : chartTube (G j) o (x, w) ∈ U' := hin (by
      rw [dist_eq_norm, Prod.mk_sub_mk, sub_zero, Prod.norm_def,
        max_eq_left (hwx.trans (mul_le_of_le_one_left (norm_nonneg _) hδ₁))]
      exact hx.trans_le (min_le_right _ _))
    have hb := hback _ hxU
    have hz : (τ (x, w)).1 ≠ z₀ := fun hz => by
      have h := (hcoreG _ _ (by rwa [Prod.mk.eta, hb])).2 hz
      rw [Prod.mk.eta, hb] at h
      exact hw (((hG j).chartTube_mem_core_iff o).1 h)
    rw [← hb]
    exact hmemS _ _ (show chartTube (F i) o' (τ (x, w)) ∈ U' by rwa [hb]) hz
      (hoff x w (hx.trans_le (min_le_left _ _)) hw hwx)
  have hA := ((hF i).isLocalDiffeomorph_chartTube o').contMDiff.continuous
  obtain ⟨θ, hθ, hθU⟩ := Metric.isOpen_iff.1 (hU'.preimage hA) (z₀, 0) hy₀U
  filter_upwards [hcirc δ hδ hδ' h hh hpos hle _ (lt_min hθ hη₂), self_mem_nhdsWithin]
    with r hr (hr0 : 0 < r)
  obtain ⟨hbase, hDw, hy, hP'⟩ := hr
  intro c hc
  let base : ℂ := z₀ + (δ * (r * h u)) • (T (0, 1)).1
  let P : ℝ → ℝ → ℂ × ℂ := fun s t =>
    (1 - s) • τ (u + (r : ℂ) * turn t, ((δ * (r * h (u + (r : ℂ) * turn t)) : ℝ) : ℂ)) +
      s • ((base, D ((r : ℂ) * turn t)) : ℂ × ℂ)
  have hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, chartTube (F i) o' (P s t) ∈ S := fun s hs t =>
    hmemS _ _ (hθU (show P s t ∈ ball (z₀, 0) θ by
      rw [mem_ball, dist_eq_norm]; exact (hP' s hs t).1.trans_le (min_le_left _ _)))
      (hP' s hs t).2.1 (hP' s hs t).2.2
  have hback' : ∀ t, chartTube (F i) o'
      (τ (u + (r : ℂ) * turn t, ((δ * (r * h (u + (r : ℂ) * turn t)) : ℝ) : ℂ))) =
        (c t : M.carrier) := fun t => (hback _ (hin (by
    rw [dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left, sub_zero]
    exact (hy t).trans_le (min_le_right _ _)))).trans (hc t).symm
  let H : C(ℝ × ℝ, ↥S) := ⟨fun q => ⟨chartTube (F i) o' (P (max 0 (min 1 q.1)) q.2),
    hP _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ _⟩, by
      refine Continuous.subtype_mk (hA.comp ?_) _
      have hcl : Continuous fun q : ℝ × ℝ => max 0 (min 1 q.1) := by fun_prop
      have ht : Continuous fun t : ℝ => (r : ℂ) * turn t :=
        continuous_const.mul continuous_turn
      refine Continuous.add (Continuous.smul (continuous_const.sub hcl) ?_)
        (hcl.smul (continuous_const.prodMk (D.continuous.comp (ht.comp continuous_snd))))
      refine Continuous.comp (g := fun t : ℝ =>
        τ (u + (r : ℂ) * turn t, ((δ * (r * h (u + (r : ℂ) * turn t)) : ℝ) : ℂ))) ?_ continuous_snd
      refine continuous_iff_continuousAt.2 fun t => ?_
      have hin : chartTube (G j) o (u + (r : ℂ) * turn t,
          ((δ * (r * h (u + (r : ℂ) * turn t)) : ℝ) : ℂ)) ∈ range (chartTube (F i) o') := by
        rw [← hc t, ← hback' t]
        exact mem_range_self _
      refine ContinuousAt.comp (g := τ)
        ((contDiffAt_tubeCoords_chartTube (hG j) (hF i) hin).continuousAt) ?_
      exact ((continuous_const.add ht).prodMk (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul
          (hh.comp (continuous_const.add ht)))))).continuousAt⟩
  let c₁ : C(ℝ, ↥S) := H.comp ⟨fun t => (1, t), by fun_prop⟩
  have hc₁ : ∀ t, (c₁ t : M.carrier) = normalPoint (F i) (planeChart o' base, D (r * turn t)) :=
    fun t => by
    show chartTube (F i) o' (P (max 0 (min 1 1)) t) = _
    rw [min_self, max_eq_right zero_le_one]
    simp only [P, sub_self, zero_smul, one_smul, zero_add]
    rfl
  have hcc₁ : transport ρ c 0 1 = transport ρ c₁ 0 1 := by
    refine loopTransport_eq_of_homotopy H (fun q => Subtype.ext ?_) (fun t => Subtype.ext ?_)
      fun t => rfl
    · show chartTube (F i) o' (P _ 1) = chartTube (F i) o' (P _ 0)
      simp only [P, show turn 1 = turn 0 by rw [← periodic_turn 0, zero_add]]
    · show _ = chartTube (F i) o' (P (max 0 (min 1 0)) t)
      rw [← hback' t, min_eq_right zero_le_one, max_self]
      simp only [P, sub_zero, one_smul, zero_smul, add_zero]
  -- the fibre over the moved point
  have hclose : ∀ w : ℂ, ‖w‖ < min θ η₂ → chartTube (F i) o' (base, w) ∈ U' := fun w hw =>
    hθU (show (base, w) ∈ ball (z₀, 0) θ by
      rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, Prod.norm_def]
      exact max_lt ((congrArg norm (add_sub_cancel_left z₀ _)).trans_lt
        (hbase.trans_le (min_le_left _ _))) (hw.trans_le (min_le_left _ _)))
  have hb0 : base ≠ z₀ := fun hb => by
    have h1 : (δ * (r * h u)) • (T (0, 1)).1 = 0 := by simpa [base] using hb
    rcases smul_eq_zero.1 h1 with h' | h'
    · have : 0 < δ * (r * h u) := by positivity
      linarith
    · exact he₁ h'
  have hcore : F i (planeChart o' base, 0) ∉ ⋃ j, sphereCore (G j) := fun hB => by
    rw [show F i (planeChart o' base, 0) = chartTube (F i) o' (base, 0) from
      (chartTube_zero ..).symm] at hB
    have h0 := hclose 0 (by rw [norm_zero]; exact lt_min hθ hη₂)
    obtain ⟨j', hj'⟩ := mem_iUnion.1 hB
    by_cases hj : j' = j
    · exact hb0 ((hcoreG base 0 h0).1 (hj ▸ hj'))
    · exact h0.2 (Or.inr (mem_iUnion.2 ⟨⟨j', hj⟩, hj'⟩))
  obtain ⟨R, hR, hgood⟩ := exists_goodRadius (S := S) (continuous_normalPoint (hF i))
    (isCompact_singleton (x := planeChart o' base)) hU'
    (fun x hx => by
      obtain rfl : x = planeChart o' base := hx
      exact hclose 0 (by rw [norm_zero]; exact lt_min hθ hη₂))
    (fun x hx w hw hwU => by
      obtain rfl : x = planeChart o' base := hx
      exact hmemS base w hwU hb0 hw)
  obtain ⟨c₀, hc₀⟩ := (hgood _ rfl).exists_circle (continuous_normalPoint (hF i))
  rw [hcc₁, ← hm _ R c₀ hcore (hgood _ rfl) hc₀]
  exact transport_linearCircle (φ := fun w => normalPoint (F i) (planeChart o' base, w))
    ((continuous_normalPoint (hF i)).comp (continuous_const.prodMk continuous_id)) hU'
    (hclose 0 (by rw [norm_zero]; exact lt_min hθ hη₂)) (fun w hw hwU => hmemS base w hwU hb0 hw)
    hDdet hr0
    (fun w hw hwr => hmemS base (D w) (hclose _ (hDw w hwr)) hb0 (planeMap_ne_zero hDdet hw))
    hR (fun w hw hwR => (hgood _ rfl).2 w hw hwR) hc₁ hc₀

end SimplyConnectedFour
