/-
The sphere with two points joined by two edges, and its cylinder.
-/
import Canon.Lemmas.TQFT.Defect.PlanePiece
import Canon.Lemmas.TQFT.Defect.StarCharts
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The sphere with two points and two edges

The Riemann sphere with the points `0` and `∞`, the two edges along the real axis and the two
hemispheres between them. Its cylinder has two lines and two walls.

* `DefectSphere.sphere c c' a b`: this closed stratified surface.
* `DefectSphere.hasStarDiscs`, `DefectSphere.isAdmissible_cylinder`: its star discs and the
  admissibility of its cylinder.
* `DefectSphere.exists_starChart_cylinder`: star charts of the cylinder at the ends of its lines.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped Manifold OnePoint

noncomputable section

namespace OrientedStratified.DefectSphere

open PlanePiece Stratification

/-- The inversion of the sphere. -/
def flipFun (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim ((0 : ℂ) : OnePoint ℂ) fun z => if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ)

theorem flipFun_coe {z : ℂ} (hz : z ≠ 0) : flipFun z = ((z⁻¹ : ℂ) : OnePoint ℂ) := if_neg hz

theorem flipFun_zero : flipFun ((0 : ℂ) : OnePoint ℂ) = ∞ := if_pos rfl

theorem flipFun_flipFun (w : OnePoint ℂ) : flipFun (flipFun w) = w := by
  induction w using OnePoint.rec with
  | infty => exact flipFun_zero
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [flipFun_zero]
      rfl
    · rw [flipFun_coe hz, flipFun_coe (inv_ne_zero hz), inv_inv]

theorem continuous_flipFun : Continuous flipFun := by
  refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
  · show Tendsto (fun z : ℂ => flipFun z) (coclosedCompact ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ))
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine Tendsto.congr' (f₁ := fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) ?_
      ((OnePoint.continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded)
    have h0 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 :=
      Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0 : ℂ)))
    exact h0.mono fun z hz => (flipFun_coe hz).symm
  · refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = 0
    · subst hz
      show Tendsto (fun z : ℂ => flipFun z) (𝓝 0) (𝓝 (flipFun ((0 : ℂ) : OnePoint ℂ)))
      rw [flipFun_zero, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨?_, flipFun_zero ▸ tendsto_pure_nhds (fun z : ℂ => flipFun z) 0⟩
      refine Tendsto.congr' (f₁ := fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) ?_
        (OnePoint.tendsto_coe_infty.comp ?_)
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact (flipFun_coe hz).symm
      · rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
    · refine ((OnePoint.continuous_coe.continuousAt).comp (continuousAt_inv₀ hz)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (flipFun_coe hw).symm

/-- The inversion of the sphere as a homeomorphism. -/
def flipSphere : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := flipFun
  invFun := flipFun
  left_inv := flipFun_flipFun
  right_inv := flipFun_flipFun
  continuous_toFun := continuous_flipFun
  continuous_invFun := continuous_flipFun

/-- The two embeddings of the plane. -/
def incl : Bool → ℂ → OnePoint ℂ
  | false => (↑)
  | true => fun z => flipFun z

theorem isOpenEmbedding_incl : ∀ k, IsOpenEmbedding (incl k)
  | false => OnePoint.isOpenEmbedding_coe
  | true => flipSphere.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

theorem exists_mem_range_incl (w : OnePoint ℂ) : ∃ k, w ∈ range (incl k) := by
  induction w using OnePoint.rec with
  | infty => exact ⟨true, 0, flipFun_zero⟩
  | coe z => exact ⟨false, z, rfl⟩

instance : SecondCountableTopology (OnePoint ℂ) := by
  let U : Bool → Set (OnePoint ℂ) := fun k => range (incl k)
  have : ∀ k, SecondCountableTopology (U k) := fun k =>
    (isOpenEmbedding_incl k).toIsEmbedding.toHomeomorph.symm.secondCountableTopology
  exact secondCountableTopology_of_countable_cover (U := U)
    (fun k => (isOpenEmbedding_incl k).isOpen_range)
    (eq_univ_of_forall fun w => mem_iUnion.2 (exists_mem_range_incl w))

/-- The two planes, with the signs of the edges reversed on the second. -/
def piece (c c' a b : ℤˣ) : Bool → Stratification fullSpace 2 ℂ
  | false => PlanePiece.strat c a b
  | true => PlanePiece.strat c' (-a) (-b)

variable (c c' a b : ℤˣ)

theorem compatible_incl (i k : Bool) (z : ℂ) (h : incl i z ∈ range (incl k)) :
    ∃ φ, (piece c c' a b i).IsOrientedIsoAt (piece c c' a b k) φ z ∧
      incl k ∘ φ =ᶠ[𝓝 z] incl i := by
  by_cases hik : i = k
  · subst hik
    exact ⟨id, Stratification.isOrientedIsoAt_id _ z, EventuallyEq.rfl⟩
  have hz : z ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := h
    cases i <;> cases k <;> first | exact hik rfl | skip
    · change flipFun w = ((0 : ℂ) : OnePoint ℂ) at hw
      have := congrArg flipFun hw
      rw [flipFun_flipFun, flipFun_zero] at this
      exact OnePoint.coe_ne_infty w this
    · change (w : OnePoint ℂ) = flipFun ((0 : ℂ) : OnePoint ℂ) at hw
      rw [flipFun_zero] at hw
      exact OnePoint.coe_ne_infty w hw
  have hev : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz
  cases i <;> cases k <;> first | exact absurd rfl hik | skip
  · refine ⟨_, isOrientedIsoAt_inv c c' a b hz, hev.mono fun w hw => ?_⟩
    show flipFun ((w⁻¹ : ℂ) : OnePoint ℂ) = w
    rw [flipFun_coe (inv_ne_zero hw), inv_inv]
  · have := isOrientedIsoAt_inv c' c (-a) (-b) hz
    rw [neg_neg, neg_neg] at this
    refine ⟨_, this, hev.mono fun w hw => ?_⟩
    show ((w⁻¹ : ℂ) : OnePoint ℂ) = flipFun w
    rw [flipFun_coe hw]

/-- The stratification of the sphere. -/
def strat : Stratification fullSpace 2 (OnePoint ℂ) :=
  Stratification.glue (piece c c' a b) incl isOpenEmbedding_incl exists_mem_range_incl
    (compatible_incl c c' a b) (Or.inl rfl)

theorem isOrientedIsoAt_incl (k : Bool) (z : ℂ) :
    (piece c c' a b k).IsOrientedIsoAt (strat c c' a b) (incl k) z :=
  Stratification.isOrientedIsoAt_glue _ _ _ _ (compatible_incl c c' a b) (Or.inl rfl) k z

theorem stratum_incl (k : Bool) (j : ℕ) (z : ℂ) :
    incl k z ∈ (strat c c' a b).stratum j ↔ z ∈ stratumOf PlanePiece.skeleton j := by
  rw [Stratification.mem_stratum_iff (isOrientedIsoAt_incl c c' a b k z).2.1.self_of_nhds j]
  cases k <;> rfl

/-- The sphere with a point of sign `c` at `0`, one of sign `c'` at `∞`, and the edges along the
positive and the negative real axis with the real part as coordinate of signs `a` and `b`. -/
def sphere : Closed.{0} 2 where
  carrier := OnePoint ℂ
  strat := strat c c' a b
  isFrontierFinite := Stratification.isFrontierFinite_of_cover (piece c c' a b) incl
    isOpenEmbedding_incl (fun w _ => exists_mem_range_incl w)
    (fun k j z => (stratum_incl c c' a b k j z).trans (by cases k <;> rfl))
    fun k => by
      rw [preimage_univ]
      cases k <;> exact PlanePiece.isFrontierFinite _ _ _

section Disc

theorem onPage_two_zero {v : Fin 3 → ℝ} :
    OnPage (0 : Fin 2) v ↔ 0 < v 0 ∧ v 1 = 0 := by
  simp only [OnPage, pageAngle]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, mul_one]
  exact ⟨fun ⟨r, hr, h0, h1⟩ => ⟨h0 ▸ hr, h1⟩, fun ⟨h0, h1⟩ => ⟨_, h0, rfl, h1⟩⟩

theorem onPage_two_one {v : Fin 3 → ℝ} :
    OnPage (1 : Fin 2) v ↔ v 0 < 0 ∧ v 1 = 0 := by
  have h : (2 * Real.pi * ((1 : Fin 2) : ℕ) / ((2 : ℕ) : ℝ)) = Real.pi := by
    simp
  simp only [OnPage, pageAngle, h, Real.cos_pi, Real.sin_pi, mul_neg, mul_one, mul_zero]
  exact ⟨fun ⟨r, hr, h0, h1⟩ => ⟨by linarith, h1⟩,
    fun ⟨h0, h1⟩ => ⟨-v 0, by linarith, by ring, h1⟩⟩

theorem exists_onPage_two {v : Fin 3 → ℝ} :
    (∃ α : Fin 2, OnPage α v) ↔ v 0 ≠ 0 ∧ v 1 = 0 := by
  simp only [Fin.exists_fin_two, onPage_two_zero, onPage_two_one]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [⟨h.ne', h'⟩, ⟨h.ne, h'⟩]
  · exact fun ⟨h, h'⟩ => (lt_or_gt_of_ne h).elim (fun h => .inr ⟨h, h'⟩) fun h => .inl ⟨h, h'⟩

/-- The reflection of the line. -/
def negModel : SignedModel (fullSpace 1) ≃ₜ SignedModel (fullSpace 1) where
  toFun p := (-p.1, ⟨-p.2.1, trivial⟩)
  invFun p := (-p.1, ⟨-p.2.1, trivial⟩)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem negModel_mem_smoothGroupoid :
    negModel.toOpenPartialHomeomorph ∈ smoothGroupoid (fullSpace 1) := by
  have key : ∀ p, IsSmoothChangeAt 1 negModel p := fun p => by
    refine ⟨by simp [KeepsInterior, fullSpace], fun v => -v, ?_, contDiff_neg.contDiffAt, ?_⟩
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq
      exact ⟨by simp [negModel, show q.1 = p.1 from hq], rfl⟩
    · rw [show fderiv ℝ (fun v : Fin 1 → ℝ => -v) (p.2 : Fin 1 → ℝ) =
        -ContinuousLinearMap.id ℝ (Fin 1 → ℝ) from
        ((hasFDerivAt_id (p.2 : Fin 1 → ℝ)).neg).fderiv, ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix', Matrix.det_fin_one]
      simp [LinearMap.toMatrix'_apply, negModel, sign, Int.units_mul_self]
  exact ⟨fun p _ => key p, fun p _ => key p⟩

theorem hasCoordinates_ray {z : ℂ} (hz : z ∈ stratumOf PlanePiece.skeleton 1) (hpos : 0 < z.re) :
    (PlanePiece.strat c a b).HasCoordinates 1 a (fun w => ![w.re]) z := by
  refine ⟨hz, rayChart a b, rayChart_mem c a b, trivial, ?_⟩
  filter_upwards [(Complex.continuous_re.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (show 0 < ((⟨z, hz⟩ : stratumOf PlanePiece.skeleton 1) : ℂ).re from hpos))]
    with w hw
  exact ⟨if_pos hw, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

theorem hasCoordinates_ray_neg {z : ℂ} (hz : z ∈ stratumOf PlanePiece.skeleton 1)
    (hneg : z.re < 0) :
    (PlanePiece.strat c a b).HasCoordinates 1 (-b) (fun w => ![-w.re]) z := by
  refine ⟨hz, rayChart a b ≫ₕ negModel.toOpenPartialHomeomorph,
    ((PlanePiece.strat c a b).strataAtlas 1).trans_mem (rayChart_mem c a b)
      negModel_mem_smoothGroupoid, ⟨trivial, trivial⟩, ?_⟩
  filter_upwards [(Complex.continuous_re.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (show ((⟨z, hz⟩ : stratumOf PlanePiece.skeleton 1) : ℂ).re < 0 from hneg))]
    with w hw
  have hw' : (w.1 : ℂ).re < 0 := hw
  exact ⟨congrArg Neg.neg (if_neg hw'.le.not_gt), funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

theorem hasCoordinates_region {z : ℂ} (hz : z ∈ stratumOf PlanePiece.skeleton 2) :
    (PlanePiece.strat c a b).HasCoordinates 2 1 (coords planeChart) z :=
  ⟨hz, regionChart, regionChart_mem c a b, trivial, Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩

theorem isStarDiscChart_plane (M : Mfd.{0} 2) (f : ℂ → M.carrier) (hf : IsOpenEmbedding f)
    (hiso : ∀ z, (PlanePiece.strat c a b).IsOrientedIsoAt M.strat f z) :
    IsStarDiscChart M ![a, -b] 1 (f 0) (moveChart hf planeChart) := by
  refine ⟨transfer_chart hf hiso (planeChart_mem c a b),
    (mem_moveChart_source hf).2 ⟨0, trivial, rfl⟩, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [coords, moveChart_apply]
    exact map_zero toFin
  · obtain ⟨z, -, rfl⟩ := (mem_moveChart_source hf).1 hy
    rw [moveChart_apply]
    rfl
  · obtain ⟨z, -, rfl⟩ := (mem_moveChart_source hf).1 hy
    have hco : coords (moveChart hf planeChart) (f z) = toFin z := by
      rw [coords, moveChart_apply]
      rfl
    simp only [transfer_stratum_iff hiso, hco, toFin_apply, exists_onPage_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_, fun α hα => ?_, fun h2 => ?_⟩
    · refine mem_zero_iff.trans ⟨fun h => ?_, fun h => ?_⟩
      · subst h
        ext i
        fin_cases i <;> simp
      · exact Complex.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)
    · exact mem_one_iff.trans and_comm
    · refine mem_two_iff.trans ⟨fun h => ⟨fun h0 => h (by simpa using congrFun h0 1),
        fun α hα => h ((exists_onPage_two.1 ⟨α, hα⟩).2)⟩, fun ⟨h0, h⟩ hi => ?_⟩
      by_cases hr : z.re = 0
      · refine h0 ?_
        ext i
        fin_cases i <;> simp [hr, hi]
      · obtain ⟨α, hα⟩ := (exists_onPage_two (v := ![z.re, z.im, 0])).2 ⟨hr, hi⟩
        exact h α hα
    · fin_cases α
      · obtain ⟨h0, h1⟩ := onPage_two_zero.1 hα
        have hz : z ∈ stratumOf PlanePiece.skeleton 1 := mem_one_iff.2 ⟨h1, h0.ne'⟩
        refine ((hasCoordinates_ray c a b hz h0).transfer hf hiso).congr
          (Eventually.of_forall fun w _ => funext fun i => ?_)
        rw [Subsingleton.elim i 0]
        simp [pageAngle, coords, moveChart, planeChart, toFin_apply]
      · obtain ⟨h0, h1⟩ := onPage_two_one.1 hα
        have hz : z ∈ stratumOf PlanePiece.skeleton 1 := mem_one_iff.2 ⟨h1, h0.ne⟩
        refine ((hasCoordinates_ray_neg c a b hz h0).transfer hf hiso).congr
          (Eventually.of_forall fun w _ => funext fun i => ?_)
        rw [Subsingleton.elim i 0]
        simp [pageAngle, coords, moveChart, planeChart, toFin_apply]
    · exact (hasCoordinates_region c a b h2).transfer hf hiso

theorem hasStarDiscs : (sphere c c' a b).HasStarDiscs := by
  intro w hw
  obtain ⟨k, z, rfl⟩ := exists_mem_range_incl w
  obtain rfl : z = 0 := mem_zero_iff.1 ((stratum_incl c c' a b k 0 z).1 hw)
  cases k
  · exact ⟨2, _, 1, _, isStarDiscChart_plane c a b (sphere c c' a b).toMfd _
      (isOpenEmbedding_incl false) (isOrientedIsoAt_incl c c' a b false)⟩
  · exact ⟨2, _, 1, _, isStarDiscChart_plane c' (-a) (-b) (sphere c c' a b).toMfd _
      (isOpenEmbedding_incl true) (isOrientedIsoAt_incl c c' a b true)⟩

end Disc

section Cylinder

theorem mem_comap {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y]
    {G : StructureGroupoid H} [ClosedUnderRestriction G] (m : MaximalAtlas G Y) {f : X → Y}
    (hf : IsLocalHomeomorph f) {e : OpenPartialHomeomorph X H} {e' : OpenPartialHomeomorph Y H}
    (he' : e' ∈ m.charts) (hm : MapsTo f e.source e'.source) (heq : EqOn (e' ∘ f) e e.source) :
    e ∈ (m.comap f hf).charts := by
  unfold MaximalAtlas.comap
  exact MaximalAtlas.subset_generate _ _ ⟨e', he', hm, heq⟩

theorem prodHalf_chart_mem {X : Type} [TopologicalSpace X] {n : ℕ}
    {S : Stratification fullSpace n X} {e : OpenPartialHomeomorph X (SignedModel (fullSpace n))}
    (he : e ∈ S.orientation.charts) :
    MaximalAtlas.prodChart (Ici 0) e ∈ S.prodHalf.orientation.charts :=
  MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n (Ici 0))) S.orientation
    (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) he

theorem prodHalf_hasCoordinates {X : Type} [TopologicalSpace X] {n j : ℕ} {σ : ℤˣ}
    {S : Stratification fullSpace n X} {q : X → Fin j → ℝ} {x : X} (h : S.HasCoordinates j σ q x)
    (t : (Ici 0 : Set ℝ)) :
    S.prodHalf.HasCoordinates (j + 1) σ (fun p => Fin.snoc (q p.1) (p.2 : ℝ)) (x, t) := by
  obtain ⟨hx, e, he, hxe, hq⟩ := h
  let h₀ := prodStratumHomeomorph S.skeleton (Ici 0) j
  refine ⟨mem_stratumOf_prodSkeleton.2 hx, h₀.toOpenPartialHomeomorph ≫ₕ MaximalAtlas.prodChart (Ici 0) e, ?_,
    ⟨trivial, ⟨hxe, trivial⟩, trivial⟩, ?_⟩
  · exact mem_comap _ h₀.isLocalHomeomorph (MaximalAtlas.prodChart_mem_prod (G' := smoothGroupoid (lastIn j (Ici 0)))
      (S.strataAtlas j) (fun _ => liftPartial_mem_smoothGroupoid (Ici 0)) he)
      (fun y hy => hy.2) fun y _ => rfl
  · filter_upwards [(continuous_fst.comp h₀.continuous).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 ((h₀ ⟨(x, t), mem_stratumOf_prodSkeleton.2 hx⟩).1), (e y).1 = σ ∧
        ((e y).2 : Fin j → ℝ) = q y from hq)] with y hy
    exact ⟨hy.1,
      congrArg (fun v : Fin j → ℝ => (Fin.snoc v ((y.1).2 : ℝ) : Fin (j + 1) → ℝ)) hy.2⟩

theorem rev_hasCoordinates {X : Type} [TopologicalSpace X] {C : ∀ j, Set (Fin j → ℝ)} {n j : ℕ}
    {σ : ℤˣ} {S : Stratification C n X} {q : X → Fin j → ℝ} {x : X}
    (h : S.HasCoordinates j σ q x) : S.rev.HasCoordinates j (-σ) q x := by
  obtain ⟨hx, e, he, hxe, hq⟩ := h
  refine ⟨hx, e ≫ₕ (mulSign (-1)).toOpenPartialHomeomorph,
    MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid he, ⟨hxe, trivial⟩, ?_⟩
  filter_upwards [hq] with y hy
  refine ⟨?_, hy.2⟩
  show -1 * (e y).1 = -σ
  rw [hy.1, neg_one_mul]

/-- The chart of the product of the plane with the half line. -/
def slabChart : OpenPartialHomeomorph (ℂ × (Ici 0 : Set ℝ)) (SignedModel (halfSpace 3)) :=
  MaximalAtlas.prodChart (Ici 0) planeChart

theorem coords_slabChart (p : ℂ × (Ici 0 : Set ℝ)) :
    coords slabChart p = ![p.1.re, p.1.im, (p.2 : ℝ)] := by
  show (Fin.snoc (toFin p.1) (p.2 : ℝ) : Fin 3 → ℝ) = _
  rw [toFin_apply]
  ext i
  fin_cases i <;> simp [Fin.snoc]

theorem slab_stratum_iff (p : ℂ × (Ici 0 : Set ℝ)) :
    (p ∈ (PlanePiece.strat c a b).prodHalf.stratum 1 ↔ p.1.re = 0 ∧ p.1.im = 0) ∧
      (p ∈ (PlanePiece.strat c a b).prodHalf.stratum 2 ↔ p.1.re ≠ 0 ∧ p.1.im = 0) ∧
        (p ∈ (PlanePiece.strat c a b).prodHalf.stratum 3 ↔ p.1.im ≠ 0) :=
  ⟨mem_stratumOf_prodSkeleton.trans (mem_zero_iff.trans
      ⟨fun h => by simp [h], fun h => Complex.ext h.1 h.2⟩),
    mem_stratumOf_prodSkeleton.trans (mem_one_iff.trans and_comm),
    mem_stratumOf_prodSkeleton.trans mem_two_iff⟩

theorem bulk_two_iff {u v t : ℝ} : v ≠ 0 ↔
    ¬(u = 0 ∧ v = 0) ∧ ∀ α : Fin 2, ¬ OnPage α ![u, v, t] := by
  refine ⟨fun h => ⟨fun h0 => h h0.2, fun α hα => h ?_⟩, fun ⟨h0, h⟩ hv => ?_⟩
  · simpa using (exists_onPage_two.1 ⟨α, hα⟩).2
  · obtain ⟨α, hα⟩ := (exists_onPage_two (v := ![u, v, t])).2
      ⟨fun hu => h0 ⟨by simpa using hu, hv⟩, by simpa using hv⟩
    exact h α hα

theorem hasCoordinates_slab_line {p : ℂ × (Ici 0 : Set ℝ)} (h : p.1.re = 0 ∧ p.1.im = 0) :
    (PlanePiece.strat c a b).prodHalf.HasCoordinates 1 c (fun z => ![(z.2 : ℝ)]) p := by
  have h0 : p.1 ∈ stratumOf PlanePiece.skeleton 0 := mem_zero_iff.2 (Complex.ext h.1 h.2)
  have : (PlanePiece.strat c a b).HasCoordinates 0 c (fun _ => Fin.elim0) p.1 :=
    ⟨h0, signChart c (X := stratumOf PlanePiece.skeleton 0) ⟨0, zero_mem⟩, signChart_mem c a b, trivial,
      Eventually.of_forall fun _ => ⟨rfl, funext fun i => i.elim0⟩⟩
  refine (prodHalf_hasCoordinates this p.2).congr (Eventually.of_forall fun w _ => ?_)
  ext i
  rw [Subsingleton.elim i 0]
  rfl

theorem hasCoordinates_slab_sheet (α : Fin 2) {p : ℂ × (Ici 0 : Set ℝ)}
    (hα : OnPage α (coords slabChart p)) :
    (PlanePiece.strat c a b).prodHalf.HasCoordinates 2 (![a, -b] α)
      (fun z => pageCoords α (coords slabChart z)) p := by
  rw [coords_slabChart] at hα
  fin_cases α
  · obtain ⟨h0, h1⟩ := onPage_two_zero.1 hα
    refine (prodHalf_hasCoordinates (hasCoordinates_ray c a b (z := p.1)
      (mem_one_iff.2 ⟨by simpa using h1, by simpa using h0.ne'⟩) (by simpa using h0)) p.2).congr
      (Eventually.of_forall fun w _ => ?_)
    ext i
    fin_cases i <;> simp [pageCoords, pageAngle, coords_slabChart, Fin.snoc]
  · obtain ⟨h0, h1⟩ := onPage_two_one.1 hα
    refine (prodHalf_hasCoordinates (hasCoordinates_ray_neg c a b (z := p.1)
      (mem_one_iff.2 ⟨by simpa using h1, by simpa using h0.ne⟩) (by simpa using h0)) p.2).congr
      (Eventually.of_forall fun w _ => ?_)
    ext i
    fin_cases i <;> simp [pageCoords, pageAngle, coords_slabChart, Fin.snoc]

theorem hasCoordinates_slab_bulk {p : ℂ × (Ici 0 : Set ℝ)} (h : p.1.im ≠ 0) :
    (PlanePiece.strat c a b).prodHalf.HasCoordinates 3 1 (coords slabChart) p :=
  (prodHalf_hasCoordinates (hasCoordinates_region c a b (z := p.1) (mem_two_iff.2 h)) p.2).congr
    (Eventually.of_forall fun _ _ => rfl)

/-- The origin of the slab. -/
def slabBase : ℂ × (Ici 0 : Set ℝ) := (0, halfLineZero)

theorem isStarChart_slab :
    (PlanePiece.strat c a b).prodHalf.IsStarChart ![a, -b] c slabBase slabChart := by
  refine ⟨⟨prodHalf_chart_mem (planeChart_mem c a b),
    ⟨⟨trivial, trivial⟩, trivial⟩, fun _ _ => rfl⟩, by simp [coords_slabChart, slabBase],
    fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, fun p _ hp => ?_, fun p _ α hα => ?_,
    fun p _ hp => ?_⟩
  · simpa [coords_slabChart] using (slab_stratum_iff c a b p).1
  · rw [exists_onPage_two]
    simpa [coords_slabChart] using (slab_stratum_iff c a b p).2.1
  · simp only [coords_slabChart, Matrix.cons_val_zero, Matrix.cons_val_one, ← bulk_two_iff]
    exact (slab_stratum_iff c a b p).2.2
  · refine (hasCoordinates_slab_line c a b ((slab_stratum_iff c a b p).1.1 hp)).congr
      (Eventually.of_forall fun w _ => ?_)
    simp [coords_slabChart]
  · exact hasCoordinates_slab_sheet c a b α hα
  · exact hasCoordinates_slab_bulk c a b ((slab_stratum_iff c a b p).2.2.1 hp)

/-- The reflection of the imaginary part. -/
def mirror : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = 1 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

theorem mirror_apply (v : Fin 3 → ℝ) : mirror v = ![v 0, -v 1, v 2] := by
  ext i
  fin_cases i <;> simp [mirror]

theorem mirror_last (v : Fin 3 → ℝ) : mirror v (Fin.last 2) = v (Fin.last 2) := by
  simp [mirror_apply]

theorem det_mirror : (mirror : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det = -1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, mirror_apply]

/-- The positive chart of the slab with all orientations reversed. -/
def slabChartRev : OpenPartialHomeomorph (ℂ × (Ici 0 : Set ℝ)) (SignedModel (halfSpace 3)) :=
  (slabChart ≫ₕ (mulSign (-1)).toOpenPartialHomeomorph) ≫ₕ
    (linearModel mirror mirror_last (-1)).toOpenPartialHomeomorph

theorem coords_slabChartRev (p : ℂ × (Ici 0 : Set ℝ)) :
    coords slabChartRev p = ![p.1.re, -p.1.im, (p.2 : ℝ)] := by
  show mirror (coords slabChart p) = _
  rw [coords_slabChart, mirror_apply]
  simp

theorem isStarChart_slab_rev :
    (PlanePiece.strat c a b).prodHalf.rev.IsStarChart ![-a, b] (-c) slabBase slabChartRev := by
  have hdet : 0 < sign (-1) * (mirror : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det := by
    simp [det_mirror, SignedModel.sign]
  refine ⟨⟨?_, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, fun _ _ => rfl⟩,
    by simp [coords_slabChartRev, slabBase],
    fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, fun p _ hp => ?_, fun p _ α hα => ?_,
    fun p _ hp => ?_⟩
  · exact ((PlanePiece.strat c a b).prodHalf.rev.orientation).trans_mem
      (MaximalAtlas.trans_mem_push (PlanePiece.strat c a b).prodHalf.orientation _ rfl
        rev_mem_degreeGroupoid (prodHalf_chart_mem (planeChart_mem c a b)))
      (linearModel_mem_degreeGroupoid hdet)
  · simpa [coords_slabChartRev] using
      (show p ∈ (PlanePiece.strat c a b).prodHalf.rev.stratum 1 ↔ p.1.re = 0 ∧ p.1.im = 0 from
        (slab_stratum_iff c a b p).1)
  · rw [exists_onPage_two]
    simpa [coords_slabChartRev] using
      (show p ∈ (PlanePiece.strat c a b).prodHalf.rev.stratum 2 ↔ p.1.re ≠ 0 ∧ p.1.im = 0 from
        (slab_stratum_iff c a b p).2.1)
  · simp only [coords_slabChartRev, Matrix.cons_val_zero, Matrix.cons_val_one, ← bulk_two_iff,
      neg_ne_zero]
    exact (slab_stratum_iff c a b p).2.2
  · refine (rev_hasCoordinates
      (hasCoordinates_slab_line c a b ((slab_stratum_iff c a b p).1.1 hp))).congr
      (Eventually.of_forall fun w _ => ?_)
    simp [coords_slabChartRev]
  · have hα' : OnPage α (coords slabChart p) := by
      rw [coords_slabChartRev] at hα
      rw [coords_slabChart]
      fin_cases α
      · exact onPage_two_zero.2 (by simpa using onPage_two_zero.1 hα)
      · exact onPage_two_one.2 (by simpa using onPage_two_one.1 hα)
    rw [show (![-a, b] α : ℤˣ) = -(![a, -b] α) by fin_cases α <;> simp]
    refine (rev_hasCoordinates (hasCoordinates_slab_sheet c a b α hα')).congr
      (Eventually.of_forall fun w _ => ?_)
    rw [coords_slabChart, coords_slabChartRev]
    fin_cases α <;> simp [pageCoords, pageAngle]
  · have := (rev_hasCoordinates
      (hasCoordinates_slab_bulk c a b ((slab_stratum_iff c a b p).2.2.1 hp))).linear mirror
      mirror_last (τ := -1) hdet
    rw [neg_mul_neg, one_mul] at this
    exact this

/-- The four slabs that cover the cylinder. -/
def slabIncl (i k : Bool) : ℂ × (Ici 0 : Set ℝ) → OnePoint ℂ × unitInterval :=
  Cylinder.incl (sphere c c' a b).toMfd i ∘ Prod.map (incl k) id

theorem isOpenEmbedding_slabIncl (i k : Bool) : IsOpenEmbedding (slabIncl c c' a b i k) :=
  (Cylinder.isOpenEmbedding_incl (sphere c c' a b).toMfd i).comp
    ((isOpenEmbedding_incl k).prodMap IsOpenEmbedding.id)

/-- The stratification of a slab. -/
def slab : Bool → Bool → Stratification halfSpace 3 (ℂ × (Ici 0 : Set ℝ))
  | false, k => (piece c c' a b k).prodHalf
  | true, k => (piece c c' a b k).prodHalf.rev

theorem isOrientedIsoAt_slabIncl (i k : Bool) (p : ℂ × (Ici 0 : Set ℝ)) :
    (slab c c' a b i k).IsOrientedIsoAt (Bord.cylinder (sphere c c' a b)).strat
      (slabIncl c c' a b i k) p := by
  have h := (isOrientedIsoAt_incl c c' a b k p.1).prodHalf p.2
  cases i
  · exact h.comp (Cylinder.isOrientedIsoAt_incl (sphere c c' a b).toMfd false (incl k p.1, p.2))
  · exact h.rev.comp
      (Cylinder.isOrientedIsoAt_incl (sphere c c' a b).toMfd true (incl k p.1, p.2))

/-- The signs of a star chart of each slab: those of the two pages, then that of the line. -/
def slabSigns : Bool → Bool → (Fin 2 → ℤˣ) × ℤˣ
  | false, false => (![a, -b], c)
  | false, true => (![-a, b], c')
  | true, false => (![-a, b], -c)
  | true, true => (![a, -b], -c')

theorem exists_starChart_slab (i k : Bool) :
    ∃ e, (slab c c' a b i k).IsStarChart (slabSigns c c' a b i k).1 (slabSigns c c' a b i k).2
      slabBase e ∧ e.source = univ := by
  cases i <;> cases k
  · exact ⟨_, isStarChart_slab c a b, eq_univ_of_forall fun _ => ⟨⟨trivial, trivial⟩, trivial⟩⟩
  · refine ⟨slabChart, ?_, eq_univ_of_forall fun _ => ⟨⟨trivial, trivial⟩, trivial⟩⟩
    simpa [slab, piece, slabSigns] using isStarChart_slab c' (-a) (-b)
  · exact ⟨_, isStarChart_slab_rev c a b, eq_univ_of_forall fun _ => ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
  · refine ⟨slabChartRev, ?_, eq_univ_of_forall fun _ => ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
    simpa [slab, piece, slabSigns] using isStarChart_slab_rev c' (-a) (-b)

theorem exists_starChart_cylinder (i k : Bool) :
    ∃ e, (Bord.cylinder (sphere c c' a b)).strat.IsStarChart (slabSigns c c' a b i k).1
      (slabSigns c c' a b i k).2 (slabIncl c c' a b i k slabBase) e ∧
      e.source = range (slabIncl c c' a b i k) := by
  obtain ⟨e, he, hsrc⟩ := exists_starChart_slab c c' a b i k
  have hne : Nonempty (ℂ × (Ici 0 : Set ℝ)) := ⟨slabBase⟩
  refine ⟨moveChart (isOpenEmbedding_slabIncl c c' a b i k) e,
    he.transfer _ (isOrientedIsoAt_slabIncl c c' a b i k), Set.ext fun y => ?_⟩
  refine (mem_moveChart_source _).trans ?_
  rw [hsrc]
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, trivial, hx⟩⟩

theorem exists_mem_range_slabIncl (y : OnePoint ℂ × unitInterval) :
    ∃ i k, y ∈ range (slabIncl c c' a b i k) := by
  obtain ⟨i, ⟨w, t⟩, rfl⟩ := Cylinder.exists_mem_range_incl (sphere c c' a b).toMfd y
  obtain ⟨k, z, rfl⟩ := exists_mem_range_incl w
  exact ⟨i, k, (z, t), rfl⟩

theorem isAdmissible_cylinder : (Bord.cylinder (sphere c c' a b)).strat.IsAdmissible := by
  refine isAdmissible_of_starCharts ?_ fun y => ?_
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨i, hi, -⟩ := (Cylinder.mem_stratum_iff (sphere c c' a b).toMfd 0 y).1 hy
    omega
  · obtain ⟨i, k, hy⟩ := exists_mem_range_slabIncl c c' a b y
    obtain ⟨e, he, hsrc⟩ := exists_starChart_cylinder c c' a b i k
    exact ⟨_, 2, _, _, e, he, hsrc ▸ hy⟩

end Cylinder

end OrientedStratified.DefectSphere
