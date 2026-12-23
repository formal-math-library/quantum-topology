import Canon.Other.Proofs.FiniteType.SurfaceCylinder
import Canon.Other.Proofs.Knot.Manifold.ProperLink
import Canon.Other.Proofs.Lemmas.Knot.ProperImmersion
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Arcs in a cylinder given by their shadow and height

An arc in `Σ × [0, 1]` is a path in the surface together with a height. The conditions on a
proper link are read off from the two: smoothness, the velocity, the boundary points and
transversality at the ends.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The point of the cylinder over `p` at height `h`, the height cut off to `[0, 1]`. -/
def cylinderPoint (p : S) (h : ℝ) : S × unitInterval := (p, projIcc 0 1 zero_le_one h)

omit [TopologicalSpace S] in
lemma cylinderPoint_fst (p : S) (h : ℝ) : (cylinderPoint p h).1 = p := rfl

omit [TopologicalSpace S] in
lemma cylinderPoint_height (p : S) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    ((cylinderPoint p h).2 : ℝ) = h := by simp [cylinderPoint, projIcc_of_mem _ hh]

omit [TopologicalSpace S] in
lemma cylinderPoint_coe (q : S × unitInterval) : cylinderPoint q.1 (q.2 : ℝ) = q := by
  simp [cylinderPoint]

/-- A point of the cylinder over an interior point of the surface is on the boundary exactly at
the heights `0` and `1`. -/
lemma isBoundaryPoint_iff {q : S × unitInterval} (hq : I.IsInteriorPoint q.1) :
    (surfaceCylinderModel I).IsBoundaryPoint q ↔ (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1 := by
  have e : (surfaceCylinderModel I).IsBoundaryPoint q ↔ (I.prod (𝓡∂ 1)).IsBoundaryPoint q := by
    simp only [ModelWithCorners.IsBoundaryPoint, surfaceCylinderModel,
      ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv,
      ModelWithCorners.transContinuousLinearEquiv_range, Function.comp_apply]
    erw [← planeLineEquiv.toHomeomorph.image_frontier]
    exact planeLineEquiv.injective.mem_set_image
  rw [e]
  change q ∈ (I.prod (𝓡∂ 1)).boundary _ ↔ _
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  have hi : q.1 ∉ I.boundary S := fun h =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint q.1).1 hq h
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · rcases h with h | h
      · left; rw [h]; rfl
      · right; rw [mem_singleton_iff.1 h]; rfl
    · exact absurd h hi
  · exact fun h => Or.inl ⟨mem_univ _, h.imp Subtype.ext fun h => Subtype.ext h⟩

/-- An interior point of the cylinder lies over an interior point of the surface. -/
lemma isInteriorPoint_fst {q : S × unitInterval}
    (hq : (surfaceCylinderModel I).IsInteriorPoint q) : I.IsInteriorPoint q.1 := by
  have e : (I.prod (𝓡∂ 1)).IsInteriorPoint q := by
    simp only [ModelWithCorners.IsInteriorPoint, surfaceCylinderModel,
      ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv,
      ModelWithCorners.transContinuousLinearEquiv_range, Function.comp_apply] at hq ⊢
    erw [← planeLineEquiv.toHomeomorph.image_interior] at hq
    exact planeLineEquiv.injective.mem_set_image.1 hq
  change q ∈ (I.prod (𝓡∂ 1)).interior _ at e
  rw [ModelWithCorners.interior_prod] at e
  exact e.1

/-- Curves in the cylinder are smooth exactly when shadow and height are. -/
lemma contMDiffOn_cylinder_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {γ : E' → S × unitInterval} {s : Set E'} :
    ContMDiffOn 𝓘(ℝ, E') (surfaceCylinderModel I) ∞ γ s ↔
      ContMDiffOn 𝓘(ℝ, E') I ∞ (fun v => (γ v).1) s ∧
        ContDiffOn ℝ ∞ (fun v => ((γ v).2 : ℝ)) s := by
  rw [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right, contMDiffOn_prod_iff]
  refine and_congr Iff.rfl ?_
  refine ⟨fun h => ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp_contMDiffOn
      h).contDiffOn,
    fun h => ?_⟩
  have := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp h.contMDiffOn
    fun v _ => (γ v).2.2
  exact this.congr fun v _ => by simp

/-- A curve made of a smooth shadow and a smooth height in `[0, 1]` is smooth. -/
lemma contMDiffOn_cylinderPoint {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {p : E' → S} {h : E' → ℝ} {s : Set E'} (hp : ContMDiffOn 𝓘(ℝ, E') I ∞ p s)
    (hh : ContDiffOn ℝ ∞ h s) (hm : MapsTo h s (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, E') (surfaceCylinderModel I) ∞ (fun v => cylinderPoint (p v) (h v)) s :=
  contMDiffOn_cylinder_iff.2
    ⟨hp, hh.congr fun v hv => cylinderPoint_height (p v) (hm hv)⟩

/-- The velocity of a curve in the cylinder: that of the shadow and that of the height. -/
theorem mfderivWithin_cylinderPoint {p : ℝ → S} {h : ℝ → ℝ} {t : ℝ}
    (hp : MDifferentiableWithinAt 𝓘(ℝ) I p (Icc 0 1) t)
    (hh : DifferentiableWithinAt ℝ h (Icc 0 1) t) (hm : MapsTo h (Icc 0 1) (Icc 0 1))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (surfaceCylinderModel I) (fun v => cylinderPoint (p v) (h v))
        (Icc 0 1) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      planeLineEquiv
        (mfderivWithin 𝓘(ℝ) I p (Icc 0 1) t (1 : ℝ),
          derivWithin h (Icc 0 1) t • mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one)
            (Icc 0 1) (h t) (1 : ℝ)) := by
  have hu := (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hq : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (h t) :=
    (contMDiffOn_projIcc (n := 1) (h t) (hm ht)).mdifferentiableWithinAt one_ne_zero
  have hc : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one ∘ h)
      (Icc 0 1) t := hq.comp t hh.mdifferentiableWithinAt hm
  have hprod := (hp.hasMFDerivWithinAt.prodMk hc.hasMFDerivWithinAt)
  have hJ : HasMFDerivWithinAt 𝓘(ℝ) (surfaceCylinderModel I)
      (fun v => cylinderPoint (p v) (h v)) (Icc 0 1) t
      ((planeLineEquiv : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin 3)).comp
        ((mfderivWithin 𝓘(ℝ) I p (Icc 0 1) t).prod
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one ∘ h) (Icc 0 1) t))) := by
    refine ⟨hprod.1, ?_⟩
    exact planeLineEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt _ hprod.2
  rw [hJ.mfderivWithin hu]
  show planeLineEquiv (_, _) = _
  congr 2
  rw [mfderivWithin_comp t hq hh.mdifferentiableWithinAt hm hu]
  show mfderivWithin 𝓘(ℝ) (𝓡∂ 1) _ _ _ (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) h (Icc 0 1) t (1 : ℝ)) = _
  rw [mfderivWithin_eq_fderivWithin]
  have : fderivWithin ℝ h (Icc 0 1) t 1 = derivWithin h (Icc 0 1) t • (1 : ℝ) := by
    rw [smul_eq_mul, mul_one, derivWithin]
  exact (congrArg _ this).trans (ContinuousLinearMap.map_smul _ _ _)

lemma projIcc_velocity_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
  intro h0
  have h1 := mfderiv_subtypeVal_Icc_one (projIcc (0 : ℝ) 1 zero_le_one t)
  rw [← mfderivWithin_projIcc_one ht] at h1
  exact one_ne_zero (α := ℝ) (h1.symm.trans ((congrArg _ h0).trans (map_zero _)))

/-- A vector that rises or falls in the interval is not tangent to the boundary at a point over
an interior point of the surface; one that does not is. -/
theorem isTangentToBoundary_cylinder_iff {q : S × unitInterval} (hq : I.IsInteriorPoint q.1)
    (hb : (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1) (v : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 1)) :
    IsTangentToBoundary (surfaceCylinderModel I) q (planeLineEquiv (v, w)) ↔ w = 0 := by
  set e := planeLineEquiv
  set z := extChartAt (I.prod (𝓡∂ 1)) q q
  have hx : extChartAt (surfaceCylinderModel I) q q = e z := rfl
  have hz : z = (extChartAt I q.1 q.1, extChartAt (𝓡∂ 1) q.2 q.2) := by
    simp [z]
  have hqb : (𝓡∂ 1).IsBoundaryPoint q.2 := by
    change q.2 ∈ (𝓡∂ 1).boundary _
    rw [boundary_Icc]
    exact hb.imp Subtype.ext fun h => mem_singleton_iff.2 (Subtype.ext h)
  have hb0 : (extChartAt (𝓡∂ 1) q.2 q.2) 0 = 0 := by
    have : extChartAt (𝓡∂ 1) q.2 q.2 ∈ frontier (range (𝓡∂ 1)) := hqb
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at this
    exact this.symm
  have hfr : ∀ᶠ y in 𝓝 z, y ∈ frontier (range (I.prod (𝓡∂ 1))) ↔ y.2 0 = 0 := by
    have hint : interior (range I) ∈ 𝓝 (extChartAt I q.1 q.1) := isOpen_interior.mem_nhds hq
    filter_upwards [(continuous_fst.tendsto z).eventually
        (by rw [show z.1 = extChartAt I q.1 q.1 by rw [hz]]; exact hint)] with y hy
    rw [ModelWithCorners.range_prod, frontier_prod_eq, I.isClosed_range.closure_eq,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact (h : (0 : ℝ) = y.2 0).symm
      · exact absurd hy h.2
    · exact fun h => Or.inl ⟨interior_subset hy, (h.symm : (0 : ℝ) = y.2 0)⟩
  have key : IsTangentToBoundary (surfaceCylinderModel I) q (e (v, w)) ↔
      (v, w) ∈ tangentConeAt ℝ {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
        y.2 0 = 0} z := by
    rw [IsTangentToBoundary, hx, ModelWithCorners.transContinuousLinearEquiv_range,
      ← tangentConeAt_congr (s := frontier (range (I.prod (𝓡∂ 1))))
        (t := {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) | y.2 0 = 0})
        (nhdsWithin_eq_iff_eventuallyEq.2 (hfr.mono fun y h => propext h))]
    erw [← e.toHomeomorph.image_frontier]
    constructor
    · intro h
      have := e.symm.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
        (s := e '' frontier (range (I.prod (𝓡∂ 1)))) (x := e z) |>.mapsTo_tangent_cone h
      simpa [image_image] using this
    · exact fun h => e.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
        |>.mapsTo_tangent_cone h
  rw [key]
  constructor
  · intro h
    let l : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
    have := l.hasFDerivAt.hasFDerivWithinAt (x := z)
      (s := {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) | y.2 0 = 0})
      |>.mapsTo_tangent_cone h
    have h0 : l '' {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) | y.2 0 = 0} ⊆
        {0} := by rintro _ ⟨y, hy, rfl⟩; exact hy
    have := tangentConeAt_mono h0 this
    have hlz : l z = 0 := by rw [hz]; exact hb0
    rw [hlz] at this
    have hw : w 0 = 0 := by
      have hz0 : ¬AccPt (0 : ℝ) (𝓟 ({0} : Set ℝ)) := fun ha => by
        obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.1 ha univ univ_mem
        exact hne hy.2
      simpa [l] using tangentConeAt_subset_zero hz0 this
    exact PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact hw
  · rintro rfl
    refine mem_tangentConeAt_of_add_smul_mem (c := fun r : ℝ => r) (l := 𝓝[≠] 0) tendsto_id
      (Eventually.of_forall fun r => ?_)
    show (z + r • (v, (0 : EuclideanSpace ℝ (Fin 1)))).2 0 = 0
    rw [hz, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    exact hb0

variable [IsManifold I ∞ S] [T2Space S]

/-- Arcs given by shadows and heights form a proper link when the shadows are smooth interior
paths, the heights run in the open interval between their ends, move at the ends and the velocity
of shadow or height never vanishes, and no point is passed twice. -/
theorem isProperLinkFamily_cylinderPoint (circle : Fin 0 → ℝ → S × unitInterval)
    (p : Fin n → ℝ → S) (h : Fin n → ℝ → ℝ)
    (hp : ∀ i, ContMDiffOn 𝓘(ℝ) I ∞ (p i) (Icc 0 1)) (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc 0 1))
    (hi : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, I.IsInteriorPoint (p i t))
    (hio : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, h i t ∈ Ioo (0 : ℝ) 1)
    (h0 : ∀ i, h i 0 = 0) (h1 : ∀ i, h i 1 = 1)
    (hd0 : ∀ i, derivWithin (h i) (Icc 0 1) 0 ≠ 0) (hd1 : ∀ i, derivWithin (h i) (Icc 0 1) 1 ≠ 0)
    (hv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (h i) (Icc 0 1) t ≠ 0 ∨
      mfderivWithin 𝓘(ℝ) I (p i) (Icc 0 1) t (1 : ℝ) ≠ 0)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      p i s = p j t → h i s = h j t → i = j ∧ s = t) :
    IsProperLinkFamily (surfaceCylinderModel I) circle
      fun i t => cylinderPoint (p i t) (h i t) := by
  have hm : ∀ i, MapsTo (h i) (Icc 0 1) (Icc 0 1) := fun i t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | a
    · simp [h0]
    rcases eq_or_lt_of_le ht.2 with rfl | b
    · simp [h1]
    exact Ioo_subset_Icc_self (hio i t ⟨a, b⟩)
  have hvel := fun i t (ht : t ∈ Icc (0 : ℝ) 1) => mfderivWithin_cylinderPoint
    ((hp i t ht).mdifferentiableWithinAt (by simp)) ((hh i).differentiableOn (by simp) t ht)
    (hm i) ht
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => contMDiffOn_cylinderPoint (hp i) (hh i) (hm i), fun i t ht hz => ?_,
    fun i t ht => ?_, fun i t ht hT => ?_⟩, fun i => i.elim0, fun i j s hs t ht he => ?_,
    fun i => i.elim0⟩
  · have hz' := planeLineEquiv.map_eq_zero_iff.1 ((hvel i t ht).symm.trans hz)
    rcases hv i t ht with hd | hd
    · exact (smul_ne_zero hd (projIcc_velocity_ne_zero (hm i ht))) (congrArg Prod.snd hz')
    · exact hd (congrArg Prod.fst hz')
  · rw [show (surfaceCylinderModel I).IsBoundaryPoint (cylinderPoint (p i t) (h i t)) ↔ _ from
        isBoundaryPoint_iff (q := cylinderPoint (p i t) (h i t)) (hi i t ht),
      cylinderPoint_height _ (hm i ht)]
    refine ⟨fun hb => ?_, fun hb => hb.imp (by rintro rfl; exact h0 i) (by rintro rfl; exact h1 i)⟩
    by_contra hne
    rw [not_or] at hne
    have := hio i t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
    rcases hb with hb | hb <;> linarith [this.1, this.2]
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hT' : IsTangentToBoundary (surfaceCylinderModel I) (cylinderPoint (p i t) (h i t))
        (planeLineEquiv (_, _)) := hvel i t hI ▸ hT
    refine smul_ne_zero ?_ (projIcc_velocity_ne_zero (hm i hI))
      ((isTangentToBoundary_cylinder_iff (q := cylinderPoint (p i t) (h i t)) (hi i t hI)
        (by rw [cylinderPoint_height _ (hm i hI)]
            exact ht.imp (by rintro rfl; exact h0 i) (by rintro rfl; exact h1 i)) _ _).1 hT')
    rcases ht with rfl | rfl
    exacts [hd0 i, hd1 i]
  · refine hinj i j s hs t ht (congrArg Prod.fst he) ?_
    have := congrArg (fun q : S × unitInterval => (q.2 : ℝ)) he
    simpa only [cylinderPoint_height _ (hm i hs), cylinderPoint_height _ (hm j ht)] using this

/-- Shadows `p` and heights `h` of `n` arcs from the points `x i` at height `0` to those at height
`1` that make a string link. -/
structure IsProfile (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H) (x : Fin n → S)
    (p : Fin n → ℝ → S) (h : Fin n → ℝ → ℝ) : Prop where
  shadow_smooth : ∀ i, ContMDiffOn 𝓘(ℝ) I ∞ (p i) (Icc 0 1)
  height_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc 0 1)
  shadow_interior : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, I.IsInteriorPoint (p i t)
  shadow_zero : ∀ i, p i 0 = x i
  shadow_one : ∀ i, p i 1 = x i
  height_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, h i t ∈ Ioo (0 : ℝ) 1
  height_zero : ∀ i, h i 0 = 0
  height_one : ∀ i, h i 1 = 1
  height_deriv_zero : ∀ i, derivWithin (h i) (Icc 0 1) 0 ≠ 0
  height_deriv_one : ∀ i, derivWithin (h i) (Icc 0 1) 1 ≠ 0
  velocity : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (h i) (Icc 0 1) t ≠ 0 ∨
    mfderivWithin 𝓘(ℝ) I (p i) (Icc 0 1) t (1 : ℝ) ≠ 0
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    p i s = p j t → h i s = h j t → i = j ∧ s = t

namespace IsProfile

variable {x : Fin n → S} {p : Fin n → ℝ → S} {h : Fin n → ℝ → ℝ}

omit [T2Space S] [IsManifold I ∞ S] in
/-- The heights stay in the interval. -/
lemma mapsTo (P : IsProfile I x p h) (i : Fin n) : MapsTo (h i) (Icc 0 1) (Icc 0 1) :=
  fun t ht => by
  rcases eq_or_lt_of_le ht.1 with rfl | a
  · simp [P.height_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | b
  · simp [P.height_one]
  exact Ioo_subset_Icc_self (P.height_mem i t ⟨a, b⟩)

omit [T2Space S] [IsManifold I ∞ S] in
/-- At its lower end a height increases. -/
lemma height_deriv_zero_pos (P : IsProfile I x p h) (i : Fin n) :
    0 < derivWithin (h i) (Icc 0 1) 0 := by
  refine lt_of_le_of_ne ?_ (P.height_deriv_zero i).symm
  have hd := ((P.height_smooth i).differentiableOn (by simp) 0 (by simp)).hasDerivWithinAt
  have hmin : IsLocalMinOn (h i) (Icc 0 1) 0 := eventually_nhdsWithin_of_forall fun t ht => by
    rw [P.height_zero]; exact (P.mapsTo i ht).1
  have h1 : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [zero_add, segment_eq_Icc zero_le_one]
  simpa using hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt h1

/-- A profile gives a proper link. -/
theorem isProperLinkFamily (P : IsProfile I x p h) (circle : Fin 0 → ℝ → S × unitInterval) :
    IsProperLinkFamily (surfaceCylinderModel I) circle
      fun i t => cylinderPoint (p i t) (h i t) :=
  isProperLinkFamily_cylinderPoint circle p h P.shadow_smooth P.height_smooth P.shadow_interior
    P.height_mem P.height_zero P.height_one P.height_deriv_zero P.height_deriv_one P.velocity
    P.injective

end IsProfile

/-- The shadows and heights of a proper link from the interior points `x i` at height `0` to
those at height `1` form a profile. -/
theorem isProfile_of_isProperLinkFamily {circle : Fin 0 → ℝ → S × unitInterval}
    {arc : Fin n → ℝ → S × unitInterval} {x : Fin n → S} (hx : ∀ i, I.IsInteriorPoint (x i))
    (hL : IsProperLinkFamily (surfaceCylinderModel I) circle arc)
    (h0 : ∀ i, arc i 0 = (x i, 0)) (h1 : ∀ i, arc i 1 = (x i, 1)) :
    IsProfile I x (fun i t => (arc i t).1) (fun i t => ((arc i t).2 : ℝ)) := by
  have hs := fun i => contMDiffOn_cylinder_iff.1 (hL.arc_smooth i)
  have hint : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, I.IsInteriorPoint (arc i t).1 := fun i t ht => by
    by_cases hb : t = 0 ∨ t = 1
    · rcases hb with rfl | rfl
      · rw [h0]; exact hx i
      · rw [h1]; exact hx i
    · exact isInteriorPoint_fst (((surfaceCylinderModel I).isInteriorPoint_iff_not_isBoundaryPoint
        _).2 fun h => hb ((hL.arc_boundary i t ht).1 h))
  have hm : ∀ i, MapsTo (fun t => ((arc i t).2 : ℝ)) (Icc 0 1) (Icc 0 1) :=
    fun i t _ => (arc i t).2.2
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ) (surfaceCylinderModel I) (arc i) (Icc 0 1) t (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)) =
        planeLineEquiv (mfderivWithin 𝓘(ℝ) I (fun t => (arc i t).1) (Icc 0 1) t (1 : ℝ),
          derivWithin (fun t => ((arc i t).2 : ℝ)) (Icc 0 1) t •
            mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1)
              ((arc i t).2 : ℝ) (1 : ℝ)) := fun i t ht => by
    have e : (fun v => cylinderPoint (arc i v).1 ((arc i v).2 : ℝ)) = arc i :=
      funext fun v => cylinderPoint_coe _
    exact ((congrArg (fun γ => (mfderivWithin 𝓘(ℝ) (surfaceCylinderModel I) γ (Icc 0 1) t
      (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) e).symm.trans
        (mfderivWithin_cylinderPoint (((hs i).1 t ht).mdifferentiableWithinAt (by simp))
          ((hs i).2.differentiableOn (by simp) t ht) (hm i) ht))
  have hend : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ),
      derivWithin (fun t => ((arc i t).2 : ℝ)) (Icc 0 1) t ≠ 0 := fun i t ht hd => by
    have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hq : ((arc i t).2 : ℝ) = 0 ∨ ((arc i t).2 : ℝ) = 1 :=
      (isBoundaryPoint_iff (hint i t hI)).1 ((hL.arc_boundary i t hI).2 ht)
    refine hL.arc_transverse i t ht ?_
    rw [hvel i t hI]
    exact (isTangentToBoundary_cylinder_iff (hint i t hI) hq _ _).2
        (by rw [hd]; exact zero_smul ℝ _)
  refine ⟨fun i => (hs i).1, fun i => (hs i).2, hint, fun i => by simp [h0], fun i => by simp [h1],
    fun i t ht => ?_, fun i => by simp [h0], fun i => by simp [h1], fun i => hend i 0 (by simp),
    fun i => hend i 1 (by simp), fun i t ht => ?_, fun i j s hs' t ht hp hh => ?_⟩
  · have hI := Ioo_subset_Icc_self ht
    have hn : ¬(surfaceCylinderModel I).IsBoundaryPoint (arc i t) := fun h => by
      rcases (hL.arc_boundary i t hI).1 h with h' | h'
      · exact ht.1.ne' h'
      · exact ht.2.ne h'
    rw [isBoundaryPoint_iff (hint i t hI), not_or] at hn
    exact ⟨lt_of_le_of_ne (arc i t).2.2.1 (Ne.symm hn.1), lt_of_le_of_ne (arc i t).2.2.2 hn.2⟩
  · by_contra hc
    rw [not_or, not_not, not_not] at hc
    refine hL.arc_velocity i t ht ((hvel i t ht).trans ?_)
    rw [hc.1, hc.2, zero_smul]
    exact map_zero _
  · exact hL.arc_injective i j s hs' t ht (Prod.ext hp (Subtype.ext hh))

end Canon.SurfaceStringLink
