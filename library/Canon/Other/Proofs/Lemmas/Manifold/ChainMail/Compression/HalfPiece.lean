import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Cone
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Dent

/-!
# A region with handles inside the result of surgery

A region meets some of the tubes of a surgery in half tubes, and beyond each band in which it meets
one lies a handle. Denting the region along the tubes and coning the handles over the half solid
tori carries their union homeomorphically into the result of surgery.

## Main definitions

* `Canon.ChainMail.halfHandle`: half of a new solid torus as a solid cylinder;
* `Canon.ChainMail.HalfModel`: a region with handles along half tubes.

## Main results

* `Canon.ChainMail.HalfModel.exists_map`
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Canon.ChainMail

open Link Link.IsOpenTubeFamily

/-- The point of the half circle on the side `-ε` over a point of `[-1,1]`. -/
def halfAngle (ε s : ℝ) : Circle := Circle.exp (-(ε * Real.arccos s))

/-- The half circle is a continuous arc. -/
theorem continuous_halfAngle (ε : ℝ) : Continuous (halfAngle ε) :=
  Circle.exp.continuous.comp (continuous_const.mul Real.continuous_arccos).neg

/-- The coordinates of the half circle. -/
theorem coe_halfAngle {ε s : ℝ} (hε : ε = 1 ∨ ε = -1) (hs : |s| ≤ 1) :
    (halfAngle ε s : ℂ) = ⟨s, -(ε * √(1 - s ^ 2))⟩ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [halfAngle, Circle.coe_exp]
  apply Complex.ext <;>
    rcases hε with rfl | rfl <;>
    simp [Complex.exp_re, Complex.exp_im, Real.cos_arccos h1 h2, Real.sin_arccos]

/-- The half circle is parametrised injectively by the diameter. -/
theorem halfAngle_injOn {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (h : halfAngle ε s = halfAngle ε t) : s = t := by
  have := congrArg (fun a : Circle => (a : ℂ).re) h
  simpa [coe_halfAngle hε hs, coe_halfAngle hε ht] using this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Half of the `i`-th new solid torus, a disc times the diameter under the half circle. -/
def halfHandle (σ : Fin L.numComponents → ℝ × ℂ → M) (i : Fin L.numComponents) (ε : ℝ)
    (v : ℂ × ℝ) : M :=
  onSolidTorus (σ i) (halfAngle ε v.2, v.1)

/-- The union of the open unit tubes. -/
def openTubes (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : Set SphereThree :=
  ⋃ i, sphereTube τ i '' {p | ‖p.2‖ < 1}

/-- A point outside the open unit tubes is off the link. -/
theorem notMem_sphereImage_of_notMem_openTubes (hτ : L.IsOpenTubeFamily τ) {q : SphereThree}
    (hq : q ∉ openTubes τ) : q ∉ L.sphereImage := fun hm => by
  obtain ⟨i, a, rfl⟩ := hτ.mem_sphereImage_iff.1 hm
  exact hq (mem_iUnion.2 ⟨i, _, by simp, rfl⟩)

variable (g : L.IsSurgeryGluing o τ ψ σ)
include g

/-- A half solid torus is parametrised continuously. -/
theorem continuous_halfHandle (i : Fin L.numComponents) (ε : ℝ) :
    Continuous (halfHandle σ i ε) :=
  (continuous_onSolidTorus (g.solid_periodic i) (continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt)).comp
    (((continuous_halfAngle ε).comp continuous_snd).prodMk continuous_fst)

/-- The side of a half solid torus is the dented band in the exterior. -/
theorem halfHandle_side (i : Fin L.numComponents) (ε : ℝ) (a : Circle) (s : ℝ) :
    halfHandle σ i ε ((a : ℂ), s) = ψ (sphereTube τ i (a, (halfAngle ε s : ℂ))) := by
  have := g.onSolidTorus_eq i (halfAngle ε s) a one_pos
  simpa [halfHandle] using this

/-- A half solid torus meets the exterior of the open tubes in its side only. -/
theorem norm_fst_eq_one_of_halfHandle_eq {i : Fin L.numComponents} {ε : ℝ} {v : ℂ × ℝ}
    (hv : ‖v.1‖ ≤ 1) {q : SphereThree} (hq : q ∉ openTubes τ)
    (h : halfHandle σ i ε v = ψ q) : ‖v.1‖ = 1 := by
  by_contra hne
  have hlt : ‖v.1‖ < 1 := lt_of_le_of_ne hv hne
  have hqL := notMem_sphereImage_of_notMem_openTubes g.tubes hq
  by_cases h0 : v.1 = 0
  · exact g.core_notMem i (Complex.arg (halfAngle ε v.2) / (2 * Real.pi))
      ⟨q, hqL, by rw [← h, halfHandle, h0]; rfl⟩
  · obtain ⟨r, b, hr, hb⟩ := Link.IsSurgeryGluing.exists_polar h0
    rw [halfHandle, hb, g.onSolidTorus_eq i _ b hr] at h
    have hz : (r : ℂ) * (halfAngle ε v.2 : ℂ) ≠ 0 := by simp [hr.ne']
    refine hq (mem_iUnion.2 ⟨i, _, ?_,
      g.exterior_injective (g.tubes.sphereTube_notMem hz) hqL h⟩)
    show ‖(r : ℂ) * (halfAngle ε v.2 : ℂ)‖ < 1
    simpa [hb, abs_of_pos hr, Circle.norm_coe] using hlt

/-- Half solid tori with a common point have the same index and parameters. -/
theorem halfHandle_inj {i j : Fin L.numComponents} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {v w : ℂ × ℝ}
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : halfHandle σ i ε v = halfHandle σ j ε w) :
    i = j ∧ v = w := by
  obtain ⟨rfl, ha, hz⟩ := g.onSolidTorus_injective h
  exact ⟨rfl, Prod.ext hz
    (halfAngle_injOn hε ((norm_snd_le v).trans hv) ((norm_snd_le w).trans hw) ha)⟩

omit g

/-- A compact region of `Y`, mapped into the sphere so that it meets the tubes of `rings` in half
tubes on their sides, with a handle beyond each band, coned over the band. -/
structure HalfModel (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (Y : Type*)
    [TopologicalSpace Y] where
  /-- The region. -/
  core : Set Y
  isCompact_core : IsCompact core
  /-- The map of the region to the sphere. -/
  map : Y → SphereThree
  continuousOn_map : ContinuousOn map core
  injOn_map : InjOn map core
  /-- The tubes met by the region. -/
  rings : Set (Fin L.numComponents)
  /-- The sides on which it meets them. -/
  side : Fin L.numComponents → ℝ
  side_eq : ∀ i, side i = 1 ∨ side i = -1
  mem_image_iff : ∀ i p, sphereTube τ i p ∈ map '' core ↔ i ∈ rings ∧ side i * p.2.im ≤ 0
  /-- The handles, solid cylinders. -/
  handle : Fin L.numComponents → ℂ × ℝ → Y
  continuousOn_handle : ∀ i ∈ rings, ContinuousOn (handle i) (closedBall 0 1)
  injOn_handle : ∀ i ∈ rings, InjOn (handle i) (closedBall 0 1)
  eq_of_handle_eq : ∀ i ∈ rings, ∀ j ∈ rings, ∀ v ∈ closedBall 0 1, ∀ w ∈ closedBall 0 1,
    handle i v = handle j w → i = j
  handle_mem_core_iff : ∀ i ∈ rings, ∀ v ∈ closedBall 0 1,
    (handle i v ∈ core ↔ v ∈ cylinderSide)
  /-- The coordinates of the bands in the tubes, coned over the handles. -/
  cone : Fin L.numComponents → C(ℂ × ℝ, ℂ × ℝ)
  bijective_cone : ∀ i ∈ rings, Function.Bijective (cone i)
  norm_cone : ∀ i ∈ rings, ∀ v, ‖cone i v‖ = ‖v‖
  mem_cylinderSide : ∀ i ∈ rings, ∀ v, cone i v ∈ cylinderSide → v ∈ cylinderSide
  map_handle : ∀ i ∈ rings, ∀ v ∈ cylinderSide,
    ∃ a : Circle, (a : ℂ) = (cone i v).1 ∧
      map (handle i v) = sphereTube τ i (a, ((cone i v).2 : ℂ))

namespace HalfModel

variable {Y : Type*} [TopologicalSpace Y] (H : HalfModel τ Y)

/-- The region and its handles. -/
def carrier : Set Y := H.core ∪ ⋃ i ∈ H.rings, H.handle i '' closedBall 0 1

/-- The points of the side of the cylinder lie in the unit ball. -/
theorem cylinderSide_subset : cylinderSide ⊆ closedBall (0 : ℂ × ℝ) 1 := fun v hv =>
  mem_closedBall_zero_iff.2 (by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le hv.1.le hv.2)

include g

/-- The region with its handles is carried into the result of surgery: the region goes onto the
exterior part of its image, by the identity of the sphere away from the boxes round the bands, and
the handles go onto half solid tori. -/
theorem exists_map [T2Space M] [T2Space Y] :
    ∃ f : Y → M, ContinuousOn f H.carrier ∧ InjOn f H.carrier ∧
      f '' H.carrier = ψ '' (H.map '' H.core \ openTubes τ) ∪
        ⋃ i ∈ H.rings, halfHandle σ i (H.side i) '' closedBall 0 1 ∧
      (∀ x ∈ H.core, (∀ i p, |p.2.re| < 1 → |p.2.im| < 2 → sphereTube τ i p ≠ H.map x) →
        f x = ψ (H.map x)) ∧
      ∀ i ∈ H.rings, ∀ v ∈ closedBall 0 1,
        f (H.handle i v) = halfHandle σ i (H.side i) (H.cone i v) := by
  have hA : IsCompact (H.map '' H.core) := H.isCompact_core.image_of_continuousOn H.continuousOn_map
  obtain ⟨D, hDi, hDr, hDb, hDo⟩ :=
    exists_dent g.tubes (J := H.rings) (side := H.side) H.side_eq
      H.mem_image_iff
  let c : ∀ x ∈ H.core, M := fun x hx => ψ (D ⟨H.map x, mem_image_of_mem _ hx⟩)
  have hDout : ∀ y, D y ∉ openTubes τ := fun y h => (hDr ▸ mem_range_self y :).2 h
  have hside : ∀ i ∈ H.rings, ∀ v ∈ cylinderSide, ∀ hx : H.handle i v ∈ H.core,
      c _ hx = halfHandle σ i (H.side i) (H.cone i v) := by
    intro i hi v hv hx
    obtain ⟨a, ha, e⟩ := H.map_handle i hi v hv
    have hs : |(H.cone i v).2| ≤ 1 := (norm_snd_le _).trans
      ((H.norm_cone i hi v).trans_le (mem_closedBall_zero_iff.1 (cylinderSide_subset hv)))
    show ψ (D _) = _
    rw [hDb i a _ hs ⟨_, mem_image_of_mem _ hx⟩ e, ← coe_halfAngle (H.side_eq i) hs,
      ← halfHandle_side g, ha]
  have hex : ∀ x : Y, ∃ y : M, (∀ hx : x ∈ H.core, y = c x hx) ∧
      ∀ i ∈ H.rings, ∀ v ∈ closedBall 0 1, H.handle i v = x →
        y = halfHandle σ i (H.side i) (H.cone i v) := fun x => by
    by_cases hx : x ∈ H.core
    · refine ⟨c x hx, fun _ => rfl, fun i hi v hv e => ?_⟩
      subst e
      exact hside i hi v ((H.handle_mem_core_iff i hi v hv).1 hx) hx
    by_cases hh : ∃ i ∈ H.rings, ∃ v ∈ closedBall 0 1, H.handle i v = x
    · obtain ⟨i, hi, v, hv, e⟩ := hh
      refine ⟨halfHandle σ i (H.side i) (H.cone i v), fun h => absurd h hx,
        fun j hj w hw e' => ?_⟩
      obtain rfl := H.eq_of_handle_eq i hi j hj v hv w hw (e.trans e'.symm)
      rw [H.injOn_handle i hi hv hw (e.trans e'.symm)]
    · exact ⟨ψ (toSphereThree 0), fun h => absurd h hx,
        fun i hi v hv e => absurd ⟨i, hi, v, hv, e⟩ hh⟩
  choose f hfc hfh using hex
  have hcone : ∀ i ∈ H.rings, ∀ v ∈ closedBall (0 : ℂ × ℝ) 1, ‖H.cone i v‖ ≤ 1 :=
    fun i hi v hv => (H.norm_cone i hi v).trans_le (mem_closedBall_zero_iff.1 hv)
  refine ⟨f, ?_, ?_, ?_, fun x hx h => ?_, fun i hi v hv => hfh _ i hi v hv rfl⟩
  · have hcore : ContinuousOn f H.core := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hq : ∀ x : H.core, D ⟨H.map x.1, mem_image_of_mem _ x.2⟩ ∉ L.sphereImage := fun x =>
        notMem_sphereImage_of_notMem_openTubes g.tubes (hDout _)
      refine (Continuous.congr ?_ fun x => (hfc x.1 x.2).symm)
      exact ContinuousOn.comp_continuous (s := L.sphereImageᶜ)
        (fun q hq' =>
          (g.exterior_localDiffeomorph q hq').contMDiffAt.continuousAt.continuousWithinAt)
        (D.continuous.comp ((continuousOn_iff_continuous_domRestrict.1
          H.continuousOn_map).subtype_mk _)) hq
    have hhandle : ∀ i ∈ H.rings, ContinuousOn f (H.handle i '' closedBall 0 1) := by
      intro i hi
      have : CompactSpace (closedBall (0 : ℂ × ℝ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      let e : closedBall (0 : ℂ × ℝ) 1 ≃ₜ H.handle i '' closedBall 0 1 :=
        Continuous.homeoOfEquivCompactToT2
          (f := (H.injOn_handle i hi).bijOn_image.equiv _)
          ((continuousOn_iff_continuous_domRestrict.1 (H.continuousOn_handle i hi)).subtype_mk
            fun v : closedBall (0 : ℂ × ℝ) 1 => mem_image_of_mem (H.handle i) v.2)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (((continuous_halfHandle g i (H.side i)).comp ((H.cone i).continuous.comp
        (continuous_subtype_val.comp e.symm.continuous))).congr fun x => ?_)
      exact (hfh x.1 i hi (e.symm x).1 (e.symm x).2
        (congrArg Subtype.val (e.apply_symm_apply x))).symm
    refine hcore.union_of_isClosed ?_ H.isCompact_core.isClosed ?_
    · have hclosed : ∀ i : H.rings, IsClosed (H.handle i '' closedBall 0 1) := fun i =>
        ((isCompact_closedBall _ _).image_of_continuousOn
          (H.continuousOn_handle i.1 i.2)).isClosed
      rw [biUnion_eq_iUnion]
      exact (locallyFinite_of_finite _).continuousOn_iUnion hclosed fun i => hhandle i.1 i.2
    · exact (toFinite _).isClosed_biUnion fun i hi =>
        ((isCompact_closedBall _ _).image_of_continuousOn (H.continuousOn_handle i hi)).isClosed
  · intro x hx y hy e
    have hcc : ∀ x ∈ H.core, ∀ y ∈ H.core, f x = f y → x = y := fun x hx y hy e => by
      rw [hfc x hx, hfc y hy] at e
      exact H.injOn_map hx hy (congrArg Subtype.val (hDi (g.exterior_injective
        (notMem_sphereImage_of_notMem_openTubes g.tubes (hDout _))
        (notMem_sphereImage_of_notMem_openTubes g.tubes (hDout _)) e)))
    have hch : ∀ x ∈ H.core, ∀ i ∈ H.rings, ∀ v ∈ closedBall 0 1,
        f x = f (H.handle i v) → x = H.handle i v := fun x hx i hi v hv e => by
      have h1 := hcone i hi v hv
      have hn : ‖(H.cone i v).1‖ = 1 := norm_fst_eq_one_of_halfHandle_eq g
        ((norm_fst_le _).trans h1) (hDout _) ((hfh _ i hi v hv rfl).symm.trans
          (e.symm.trans (hfc x hx)))
      have hvs := H.mem_cylinderSide i hi v ⟨hn, (norm_snd_le _).trans h1⟩
      exact hcc x hx _ ((H.handle_mem_core_iff i hi v hv).2 hvs) e
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hcc x hx y hy e
    · obtain ⟨i, hi, v, hv, rfl⟩ := mem_iUnion₂.1 hy
      exact hch x hx i hi v hv e
    · obtain ⟨i, hi, v, hv, rfl⟩ := mem_iUnion₂.1 hx
      exact (hch y hy i hi v hv e.symm).symm
    · obtain ⟨i, hi, v, hv, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨j, hj, w, hw, rfl⟩ := mem_iUnion₂.1 hy
      rw [hfh _ i hi v hv rfl, hfh _ j hj w hw rfl] at e
      by_cases hij : i = j
      · subst hij
        rw [(H.bijective_cone i hi).1
          (halfHandle_inj g (H.side_eq i) (hcone i hi v hv) (hcone i hi w hw) e).2]
      · exact absurd (g.onSolidTorus_injective e).1 hij
  · rw [carrier, image_union, image_iUnion₂]
    refine congrArg₂ (· ∪ ·) (Subset.antisymm ?_ ?_) (iUnion₂_congr fun i hi => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, (hDr ▸ mem_range_self _ :), (hfc x hx).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨⟨_, x, hx, rfl⟩, hy⟩ := (hDr.symm ▸ hq : q ∈ range D)
      exact ⟨x, hx, (hfc x hx).trans (congrArg ψ hy)⟩
    · rw [image_image]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨_, mem_closedBall_zero_iff.2 (hcone i hi v hv), (hfh _ i hi v hv rfl).symm⟩
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨v, rfl⟩ := (H.bijective_cone i hi).2 w
        have hv : v ∈ closedBall (0 : ℂ × ℝ) 1 := mem_closedBall_zero_iff.2
          ((H.norm_cone i hi v).symm.trans_le (mem_closedBall_zero_iff.1 hw))
        exact ⟨v, hv, hfh _ i hi v hv rfl⟩
  · rw [hfc x hx]
    exact congrArg ψ (hDo ⟨_, mem_image_of_mem _ hx⟩ h)

/-- Two regions which meet the tubes on opposite sides are carried to sets meeting in the common
part of their images outside the open tubes and in the ends of the common handles. -/
theorem eq_iff {Y' : Type*} [TopologicalSpace Y'] (H' : HalfModel τ Y')
    (hop : ∀ i ∈ H.rings ∩ H'.rings, H'.side i = -H.side i)
    {f : Y → M} (hf : InjOn f H.carrier)
    (himage : f '' H.carrier = ψ '' (H.map '' H.core \ openTubes τ) ∪
      ⋃ i ∈ H.rings, halfHandle σ i (H.side i) '' closedBall 0 1)
    (hcore : ∀ x ∈ H.core, (∀ i p, |p.2.re| < 1 → |p.2.im| < 2 → sphereTube τ i p ≠ H.map x) →
      f x = ψ (H.map x))
    (hhandle : ∀ i ∈ H.rings, ∀ v ∈ closedBall 0 1,
      f (H.handle i v) = halfHandle σ i (H.side i) (H.cone i v))
    {f' : Y' → M} (hf' : InjOn f' H'.carrier)
    (himage' : f' '' H'.carrier = ψ '' (H'.map '' H'.core \ openTubes τ) ∪
      ⋃ i ∈ H'.rings, halfHandle σ i (H'.side i) '' closedBall 0 1)
    (hcore' : ∀ x ∈ H'.core, (∀ i p, |p.2.re| < 1 → |p.2.im| < 2 → sphereTube τ i p ≠ H'.map x) →
      f' x = ψ (H'.map x))
    (hhandle' : ∀ i ∈ H'.rings, ∀ v ∈ closedBall 0 1,
      f' (H'.handle i v) = halfHandle σ i (H'.side i) (H'.cone i v))
    {x : Y} (hx : x ∈ H.carrier) {y : Y'} (hy : y ∈ H'.carrier) :
    f x = f' y ↔
      (x ∈ H.core ∧ y ∈ H'.core ∧ H.map x = H'.map y ∧ H.map x ∉ openTubes τ) ∨
      ∃ i ∈ H.rings ∩ H'.rings, ∃ v ∈ closedBall 0 1, ∃ w ∈ closedBall 0 1,
        x = H.handle i v ∧ y = H'.handle i w ∧ H.cone i v = H'.cone i w ∧
        |(H.cone i v).2| = 1 := by
  have hbox : ∀ q, q ∉ openTubes τ → q ∈ H.map '' H.core → q ∈ H'.map '' H'.core →
      ∀ i p, |p.2.re| < 1 → |p.2.im| < 2 → sphereTube τ i p ≠ q := by
    intro q hq h1 h2 i p hre _ e
    obtain ⟨hi, hs⟩ := (H.mem_image_iff i p).1 (e.symm ▸ h1)
    obtain ⟨hi', hs'⟩ := (H'.mem_image_iff i p).1 (e.symm ▸ h2)
    rw [hop i ⟨hi, hi'⟩] at hs'
    have him : p.2.im = 0 := by
      rcases H.side_eq i with h | h <;> rw [h] at hs hs' <;> linarith
    refine hq (mem_iUnion.2 ⟨i, p, ?_, e⟩)
    show ‖p.2‖ < 1
    rwa [show p.2 = (p.2.re : ℂ) from Complex.ext rfl (by simp [him]), Complex.norm_real,
      Real.norm_eq_abs]
  have hkey : ∀ x₀ ∈ H.core, ∀ y₀ ∈ H'.core, H.map x₀ = H'.map y₀ → H.map x₀ ∉ openTubes τ →
      f x₀ = ψ (H.map x₀) ∧ f' y₀ = ψ (H.map x₀) := fun x₀ hx₀ y₀ hy₀ e hq => by
    have hb := hbox _ hq (mem_image_of_mem _ hx₀) (e ▸ mem_image_of_mem _ hy₀)
    exact ⟨hcore _ hx₀ hb, (hcore' _ hy₀ (by rwa [← e])).trans (by rw [e])⟩
  have hcone : ∀ i ∈ H.rings, ∀ v ∈ closedBall (0 : ℂ × ℝ) 1, ‖H.cone i v‖ ≤ 1 :=
    fun i hi v hv => (H.norm_cone i hi v).trans_le (mem_closedBall_zero_iff.1 hv)
  constructor
  · intro e
    by_cases hxy : ∃ q ∈ H.map '' H.core ∩ H'.map '' H'.core, q ∉ openTubes τ ∧ f x = ψ q
    · obtain ⟨_, ⟨⟨x₀, hx₀, rfl⟩, y₀, hy₀, hq'⟩, hq, hfx⟩ := hxy
      obtain ⟨h1, h2⟩ := hkey x₀ hx₀ y₀ hy₀ hq'.symm hq
      obtain rfl := hf hx (Or.inl hx₀) (hfx.trans h1.symm)
      obtain rfl := hf' hy (Or.inl hy₀) (e.symm.trans (hfx.trans h2.symm))
      exact Or.inl ⟨hx₀, hy₀, hq'.symm, hq⟩
    have hmx : f x ∈ f '' H.carrier := mem_image_of_mem f hx
    have hmy : f' y ∈ f' '' H'.carrier := mem_image_of_mem f' hy
    rw [himage] at hmx
    rw [himage', ← e] at hmy
    have hsideq : ∀ {q : SphereThree} {i : Fin L.numComponents} {ε : ℝ} {v : ℂ × ℝ},
        ε = 1 ∨ ε = -1 → v ∈ closedBall 0 1 → q ∉ openTubes τ → halfHandle σ i ε v = ψ q →
        ∃ a : Circle, ‖v.1‖ = 1 ∧ ε * (halfAngle ε v.2 : ℂ).im ≤ 0 ∧
          q = sphereTube τ i (a, (halfAngle ε v.2 : ℂ)) := by
      intro q i ε v hε hv hq hh
      rw [mem_closedBall_zero_iff] at hv
      have hn := norm_fst_eq_one_of_halfHandle_eq g ((norm_fst_le v).trans hv) hq hh
      let a : Circle := ⟨v.1, mem_sphere_zero_iff_norm.2 hn⟩
      refine ⟨a, hn, ?_, g.exterior_injective (notMem_sphereImage_of_notMem_openTubes g.tubes hq)
        (g.tubes.sphereTube_notMem (Circle.coe_ne_zero _))
        (hh.symm.trans (halfHandle_side g i ε a v.2))⟩
      rw [coe_halfAngle hε ((norm_snd_le v).trans hv)]
      show ε * -(ε * √(1 - v.2 ^ 2)) ≤ 0
      rcases hε with rfl | rfl <;> simp [Real.sqrt_nonneg]
    rcases hmx with ⟨q, hq, hqe⟩ | hmx
    · rcases hmy with ⟨q', hq', hqe'⟩ | hmy
      · obtain rfl := g.exterior_injective (notMem_sphereImage_of_notMem_openTubes g.tubes hq.2)
          (notMem_sphereImage_of_notMem_openTubes g.tubes hq'.2) (hqe.trans hqe'.symm)
        exact absurd ⟨q, ⟨hq.1, hq'.1⟩, hq.2, hqe.symm⟩ hxy
      · obtain ⟨i, hi, w, hw, hwe⟩ := mem_iUnion₂.1 hmy
        obtain ⟨a, -, hs, rfl⟩ := hsideq (H'.side_eq i) hw hq.2 (hwe.trans hqe.symm)
        exact absurd ⟨_, ⟨hq.1, (H'.mem_image_iff i _).2 ⟨hi, hs⟩⟩, hq.2, hqe.symm⟩ hxy
    · obtain ⟨i, hi, v, hv, hve⟩ := mem_iUnion₂.1 hmx
      rcases hmy with ⟨q', hq', hqe'⟩ | hmy
      · obtain ⟨a, -, hs, rfl⟩ := hsideq (H.side_eq i) hv hq'.2 (hve.trans hqe'.symm)
        exact absurd ⟨_, ⟨(H.mem_image_iff i _).2 ⟨hi, hs⟩, hq'.1⟩, hq'.2, hqe'.symm⟩ hxy
      obtain ⟨j, hj, w, hw, hwe⟩ := mem_iUnion₂.1 hmy
      obtain ⟨rfl, ha, hz⟩ := g.onSolidTorus_injective (hve.trans hwe.symm)
      obtain ⟨v₀, rfl⟩ := (H.bijective_cone i hi).2 v
      obtain ⟨w₀, rfl⟩ := (H'.bijective_cone i hj).2 w
      rw [mem_closedBall_zero_iff] at hv hw
      have hv₀ : v₀ ∈ closedBall (0 : ℂ × ℝ) 1 :=
        mem_closedBall_zero_iff.2 ((H.norm_cone i hi v₀).symm.trans_le hv)
      have hw₀ : w₀ ∈ closedBall (0 : ℂ × ℝ) 1 :=
        mem_closedBall_zero_iff.2 ((H'.norm_cone i hj w₀).symm.trans_le hw)
      have hs := (norm_snd_le (H.cone i v₀)).trans hv
      have ht := (norm_snd_le (H'.cone i w₀)).trans hw
      have h2 := congrArg (fun a : Circle => (a : ℂ)) ha
      simp only [coe_halfAngle (H.side_eq i) hs, coe_halfAngle (H'.side_eq i) ht] at h2
      have hre : (H.cone i v₀).2 = (H'.cone i w₀).2 := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      simp only [hre, hop i ⟨hi, hj⟩] at him
      have hzero : √(1 - (H'.cone i w₀).2 ^ 2) = 0 := by
        rcases H.side_eq i with h | h <;> rw [h] at him <;> linarith
      refine Or.inr ⟨i, ⟨hi, hj⟩, v₀, hv₀, w₀, hw₀, hf hx ?_ ?_, hf' hy ?_ ?_,
        Prod.ext hz hre, ?_⟩
      · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, _, hv₀, rfl⟩)
      · rw [hhandle i hi v₀ hv₀, hve]
      · exact Or.inr (mem_iUnion₂.2 ⟨i, hj, _, hw₀, rfl⟩)
      · rw [hhandle' i hj w₀ hw₀, hwe, e]
      · rw [hre]
        have h1 : (H'.cone i w₀).2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 ht
        rw [Real.sqrt_eq_zero (by linarith)] at hzero
        rw [← sq_abs] at hzero
        nlinarith [abs_nonneg (H'.cone i w₀).2]
  · rintro (⟨hxc, hyc, e, hq⟩ | ⟨i, ⟨hi, hi'⟩, v, hv, w, hw, rfl, rfl, e, h1⟩)
    · obtain ⟨h1, h2⟩ := hkey x hxc y hyc e hq
      rw [h1, h2]
    · rw [hhandle i hi v hv, hhandle' i hi' w hw, ← e, halfHandle, halfHandle]
      refine congrArg (fun a => onSolidTorus (σ i) (a, (H.cone i v).1)) (Circle.ext ?_)
      rw [coe_halfAngle (H.side_eq i) h1.le, coe_halfAngle (H'.side_eq i) h1.le,
        show (H.cone i v).2 ^ 2 = 1 by rw [← sq_abs, h1, one_pow]]
      simp

end HalfModel

end Canon.ChainMail

end
