import Canon.Other.Proofs.Lemmas.FactorizationHomology.CoordinateMaps
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RadialPush
import Canon.Other.Proofs.Manifold.SurfaceOrientationRestrict

/-!
# Pushing a surface away from a puncture

An embedded disc gives coordinates at its centre. In them the radial push is an isotopy, supported
inside the disc, of the surface without the centre, and maps of the plane into the punctured unit
disc give families of discs of the surface without the centre.

## Main definitions

* `Canon.DiscEmbeddings.puncturePush`: the radial push of the surface away from the centre.
* `Canon.DiscEmbeddings.planeDiscs`: discs given in the coordinates of the embedded disc.
-/

open Set Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace Canon.DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} (d : DiscEmbeddings o 1)

/-- A point moved away from the centre for time `t`. -/
def pushPoint (t : ℝ) (y : S) : S :=
  d.carry (radialPush t) y

theorem pushPoint_of_mem (t : ℝ) {y : S} (hy : y ∈ d.coord.source) :
    d.pushPoint t y = d.coord.symm (radialPush t (d.coord y)) :=
  d.carry_of_mem _ hy

theorem pushPoint_of_notMem (t : ℝ) {y : S} (hy : y ∉ d.coord.source) : d.pushPoint t y = y :=
  d.carry_of_notMem _ hy

theorem pushPoint_of_notMem_image (t : ℝ) {y : S}
    (hy : y ∉ d.coord.symm '' closedBall (0 : ℂ) (3 / 4)) : d.pushPoint t y = y :=
  d.carry_of_notMem_image (fun _ => radialPush_of_ge) hy

theorem radialPush_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radialPush t z ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (norm_radialPush_lt_one ht.1 ht.2 (mem_ball_zero_iff.1 hz))

theorem pushPoint_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : S} (hy : y ≠ d.centrePoint) :
    d.pushPoint t y ≠ d.centrePoint := by
  by_cases h : y ∈ d.coord.source
  · rw [d.pushPoint_of_mem t h]
    exact d.coord_symm_ne_centrePoint (radialPush_mem ht (d.coord_mem_ball h))
      (radialPush_ne_zero ht.1 (d.coord_ne_zero h hy))
  · rwa [d.pushPoint_of_notMem t h]

theorem continuousAt_pushPoint [T2Space S] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : S}
    (hy : y ≠ d.centrePoint) : ContinuousAt (fun p : ℝ × S => d.pushPoint p.1 p.2) (t, y) :=
  d.continuousAt_carry (F := radialPush) (a := t) (fun _ _ hz => radialPush_of_ge hz)
    (fun h => continuousAt_radialPush t (d.coord_ne_zero h hy))
    fun h => radialPush_mem ht (d.coord_mem_ball h)

theorem injOn_pushPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (d.pushPoint t) {y | y ≠ d.centrePoint} :=
  (d.injOn_carry (fun _ hz _ => radialPush_mem ht hz) (injOn_radialPush ht.1 ht.2)).mono
    fun _ hy h => d.coord_ne_zero h hy

theorem isOpen_image_pushPoint [T2Space S] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {V : Set S}
    (hV : IsOpen V) (hne : ∀ y ∈ V, y ≠ d.centrePoint) : IsOpen (d.pushPoint t '' V) :=
  d.isOpen_image_carry (fun _ => radialPush_of_ge) (fun _ hz _ => radialPush_mem ht hz)
    (continuousOn_radialPush t) (injOn_radialPush ht.1 ht.2) hV
    fun y hy h => d.coord_ne_zero h (hne y hy)

variable [T2Space S]

/-- The radial push of the surface without the centre. -/
def puncturePush : C(I × ({d.centrePoint}ᶜ : Set S), ({d.centrePoint}ᶜ : Set S)) where
  toFun p := ⟨d.pushPoint p.1 p.2, d.pushPoint_ne p.1.2 p.2.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p =>
    (d.continuousAt_pushPoint p.1.2 p.2.2).comp (f := fun q : I × ({d.centrePoint}ᶜ : Set S) =>
      ((q.1 : ℝ), (q.2 : S))) (by fun_prop)) _

theorem puncturePush_zero (y : ({d.centrePoint}ᶜ : Set S)) : d.puncturePush (0, y) = y := by
  refine Subtype.ext ?_
  show d.pushPoint 0 y = y
  by_cases h : (y : S) ∈ d.coord.source
  · rw [d.pushPoint_of_mem 0 h, radialPush_zero, d.coord.left_inv h]
  · exact d.pushPoint_of_notMem 0 h

theorem isOpenEmbedding_puncturePush (t : I) :
    IsOpenEmbedding fun y : ({d.centrePoint}ᶜ : Set S) => d.puncturePush (t, y) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop)
    (fun y z h => Subtype.ext (d.injOn_pushPoint t.2 y.2 z.2 (congrArg Subtype.val h)))
    fun V hV => ?_
  have hU : IsOpen ({d.centrePoint}ᶜ : Set S) := isClosed_singleton.isOpen_compl
  rw [hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, ← image_comp]
  rw [show (Subtype.val ∘ fun y : ({d.centrePoint}ᶜ : Set S) => d.puncturePush (t, y)) =
    d.pushPoint t ∘ Subtype.val from rfl, image_comp]
  exact d.isOpen_image_pushPoint t.2 (hU.isOpenMap_subtype_val _ hV)
    (by rintro _ ⟨y, -, rfl⟩; exact y.2)

theorem isPositiveAt_puncturePush_comp (t : I) {h : ℂ → ({d.centrePoint}ᶜ : Set S)} {p : ℂ}
    (hh : (o.restrict isClosed_singleton.isOpen_compl).IsPositiveAt h p) :
    (o.restrict isClosed_singleton.isOpen_compl).IsPositiveAt
      (fun z => d.puncturePush (t, h z)) p :=
  SurfaceOrientation.isPositiveAt_restrict <|
    d.isPositiveAt_carry_comp (f := radialPush t) (V := {z | z ≠ 0}) (fun _ => radialPush_of_ge)
      (fun _ hz _ => radialPush_mem t.2 hz) isOpen_ne (continuousOn_radialPush t)
      (injOn_radialPush t.2.1 t.2.2)
      (fun _ hz => isPlaneOrientationPreservingAt_radialPush t.2.1 t.2.2 hz)
      (SurfaceOrientation.isPositiveAt_coe hh) fun hs => d.coord_ne_zero hs (h p).2

/-- Discs of the surface without the centre, given in the coordinates of the embedded disc by maps
of the plane. -/
def planeDiscs {r : ℕ} (f : Fin r → ℂ → ℂ) (hc : ∀ i, ContinuousOn (f i) (ball 0 1))
    (hmem : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, f i z ∈ ball (0 : ℂ) 1 ∧ f i z ≠ 0)
    (hi : ∀ i j, ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, f i z = f j w → i = j ∧ z = w)
    (hp : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, IsPlaneOrientationPreservingAt (f i) z) :
    DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r :=
  ⟨⟨fun q => ⟨d.coord.symm (f q.1 q.2),
      d.coord_symm_ne_centrePoint (hmem q.1 _ q.2.2).1 (hmem q.1 _ q.2.2).2⟩,
    Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i =>
      d.continuousOn_coord_symm.comp_continuous
        (continuousOn_iff_continuous_domRestrict.1 (hc i)) fun z => (hmem i _ z.2).1) _⟩, by
    refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) ?_ ?_
    · rintro ⟨i, z⟩ ⟨j, w⟩ h
      have h' := d.injOn_coord_symm (hmem i _ z.2).1 (hmem j _ w.2).1 (congrArg Subtype.val h)
      exact Prod.ext (hi i j _ z.2 _ w.2 h').1 (Subtype.ext (hi i j _ z.2 _ w.2 h').2)
    · intro V hV
      have hU : IsOpen ({d.centrePoint}ᶜ : Set S) := isClosed_singleton.isOpen_compl
      rw [hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, ← image_comp,
        show V = ⋃ i, Prod.mk i '' (Prod.mk i ⁻¹' V) by ext ⟨i, z⟩; simp, image_iUnion]
      refine isOpen_iUnion fun i => ?_
      have hW : IsOpen (Subtype.val '' (Prod.mk i ⁻¹' V) : Set ℂ) :=
        isOpen_ball.isOpenMap_subtype_val _ (hV.preimage (Continuous.prodMk_right i))
      have hsub : (Subtype.val '' (Prod.mk i ⁻¹' V) : Set ℂ) ⊆ ball 0 1 :=
        Subtype.coe_image_subset _ _
      have hfW := isOpen_image_of_continuousOn_injOn hW ((hc i).mono hsub)
        fun z hz w hw e => (hi i i z (hsub hz) w (hsub hw) e).2
      convert d.coord.symm.isOpen_image_of_subset_source hfW (by
        rintro _ ⟨z, hz, rfl⟩
        simpa [coord_target] using (hmem i z (hsub hz)).1) using 1
      simp only [image_image]
      rfl,
    fun i z hz => by
      refine SurfaceOrientation.isPositiveAt_restrict ?_
      refine ((d.isPositiveAt_coord_symm (hmem i z hz).1).comp (hp i z hz)
        ((hc i).continuousAt (isOpen_ball.mem_nhds hz)) (isOpen_ball.mem_nhds (hmem i z hz).1)
        d.continuousOn_coord_symm d.injOn_coord_symm).congr ?_
      filter_upwards [isOpen_ball.eventually_mem hz] with u hu
      simp [discToPlane, hu]⟩

end Canon.DiscEmbeddings

end
