/-
Pointed curves with given points and given directions there, and their families.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Extension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Interpolation

/-!
# Based pointed curves

A frame fixes all the points of a pointed curve and a direction at each of them; a curve based at
the frame has these points, and coordinates which take the directions to the positive real axis.
The based curves form a space without holes: complex structures are the points of a convex set of
Beltrami fields, and the coordinates at a point form a convex set for each of them.  So two based
curves are joined by a smooth path of based curves, and two such paths with the same ends by a
smooth family over the plane.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.Frame`: points and directions.
* `FarTopology.ConformalBlocks.PointedCurve.IsBasedAt`: the curves based at a frame.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_based_interpolation`: interpolated families.
* `FarTopology.ConformalBlocks.PointedCurve.exists_based_path` and
  `FarTopology.ConformalBlocks.PointedCurve.exists_based_homotopy`: paths and homotopies.
-/

open BordismB CFT Complex Set Filter Topology Function
open FarTopology.Beltrami (coefficientOf)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- If the identity is holomorphic from one complex structure to another, so is it back. -/
theorem ComplexStructure.mdifferentiable_id_symm {S : BordismB.ClosedOrientedManifold 2}
    {C C' : ComplexStructure S}
    (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (M' := C'.Curve) (id : S.carrier → S.carrier)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) (M' := C.Curve) (id : S.carrier → S.carrier) :=
  C.mdifferentiable_id_of_coefficient_eqOn fun e =>
    (C.coefficient_eqOn_of_mdifferentiable_id h e).symm

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- A **frame** on a marked surface: the points of a pointed curve and a nonzero tangent vector at
each, the one at a marked point on its ray. -/
structure Frame (S : MarkedSurface) (m : ℕ) where
  /-- The points. -/
  point : PointIndex S m ↪ S.surface.carrier
  /-- The points indexed by the marked points are these marked points. -/
  point_inl : ∀ p : S.points, point (Sum.inl p) = (p : S.surface.carrier)
  /-- Every component holds one of the points. -/
  exists_point_mem : ∀ x : S.surface.carrier, ∃ i, point i ∈ connectedComponent x
  /-- The directions, read in the model plane. -/
  dir : PointIndex S m → EuclideanSpace ℝ (Fin 2)
  /-- The directions are nonzero. -/
  dir_ne_zero : ∀ i, dir i ≠ 0
  /-- The direction at a marked point is on the tangent ray. -/
  ray_dir : ∀ p : S.points,
    rayOfNeZero ℝ (dir (Sum.inl p) : TangentSpace (𝓡 2) (p : S.surface.carrier))
      (dir_ne_zero (Sum.inl p)) = S.ray p

/-- A pointed curve is **based** at a frame when it has its points, and its coordinates take the
directions to positive real numbers. -/
def IsBasedAt (c : PointedCurve S m) (F : Frame S m) : Prop :=
  ∀ i, c.point i = F.point i ∧ IsNormalisedAt (F.point i) (F.dir i) (c.coord i)

/-- A pointed curve with the points of a frame, normalised at the further points, is based. -/
theorem isBasedAt_of_inr {c : PointedCurve S m} {F : Frame S m}
    (hpt : ∀ k, c.point (Sum.inr k) = F.point (Sum.inr k))
    (hn : ∀ k, IsNormalisedAt (F.point (Sum.inr k)) (F.dir (Sum.inr k)) (c.coord (Sum.inr k))) :
    c.IsBasedAt F := by
  rintro (p | k)
  · have hp : c.point (Sum.inl p) = F.point (Sum.inl p) :=
      (c.point_inl p).trans (F.point_inl p).symm
    refine ⟨hp, ?_, ?_⟩
    · rw [← hp]
      exact (c.insertion.2 (Sum.inl p)).2.2
    · rw [F.point_inl p]
      exact c.coord_ray p (F.dir (Sum.inl p)) (F.dir_ne_zero _) (F.ray_dir p)
  · exact ⟨hpt k, hn k⟩

/-- The frame of a curve: its points, with the directions taken to `1` by its coordinates. -/
theorem exists_isBasedAt (c : PointedCurve S m) : ∃ F : Frame S m, c.IsBasedAt F := by
  have hb : ∀ i, Bijective (coordinateDifferential (c.coord i) (c.point i)) := fun i =>
    bijective_coordinateDifferential_of_preservesAt (c.preservesAt_coord (c.insertion.2 i).2.1)
  choose v hv using fun i => (hb i).2 1
  let dir : PointIndex S m → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim (fun p => (S.ray p).someVector) fun k => v (Sum.inr k)
  have hne : ∀ i, dir i ≠ 0 := by
    rintro (p | k)
    · exact (S.ray p).someVector_ne_zero
    · intro h0
      have h1 := hv (Sum.inr k)
      rw [show v (Sum.inr k) = 0 from h0] at h1
      exact one_ne_zero (h1.symm.trans (map_zero _))
  let F : Frame S m :=
    { point := c.insertion.1.1
      point_inl := c.point_inl
      exists_point_mem := c.exists_point_mem
      dir := dir
      dir_ne_zero := hne
      ray_dir := fun p => (S.ray p).someVector_ray }
  refine ⟨F, isBasedAt_of_inr (fun k => rfl) fun k => ⟨(c.insertion.2 (Sum.inr k)).2.2, ?_⟩⟩
  have h1 : coordinateDifferential (c.coord (Sum.inr k)) (c.point (Sum.inr k))
      (v (Sum.inr k)) = 1 := hv _
  show (coordinateDifferential (c.coord (Sum.inr k)) (c.point (Sum.inr k)) (v (Sum.inr k))).im = 0 ∧
    0 < (coordinateDifferential (c.coord (Sum.inr k)) (c.point (Sum.inr k)) (v (Sum.inr k))).re
  rw [h1]
  exact ⟨one_im, by rw [one_re]; exact one_pos⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A constant family of pointed curves is smooth. -/
theorem isSmoothFamily_const (c : PointedCurve S m) : IsSmoothFamily fun _ : P => c :=
  isSmoothFamily_of_structureFamily (ComplexStructure.isSmoothFamily_const c.complexStructure)
    fun _ i => ⟨univ ×ˢ c.coordDomain i,
      prod_mem_nhds univ_mem ((c.insertion.coord i).open_source.mem_nhds (c.insertion.2 i).2.1),
      fun _ hq => hq.2, (c.contMDiffOn_coord i).comp contMDiffOn_snd fun _ hq => hq.2⟩

variable [FiniteDimensional ℝ P]

/-- Normalised coordinates on all parameters give a based family. -/
theorem exists_based_family_of_normalised (F : Frame S m) {C : P → ComplexStructure S.surface}
    (hC : ComplexStructure.IsSmoothFamily C) {z : PointIndex S m → P → S.surface.carrier → ℂ}
    (hz : ∀ i, IsNormalisedFamilyOn C (F.point i) (F.dir i) (z i) univ) :
    ∃ c : P → PointedCurve S m, IsSmoothFamily c ∧
      ∀ p, (c p).complexStructure = C p ∧ (c p).IsBasedAt F ∧
        ∀ i (y : S.surface.carrier), (c p).coord i y = z i p y := by
  choose E hE hEx hEn using fun i => exists_coordinates_of_isNormalisedFamilyOn (hz i)
  have hdiff : ∀ i p, coordinateDifferential (X := S.surface.carrier)
      (E i p : S.surface.carrier → ℂ) (F.point i) = coordinateDifferential (z i p) (F.point i) :=
    fun i p => congrArg (fun f => coordinateDifferential f (F.point i)) (funext (hEx i p).2)
  let c : P → PointedCurve S m := fun p =>
    { complexStructure := C p
      insertion := ⟨(⟨F.point, F.point.injective⟩, fun i => E i p), fun i =>
        ⟨hE i p, (hEx i p).1, ((hEx i p).2 _).trans (hz i p trivial).1.1⟩⟩
      point_inl := F.point_inl
      exists_point_mem := F.exists_point_mem
      coord_ray := fun q w hw hr => by
        obtain ⟨r, hr0, hrw⟩ : ∃ r : ℝ, 0 < r ∧ w = r • F.dir (Sum.inl q) := by
          have hr' : SameRay ℝ w (F.dir (Sum.inl q) : TangentSpace (𝓡 2) (q : S.surface.carrier)) :=
            (ray_eq_iff hw (F.dir_ne_zero _)).1 (hr.trans (F.ray_dir q).symm)
          obtain ⟨s, hs0, hsw⟩ := hr'.exists_pos_left hw (F.dir_ne_zero _)
          exact ⟨s⁻¹, inv_pos.2 hs0, (inv_smul_smul₀ hs0.ne' w).symm.trans (congrArg _ hsw)⟩
        obtain ⟨-, him, hre⟩ := (hz (Sum.inl q) p trivial).1
        rw [← hdiff (Sum.inl q) p] at him hre
        rw [F.point_inl q] at him hre
        subst hrw
        show (coordinateDifferential (X := S.surface.carrier)
            (E (Sum.inl q) p : S.surface.carrier → ℂ) (q : S.surface.carrier)
              (r • F.dir (Sum.inl q))).im = 0 ∧
          0 < (coordinateDifferential (X := S.surface.carrier)
            (E (Sum.inl q) p : S.surface.carrier → ℂ) (q : S.surface.carrier)
              (r • F.dir (Sum.inl q))).re
        erw [map_smul]
        refine ⟨?_, ?_⟩
        · rw [smul_im, him, smul_zero]
        · rw [smul_re, smul_eq_mul]
          exact mul_pos hr0 hre }
  refine ⟨c, isSmoothFamily_of_structureFamily hC fun p i => ?_, fun p => ⟨rfl, ?_, fun i => ?_⟩⟩
  · obtain ⟨W, hW, hWs, -⟩ := (hz i p trivial).2
    exact ⟨_, inter_mem (hEn i p) hW, fun q hq => hq.1,
      (hWs.mono inter_subset_right).congr fun q _ => (hEx i q.1).2 q.2⟩
  · intro i
    refine ⟨rfl, ((hEx i p).2 _).trans (hz i p trivial).1.1, ?_⟩
    show (coordinateDifferential (X := S.surface.carrier) (E i p : S.surface.carrier → ℂ)
        (F.point i) (F.dir i)).im = 0 ∧ 0 < (coordinateDifferential (X := S.surface.carrier)
          (E i p : S.surface.carrier → ℂ) (F.point i) (F.dir i)).re
    rw [hdiff i p]
    exact (hz i p trivial).1.2
  · exact (hEx i p).2

/-- The convex combination of the coefficients of two smooth families of structures is the
coefficient of a smooth family. -/
theorem exists_structureFamily_convexComb {C₀ : ComplexStructure S.surface}
    {C D : P → ComplexStructure S.surface} (hC : ComplexStructure.IsSmoothFamily C)
    (hD : ComplexStructure.IsSmoothFamily D) {r : P → ℝ} (hr : ContDiff ℝ ∞ r)
    (hr' : ∀ p, r p ∈ Icc (0 : ℝ) 1) :
    ∃ E : P → ComplexStructure S.surface, ComplexStructure.IsSmoothFamily E ∧
      ∀ p (e : atlas ℂ C₀.Curve), EqOn (coefficientOf (C₀.change (E p)) e)
        ((1 - r p) • coefficientOf (C₀.change (C p)) e + r p • coefficientOf (C₀.change (D p)) e)
        (C₀.carrierChart e).target := by
  let M : P → atlas ℂ C₀.Curve → ℂ → ℂ := fun p =>
    (1 - r p) • coefficientOf (C₀.change (C p)) + r p • coefficientOf (C₀.change (D p))
  have hM : ∀ p, IsBeltramiField (M p) := fun p =>
    (C₀.isBeltramiField_coefficientOf (C p)).convexComb (C₀.isBeltramiField_coefficientOf (D p))
      (hr' p)
  have hMs : Beltrami.IsSmoothFamilyOn M univ := fun e =>
    (((contDiff_const.sub hr).comp contDiff_fst).contDiffOn.smul
      (C₀.isSmoothFamilyOn_coefficientOf hC e)).add
        ((hr.comp contDiff_fst).contDiffOn.smul (C₀.isSmoothFamilyOn_coefficientOf hD e))
  exact ⟨fun p => (hM p).toComplexStructure, ComplexStructure.isSmoothFamily_of_coefficient hM hMs
    fun p e => (hM p).coefficient_toComplexStructure e,
    fun p e => (hM p).coefficient_toComplexStructure e⟩

/-- **Two based families are interpolated.**  Between based families `c₀` and `c₁` and along a
smooth function `r` with values in `[0, 1]` there is a based family which, on a closed set near
which at each parameter `r` is `0` or `1` or the families have the same germs, has the germs of
`c₀` where `r = 0` or the germs agree and of `c₁` where `r = 1`. -/
theorem exists_based_interpolation (F : Frame S m) {c₀ c₁ : P → PointedCurve S m}
    (h₀ : IsSmoothFamily c₀) (h₁ : IsSmoothFamily c₁) (hb₀ : ∀ p, (c₀ p).IsBasedAt F)
    (hb₁ : ∀ p, (c₁ p).IsBasedAt F) {r : P → ℝ} (hr : ContDiff ℝ ∞ r)
    (hr' : ∀ p, r p ∈ Icc (0 : ℝ) 1) {K U : Set P} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U)
    (hflat : ∀ p ∈ U, r p = 0 ∨ r p = 1 ∨ IsExtension (Embedding.refl _) (c₀ p) (c₁ p)) :
    ∃ c : P → PointedCurve S m, IsSmoothFamily c ∧ (∀ p, (c p).IsBasedAt F) ∧
      ∀ p ∈ K, ((r p = 0 ∨ IsExtension (Embedding.refl _) (c₀ p) (c₁ p)) →
          IsExtension (Embedding.refl _) (c₀ p) (c p)) ∧
        (r p = 1 → IsExtension (Embedding.refl _) (c₁ p) (c p)) := by
  obtain ⟨C₀⟩ := exists_complexStructure S.surface
  obtain ⟨E, hE, hEc⟩ := exists_structureFamily_convexComb (C₀ := C₀) h₀.structureFamily
    h₁.structureFamily hr hr'
  have hfst : ∀ p, (r p = 0 ∨ IsExtension (Embedding.refl _) (c₀ p) (c₁ p)) →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := (E p).Curve) (M' := (c₀ p).complexStructure.Curve)
        (id : S.surface.carrier → S.surface.carrier) := fun p hp =>
    C₀.mdifferentiable_id_of_coefficient_eqOn fun e w hw => by
      rw [hEc p e hw, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases hp with h | h
      · rw [h, sub_zero, one_smul, zero_smul, add_zero]
      · rw [← C₀.coefficient_eqOn_of_mdifferentiable_id h.1 e hw, ← add_smul, sub_add_cancel,
          one_smul]
  have hsnd : ∀ p, r p = 1 →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := (E p).Curve) (M' := (c₁ p).complexStructure.Curve)
        (id : S.surface.carrier → S.surface.carrier) := fun p hp =>
    C₀.mdifferentiable_id_of_coefficient_eqOn fun e w hw => by
      rw [hEc p e hw, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hp, sub_self, zero_smul,
        one_smul, zero_add]
  have hz₀ : ∀ i, IsNormalisedFamilyOn E (F.point i) (F.dir i)
      (fun p y => (1 - r p) • (c₀ p).coord i y + r p • (c₁ p).coord i y) U := by
    intro i p hp
    obtain ⟨W₀, hW₀, hd₀, hs₀⟩ := h₀.2 p i
    obtain ⟨W₁, hW₁, hd₁, hs₁⟩ := h₁.2 p i
    rw [(hb₀ p i).1] at hW₀
    rw [(hb₁ p i).1] at hW₁
    obtain ⟨W, hWsub, hWo, hWp⟩ := mem_nhds_iff.1 (inter_mem hW₀ hW₁)
    have hd : ∀ {c : P → PointedCurve S m} {V : Set (P × S.surface.carrier)},
        V ∈ 𝓝 (p, F.point i) → ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
          (fun q : P × S.surface.carrier => (c q.1).coord i q.2) V →
        MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((c p).coord i) (F.point i) := fun {c} {_} hV hsV =>
      (contMDiffAt_slice (z := fun q => (c q).coord i) hsV hV).mdifferentiableAt (by simp)
    refine ⟨((convex_isNormalisedAt (F.point i) (F.dir i)) ⟨hd hW₀ hs₀, (hb₀ p i).2⟩
      ⟨hd hW₁ hs₁, (hb₁ p i).2⟩ (sub_nonneg.2 (hr' p).2) (hr' p).1 (sub_add_cancel 1 _)).2,
      W ∩ U ×ˢ univ, (hWo.inter (hU.prod isOpen_univ)).mem_nhds ⟨hWp, hp, trivial⟩, ?_,
      fun q y hy => ?_⟩
    · have hrs : ContMDiff (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
          fun q : P × S.surface.carrier => r q.1 := hr.contMDiff.comp contMDiff_fst
      exact (((contMDiff_const.sub hrs).contMDiffOn.smul
        (hs₀.mono fun q hq => (hWsub hq.1).1)).add
          (hrs.contMDiffOn.smul (hs₁.mono fun q hq => (hWsub hq.1).2)))
    · have k₀ : (r q = 0 ∨ IsExtension (Embedding.refl _) (c₀ q) (c₁ q)) →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (E q).Curve) ((c₀ q).coord i) y := fun h =>
        MDifferentiableAt.comp (M := (E q).Curve) (M' := (c₀ q).complexStructure.Curve) y
          (((contMDiffOn_of_mem_maximalAtlas ((c₀ q).insertion.2 i).1).contMDiffAt
            (((c₀ q).insertion.coord i).open_source.mem_nhds
              (hd₀ _ (hWsub hy.1).1))).mdifferentiableAt (by simp)) (hfst q h y)
      have k₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := (E q).Curve)
            (M' := (c₁ q).complexStructure.Curve)
            (id : S.surface.carrier → S.surface.carrier) →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (E q).Curve) ((c₁ q).coord i) y := fun h =>
        MDifferentiableAt.comp (M := (E q).Curve) (M' := (c₁ q).complexStructure.Curve) y
          (((contMDiffOn_of_mem_maximalAtlas ((c₁ q).insertion.2 i).1).contMDiffAt
            (((c₁ q).insertion.coord i).open_source.mem_nhds
              (hd₁ _ (hWsub hy.1).2))).mdifferentiableAt (by simp)) (h y)
      rcases hflat q hy.2.1 with h | h | h
      · refine (k₀ (Or.inl h)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        show (1 - r q) • _ + r q • _ = _
        rw [h, sub_zero, one_smul, zero_smul, add_zero]
      · refine (k₁ (hsnd q h)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        show (1 - r q) • _ + r q • _ = _
        rw [h, sub_self, one_smul, zero_smul, zero_add]
      · have hid₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := (E q).Curve)
            (M' := (c₁ q).complexStructure.Curve)
            (id : S.surface.carrier → S.surface.carrier) :=
          MDifferentiable.comp (M' := (c₀ q).complexStructure.Curve) h.1 (hfst q (Or.inr h))
        have hm : ∀ a : ℝ, DifferentiableAt ℂ (fun w : ℂ => a • w) ((c₀ q).coord i y) ∧
            DifferentiableAt ℂ (fun w : ℂ => a • w) ((c₁ q).coord i y) := fun a =>
          ⟨by simpa [real_smul] using differentiableAt_id.const_mul (a : ℂ),
            by simpa [real_smul] using differentiableAt_id.const_mul (a : ℂ)⟩
        exact ((hm (1 - r q)).1.mdifferentiableAt.comp (M := (E q).Curve) y (k₀ (Or.inr h))).add
          ((hm (r q)).2.mdifferentiableAt.comp (M := (E q).Curve) y (k₁ hid₁))
  choose z hz hzK using fun i =>
    exists_isNormalisedFamilyOn_univ hE (F.point i) (F.dir_ne_zero i) hK hU hKU (hz₀ i)
  obtain ⟨c, hc, hcp⟩ := exists_based_family_of_normalised F hE hz
  have hval : ∀ p ∈ K, ∀ i y,
      (c p).coord i y = (1 - r p) • (c₀ p).coord i y + r p • (c₁ p).coord i y := fun p hp i y =>
    ((hcp p).2.2 i y).trans (congrFun (hzK i p hp).self_of_nhds y)
  refine ⟨c, hc, fun p => (hcp p).2.1, fun p hp => ⟨fun h => ⟨?_, fun i => ?_⟩,
    fun h => ⟨?_, fun i => ?_⟩⟩⟩
  · rw [(hcp p).1]
    exact ComplexStructure.mdifferentiable_id_symm (hfst p h)
  · rw [Embedding.coe_refl, Sum.map_id_id]
    refine ⟨((hcp p).2.1 i).1.trans ((hb₀ p i).1).symm, ?_⟩
    rcases h with h | h
    · exact Eventually.of_forall fun y => by
        rw [hval p hp, h, sub_zero, one_smul, zero_smul, add_zero]; rfl
    · have he := (h.2 i).2
      rw [Embedding.coe_refl, Sum.map_id_id] at he
      filter_upwards [he] with y hy
      rw [show (id i : PointIndex S m) = i from rfl] at hy ⊢
      rw [hval p hp, hy, ← add_smul, sub_add_cancel, one_smul]
  · rw [(hcp p).1]
    exact ComplexStructure.mdifferentiable_id_symm (hsnd p h)
  · rw [Embedding.coe_refl, Sum.map_id_id]
    exact ⟨((hcp p).2.1 i).1.trans ((hb₁ p i).1).symm, Eventually.of_forall fun y => by
      rw [show (id i : PointIndex S m) = i from rfl, hval p hp, h, sub_self, one_smul, zero_smul,
        zero_add]⟩

/-- **Based curves are joined by based paths**, with the germs of the ends near the ends. -/
theorem exists_based_path (F : Frame S m) {a b : PointedCurve S m} (ha : a.IsBasedAt F)
    (hb : b.IsBasedAt F) :
    ∃ c : ℝ → PointedCurve S m, IsSmoothPath c ∧ (∀ t, (c t).IsBasedAt F) ∧
      (∀ t ≤ 1 / 8, IsExtension (Embedding.refl _) a (c t)) ∧
      ∀ t, 7 / 8 ≤ t → IsExtension (Embedding.refl _) b (c t) := by
  obtain ⟨c, hc, hcb, hK⟩ := exists_based_interpolation F (isSmoothFamily_const a)
    (isSmoothFamily_const b) (fun _ => ha) (fun _ => hb) contDiff_interpolationStep
    (fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (isClosed_Iic.union isClosed_Ici) (isOpen_Iio.union isOpen_Ioi)
    (show Iic (1 / 8 : ℝ) ∪ Ici (7 / 8) ⊆ Iio (1 / 4 : ℝ) ∪ Ioi (3 / 4) from
      union_subset_union (Iic_subset_Iio.2 (by norm_num)) (Ici_subset_Ioi.2 (by norm_num)))
    (fun p hp => hp.elim (fun h => Or.inl (interpolationStep_eq_zero h.le))
      fun h => Or.inr (Or.inl (interpolationStep_eq_one h.le)))
  exact ⟨c, isSmoothFamily_iff_isSmoothPath.1 hc, hcb,
    fun t ht => (hK t (Or.inl ht)).1 (Or.inl (interpolationStep_eq_zero (ht.trans (by norm_num)))),
    fun t ht => (hK t (Or.inr ht)).2 (interpolationStep_eq_one (le_trans (by norm_num) ht))⟩

/-- **Based paths with the same ends are homotopic through based curves.** -/
theorem exists_based_homotopy (F : Frame S m) {γ₀ γ₁ : ℝ → PointedCurve S m}
    (h₀ : IsSmoothPath γ₀) (h₁ : IsSmoothPath γ₁) (hb₀ : ∀ t, (γ₀ t).IsBasedAt F)
    (hb₁ : ∀ t, (γ₁ t).IsBasedAt F)
    (hends : ∀ t, t < 1 / 8 ∨ 7 / 8 < t → IsExtension (Embedding.refl _) (γ₀ t) (γ₁ t)) :
    ∃ H : ℝ × ℝ → PointedCurve S m, IsSmoothFamily H ∧ (∀ p, (H p).IsBasedAt F) ∧
      (∀ t, IsExtension (Embedding.refl _) (γ₀ t) (H (0, t))) ∧
      (∀ t, IsExtension (Embedding.refl _) (γ₁ t) (H (1, t))) ∧
      ∀ s t, t ≤ 0 ∨ 1 ≤ t → IsExtension (Embedding.refl _) (γ₀ t) (H (s, t)) := by
  obtain ⟨H, hH, hHb, hK⟩ := exists_based_interpolation F (c₀ := fun p : ℝ × ℝ => γ₀ p.2)
    (c₁ := fun p : ℝ × ℝ => γ₁ p.2) ((isSmoothFamily_iff_isSmoothPath.2 h₀).comp contDiff_snd)
    ((isSmoothFamily_iff_isSmoothPath.2 h₁).comp contDiff_snd) (fun p => hb₀ p.2)
    (fun p => hb₁ p.2) (r := fun p => interpolationStep p.1)
    (contDiff_interpolationStep.comp contDiff_fst)
    (fun p => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (K := {p : ℝ × ℝ | p.1 ≤ 0 ∨ 1 ≤ p.1 ∨ p.2 ≤ 0 ∨ 1 ≤ p.2})
    (U := {p : ℝ × ℝ | p.1 < 1 / 4 ∨ 3 / 4 < p.1 ∨ p.2 < 1 / 8 ∨ 7 / 8 < p.2})
    ((isClosed_le continuous_fst continuous_const).union
      ((isClosed_le continuous_const continuous_fst).union
        ((isClosed_le continuous_snd continuous_const).union
          (isClosed_le continuous_const continuous_snd))))
    ((isOpen_lt continuous_fst continuous_const).union
      ((isOpen_lt continuous_const continuous_fst).union
        ((isOpen_lt continuous_snd continuous_const).union
          (isOpen_lt continuous_const continuous_snd))))
    (by
      rintro p (h | h | h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith))))
    (by
      rintro p (h | h | h | h)
      · exact Or.inl (interpolationStep_eq_zero h.le)
      · exact Or.inr (Or.inl (interpolationStep_eq_one h.le))
      · exact Or.inr (Or.inr (hends _ (Or.inl h)))
      · exact Or.inr (Or.inr (hends _ (Or.inr h))))
  refine ⟨H, hH, hHb, fun t => (hK (0, t) (Or.inl le_rfl)).1
      (Or.inl (interpolationStep_eq_zero (by norm_num))),
    fun t => (hK (1, t) (Or.inr (Or.inl le_rfl))).2 (interpolationStep_eq_one (by norm_num)),
    fun s t ht => ?_⟩
  rcases ht with h | h
  · exact (hK (s, t) (Or.inr (Or.inr (Or.inl h)))).1 (Or.inr (hends t (Or.inl (by linarith))))
  · exact (hK (s, t) (Or.inr (Or.inr (Or.inr h)))).1 (Or.inr (hends t (Or.inr (by linarith))))

/-- **Based curves exist.** -/
theorem exists_based (F : Frame S m) (C : ComplexStructure S.surface) :
    ∃ c : PointedCurve S m, c.complexStructure = C ∧ c.IsBasedAt F := by
  obtain ⟨c, -, hc⟩ := exists_based_family_of_normalised (P := ℝ) F
    (ComplexStructure.isSmoothFamily_const C) (z := fun i =>
      (exists_isNormalisedFamilyOn_univ (ComplexStructure.isSmoothFamily_const (P := ℝ) C)
        (F.point i) (F.dir_ne_zero i) isClosed_empty isOpen_empty (empty_subset _)
        (z₀ := 0) fun p hp => hp.elim).choose) fun i =>
      (exists_isNormalisedFamilyOn_univ (ComplexStructure.isSmoothFamily_const (P := ℝ) C)
        (F.point i) (F.dir_ne_zero i) isClosed_empty isOpen_empty (empty_subset _)
        (z₀ := 0) fun p hp => hp.elim).choose_spec.1
  exact ⟨c 0, (hc 0).1, (hc 0).2.1⟩

end PointedCurve

end FarTopology.ConformalBlocks

end
