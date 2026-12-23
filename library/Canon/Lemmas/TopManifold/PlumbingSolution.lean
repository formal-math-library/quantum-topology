/-
The surfaces of the plumbing.
-/
import Canon.Lemmas.SingularHomology.SurfaceClassLift
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopManifold.PlumbingBoundary
import Canon.TopManifold.FramedSurface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The surfaces of the plumbing

The sphere over the corner and the torus over the north pole are framed surfaces meeting
transversely in one point, and carry a basis of the second homology.  The loops of the sphere are
trivial and those of the torus generate the abelian fundamental group, so the sphere is an
`(n)`-surface for every `n` and the torus only a `(0)`-surface: no basis is carried by
`(1)`-surfaces.

## Main results

* `TopManifold.Plumbing.isFramedDerivedSurface_sphereSlice`,
  `TopManifold.Plumbing.isFramedDerivedSurface_torusSlice`,
  `TopManifold.Plumbing.meetOnceTransversely_slices`: the two surfaces.
* `TopManifold.Plumbing.not_forall_isFramedDerivedSurface_one`: no basis of `(1)`-surfaces.
-/

open Set Metric Topology AlgebraicTopology CategoryTheory SingularHomology

noncomputable section

namespace TopManifold.Plumbing

/-- The right half of the circle is a line. -/
def halfCircle : ℝ ≃ₜ {z : Circle // 0 < (z : ℂ).re} where
  toFun s := ⟨Circle.exp (Real.arctan s), by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_arctan_pos s⟩
  invFun z := (z.1 : ℂ).im / (z.1 : ℂ).re
  left_inv s := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  right_inv z := Subtype.ext (by
    have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl z.2))
    show Circle.exp (Real.arctan ((z.1 : ℂ).im / (z.1 : ℂ).re)) = z.1
    rw [← Complex.tan_arg, Real.arctan_tan h.1 h.2, Circle.exp_arg])
  continuous_toFun := by fun_prop
  continuous_invFun := (by fun_prop : Continuous fun z : {z : Circle // 0 < (z : ℂ).re} =>
    (z.1 : ℂ).im).div (by fun_prop) fun z => z.2.ne'

/-- The coordinates around the corner. -/
def squareCoord (v : EuclideanSpace ℝ (Fin 2)) : Torus :=
  ((halfCircle (v 0)).1, (halfCircle (v 1)).1)

/-- The coordinates around the corner fill an open square. -/
theorem isOpenEmbedding_squareCoord : IsOpenEmbedding squareCoord := by
  have hopen : IsOpen {z : Circle | 0 < (z : ℂ).re} := isOpen_lt continuous_const (by fun_prop)
  have h : IsOpenEmbedding fun s => (halfCircle s).1 :=
    hopen.isOpenEmbedding_subtypeVal.comp halfCircle.isOpenEmbedding
  let P : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans (Homeomorph.piFinTwo fun _ => ℝ)
  exact (h.prodMap h).comp P.isOpenEmbedding

/-- The square is in the part of positive height. -/
theorem torusHeight_squareCoord (v : EuclideanSpace ℝ (Fin 2)) :
    0 < torusHeight (squareCoord v) :=
  lt_min (halfCircle (v 0)).2 (halfCircle (v 1)).2

/-- The square is centred at the corner. -/
theorem squareCoord_eq_corner_iff (v : EuclideanSpace ℝ (Fin 2)) :
    squareCoord v = corner ↔ v 0 = 0 ∧ v 1 = 0 := by
  have h0 : (halfCircle 0).1 = 1 := by simp [halfCircle]
  simp only [squareCoord, corner, Prod.mk.injEq]
  conv_lhs => rw [← h0]
  rw [Subtype.val_inj, Subtype.val_inj, halfCircle.injective.eq_iff, halfCircle.injective.eq_iff]

/-- A vector over the upper cap. -/
def capLift (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := !₂[1, v 0, v 1]

/-- The lift is not zero. -/
theorem capLift_ne_zero (v : EuclideanSpace ℝ (Fin 2)) : capLift v ≠ 0 := fun h => by
  simpa [capLift] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h

/-- A lift points into the upper cap. -/
theorem sphereHeight_capLift_pos (v : EuclideanSpace ℝ (Fin 2)) :
    0 < sphereHeight (sphereDirection (capLift v) (capLift_ne_zero v)) := by
  rw [sphereHeight_direction]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (capLift_ne_zero v))) (by simp [capLift])

/-- The upper cap is a plane. -/
def upperCap : EuclideanSpace ℝ (Fin 2) ≃ₜ {y : Sphere // 0 < sphereHeight y} where
  toFun v := ⟨sphereDirection (capLift v) (capLift_ne_zero v), sphereHeight_capLift_pos v⟩
  invFun y := !₂[(y.1 : EuclideanSpace ℝ (Fin 3)) 1 / sphereHeight y.1,
    (y.1 : EuclideanSpace ℝ (Fin 3)) 2 / sphereHeight y.1]
  left_inv v := by
    have h := norm_ne_zero_iff.2 (capLift_ne_zero v)
    ext i
    fin_cases i <;> simp [sphereDirection, sphereHeight, capLift, PiLp.smul_apply] <;> field_simp
  right_inv y := Subtype.ext (Subtype.ext (by
    obtain ⟨⟨y, hy⟩, hy0⟩ := y
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    have h0 : 0 < y 0 := hy0
    have hw : capLift !₂[y 1 / y 0, y 2 / y 0] = (y 0)⁻¹ • y := by
      ext i
      fin_cases i <;> simp [capLift, PiLp.smul_apply] <;> field_simp
    show ‖capLift !₂[y 1 / y 0, y 2 / y 0]‖⁻¹ • capLift !₂[y 1 / y 0, y 2 / y 0] = y
    rw [hw, norm_smul, hy1, mul_one,
      norm_inv, Real.norm_of_nonneg h0.le, inv_inv, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]))
  continuous_toFun :=
    (continuous_sphereDirection (by unfold capLift; fun_prop) capLift_ne_zero).subtype_mk
        sphereHeight_capLift_pos
  continuous_invFun := by
    have hg : Continuous fun y : {y : Sphere // 0 < sphereHeight y} => sphereHeight y.1 :=
      continuous_sphereHeight.comp continuous_subtype_val
    have h : ∀ i : Fin 3, Continuous fun y : {y : Sphere // 0 < sphereHeight y} =>
        (y.1 : EuclideanSpace ℝ (Fin 3)) i / sphereHeight y.1 := fun i =>
      (by fun_prop : Continuous fun y : {y : Sphere // 0 < sphereHeight y} =>
        (y.1 : EuclideanSpace ℝ (Fin 3)) i).div hg fun y => y.2.ne'
    have := h 1
    have := h 2
    fun_prop

/-- The coordinates around the north pole. -/
def capCoord (v : EuclideanSpace ℝ (Fin 2)) : Sphere := (upperCap v).1

/-- The coordinates around the north pole fill an open cap. -/
theorem isOpenEmbedding_capCoord : IsOpenEmbedding capCoord :=
  (isOpen_lt continuous_const continuous_sphereHeight).isOpenEmbedding_subtypeVal.comp
    upperCap.isOpenEmbedding

/-- The cap is centred at the north pole. -/
theorem capCoord_eq_north_iff (v : EuclideanSpace ℝ (Fin 2)) :
    capCoord v = north ↔ v 0 = 0 ∧ v 1 = 0 := by
  have h0 : (upperCap 0).1 = north := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have : capLift 0 = basisZero 3 := by
      ext j
      fin_cases j <;> simp [capLift, basisZero]
    have hval : ((upperCap 0).1 : EuclideanSpace ℝ (Fin 3)) = ‖capLift 0‖⁻¹ • capLift 0 := rfl
    rw [hval, this, norm_basisZero, inv_one, one_smul]
    rfl
  rw [capCoord, ← h0, Subtype.val_inj, upperCap.injective.eq_iff]
  exact ⟨fun h => by simp [h], fun h => PiLp.ext fun i => by fin_cases i <;> simp [h.1, h.2]⟩

/-- A map into the plumbing is an open embedding if it is one into the ambient product. -/
theorem isOpenEmbedding_of_ambient {Y : Type} [TopologicalSpace Y] {f : Y → plumbing}
    (h : IsOpenEmbedding fun y => (f y).1) : IsOpenEmbedding f := by
  refine ⟨IsEmbedding.of_comp (IsEmbedding.subtypeVal.continuous_iff.2 h.continuous)
    continuous_subtype_val h.isEmbedding, ?_⟩
  rw [show range f = Subtype.val ⁻¹' range fun y => (f y).1 by
    ext x
    exact ⟨fun ⟨y, e⟩ => ⟨y, e ▸ rfl⟩, fun ⟨y, e⟩ => ⟨y, Subtype.ext e⟩⟩]
  exact h.isOpen_range.preimage continuous_subtype_val

/-- The torus slice is an embedding. -/
theorem isEmbedding_torusSlice : IsEmbedding torusSlice :=
  Function.LeftInverse.isEmbedding (f := torusProj) (fun _ => rfl) torusProj.continuous
    torusSlice.continuous

/-- The sphere slice is an embedding. -/
theorem isEmbedding_sphereSlice : IsEmbedding sphereSlice :=
  Function.LeftInverse.isEmbedding (f := sphereProj) (fun _ => rfl) sphereProj.continuous
    sphereSlice.continuous

/-- The sphere is a framed surface as deep as wanted. -/
theorem isFramedDerivedSurface_sphereSlice (n : ℕ) :
    IsFramedDerivedSurface n (range sphereSlice) := by
  let e : range sphereSlice ≃ₜ Sphere := isEmbedding_sphereSlice.toHomeomorph.symm
  have he : ∀ s, sphereSlice (e s) = s.1 := fun s =>
    congrArg Subtype.val (isEmbedding_sphereSlice.toHomeomorph.apply_symm_apply s)
  refine ⟨⟨0, Surface.isOfType_of_homeomorph_standard
      (e.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))⟩,
    ⟨fun q => ⟨(squareCoord q.2, e q.1),
      le_max_of_le_left (torusHeight_squareCoord q.2).le⟩, ?_, fun s => ?_⟩, fun x => ?_⟩
  · exact isOpenEmbedding_of_ambient ((Homeomorph.prodComm Sphere Torus).isOpenEmbedding.comp
      (e.isOpenEmbedding.prodMap isOpenEmbedding_squareCoord))
  · rw [← he s]
    exact Subtype.ext (Prod.ext ((squareCoord_eq_corner_iff 0).2 ⟨rfl, rfl⟩) rfl)
  · have : SimplyConnectedSpace Sphere :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace (range sphereSlice) := e.toHomotopyEquiv.simplyConnectedSpace
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q 1, map_one]
    exact one_mem _

/-- The torus is a framed surface. -/
theorem isFramedDerivedSurface_torusSlice : IsFramedDerivedSurface 0 (range torusSlice) := by
  let e : range torusSlice ≃ₜ Torus := isEmbedding_torusSlice.toHomeomorph.symm
  have he : ∀ s, torusSlice (e s) = s.1 := fun s =>
    congrArg Subtype.val (isEmbedding_torusSlice.toHomeomorph.apply_symm_apply s)
  refine ⟨⟨1, Surface.isOfType_of_homeomorph_standard
      (e.trans Surface.torusHomeomorphStandard)⟩,
    ⟨fun q => ⟨(e q.1, capCoord q.2), le_max_of_le_right (upperCap q.2).2.le⟩, ?_, fun s => ?_⟩,
    fun x => le_top.trans_eq (derivedSeries_zero _).symm⟩
  · exact isOpenEmbedding_of_ambient (e.isOpenEmbedding.prodMap isOpenEmbedding_capCoord)
  · rw [← he s]
    exact Subtype.ext (Prod.ext rfl ((capCoord_eq_north_iff 0).2 ⟨rfl, rfl⟩))

/-- The pairs of coordinates of `ℝ⁴`. -/
def pairCoord :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) where
  toFun y := (!₂[y 0, y 1], !₂[y 2, y 3])
  invFun q := !₂[q.1 0, q.1 1, q.2 0, q.2 1]
  left_inv y := PiLp.ext fun i => by fin_cases i <;> rfl
  right_inv q := Prod.ext (PiLp.ext fun i => by fin_cases i <;> rfl)
    (PiLp.ext fun i => by fin_cases i <;> rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates around the meeting point: two along the sphere and two along the torus. -/
def meetingCoord (y : EuclideanSpace ℝ (Fin 4)) : plumbing :=
  ⟨(squareCoord (pairCoord y).2, capCoord (pairCoord y).1),
    le_max_of_le_left (torusHeight_squareCoord _).le⟩

/-- The coordinates around the meeting point fill an open set. -/
theorem isOpenEmbedding_meetingCoord : IsOpenEmbedding meetingCoord := by
  have h1 : IsOpenEmbedding (Prod.map squareCoord capCoord) :=
    isOpenEmbedding_squareCoord.prodMap isOpenEmbedding_capCoord
  have h2 : IsOpenEmbedding (Prod.swap ∘ pairCoord) :=
    (Homeomorph.prodComm (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).isOpenEmbedding.comp pairCoord.isOpenEmbedding
  have h3 := h1.comp h2
  refine isOpenEmbedding_of_ambient ?_
  have he : (fun y => (meetingCoord y).1) = Prod.map squareCoord capCoord ∘ Prod.swap ∘ pairCoord :=
    funext fun _ => rfl
  rw [he]
  exact h3

/-- The two surfaces meet transversely in one point. -/
theorem meetOnceTransversely_slices :
    MeetOnceTransversely (range sphereSlice) (range torusSlice) := by
  let Φ := (isOpenEmbedding_meetingCoord.toOpenPartialHomeomorph meetingCoord).symm
  have hs : Φ.source = range meetingCoord := by simp [Φ]
  have ht : Φ.target = univ := by simp [Φ]
  have himage : ∀ S : Set plumbing, Φ '' (Φ.source ∩ S) = meetingCoord ⁻¹' S := fun S => by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      have hx' : meetingCoord (Φ x) = x := Φ.left_inv hx
      show meetingCoord (Φ x) ∈ S
      rwa [hx']
    · intro hy
      exact ⟨meetingCoord y, ⟨hs ▸ ⟨y, rfl⟩, hy⟩, Φ.right_inv (ht ▸ mem_univ y)⟩
  have hL : range sphereSlice = {x : plumbing | x.1.1 = corner} := by
    ext x
    exact ⟨fun ⟨y, e⟩ => e ▸ rfl, fun h => ⟨x.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩⟩
  have hD : range torusSlice = {x : plumbing | x.1.2 = north} := by
    ext x
    exact ⟨fun ⟨y, e⟩ => e ▸ rfl, fun h => ⟨x.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩⟩
  refine ⟨torusSlice corner, ?_, Φ, hs ▸ ⟨0, Subtype.ext (Prod.ext
    ((squareCoord_eq_corner_iff _).2 ⟨rfl, rfl⟩) ((capCoord_eq_north_iff _).2 ⟨rfl, rfl⟩))⟩, ?_, ?_⟩
  · rw [hL, hD]
    ext x
    exact ⟨fun h => Subtype.ext (Prod.ext h.1 h.2), fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  · rw [himage, ht, univ_inter, hL]
    ext y
    exact squareCoord_eq_corner_iff _
  · rw [himage, ht, univ_inter, hD]
    ext y
    exact capCoord_eq_north_iff _

/-- The boundary map has the boundary as range. -/
theorem range_boundaryMap : range boundaryMap = boundary 4 plumbing := by
  rw [boundary_eq]
  exact Subtype.range_coe

/-- The plumbing is connected. -/
theorem connectedSpace : ConnectedSpace plumbing :=
  have := pathConnectedSpace
  inferInstance

/-- The fundamental group of the torus is abelian. -/
theorem derivedSeries_one_fundamentalGroup (t : Torus) :
    derivedSeries (FundamentalGroup Torus t) 1 = ⊥ := by
  rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro p _
  refine Subgroup.mem_centralizer_iff.2 fun q _ => ?_
  apply (FundamentalGroup.prodMulEquiv t.1 t.2).injective
  rw [map_mul, map_mul]
  refine Prod.ext ?_ ?_ <;>
    exact (Circle.fundamentalGroupEquiv _).injective
      ((map_mul _ _ _).trans ((mul_comm _ _).trans (map_mul _ _ _).symm))

/-- **No basis of the second homology is carried by `(1)`-surfaces.** -/
theorem not_forall_isFramedDerivedSurface_one {ι : Type} (S : ι → Set plumbing)
    (b : Module.Basis ι ℤ (integralH2 plumbing)) (hS : ∀ s, IsFramedDerivedSurface 1 (S s))
    (hb : ∀ s, IsSurfaceClass (S s) (b s)) : False := by
  obtain ⟨b₀, -, -, hne⟩ := exists_basis
  refine hne (congrArg (fun l : integralH2 plumbing →ₗ[ℤ] integralH2 Torus => l (b₀ (.inr 0)))
    (b.ext (f₂ := 0) fun s => ?_))
  obtain ⟨⟨g, hg⟩, -, hN⟩ := hS s
  refine (hb s).map_torus_eq_zero hg torusProj fun x q => ?_
  have h := map_derivedSeries_le_derivedSeries (FundamentalGroup.map torusProj x.1) 1
    (Subgroup.mem_map_of_mem _ (hN x ⟨q, rfl⟩))
  rw [derivedSeries_one_fundamentalGroup, Subgroup.mem_bot] at h
  rw [← h]
  induction q using Path.Homotopic.Quotient.ind
  rfl

end TopManifold.Plumbing

end
