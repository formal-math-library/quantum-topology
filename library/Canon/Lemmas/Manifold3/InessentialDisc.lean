/-
Discs of an irreducible 3-manifold with incompressible boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.BallSides
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.TopManifold.TwoPieceChart
import Canon.Lemmas.Topology.SphereCone

/-!
# Inessential discs

In a compact irreducible 3-manifold `M` with incompressible boundary a properly embedded two-sided
disc `D` can be moved into the boundary.  The circle `∂D` bounds a disc `E` of `∂M`, the sphere
`D ∪ E` bounds a ball, and `D` falls through the ball onto `E`.

Irreducibility gives balls for spheres with a bicollar, and `D ∪ E` touches the boundary.  So `M` is
cut along `D`: without a slab next to `D` it is a 3-manifold with boundary, and `D ∪ E` is a
component of that boundary.  A parallel sphere in a collar has a bicollar and bounds a ball, and the
outer half of the collar extends the ball to `D ∪ E`.

## Main results

* `Manifold3.InessentialDisc.isIsotopicIntoBoundary_of_ball`: a disc in the sphere of a ball falls
  through the ball.
* `Manifold3.InessentialDisc.isTopologicalManifold_cut`: a 3-manifold without the slab next to a
  disc is a 3-manifold.
* `Manifold3.InessentialDisc.exists_ball`: a disc and a disc of the boundary with one rim bound a
  ball.
* `Manifold3.InessentialDisc.isIsotopicIntoBoundary_of_isTwoSided`: discs are inessential when the
  boundary is incompressible.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology Homeomorph

namespace Manifold3.InessentialDisc

section Ball

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-- The parametrisation of a ball can be given any values on the sphere. -/
theorem exists_ball_eq_on_sphere {φ : closedBall (0 : E) 1 → X} (hφ : IsEmbedding φ)
    {q : sphere (0 : E) 1 → X} (hq : IsEmbedding q)
    (h : range q = φ '' {x | ‖(x : E)‖ = 1}) :
    ∃ K : closedBall (0 : E) 1 → X, IsEmbedding K ∧ range K = range φ ∧
      ∀ x : closedBall (0 : E) 1, ∀ hx : ‖(x : E)‖ = 1,
        K x = q ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ := by
  have ha : IsEmbedding (φ ∘ inclusion (sphere_subset_closedBall (x := (0 : E)) (ε := 1))) :=
    hφ.comp (IsEmbedding.inclusion _)
  have hr : range (φ ∘ inclusion (sphere_subset_closedBall (x := (0 : E)) (ε := 1))) =
      range q := by
    rw [h, range_comp, range_inclusion]
    congr 1
    ext x
    exact mem_sphere_zero_iff_norm
  let θ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    hq.toHomeomorph.trans ((Homeomorph.setCongr hr.symm).trans ha.toHomeomorph.symm)
  have hθ : ∀ x, φ (inclusion sphere_subset_closedBall (θ x)) = q x := fun x =>
    congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr.symm (hq.toHomeomorph x)))
  refine ⟨φ ∘ SphereCone.coneHomeomorph θ, hφ.comp (SphereCone.coneHomeomorph θ).isEmbedding,
    (SphereCone.coneHomeomorph θ).surjective.range_comp φ, fun x hx => ?_⟩
  rw [← hθ]
  exact congrArg φ (Subtype.ext (SphereCone.cone_of_norm_eq_one θ hx))

end Ball

section Sphere

/-- The point of space over `z` at height `w`. -/
noncomputable def point (z : ℂ) (w : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, w]

/-- The shadow of a point of space in the plane. -/
noncomputable def shadow (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 0, x 1⟩

/-- A point is over its shadow at its height. -/
theorem point_shadow (x : EuclideanSpace ℝ (Fin 3)) : point (shadow x) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

/-- The shadow of a point over `z`. -/
theorem shadow_point (z : ℂ) (w : ℝ) : shadow (point z w) = z := rfl

/-- The norm of a point, by shadow and height. -/
theorem norm_point_sq (z : ℂ) (w : ℝ) : ‖point z w‖ ^ 2 = ‖z‖ ^ 2 + w ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp [point]
  ring

/-- Points depend continuously on shadow and height. -/
theorem continuous_point : Continuous fun p : ℂ × ℝ => point p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact continuous_snd

/-- The shadow is continuous. -/
theorem continuous_shadow : Continuous shadow := by
  have : shadow = fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    ext x
    exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]
  fun_prop

/-- Shadow and height of a point of the sphere. -/
theorem norm_shadow_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖shadow x‖ ^ 2 + x.1 2 ^ 2 = 1 := by
  rw [← norm_point_sq, point_shadow, mem_sphere_zero_iff_norm.1 x.2, one_pow]

/-- The shadow of a point of the sphere, in the disc. -/
noncomputable def disc (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : closedBall (0 : ℂ) 1 :=
  ⟨shadow x, mem_closedBall_zero_iff.2 <| by
    nlinarith [norm_shadow_sq x, sq_nonneg (x.1 2), norm_nonneg (shadow x)]⟩

/-- The shadow is on the rim exactly at height zero. -/
theorem norm_disc_eq_one_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖(disc x : ℂ)‖ = 1 ↔ x.1 2 = 0 := by
  have h := norm_shadow_sq x
  show ‖shadow x‖ = 1 ↔ _
  constructor
  · intro h1
    rw [h1] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · intro h0
    rw [h0] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)

/-- A point of the sphere over `z`. -/
theorem exists_disc_eq (z : closedBall (0 : ℂ) 1) :
    ‖point z √(1 - ‖(z : ℂ)‖ ^ 2)‖ = 1 ∧ ‖point z (-√(1 - ‖(z : ℂ)‖ ^ 2))‖ = 1 := by
  have hz : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
    nlinarith [mem_closedBall_zero_iff.1 z.2, norm_nonneg (z : ℂ)]
  constructor <;>
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_point_sq]
    simp [Real.sq_sqrt hz]

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Two discs with one rim make a sphere**, the first its upper half. -/
theorem exists_sphere {α β : closedBall (0 : ℂ) 1 → X} (hα : IsEmbedding α) (hβ : IsEmbedding β)
    (hrim : α '' {z | ‖(z : ℂ)‖ = 1} = β '' {z | ‖(z : ℂ)‖ = 1})
    (hmeet : ∀ z w, α z = β w → ‖(z : ℂ)‖ = 1) :
    ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X, IsEmbedding q ∧
      range q = range α ∪ range β ∧ (∀ x, 0 ≤ x.1 2 → q x = α (disc x)) ∧
      ∀ x, x.1 2 ≤ 0 → q x ∈ range β := by
  obtain ⟨β', hβ', hr, he⟩ := exists_ball_eq_on_sphere hβ
    (hα.comp (IsEmbedding.inclusion (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1))))
    (by
      rw [← hrim, range_comp, range_inclusion]
      congr 1
      ext x
      exact mem_sphere_zero_iff_norm)
  have heq : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → β' z = α z := fun z hz => he z hz
  have hmeet' : ∀ z w, α z = β' w → ‖(z : ℂ)‖ = 1 := fun z w h => by
    obtain ⟨w', hw'⟩ := hr.subset (mem_range_self w)
    exact hmeet z w' (h.trans hw'.symm)
  have hd : Continuous disc := (continuous_shadow.comp continuous_subtype_val).subtype_mk _
  have hh : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => x.1 2 := by fun_prop
  let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X := fun x =>
    if 0 ≤ x.1 2 then α (disc x) else β' (disc x)
  have hup : ∀ x, 0 ≤ x.1 2 → q x = α (disc x) := fun x hx => if_pos hx
  have hlow : ∀ x, x.1 2 ≤ 0 → q x = β' (disc x) := fun x hx => by
    rcases hx.eq_or_lt with h0 | h0
    · rw [hup x h0.ge, heq _ ((norm_disc_eq_one_iff x).2 h0)]
    · exact if_neg (not_le.2 h0)
  have hq : Continuous q := Continuous.if_le (hα.continuous.comp hd) (hβ'.continuous.comp hd)
    continuous_const hh fun x hx => (heq _ ((norm_disc_eq_one_iff x).2 hx.symm)).symm
  have hsq : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, disc x = disc y →
      (x.1 2 = y.1 2 ∨ x.1 2 = -y.1 2) ∧ (x.1 2 = y.1 2 → x = y) := fun x y h => by
    have h1 : shadow x = shadow y := congrArg Subtype.val h
    refine ⟨sq_eq_sq_iff_eq_or_eq_neg.1 ?_, fun h2 => Subtype.ext ?_⟩
    · linarith [norm_shadow_sq x, norm_shadow_sq y, congrArg (fun z : ℂ => ‖z‖ ^ 2) h1]
    · rw [← point_shadow x, ← point_shadow y, h1, h2]
  have hinj : Function.Injective q := by
    intro x y h
    rcases le_total 0 (x.1 2) with hx | hx <;> rcases le_total 0 (y.1 2) with hy | hy
    · rw [hup x hx, hup y hy] at h
      obtain ⟨h1, h2⟩ := hsq x y (hα.injective h)
      exact h2 (h1.elim id fun h3 => by linarith)
    · rw [hup x hx, hlow y hy] at h
      have h1 := hmeet' _ _ h
      rw [← heq _ h1] at h
      obtain ⟨h2, h3⟩ := hsq x y (hβ'.injective h)
      have h0 := (norm_disc_eq_one_iff x).1 h1
      exact h3 (h2.elim id fun h4 => by linarith)
    · rw [hlow x hx, hup y hy] at h
      have h1 := hmeet' _ _ h.symm
      rw [← heq _ h1] at h
      obtain ⟨h2, h3⟩ := hsq x y (hβ'.injective h)
      have h0 := (norm_disc_eq_one_iff y).1 h1
      exact h3 (h2.elim id fun h4 => by linarith)
    · rw [hlow x hx, hlow y hy] at h
      obtain ⟨h1, h2⟩ := hsq x y (hβ'.injective h)
      exact h2 (h1.elim id fun h3 => by linarith)
  refine ⟨q, (hq.isClosedEmbedding hinj).isEmbedding, Subset.antisymm ?_ ?_, hup,
    fun x hx => hr.subset (hlow x hx ▸ mem_range_self _)⟩
  · rintro _ ⟨x, rfl⟩
    rcases le_total 0 (x.1 2) with hx | hx
    · exact Or.inl (hup x hx ▸ mem_range_self _)
    · exact Or.inr (hr.subset (hlow x hx ▸ mem_range_self _))
  · rintro _ (⟨z, rfl⟩ | h)
    · refine ⟨⟨_, mem_sphere_zero_iff_norm.2 (exists_disc_eq z).1⟩, ?_⟩
      exact hup _ (Real.sqrt_nonneg _)
    · obtain ⟨z, rfl⟩ := hr.superset h
      refine ⟨⟨_, mem_sphere_zero_iff_norm.2 (exists_disc_eq z).2⟩, ?_⟩
      exact hlow _ (neg_nonpos.2 (Real.sqrt_nonneg _))

end Sphere

section Isotopy

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The point over `z` at the fraction `1 - 2 t` of the height of the sphere there. -/
noncomputable def fall (z : closedBall (0 : ℂ) 1) (t : unitInterval) :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨point z ((1 - 2 * t) * √(1 - ‖(z : ℂ)‖ ^ 2)), mem_closedBall_zero_iff.2 <| by
    have hz : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
      nlinarith [mem_closedBall_zero_iff.1 z.2, norm_nonneg (z : ℂ)]
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_point_sq, mul_pow, Real.sq_sqrt hz]
    nlinarith [mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)) hz]⟩

/-- The fall is continuous. -/
theorem continuous_fall : Continuous fun p : closedBall (0 : ℂ) 1 × unitInterval =>
    fall p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_point.comp (f := fun p : closedBall (0 : ℂ) 1 ×
    unitInterval => ((p.1 : ℂ), (1 - 2 * (p.2 : ℝ)) * √(1 - ‖(p.1 : ℂ)‖ ^ 2))) ?_) _
  fun_prop

/-- **A disc in the sphere of a ball falls through the ball.**  When the rest of the sphere lies in
the boundary of `M`, the disc is isotopic into the boundary. -/
theorem isIsotopicIntoBoundary_of_ball {D : Set M} {α : closedBall (0 : ℂ) 1 → M}
    (hα : IsEmbedding α) (hD : range α = D)
    {K : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hK : IsEmbedding K)
    (htop : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ hx : ‖x.1‖ = 1, 0 ≤ x.1 2 →
      K x = α (disc ⟨x, mem_sphere_zero_iff_norm.2 hx⟩))
    (hbot : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x.1‖ = 1 → x.1 2 ≤ 0 →
      K x ∈ TopManifold.boundary 3 M) : IsIsotopicIntoBoundary D := by
  subst hD
  let a : range α ≃ₜ closedBall (0 : ℂ) 1 := hα.toHomeomorph.symm
  have ha : ∀ s, α (a s) = s := fun s => congrArg Subtype.val (hα.toHomeomorph.apply_symm_apply s)
  have hcomp : CompactSpace (range α) := a.symm.compactSpace
  have hc : Continuous fun p : range α × unitInterval => K (fall (a p.1) p.2) :=
    hK.continuous.comp (continuous_fall.comp ((a.continuous.comp continuous_fst).prodMk
      continuous_snd))
  refine ⟨fun p => K (fall (a p.1) p.2), hc, fun t => ?_, fun s => ?_, fun s => ?_,
    fun s hs t => ?_⟩
  · refine (Continuous.isClosedEmbedding (hc.comp (Continuous.prodMk_left t)) ?_).isEmbedding
    intro s s' h
    have h1 := congrArg (fun x => shadow x.1) (hK.injective h)
    exact a.injective (Subtype.ext h1)
  · have h1 : ‖(fall (a s) 0).1‖ = 1 := by
      simpa [fall] using (exists_disc_eq (a s)).1
    refine (htop _ h1 ?_).trans ?_
    · simp [fall, point]
    · exact (congrArg α (Subtype.ext rfl)).trans (ha s)
  · have h1 : ‖(fall (a s) 1).1‖ = 1 := by
      have h := (exists_disc_eq (a s)).2
      simp only [fall]
      convert h using 3
      show (1 - 2 * (1 : ℝ)) * _ = _
      ring
    refine hbot _ h1 ?_
    have : (fall (a s) 1).1 2 = (1 - 2 * 1) * √(1 - ‖(a s : ℂ)‖ ^ 2) := by simp [fall, point]
    rw [this]
    linarith [Real.sqrt_nonneg (1 - ‖(a s : ℂ)‖ ^ 2)]
  · have h1 : ‖(a s : ℂ)‖ = 1 := by
      have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) a.isOpenEmbedding s).2 hs
      rwa [TopManifold.boundary_complexClosedBall] at h
    have h2 : (fall (a s) t).1 = point (a s) 0 := by
      simp [fall, h1]
    refine hbot _ ?_ ?_
    · rw [h2, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_point_sq, h1]
      norm_num
    · rw [h2]
      exact le_refl (0 : ℝ)

end Isotopy

section Sides

variable {M : Type*} [TopologicalSpace M]

/-- The rim of the disc. -/
def rim : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}

/-- In a product neighbourhood of a disc the boundary points are those over the rim. -/
theorem apply_mem_boundary_iff {c : closedBall (0 : ℂ) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (z : closedBall (0 : ℂ) 1) (t : ℝ) : c (z, t) ∈ TopManifold.boundary 3 M ↔ z ∈ rim := by
  have h := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := z) (x := t)
    (exists_complexClosedBall_chart z)
    ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ t⟩
  rw [TopManifold.boundary_complexClosedBall] at h
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hc (z, t)).trans h

/-- The inside of a disc in the boundary is open there. -/
theorem exists_isOpen_inter_boundary {β : closedBall (0 : ℂ) 1 → M} (hβ : IsEmbedding β)
    (hB : range β ⊆ TopManifold.boundary 3 M) :
    ∃ O : Set M, IsOpen O ∧ O ∩ TopManifold.boundary 3 M = β '' {z | ‖(z : ℂ)‖ < 1} := by
  let b : ball (0 : ℂ) 1 → TopManifold.boundary 3 M := fun z =>
    ⟨β (inclusion ball_subset_closedBall z), hB (mem_range_self _)⟩
  have hb : Continuous b := (hβ.continuous.comp (continuous_inclusion _)).subtype_mk _
  have hinj : Function.Injective b := fun z w h =>
    inclusion_injective _ (hβ.injective (congrArg Subtype.val h))
  have hopen : IsOpenMap b := by
    refine TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 2) (fun z => ?_)
      (fun q => TopManifold.exists_chart_boundary (n := 2) q) hb hinj
    have : Nonempty (ball (0 : ℂ) 1) := ⟨z⟩
    have hj : IsOpenEmbedding (Complex.orthonormalBasisOneI.repr.toHomeomorph ∘
        (Subtype.val : ball (0 : ℂ) 1 → ℂ)) :=
      (Complex.orthonormalBasisOneI.repr.toHomeomorph).isOpenEmbedding.comp
        isOpen_ball.isOpenEmbedding_subtypeVal
    exact ⟨hj.toOpenPartialHomeomorph _, mem_univ z⟩
  obtain ⟨O, hO, hOb⟩ := isOpen_induced_iff.1 hopen.isOpen_range
  refine ⟨O, hO, ?_⟩
  rw [inter_comm, ← Subtype.image_preimage_coe, hOb, ← range_comp]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨inclusion ball_subset_closedBall z, mem_ball_zero_iff.1 z.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_ball_zero_iff.2 hz⟩, rfl⟩

/-- **The two sides of a disc along its rim.**  A disc in the boundary with the same rim runs along
one side of the product neighbourhood, say the positive one, and does not meet the other. -/
theorem exists_side [T2Space M] {c : closedBall (0 : ℂ) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    {β : closedBall (0 : ℂ) 1 → M} (hβ : IsEmbedding β)
    (hB : range β ⊆ TopManifold.boundary 3 M)
    (hrim : (fun z => c (z, 0)) '' rim = β '' rim) :
    ∃ c' : closedBall (0 : ℂ) 1 × ℝ → M, IsOpenEmbedding c' ∧ (∀ z, c' (z, 0) = c (z, 0)) ∧
      (∀ z ∈ rim, ∀ t, 0 < t → c' (z, t) ∈ range β) ∧
      ∀ z ∈ rim, ∀ t, t < 0 → c' (z, t) ∉ range β := by
  obtain ⟨O, hO, hOβ⟩ := exists_isOpen_inter_boundary hβ hB
  have hcl : IsClosed (range β) := (isCompact_range hβ.continuous).isClosed
  have hmem : ∀ z ∈ rim, ∀ t, c (z, t) ∈ range β → t = 0 ∨ c (z, t) ∈ O := by
    rintro z - t ⟨w, hw⟩
    rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with h1 | h1
    · exact Or.inr (hOβ.superset ⟨w, h1, hw⟩).1
    · obtain ⟨z', -, hz'⟩ := hrim.superset ⟨w, h1, hw⟩
      exact Or.inl (congrArg Prod.snd (hc.injective hz')).symm
  have key : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, t ≠ 0) →
      (∀ z ∈ rim, ∀ t ∈ J, c (z, t) ∈ range β) ∨ ∀ z ∈ rim, ∀ t ∈ J, c (z, t) ∉ range β := by
    intro J hJ hJ0
    have hpre : IsPreconnected (c '' (rim ×ˢ J)) :=
      (isPreconnected_unitCircle_closedBall.prod hJ).image c hc.continuous.continuousOn
    refine (isPreconnected_iff_subset_of_disjoint.1 hpre O (range β)ᶜ hO hcl.isOpen_compl ?_
      ?_).imp (fun h z hz t ht => ?_) fun h z hz t ht => h ⟨(z, t), ⟨hz, ht⟩, rfl⟩
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      by_cases hr : c (z, t) ∈ range β
      · exact Or.inl ((hmem z hz t hr).resolve_left (hJ0 t ht))
      · exact Or.inr hr
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩, hxO, hx⟩
      exact hx (image_subset_range _ _ (hOβ.subset ⟨hxO, (apply_mem_boundary_iff hc z t).2 hz⟩))
    · exact image_subset_range _ _ (hOβ.subset
        ⟨h ⟨(z, t), ⟨hz, ht⟩, rfl⟩, (apply_mem_boundary_iff hc z t).2 hz⟩)
  have hboth : ¬ ((∀ z ∈ rim, ∀ t ∈ Ioi (0 : ℝ), c (z, t) ∈ range β) ∧
      ∀ z ∈ rim, ∀ t ∈ Iio (0 : ℝ), c (z, t) ∈ range β) := by
    rintro ⟨hp, hn⟩
    let b : closedBall (0 : ℂ) 1 → TopManifold.boundary 3 M := fun z => ⟨β z, hB (mem_range_self z)⟩
    have hb : IsEmbedding b := hβ.codRestrict _ _
    have hr : range b = Subtype.val ⁻¹' (O ∪ range c) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨w, hw⟩
        have hw' : β w = y := congrArg Subtype.val hw
        rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with h1 | h1
        · exact Or.inl (hOβ.superset ⟨w, h1, hw'⟩).1
        · obtain ⟨z', -, hz'⟩ := hrim.superset ⟨w, h1, hw'⟩
          exact Or.inr ⟨_, hz'⟩
      · rintro (h | ⟨⟨z, t⟩, rfl⟩)
        · obtain ⟨w, -, hw⟩ := hOβ.subset ⟨h, hy⟩
          exact ⟨w, Subtype.ext hw⟩
        · have hz := (apply_mem_boundary_iff hc z t).1 hy
          obtain ⟨w, hw⟩ : c (z, t) ∈ range β := by
            rcases lt_trichotomy t 0 with ht | rfl | ht
            · exact hn z hz t ht
            · exact image_subset_range _ _ (hrim.subset ⟨z, hz, rfl⟩)
            · exact hp z hz t ht
          exact ⟨w, Subtype.ext hw⟩
    have hbo : IsOpenEmbedding b := ⟨hb, hr ▸ (hO.union hc.isOpen_range).preimage
      continuous_subtype_val⟩
    have h1 := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) hbo ⟨1, by simp⟩).2 (by
      rw [TopManifold.boundary_complexClosedBall]
      exact norm_one)
    rw [TopManifold.boundary_eq_empty_of_forall_exists_chart fun q =>
      TopManifold.exists_chart_boundary (n := 2) q] at h1
    exact h1
  have hnone : ¬ ((∀ z ∈ rim, ∀ t ∈ Ioi (0 : ℝ), c (z, t) ∉ range β) ∧
      ∀ z ∈ rim, ∀ t ∈ Iio (0 : ℝ), c (z, t) ∉ range β) := by
    rintro ⟨hp, hn⟩
    let γ : unitInterval → closedBall (0 : ℂ) 1 := fun r => ⟨((r : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.2.1]
      exact r.2.2⟩
    have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
    have hγn : ∀ r, ‖(γ r : ℂ)‖ = r := fun r => by
      show ‖((r : ℝ) : ℂ)‖ = r
      rw [Complex.norm_real, Real.norm_of_nonneg r.2.1]
    obtain ⟨z₁, -, hz₁⟩ := hrim.superset ⟨γ 1, hγn 1, rfl⟩
    have h1 : (1 : unitInterval) ∈ closure (Iio 1) := by
      rw [closure_Iio' ⟨0, zero_lt_one⟩]
      exact self_mem_Iic
    obtain ⟨r, ⟨⟨z, t⟩, hzt⟩, hr⟩ := mem_closure_iff.1 h1 _
      (hc.isOpen_range.preimage (hβ.continuous.comp hγ)) ⟨_, hz₁⟩
    have hz : z ∈ rim := (apply_mem_boundary_iff hc z t).1 (hzt ▸ hB (mem_range_self _))
    have hmem' : c (z, t) ∈ range β := hzt ▸ mem_range_self _
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hn z hz t ht hmem'
    · obtain ⟨w, hw, hwz⟩ := hrim.subset ⟨z, hz, rfl⟩
      have h2 : w = γ r := hβ.injective (hwz.trans hzt)
      have h3 : ‖(γ r : ℂ)‖ = 1 := h2 ▸ hw
      rw [hγn] at h3
      exact (show r < 1 from hr).ne (Subtype.ext h3)
    · exact hp z hz t ht hmem'
  rcases key (Ioi 0) isPreconnected_Ioi (fun t ht => (show 0 < t from ht).ne') with hp | hp <;>
    rcases key (Iio 0) isPreconnected_Iio (fun t ht => (show t < 0 from ht).ne) with hn | hn
  · exact (hboth ⟨hp, hn⟩).elim
  · exact ⟨c, hc, fun _ => rfl, hp, hn⟩
  · refine ⟨fun p => c (p.1, -p.2), hc.comp
      ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding,
      fun z => by simp, fun z hz t ht => hn z hz _ (neg_lt_zero.2 ht),
      fun z hz t ht => hp z hz _ (neg_pos.2 ht)⟩
  · exact (hnone ⟨hp, hn⟩).elim

end Sides

section Collar

open scoped unitInterval

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- **A collar can be absorbed.**  What is left of a compact manifold when the outer half of a
collar of its boundary is taken away maps injectively to the manifold, the middle level of the
collar going back to the boundary. -/
theorem exists_collar_absorb [CompactSpace X] (hX : TopManifold.IsTopologicalManifold n X) :
    ∃ (k : TopManifold.boundary n X × I → X) (s : X → X), IsEmbedding k ∧ (∀ y, k (y, 0) = y) ∧
      (∀ y t, k (y, t) ∈ TopManifold.boundary n X → t = 0) ∧
      IsOpen (k '' {p | (p.2 : ℝ) < 1}) ∧ ContinuousOn s (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ ∧
      InjOn s (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ ∧
      ∀ (y) (t : I), (t : ℝ) = 1 / 2 → s (k (y, t)) = y := by
  classical
  have : T2Space X := hX.t2Space
  obtain ⟨k, hk, hk0, hkb, hko⟩ := TopManifold.exists_boundaryCollar hX
  let g : TopManifold.boundary n X × I → TopManifold.boundary n X × I := fun p =>
    (p.1, projIcc 0 1 zero_le_one (2 * p.2 - 1))
  have hg : Continuous g := continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))
  have hgt : ∀ p : TopManifold.boundary n X × I, 1 / 2 ≤ (p.2 : ℝ) → ((g p).2 : ℝ) = 2 * p.2 - 1 :=
    fun p hp => by
      show ((projIcc (0 : ℝ) 1 zero_le_one (2 * p.2 - 1) : I) : ℝ) = _
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [p.2.2.2]⟩]
  let H : Set (TopManifold.boundary n X × I) := {p | 1 / 2 ≤ (p.2 : ℝ)}
  let s : X → X := fun x => if h : ∃ p ∈ H, k p = x then k (g h.choose) else x
  have hsk : ∀ p ∈ H, s (k p) = k (g p) := fun p hp => by
    have h : ∃ p' ∈ H, k p' = k p := ⟨p, hp, rfl⟩
    simp only [s, dif_pos h]
    exact congrArg (k ∘ g) (hk.injective h.choose_spec.2)
  have hs1 : ∀ x, x ∉ k '' {p | (p.2 : ℝ) < 1} → s x = x := fun x hx => by
    by_cases h : ∃ p ∈ H, k p = x
    · obtain ⟨p, hp, rfl⟩ := h
      have hp1 : (p.2 : ℝ) = 1 := le_antisymm p.2.2.2 (not_lt.1 fun h => hx ⟨p, h, rfl⟩)
      rw [hsk p hp]
      exact congrArg k (Prod.ext rfl (Subtype.ext (by rw [hgt p hp, hp1]; norm_num)))
    · exact dif_neg h
  have hcov : ∀ x ∈ (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ, x ∈ k '' H ∨ x ∉ range k := fun x hx => by
    by_cases h : x ∈ range k
    · obtain ⟨p, rfl⟩ := h
      have hp : 1 / 2 ≤ (p.2 : ℝ) := not_lt.1 fun h => hx ⟨p, h, rfl⟩
      exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr h
  have hHc : IsClosed H := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hBc : CompactSpace (TopManifold.boundary n X × I) := hk.compactSpace
  refine ⟨k, s, hk.isEmbedding, hk0, hkb, hko, ?_, ?_, fun y t ht => ?_⟩
  · have h1 : ContinuousOn s (k '' H) := TopManifold.continuousOn_image_of_isCompact hHc.isCompact
      k.continuous.continuousOn ((k.continuous.comp hg).continuousOn.congr hsk)
    have h2 : ContinuousOn s (k '' {p | (p.2 : ℝ) < 1})ᶜ := continuousOn_id.congr hs1
    refine (h1.union_of_isClosed h2 (hHc.isCompact.image k.continuous).isClosed
      hko.isClosed_compl).mono fun x hx => (hcov x hx).imp id fun h h' => h ?_
    exact image_subset_range _ _ h'
  · intro x hx x' hx' h
    rcases hcov x hx with ⟨p, hp, rfl⟩ | h1 <;> rcases hcov x' hx' with ⟨p', hp', rfl⟩ | h2
    · rw [hsk p hp, hsk p' hp'] at h
      have h3 := hk.injective h
      have h4 := congrArg (fun q : TopManifold.boundary n X × I => (q.2 : ℝ)) h3
      have h5 : (g p).1 = (g p').1 := congrArg Prod.fst h3
      simp only [hgt p hp, hgt p' hp'] at h4
      exact congrArg k (Prod.ext h5 (Subtype.ext (by linarith)))
    · rw [hsk p hp, hs1 x' fun h' => h2 (image_subset_range _ _ h')] at h
      exact (h2 ⟨_, h⟩).elim
    · rw [hsk p' hp', hs1 x fun h' => h1 (image_subset_range _ _ h')] at h
      exact (h1 ⟨_, h.symm⟩).elim
    · rwa [hs1 x fun h' => h1 (image_subset_range _ _ h'),
        hs1 x' fun h' => h2 (image_subset_range _ _ h')] at h
  · rw [hsk (y, t) ht.ge, ← hk0 y]
    exact congrArg k (Prod.ext rfl (Subtype.ext (by rw [hgt (y, t) ht.ge, ht]; norm_num)))

end Collar

section Cut

open scoped NNReal

variable {M : Type*} [TopologicalSpace M] {c : closedBall (0 : ℂ) 1 × ℝ → M}

/-- What is left of `M` without the open slab between the heights `-1` and `0`. -/
def cut (c : closedBall (0 : ℂ) 1 × ℝ → M) : Set M := (c '' (univ ×ˢ Ioo (-1) 0))ᶜ

/-- The points of the product neighbourhood that are left. -/
theorem apply_mem_cut (hc : IsOpenEmbedding c) {z : closedBall (0 : ℂ) 1} {t : ℝ} :
    c (z, t) ∈ cut c ↔ t ∉ Ioo (-1 : ℝ) 0 := by
  rw [cut, mem_compl_iff, hc.injective.mem_set_image]
  simp

/-- One of the two faces, with the part of the neighbourhood beyond it. -/
theorem isOpenEmbedding_face (hc : IsOpenEmbedding c) {s : ℝ≥0 → ℝ} (hs : IsEmbedding s)
    {J : Set ℝ} (hJ : IsOpen J) (hr : range s = J \ Ioo (-1) 0) :
    ∃ f : closedBall (0 : ℂ) 1 × ℝ≥0 → cut c,
      IsOpenEmbedding f ∧ ∀ z t, (f (z, t)).1 = c (z, s t) := by
  have hmem : ∀ p : closedBall (0 : ℂ) 1 × ℝ≥0, c (p.1, s p.2) ∈ cut c := fun p =>
    (apply_mem_cut hc).2 (hr.subset (mem_range_self p.2)).2
  have he : IsEmbedding fun p : closedBall (0 : ℂ) 1 × ℝ≥0 => c (p.1, s p.2) :=
    hc.isEmbedding.comp (IsEmbedding.id.prodMap hs)
  refine ⟨fun p => ⟨c (p.1, s p.2), hmem p⟩, ⟨he.codRestrict _ hmem, ?_⟩, fun _ _ => rfl⟩
  have : (range fun p : closedBall (0 : ℂ) 1 × ℝ≥0 => (⟨c (p.1, s p.2), hmem p⟩ : cut c)) =
      Subtype.val ⁻¹' (c '' (univ ×ˢ J)) := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨(p.1, s p.2), ⟨mem_univ _, (hr.subset (mem_range_self p.2)).1⟩,
        congrArg Subtype.val hp⟩
    · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      obtain ⟨r, rfl⟩ := hr.superset ⟨ht, (apply_mem_cut hc).1 hx⟩
      exact ⟨(z, r), rfl⟩
  rw [this]
  exact (hc.isOpenMap _ (isOpen_univ.prod hJ)).preimage continuous_subtype_val

/-- The two faces. -/
theorem exists_face (hc : IsOpenEmbedding c) {a : ℝ} (ha : a = 0 ∨ a = -1) :
    ∃ f : closedBall (0 : ℂ) 1 × ℝ≥0 → cut c, IsOpenEmbedding f ∧ ∀ z, (f (z, 0)).1 = c (z, a) := by
  rcases ha with rfl | rfl
  · obtain ⟨f, hf, hfc⟩ := isOpenEmbedding_face hc (s := fun t => (t : ℝ)) IsEmbedding.subtypeVal
      (J := Ioi (-1)) isOpen_Ioi (by
        ext t
        constructor
        · rintro ⟨r, rfl⟩
          exact ⟨(neg_one_lt_zero.trans_le r.2 : (-1 : ℝ) < r), fun h => (not_lt.2 r.2) h.2⟩
        · exact fun h => ⟨⟨t, not_lt.1 fun h0 => h.2 ⟨h.1, h0⟩⟩, rfl⟩)
    exact ⟨f, hf, fun z => hfc z 0⟩
  · obtain ⟨f, hf, hfc⟩ := isOpenEmbedding_face hc (s := fun t => -1 - (t : ℝ))
      ((Homeomorph.subLeft (-1 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal)
      (J := Iio 0) isOpen_Iio (by
        ext t
        constructor
        · rintro ⟨r, rfl⟩
          have hr : (0 : ℝ) ≤ r := r.2
          refine ⟨?_, fun h => ?_⟩
          · show -1 - (r : ℝ) < 0
            linarith
          · linarith [h.1]
        · intro h
          have h1 : t ≤ -1 := not_lt.1 fun h0 => h.2 ⟨h0, h.1⟩
          exact ⟨⟨-1 - t, by linarith⟩, sub_sub_cancel (-1) t⟩)
    exact ⟨f, hf, fun z => by simpa using hfc z 0⟩

variable [T2Space M]

/-- The slab with its two faces is compact. -/
theorem isClosed_slab (hc : IsOpenEmbedding c) : IsClosed (c '' (univ ×ˢ Icc (-1) 0)) :=
  ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed

/-- **The rest is a manifold**, and its boundary adds the two faces to that of `M`. -/
theorem isTopologicalManifold_cut (hM : TopManifold.IsTopologicalManifold 3 M)
    (hc : IsOpenEmbedding c) :
    TopManifold.IsTopologicalManifold 3 (cut c) ∧
      ∀ x : cut c, x ∈ TopManifold.boundary 3 (cut c) ↔
        (∃ z, x.1 = c (z, 0) ∨ x.1 = c (z, -1)) ∨ x.1 ∈ TopManifold.boundary 3 M := by
  have := hM.secondCountableTopology
  let R : Set M := (c '' (univ ×ˢ Icc (-1) 0))ᶜ
  have hR : IsOpen R := (isClosed_slab hc).isOpen_compl
  have hRc : R ⊆ cut c := compl_subset_compl.2
    (image_mono (prod_mono_right Ioo_subset_Icc_self))
  have hRo : IsOpenEmbedding (inclusion hRc) := by
    refine ⟨IsEmbedding.inclusion hRc, ?_⟩
    rw [range_inclusion]
    exact hR.preimage continuous_subtype_val
  have hprod : TopManifold.IsTopologicalManifold 3 (closedBall (0 : ℂ) 1 × ℝ≥0) :=
    TopManifold.isTopologicalManifold_complexClosedBall.prod_one
      TopManifold.isTopologicalManifold_nnreal
  have hcase : ∀ x : cut c, x.1 ∉ R → ∃ z, x.1 = c (z, 0) ∨ x.1 = c (z, -1) := by
    rintro ⟨x, hx⟩ hxR
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := not_not.1 hxR
    have ht' := (apply_mem_cut hc).1 hx
    refine ⟨z, ?_⟩
    rcases ht.2.eq_or_lt with h0 | h0
    · exact Or.inl (congrArg (fun r => c (z, r)) h0)
    · exact Or.inr (congrArg (fun r => c (z, r))
        (le_antisymm (not_lt.1 fun h => ht' ⟨h, h0⟩) ht.1))
  have hface : ∀ x : cut c, (∃ z, x.1 = c (z, 0) ∨ x.1 = c (z, -1)) →
      ∃ f : closedBall (0 : ℂ) 1 × ℝ≥0 → cut c, IsOpenEmbedding f ∧ ∃ z, f (z, 0) = x := by
    rintro x ⟨z, hx | hx⟩
    · obtain ⟨f, hf, hfz⟩ := exists_face hc (Or.inl rfl)
      exact ⟨f, hf, z, Subtype.ext ((hfz z).trans hx.symm)⟩
    · obtain ⟨f, hf, hfz⟩ := exists_face hc (Or.inr rfl)
      exact ⟨f, hf, z, Subtype.ext ((hfz z).trans hx.symm)⟩
  refine ⟨TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_, fun x => ?_⟩
  · by_cases hx : x.1 ∈ R
    · exact (hM.of_isOpenEmbedding hR.isOpenEmbedding_subtypeVal).exists_halfSpace_chart_apply hRo
        ⟨x.1, hx⟩
    · obtain ⟨f, hf, z, rfl⟩ := hface x (hcase x hx)
      exact hprod.exists_halfSpace_chart_apply hf (z, 0)
  · by_cases hx : ∃ z, x.1 = c (z, 0) ∨ x.1 = c (z, -1)
    · obtain ⟨f, hf, z, rfl⟩ := hface x hx
      refine ⟨fun _ => Or.inl hx, fun _ => ?_⟩
      refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hf (z, 0)).2 ?_
      exact (TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := 2) (y := z)
        (x := (0 : ℝ≥0)) (exists_complexClosedBall_chart z)
        (TopManifold.isTopologicalManifold_nnreal.exists_halfSpace_chart 0)).2
        (Or.inr (by rw [TopManifold.boundary_nnreal]; rfl))
    · have hxR : x.1 ∈ R := by
        by_contra h
        exact hx (hcase x h)
      rw [or_iff_right hx]
      exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hRo ⟨x.1, hxR⟩).trans
        (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
          hR.isOpenEmbedding_subtypeVal ⟨x.1, hxR⟩).symm

/-- The points of the rest that are not on the two faces are in the open complement of the slab. -/
theorem coe_notMem_slab (hM : TopManifold.IsTopologicalManifold 3 M) (hc : IsOpenEmbedding c)
    {x : cut c} (hx : x ∉ TopManifold.boundary 3 (cut c)) :
    x.1 ∉ c '' (univ ×ˢ Icc (-1) 0) := by
  rintro ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩
  have ht' := (apply_mem_cut hc).1 (hzt.symm ▸ x.2)
  refine hx (((isTopologicalManifold_cut hM hc).2 x).2 (Or.inl ⟨z, ?_⟩))
  rcases ht.2.eq_or_lt with h0 | h0
  · exact Or.inl (hzt.symm.trans (congrArg (fun r => c (z, r)) h0))
  · exact Or.inr (hzt.symm.trans (congrArg (fun r => c (z, r))
      (le_antisymm (not_lt.1 fun h => ht' ⟨h, h0⟩) ht.1)))

/-- The inner levels of a collar. -/
theorem arctanUnitInterval_mem_Ioo (t : ℝ) :
    (LevelTorus.arctanUnitInterval t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : -(1 / 2) < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan t]
  have h2 : Real.arctan t / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two t]
  rw [LevelTorus.coe_arctanUnitInterval]
  exact ⟨by linarith, by linarith⟩

/-- **A boundary sphere of the rest bounds a ball** in an irreducible manifold.  A parallel sphere
in the collar bounds a ball.  The ball does not meet the outer half of the collar, which can be
absorbed. -/
theorem exists_ball_of_isOpenEmbedding [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hirr : IsIrreducible M) (hc : IsOpenEmbedding c)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → TopManifold.boundary 3 (cut c)}
    (hp : IsOpenEmbedding p) :
    ∃ K : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding K ∧
      ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ hx : ‖x.1‖ = 1,
        K x = (p ⟨x, mem_sphere_zero_iff_norm.2 hx⟩).1 := by
  obtain ⟨hP, hPb⟩ := isTopologicalManifold_cut hM hc
  have hcl : IsClosed (cut c) :=
    (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
  have : CompactSpace (cut c) := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨k, s, hk, hk0, hkb, hko, hsc, hsi, hs⟩ := exists_collar_absorb hP
  have hR : ∀ y t, t ≠ 0 → (k (y, t)).1 ∉ c '' (univ ×ˢ Icc (-1) 0) := fun y t ht =>
    coe_notMem_slab hM hc fun h => ht (hkb y t h)
  have ha0 : ∀ t, LevelTorus.arctanUnitInterval t ≠ 0 := fun t h =>
    (arctanUnitInterval_mem_Ioo t).1.ne' (congrArg Subtype.val h)
  -- the parallel spheres in the collar
  let κ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M := fun x =>
    (k (p x.1, LevelTorus.arctanUnitInterval x.2)).1
  have hpa := hp.prodMap LevelTorus.isOpenEmbedding_arctanUnitInterval
  have hκ : IsOpenEmbedding κ := by
    refine ⟨IsEmbedding.subtypeVal.comp (hk.comp hpa.isEmbedding), ?_⟩
    obtain ⟨W, hW, hWk⟩ := hk.isInducing.isOpen_iff.1 hpa.isOpen_range
    obtain ⟨W', hW', hWW'⟩ := isOpen_induced_iff.1 (hko.inter hW)
    have : range κ = W' ∩ (c '' (univ ×ˢ Icc (-1) 0))ᶜ := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, rfl⟩
        refine ⟨hWW'.superset ⟨⟨_, (arctanUnitInterval_mem_Ioo t).2, rfl⟩, ?_⟩, hR _ _ (ha0 t)⟩
        exact hWk.superset ⟨(y, t), rfl⟩
      · rintro ⟨hx, hxR⟩
        have hxc : x ∈ cut c := fun h => hxR (image_mono (prod_mono_right Ioo_subset_Icc_self) h)
        obtain ⟨⟨y, -, hy⟩, hxW⟩ :=
          hWW'.subset (show (⟨x, hxc⟩ : cut c) ∈ Subtype.val ⁻¹' W' from hx)
        obtain ⟨w, hw⟩ := hWk.subset (show k y ∈ W from hy ▸ hxW)
        exact ⟨w, congrArg Subtype.val ((congrArg k hw).trans hy)⟩
    exact this ▸ hW'.inter (isClosed_slab hc).isOpen_compl
  obtain ⟨f, hf, hfo, hfS⟩ := hirr κ hκ
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hκ0 : (range fun x => κ (x, 0)) = range fun x => (k (p x, m)).1 := by
    congr 1
    exact funext fun x => congrArg (fun t => (k (p x, t)).1)
      (Subtype.ext LevelTorus.coe_arctanUnitInterval_zero)
  rw [hκ0] at hfS
  have hball : IsOpenEmbedding (f ∘ inclusion (ball_subset_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1))) := by
    refine ⟨hf.comp (IsEmbedding.inclusion _), ?_⟩
    rw [range_comp, range_inclusion]
    convert hfo using 2
    ext x
    exact mem_ball_zero_iff
  have hcov : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f x ∈ f '' {x | ‖x.1‖ < 1} ∨ ∃ y, (k (p y, m)).1 = f x := fun x =>
    (mem_closedBall_zero_iff.1 x.2).lt_or_eq.imp (fun h => ⟨x, h, rfl⟩) fun h =>
      hfS.subset ⟨x, h, rfl⟩
  have hside : ∀ P : Set M, IsPreconnected P → (∀ y, (k (p y, m)).1 ∉ P) →
      (∃ x ∈ P, x ∉ f '' {x | ‖x.1‖ < 1}) → ∀ x ∈ P, x ∉ f '' {x | ‖x.1‖ < 1} := by
    rintro P hP hPm ⟨x, hx, hxn⟩ x' hx' hx'n
    refine hxn (LowDimensionalTopology.Tower.subset_of_isPreconnected (S := f '' {x | ‖x.1‖ = 1}) hfo ?_ hP ?_
      ⟨x', hx', hx'n⟩ hx)
    · have h : {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖x.1‖ < 1} ∪ {x | ‖x.1‖ = 1} =
          univ := eq_univ_of_forall fun x => (mem_closedBall_zero_iff.1 x.2).lt_or_eq
      rw [← image_union, h, image_univ]
      exact (isCompact_range hf.continuous).isClosed
    · rw [hfS, disjoint_right]
      rintro _ ⟨y, rfl⟩
      exact hPm y
  have hbd : ∀ x ∈ TopManifold.boundary 3 M, x ∉ f '' {x | ‖x.1‖ < 1} := by
    rintro _ hx ⟨x, h, rfl⟩
    have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hball
      ⟨x, mem_ball_zero_iff.2 h⟩).1 hx
    rw [TopManifold.boundary_subtype_of_isOpen isOpen_ball, TopManifold.boundary_euclideanSpace]
      at this
    exact this
  have hm0 : m ≠ 0 := fun h => by
    have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
    norm_num at this
  have hslab : ∀ x ∈ c '' (univ ×ˢ Icc (-1) 0), x ∉ f '' {x | ‖x.1‖ < 1} := by
    refine hside _ ?_ (fun y => hR _ _ hm0) ⟨c (⟨1, by simp⟩, 0), ⟨_, ⟨mem_univ _, by simp⟩, rfl⟩,
      hbd _ ((apply_mem_boundary_iff hc _ _).2 norm_one)⟩
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
    exact (isPreconnected_univ.prod isPreconnected_Icc).image c hc.continuous.continuousOn
  have hcollar : ∀ y (t : unitInterval), (t : ℝ) < 1 / 2 →
      (k (y, t)).1 ∉ f '' {x | ‖x.1‖ < 1} := fun y t ht => by
    refine hside ((fun r => (k (y, r)).1) '' Iic t) (isPreconnected_Iic.image _
      (continuous_subtype_val.comp (hk.continuous.comp
        (Continuous.prodMk_right y))).continuousOn) ?_ ⟨_, ⟨0, unitInterval.nonneg t, rfl⟩, ?_⟩ _
      ⟨t, self_mem_Iic, rfl⟩
    · rintro y' ⟨r, hr, h⟩
      have h1 : r = m := congrArg Prod.snd (hk.injective (Subtype.ext h))
      exact absurd (h1 ▸ hr : m ≤ t) (not_le.2 ht)
    · show (k (y, 0)).1 ∉ _
      rw [hk0]
      rcases (hPb y.1).1 y.2 with ⟨z, h | h⟩ | h
      · exact hslab _ ⟨(z, 0), by simp, h.symm⟩
      · exact hslab _ ⟨(z, -1), by simp, h.symm⟩
      · exact hbd _ h
  -- the ball, after the outer half of the collar has been absorbed
  have hfc : ∀ x, f x ∈ cut c := fun x => (hcov x).elim
    (fun h h' => hslab _ (image_mono (prod_mono_right Ioo_subset_Icc_self) h') h)
    fun ⟨y, hy⟩ => hy ▸ (k (p y, m)).2
  have hfk : ∀ x, (⟨f x, hfc x⟩ : cut c) ∉ k '' {p | (p.2 : ℝ) < 1 / 2} := by
    rintro x ⟨⟨y, t⟩, ht, h⟩
    have h' : (k (y, t)).1 = f x := congrArg Subtype.val h
    rcases hcov x with h1 | ⟨y', hy'⟩
    · exact hcollar y t ht (h' ▸ h1)
    · have h2 := congrArg Prod.snd (hk.injective (Subtype.ext (h'.trans hy'.symm)))
      exact ht.ne (congrArg Subtype.val h2)
  have hg : Continuous fun x => s ⟨f x, hfc x⟩ :=
    hsc.comp_continuous (hf.continuous.subtype_mk _) hfk
  have hgi : Function.Injective fun x => s ⟨f x, hfc x⟩ := fun x x' h =>
    hf.injective (congrArg Subtype.val (hsi (hfk x) (hfk x') h))
  obtain ⟨K, hK, -, hKp⟩ := exists_ball_eq_on_sphere
    (IsEmbedding.subtypeVal.comp (hg.isClosedEmbedding hgi).isEmbedding)
    (IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp hp.isEmbedding)) (by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨w, hw, hwy⟩ := hfS.superset ⟨y, rfl⟩
        exact ⟨w, hw, congrArg Subtype.val
          ((congrArg s (Subtype.ext hwy)).trans (hs (p y) m rfl))⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨y, hy⟩ := hfS.subset ⟨w, hw, rfl⟩
        exact ⟨y, congrArg Subtype.val
          ((hs (p y) m rfl).symm.trans (congrArg s (Subtype.ext hy)))⟩)
  exact ⟨K, hK, hKp⟩

/-- **A disc and a disc of the boundary with one rim bound a ball** in an irreducible manifold:
the sphere that they make is a boundary component of what is left without a slab behind the
disc. -/
theorem exists_ball [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hirr : IsIrreducible M) (hc : IsOpenEmbedding c) {β : closedBall (0 : ℂ) 1 → M}
    (hβ : IsEmbedding β) (hB : range β ⊆ TopManifold.boundary 3 M)
    (hrim : (fun z => c (z, 0)) '' rim = β '' rim)
    (hpos : ∀ z ∈ rim, ∀ t, 0 < t → c (z, t) ∈ range β)
    (hneg : ∀ z ∈ rim, ∀ t, t < 0 → c (z, t) ∉ range β)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hq : IsEmbedding q)
    (hqr : range q = (range fun z => c (z, 0)) ∪ range β) :
    ∃ K : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding K ∧
      ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ hx : ‖x.1‖ = 1,
        K x = q ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ := by
  have hPb := (isTopologicalManifold_cut hM hc).2
  have hqP : ∀ x, q x ∈ cut c := fun x => by
    rcases hqr.subset (mem_range_self x) with ⟨z, hz⟩ | h
    · exact hz ▸ (apply_mem_cut hc).2 fun h => lt_irrefl _ h.2
    · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩
      exact hneg z ((apply_mem_boundary_iff hc z t).1 (hzt ▸ hB h)) t ht.2 (hzt ▸ h)
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → TopManifold.boundary 3 (cut c) := fun x =>
    ⟨⟨q x, hqP x⟩, (hPb _).2 <| (hqr.subset (mem_range_self x)).imp
      (fun ⟨z, hz⟩ => ⟨z, Or.inl hz.symm⟩) fun h => hB h⟩
  have hp : IsEmbedding p := (hq.codRestrict _ hqP).codRestrict _ _
  obtain ⟨O, hO, hOβ⟩ := exists_isOpen_inter_boundary hβ hB
  have hmem : ∀ y : TopManifold.boundary 3 (cut c), y ∈ range p ↔ y.1.1 ∈
      O ∩ (c '' (univ ×ˢ Icc (-1) 0))ᶜ ∪ c '' (univ ×ˢ Ioi (-1)) := by
    intro y
    have h0 : ∀ z, c (z, 0) ∈ c '' (univ ×ˢ Ioi (-1)) := fun z => ⟨(z, 0), by simp, rfl⟩
    constructor
    · rintro ⟨x, rfl⟩
      show q x ∈ _
      rcases hqr.subset (mem_range_self x) with ⟨z, hz⟩ | ⟨w, hw⟩
      · exact Or.inr (hz ▸ h0 z)
      rw [← hw]
      rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with h1 | h1
      · refine or_iff_not_imp_right.2 fun h2 => ⟨(hOβ.superset ⟨w, h1, rfl⟩).1, ?_⟩
        rintro ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩
        rcases ht.2.eq_or_lt with h3 | h3
        · exact h2 ⟨(z, t), ⟨mem_univ _, (neg_one_lt_zero.trans_eq h3.symm : (-1 : ℝ) < t)⟩, hzt⟩
        · exact hneg z ((apply_mem_boundary_iff hc z t).1 (hzt ▸ hB (mem_range_self w))) t h3
            (hzt ▸ mem_range_self w)
      · obtain ⟨z, -, hz⟩ := hrim.superset ⟨w, h1, rfl⟩
        exact Or.inr (hz ▸ h0 z)
    · intro hy
      suffices h : y.1.1 ∈ range q by
        obtain ⟨x, hx⟩ := h
        exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
      rw [hqr]
      rcases (hPb y.1).1 y.2 with ⟨z, h | h⟩ | h
      · exact Or.inl ⟨z, h.symm⟩
      · exfalso
        rw [h] at hy
        rcases hy with h1 | ⟨⟨z', t⟩, ⟨-, ht⟩, hzt⟩
        · exact h1.2 ⟨(z, -1), by simp, rfl⟩
        · exact (show -1 < t from ht).ne' (congrArg Prod.snd (hc.injective hzt))
      · rcases hy with h1 | ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩
        · exact Or.inr (image_subset_range _ _ (hOβ.subset ⟨h1.1, h⟩))
        · have hz := (apply_mem_boundary_iff hc z t).1 (hzt ▸ h)
          rw [← hzt]
          rcases (not_lt.1 fun h2 => (apply_mem_cut hc).1 (hzt ▸ y.1.2) ⟨ht, h2⟩).eq_or_lt with
            h3 | h3
          · exact Or.inl ⟨z, congrArg (fun r => c (z, r)) h3⟩
          · exact Or.inr (hpos z hz t h3)
  exact exists_ball_of_isOpenEmbedding hM hirr hc (p := p) ⟨hp, by
    rw [show range p = _ from ext hmem]
    exact ((hO.inter (isClosed_slab hc).isOpen_compl).union
      (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))).preimage
        (continuous_subtype_val.comp continuous_subtype_val)⟩

/-- A disc with a product neighbourhood is isotopic into an incompressible boundary. -/
theorem isIsotopicIntoBoundary_range [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hirr : IsIrreducible M) (hb : IsLoopIncompressible (TopManifold.boundary 3 M))
    (hc : IsOpenEmbedding c) : IsIsotopicIntoBoundary (range fun z => c (z, 0)) := by
  obtain ⟨g, hg, hgD⟩ := hb (fun z => c (z, 0)) (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0))
    (ext fun z => apply_mem_boundary_iff hc z 0)
  have hβ : IsEmbedding (Subtype.val ∘ g) := IsEmbedding.subtypeVal.comp hg
  have hB : range (Subtype.val ∘ g) ⊆ TopManifold.boundary 3 M := by
    rintro _ ⟨z, rfl⟩
    exact (g z).2
  have hrim : (fun z => c (z, 0)) '' rim = (Subtype.val ∘ g) '' rim := by
    rw [image_comp, show g '' rim = _ from hgD, Subtype.image_preimage_coe, inter_eq_right.2]
    · rfl
    · rintro _ ⟨z, hz, rfl⟩
      exact (apply_mem_boundary_iff hc z 0).2 hz
  obtain ⟨c', hc', hcc, hpos, hneg⟩ := exists_side hc hβ hB hrim
  have hcc' : (fun z => c (z, 0)) = fun z => c' (z, 0) := funext fun z => (hcc z).symm
  rw [hcc'] at hrim ⊢
  have hα : IsEmbedding fun z => c' (z, 0) := hc'.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨q, hq, hqr, hup, hlow⟩ := exists_sphere hα hβ hrim fun z w h =>
    (apply_mem_boundary_iff hc' z 0).1 (h ▸ hB (mem_range_self w))
  obtain ⟨K, hK, hKq⟩ := exists_ball hM hirr hc' hβ hB hrim hpos hneg hq hqr
  exact isIsotopicIntoBoundary_of_ball hα rfl hK
    (fun x hx h0 => (hKq x hx).trans (hup _ h0)) fun x hx h0 => hKq x hx ▸ hB (hlow _ h0)

end Cut

/-- **Discs are inessential when the boundary is incompressible**: in a compact irreducible
3-manifold with incompressible boundary every two-sided disc is isotopic into the boundary. -/
theorem isIsotopicIntoBoundary_of_isTwoSided {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hirr : IsIrreducible M)
    (hb : IsLoopIncompressible (TopManifold.boundary 3 M)) {D : Set M} (hD : IsTwoSided D)
    (e : D ≃ₜ closedBall (0 : ℂ) 1) : IsIsotopicIntoBoundary D := by
  have : T2Space M := hM.t2Space
  obtain ⟨h, hh, h0, hnhds, -⟩ := hD
  obtain ⟨c, hc, hc0⟩ := exists_isOpenEmbedding_real_of_bicollarNhd
    (isCompact_iff_compactSpace.2 e.symm.compactSpace) hh h0 hnhds
  have hr : (range fun z => (c ∘ e.symm.prodCongr (Homeomorph.refl ℝ)) (z, 0)) = D :=
    (congrArg range (funext fun z => hc0 (e.symm z))).trans
      ((e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe)
  exact hr ▸ isIsotopicIntoBoundary_range hM hirr hb
    (hc.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)

end Manifold3.InessentialDisc
