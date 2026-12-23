/-
Signs of the tetrahedra of a gluing and orientations of the glued space.
-/
import Canon.Lemmas.NormalSurfaces.Orientation.TetrahedronCharts
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.NormalSurfaces.Signing

/-!
# Signs of tetrahedra and orientations

Signs of the tetrahedra are coherent when two glued tetrahedra have equal signs exactly if the
bijection of their labels is odd.  For a gluing whose space is a closed 3-manifold they are the
same as orientations of the space: an orientation gives the affine simplices of each tetrahedron
a sign, and crossing a face reverses the frames.

## Main results

* `NormalSurfaces.exists_isSigning_of_orientation`: an orientation gives signs.
* `NormalSurfaces.exists_isSigning_of_subsingleton_homology`: so does `H₁ = 0`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Equiv Module Filter Topology AlgebraicTopology

noncomputable section

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The standard orientation of the coordinates or, for one, the other one. -/
def signOrientation (s : ZMod 2) : _root_.Orientation ℝ Coords (Fin 3) :=
  if s = 0 then (Pi.basisFun ℝ (Fin 3)).orientation else -(Pi.basisFun ℝ (Fin 3)).orientation

/-- Adding one takes the other orientation. -/
theorem signOrientation_add_one (s : ZMod 2) :
    signOrientation (s + 1) = -signOrientation s := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s
  · simp [signOrientation]
  · have h : (1 : ZMod 2) + 1 = 0 := rfl
    rw [signOrientation, signOrientation, if_pos h, if_neg one_ne_zero]
    exact (neg_neg (Pi.basisFun ℝ (Fin 3)).orientation).symm

/-- An automorphism of determinant a sign moves the orientations by that sign. -/
theorem map_signOrientation (L : Coords ≃ₗ[ℝ] Coords) (r s : ZMod 2)
    (hL : LinearMap.det (L : Coords →ₗ[ℝ] Coords) = if r = 0 then 1 else -1) :
    _root_.Orientation.map (Fin 3) L (signOrientation s) = signOrientation (s + r) := by
  rw [orientation_map_eq (by simp) L]
  obtain rfl | rfl : r = 0 ∨ r = 1 := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
  · rw [if_pos rfl] at hL
    rw [if_pos (by rw [hL]; exact one_pos), add_zero]
  · rw [if_neg one_ne_zero] at hL
    rw [if_neg (by rw [hL]; norm_num), signOrientation_add_one]

/-- The change of order as an automorphism. -/
def cornerEquiv (ρ : Perm (Fin 4)) : Coords ≃ₗ[ℝ] Coords :=
  LinearMap.equivOfIsUnitDet (f := cornerLinear ρ) (by
    rw [det_cornerLinear]
    rcases Int.units_eq_one_or (Perm.sign ρ) with h | h <;> simp [h])

/-- The automorphism has the determinant of the change of order. -/
theorem det_cornerEquiv (ρ : Perm (Fin 4)) :
    LinearMap.det (cornerEquiv ρ : Coords →ₗ[ℝ] Coords) =
      if signBit ρ = 0 then 1 else -1 := by
  rw [show (cornerEquiv ρ : Coords →ₗ[ℝ] Coords) = cornerLinear ρ by ext1; simp [cornerEquiv],
    det_cornerLinear]
  rcases Int.units_eq_one_or (Perm.sign ρ) with h | h <;> simp [h, signBit]

/-- The inside of the simplex of coordinates. -/
def openCornerSimplex : Set Coords := {u | ∀ j, 0 < u j} ∩ {u | ∑ j, u j < 1}

/-- It is open. -/
theorem isOpen_openCornerSimplex : IsOpen openCornerSimplex := by
  refine IsOpen.inter ?_ (isOpen_lt (by fun_prop) continuous_const)
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

/-- It is convex. -/
theorem convex_openCornerSimplex : Convex ℝ openCornerSimplex := by
  refine Convex.inter ?_ (convex_halfSpace_lt ⟨fun u v => by simp [Finset.sum_add_distrib],
    fun c u => by simp [Finset.mul_sum]⟩ 1)
  simp only [Set.ofPred_forall]
  exact convex_iInter fun j => convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

/-- It lies in the simplex. -/
theorem openCornerSimplex_subset : openCornerSimplex ⊆ cornerSimplex :=
  fun _ hu => ⟨fun j => (hu.1 j).le, hu.2.le⟩

/-- Inside the simplex no coordinate vanishes. -/
theorem cornerCoords_pos {π : Perm (Fin 4)} {u : Coords} (hu : u ∈ openCornerSimplex) (c : Fin 4) :
    0 < cornerCoords π u c := by
  obtain ⟨k, rfl⟩ := π.surjective c
  induction k using Fin.cases with
  | zero => rw [cornerCoords_zero]; exact sub_pos.2 hu.2
  | succ j => rw [cornerCoords_succ]; exact hu.1 j

/-- The chart of an open tetrahedron is injective. -/
theorem injOn_cornerChart (t : τ) (π : Perm (Fin 4)) :
    InjOn (cornerChart g t π) openCornerSimplex := by
  intro u hu v hv he
  rw [cornerChart_eq g t π (openCornerSimplex_subset hu),
    cornerChart_eq g t π (openCornerSimplex_subset hv)] at he
  have h := TetrahedralGluing.eq_of_mk_eq_of_interior (fun c => (cornerCoords_pos hu c).ne') he
  have := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  rw [← cornerRead_cornerCoords π u, ← cornerRead_cornerCoords π v]
  exact congrArg (cornerRead π) this

/-- In a 3-manifold the injective image of an open set of coordinates is open. -/
theorem isOpen_image_of_chart {X : Type} [TopologicalSpace X]
    (hX : TopManifold.IsClosedManifold 3 X) {D : Set Coords} {f : Coords → X}
    (hf : ContinuousOn f D) (hinj : InjOn f D) : ∀ U ⊆ D, IsOpen U → IsOpen (f '' U) := by
  have := hX.chartedSpace
  intro U hUD hU
  have h := Brouwer.isOpenMap_of_continuous_of_injective (E := Coords)
    (F := EuclideanSpace ℝ (Fin 3)) (H := EuclideanSpace ℝ (Fin 3)) (ι := id) (by simp)
    continuous_id Function.injective_id
    (fun p : U =>
      have : Nonempty U := ⟨p⟩
      ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph, by simp⟩)
    (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) (g := fun u : U => f u)
    (continuousOn_iff_continuous_domRestrict.1 (hf.mono hUD))
    fun u v e => Subtype.ext (hinj (hUD u.2) (hUD v.2) e)
  have h2 := h.isOpen_range
  rwa [show range (fun u : U => f u) = f '' U by ext; simp] at h2

/-- The classes in the chart of an open tetrahedron after a change of the order. -/
theorem hasSimplexClass_change {t : τ} {π π' : Perm (Fin 4)} {E : Set Coords}
    (hE : E ⊆ openCornerSimplex) {f : Coords → g.space} (hf : ∀ u ∈ E, f u = cornerChart g t π u)
    {hg : ContinuousOn f E} {x : g.space} {s : ZMod 2}
    {κ : homologyAlong ℤ ({x} : Set g.space) 3} (h : HasSimplexClass hg x (signOrientation s) κ) :
    HasSimplexClass ((continuousOn_cornerChart g t π').mono openCornerSimplex_subset) x
      (signOrientation (s + signBit (π⁻¹ * π'))) κ := by
  rw [← map_signOrientation _ _ s (det_cornerEquiv (π⁻¹ * π'))]
  have hmem : ∀ v ∈ E, cornerRead π' (cornerCoords π v) ∈ openCornerSimplex := fun v hv =>
    ⟨fun j => cornerCoords_pos (hE hv) _, by
      have h1 := sum_cornerCoords π v
      rw [← Equiv.sum_comp π' (cornerCoords π v), Fin.sum_univ_succ] at h1
      have := cornerCoords_pos (π := π) (hE hv) (π' 0)
      show ∑ j, cornerRead π' (cornerCoords π v) j < 1
      simp only [cornerRead]
      linarith⟩
  have hrw : ∀ v, cornerEquiv (π⁻¹ * π') v + cornerRead π' (cornerCoords π 0) =
      cornerRead π' (cornerCoords π v) := fun v => by
    rw [cornerRead_cornerCoords_eq π π' v]; simp [cornerEquiv]
  refine hasSimplexClass_comp _ (cornerRead π' (cornerCoords π 0)) (fun v hv => ?_)
    (fun v hv => ?_) h
  · rw [hrw]; exact hmem v hv
  · rw [hrw, hf v hv, cornerChart_eq g t π (openCornerSimplex_subset (hE hv)),
      cornerChart_eq g t π' (openCornerSimplex_subset (hmem v hv))]
    refine congrArg (fun p => Quot.mk g.Glued (⟨t, p⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)))
      (Subtype.ext ?_)
    exact (cornerCoords_cornerRead π' (sum_cornerCoords π v)).symm

variable {g}

/-- The reflection as an automorphism. -/
def faceFlipEquiv : Coords ≃ₗ[ℝ] Coords :=
  LinearMap.equivOfIsUnitDet (f := faceFlipLinear) (by rw [det_faceFlipLinear]; simp)

/-- A point of the near half inside its tetrahedron, and one of the far half. -/
theorem exists_mem_bipyramid_near_far :
    (∃ u ∈ bipyramid, ∑ j, u j < 1) ∧ ∃ u ∈ bipyramid, 1 < ∑ j, u j := by
  refine ⟨⟨fun _ => 3 / 10, fun j => ?_, ?_⟩, fun _ => 35 / 100, fun j => ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_three]

/-- **An orientation gives coherent signs.** -/
theorem exists_isSigning (hM : TopManifold.IsClosedManifold 3 g.space)
    {μ : ∀ x : g.space, homologyAlong ℤ ({x} : Set g.space) 3}
    (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hμ : IsLocallyConsistent ℤ 3 μ) :
    ∃ ε, IsSigning g ε := by
  classical
  have := hM.chartedSpace
  have := hM.t2Space
  have hchart : ∀ x : g.space,
      ∃ e : OpenPartialHomeomorph g.space (EuclideanSpace ℝ (Fin 3)), x ∈ e.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have hF : finrank ℝ Coords = 3 := by simp
  have hsigned : ∀ {D : Set Coords} {f : Coords → g.space} (hD : IsOpen D), IsPreconnected D →
      InjOn f D → ∀ hf : ContinuousOn f D,
      ∃ s : ZMod 2, ∀ u ∈ D, HasSimplexClass hf (f u) (signOrientation s) (μ (f u)) := by
    intro D f hD hc hi hf
    rcases exists_sign_hasSimplexClass (hg := hf) hF hD hc hi (isOpen_image_of_chart hM hf hi)
      hchart hgen hμ (signOrientation 0) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, by rwa [show (1 : ZMod 2) = 0 + 1 from rfl, signOrientation_add_one]⟩
  -- the sign of each tetrahedron
  choose ε hε using fun t : τ => hsigned isOpen_openCornerSimplex
    convex_openCornerSimplex.isPreconnected (injOn_cornerChart g t 1)
    ((continuousOn_cornerChart g t 1).mono openCornerSimplex_subset)
  -- signs read at a point of a tetrahedron
  have hread : ∀ (t : τ) {E : Set Coords} (f : Coords → g.space) (hf : ContinuousOn f E)
      (π : Perm (Fin 4)), E ⊆ openCornerSimplex → (∀ u ∈ E, f u = cornerChart g t π u) →
      ∀ u ∈ E, ∀ s, HasSimplexClass hf (f u) (signOrientation s) (μ (f u)) →
        ε t = s + signBit π := by
    intro t E f hf π hE hfe u hu s h
    have h' := hasSimplexClass_change g (π' := 1) hE hfe h
    rw [mul_one, signBit_inv] at h'
    have hv : cornerRead 1 (cornerCoords π u) ∈ openCornerSimplex :=
      ⟨fun j => cornerCoords_pos (hE hu) _, by
        have h1 := sum_cornerCoords π u
        rw [Fin.sum_univ_succ] at h1
        have := cornerCoords_pos (π := π) (hE hu) 0
        show ∑ j : Fin 3, cornerRead 1 (cornerCoords π u) j < 1
        simp only [cornerRead, Perm.coe_one, id_eq]
        linarith⟩
    have hfu : cornerChart g t 1 (cornerRead 1 (cornerCoords π u)) = f u := by
      rw [hfe u hu, cornerChart_eq g t π (openCornerSimplex_subset (hE hu)),
        cornerChart_eq g t 1 (openCornerSimplex_subset hv)]
      exact congrArg (fun p => Quot.mk g.Glued (⟨t, p⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)))
        (Subtype.ext (cornerCoords_cornerRead 1 (sum_cornerCoords π u)))
    have h2 := hε t _ hv
    rw [hfu] at h2
    by_contra hne
    have he : ε t = s + signBit π + 1 :=
      (by decide : ∀ a b : ZMod 2, a ≠ b → a = b + 1) _ _ hne
    rw [he, signOrientation_add_one] at h2
    exact ne_neg_of_span_eq_top hchart (hgen _) (h2.unique
      (h'.neg hF (by norm_num) isOpen_openCornerSimplex (injOn_cornerChart g t 1))
      isOpen_openCornerSimplex (injOn_cornerChart g t 1))
  refine ⟨ε, fun ⟨t, a⟩ => ?_⟩
  set π : Perm (Fin 4) := swap 0 a
  have hπ : π 0 = a := swap_apply_left 0 a
  obtain ⟨s, hs⟩ := hsigned isOpen_bipyramid convex_bipyramid.isPreconnected
    (injOn_faceChart g t π) (continuousOn_faceChart g t π)
  obtain ⟨⟨u, hu, hu1⟩, v, hv, hv1⟩ := exists_mem_bipyramid_near_far
  -- near half
  let N : Set Coords := bipyramid ∩ {w | ∑ j, w j < 1}
  have hNsub : N ⊆ openCornerSimplex := fun w hw => ⟨pos_of_mem_bipyramid hw.1, hw.2⟩
  have hN : ε t = s + signBit π := by
    refine hread t _ ((continuousOn_faceChart g t π).mono inter_subset_left) π hNsub
      (fun w hw => by rw [faceChart, if_pos (le_of_lt hw.2)]) u ⟨hu, hu1⟩ s ?_
    obtain ⟨κ, hκ, hcl⟩ := exists_hasSimplexClass
      (hg := (continuousOn_faceChart g t π).mono (inter_subset_left : N ⊆ bipyramid)) hF
      (by norm_num) (isOpen_bipyramid.inter (isOpen_lt (by fun_prop) continuous_const))
      ((injOn_faceChart g t π).mono inter_subset_left)
      (fun U hU => isOpen_image_of_chart hM (continuousOn_faceChart g t π)
        (injOn_faceChart g t π) U (hU.trans inter_subset_left))
      (⟨hu, hu1⟩ : u ∈ N) (signOrientation s)
    have h2 := hasSimplexClass_comp (hg := continuousOn_faceChart g t π)
      (LinearEquiv.refl ℝ Coords) 0 (fun w hw => by simpa using hw.1) (fun w hw => by simp) hcl
    rw [Orientation.map_refl] at h2
    rwa [h2.unique (hs u hu) isOpen_bipyramid (injOn_faceChart g t π)] at hcl
  -- far half, read after the reflection
  set σ := g.vertexMap (t, π 0)
  let E : Set Coords := openCornerSimplex ∩ faceFlip ⁻¹' (bipyramid ∩ {w | 1 < ∑ j, w j})
  have hfar : faceFlip v ∈ E := by
    refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
    · have := (hv j).2
      simp only [faceFlip]
      linarith
    · show ∑ j, faceFlip v j < 1
      rw [sum_faceFlip]; linarith
    · simp only [mem_preimage, faceFlip_faceFlip]
      exact ⟨hv, hv1⟩
  have hEopen : IsOpen E := isOpen_openCornerSimplex.inter (continuous_faceFlip.isOpen_preimage _
    (isOpen_bipyramid.inter (isOpen_lt continuous_const (by fun_prop))))
  have hfE : ∀ w ∈ E,
      faceChart g t π (faceFlip w) = cornerChart g (g.partner (t, π 0)).1 (σ * π) w := by
    intro w hw
    rw [faceChart, if_neg (not_le.2 (show 1 < ∑ j, faceFlip w j from hw.2.2)), faceFlip_faceFlip]
  have hcE : ContinuousOn (fun w => faceChart g t π (faceFlip w)) E :=
    (continuousOn_faceChart g t π).comp continuous_faceFlip.continuousOn fun w hw => hw.2.1
  have hiE : InjOn (fun w => faceChart g t π (faceFlip w)) E := fun a ha b hb e => by
    have := injOn_faceChart g t π ha.2.1 hb.2.1 e
    rw [← faceFlip_faceFlip a, ← faceFlip_faceFlip b, this]
  have hF' : ε (g.partner (t, π 0)).1 = s + 1 + signBit (σ * π) := by
    refine hread _ _ hcE (σ * π) inter_subset_left hfE (faceFlip v) hfar (s + 1) ?_
    obtain ⟨κ, hκ, hcl⟩ := exists_hasSimplexClass (hg := hcE) hF (by norm_num) hEopen hiE
      (isOpen_image_of_chart hM hcE hiE) hfar (signOrientation (s + 1))
    have hflip : ∀ w, faceFlipEquiv w + faceFlip 0 = faceFlip w := fun w => by
      rw [faceFlip_eq w]; simp [faceFlipEquiv]
    have h2 := hasSimplexClass_comp (hg := continuousOn_faceChart g t π) faceFlipEquiv
      (faceFlip 0) (fun w hw => by rw [hflip]; exact hw.2.1) (fun w hw => by simp only [hflip]) hcl
    rw [map_signOrientation _ 1 _ (by
        rw [show (faceFlipEquiv : Coords →ₗ[ℝ] Coords) = faceFlipLinear by
          ext1; simp [faceFlipEquiv], det_faceFlipLinear, if_neg one_ne_zero]),
      show s + 1 + 1 = s by rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]] at h2
    have h3 := hs (faceFlip (faceFlip v)) (by rw [faceFlip_faceFlip]; exact hv)
    rwa [h2.unique h3 isOpen_bipyramid (injOn_faceChart g t π)] at hcl
  rw [hπ] at hF'
  rw [hF', hN, signBit_mul]
  have key : ∀ a b c : ZMod 2, a + 1 + (b + c) = a + c + (b + 1) := by decide
  rw [key]
  simp only [σ, hπ, signBit]
  split_ifs <;> rfl

/-- An orientation of the glued space gives coherent signs. -/
theorem exists_isSigning_of_orientation (hM : TopManifold.IsClosedManifold 3 g.space)
    (hO : Nonempty (TopManifold.Orientation 3 g.space)) : ∃ ε, IsSigning g ε :=
  let ⟨_, hgen, hμ⟩ := (nonempty_orientation_iff hM).1 hO
  exists_isSigning hM hgen hμ

/-- A connected closed manifold with trivial first homology has coherent signs. -/
theorem exists_isSigning_of_subsingleton_homology [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (h1 : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of g.space))) :
    ∃ ε, IsSigning g ε :=
  let ⟨_, hgen, hμ⟩ := exists_isLocallyConsistent_of_subsingleton_homology hM h1
  exists_isSigning hM hgen hμ

end NormalSurfaces
