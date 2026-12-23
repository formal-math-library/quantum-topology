/-
The orientations of the 3-sphere seen on the two tetrahedra of the doubled tetrahedron.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.TopManifold.ROrientation
import Canon.Lemmas.SpineCalculus.DoubledSphere
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Orientations of the doubled tetrahedron

The tetrahedron `true` of the doubled tetrahedron is homotopic, away from its barycentre, to
`frameSimplex`, the affine tetrahedron around `0` carried over by the stereographic projection, so
the two have one class at the south pole. The difference of the two tetrahedra is a cycle, so an
orientation that is this class at the south pole is at the north pole the negative of the class of
the tetrahedron `false`. Exchanging two vertices, and the mirror of the sphere, change the sign.
-/

noncomputable section

open AlgebraicTopology Set TuraevViro QuantumHyperbolic
open scoped Manifold

namespace SpineCalculus.DoubledSphere

/-- The map to the sphere of a tetrahedron, as a singular simplex. -/
def cell (t : Bool) : C(stdSimplex ℝ (Fin 4), S3) := ⟨toSphere t, continuous_toSphere t⟩

/-- The south pole. -/
abbrev south : S3 := Knot.stereoInv 0

/-- The vertices of the affine tetrahedron around `0`. -/
def frame : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[-1, -1, -1], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]

/-- The affine tetrahedron around `0` in coordinates. -/
theorem affine_frame (x : stdSimplex ℝ (Fin 4)) :
    SingularSimplex.affine frame x = !₂[x.1 1 - x.1 0, x.1 2 - x.1 0, x.1 3 - x.1 0] := by
  rw [SingularSimplex.affine_apply]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_four, frame] <;> exact neg_add_eq_sub _ _

/-- The barycentre has all coordinates one quarter. -/
theorem barycenter_val (i : Fin 4) :
    (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 i = 1 / 4 := by
  simp [stdSimplex.barycenter]

/-- Only the barycentre goes to `0`. -/
theorem affine_frame_eq_zero_iff (x : stdSimplex ℝ (Fin 4)) :
    SingularSimplex.affine frame x = 0 ↔ x = stdSimplex.barycenter := by
  rw [affine_frame]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hs := x.2.2
    rw [Fin.sum_univ_four] at hs
    simp at h0 h1 h2
    refine Subtype.ext (funext fun i => ?_)
    rw [barycenter_val]
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    ext i
    fin_cases i <;> simp

/-- A point with a zero coordinate is not the barycentre. -/
theorem ne_barycenter {x : stdSimplex ℝ (Fin 4)} (h : ∃ i, x i = 0) :
    x ≠ stdSimplex.barycenter := by
  rintro rfl
  obtain ⟨i, hi⟩ := h
  have := barycenter_val i
  change (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 i = 0 at hi
  linarith

/-- The barycentre of the tetrahedron `true` is the south pole. -/
theorem toSphere_true_barycenter : toSphere true stdSimplex.barycenter = south := by
  refine Subtype.ext ?_
  have e : vec true (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 =
      (4 : ℝ)⁻¹ • !₂[0, 0, 0, -1] := by
    ext i
    fin_cases i <;> simp [vec, sign, least]
  have hn : ‖(!₂[0, 0, 0, -1] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_four]
  rw [Knot.stereoInv_zero]
  simp only [toSphere, e, norm_smul, hn]
  norm_num [smul_smul]

/-- The barycentre of the tetrahedron `false` is not the south pole. -/
theorem toSphere_false_barycenter_ne_south : toSphere false stdSimplex.barycenter ≠ south := by
  intro h
  rw [← toSphere_true_barycenter] at h
  obtain ⟨-, ht⟩ := eq_of_toSphere_eq h
  exact ne_barycenter (ht.resolve_left (by decide)) rfl

/-- Only the barycentre of the tetrahedron `true` is at the south pole. -/
theorem toSphere_true_eq_south_iff (x : stdSimplex ℝ (Fin 4)) :
    toSphere true x = south ↔ x = stdSimplex.barycenter := by
  rw [← toSphere_true_barycenter]
  exact ⟨fun h => (eq_of_toSphere_eq h).1, congrArg _⟩

/-- The tetrahedron `false` misses the south pole. -/
theorem toSphere_false_ne_south (x : stdSimplex ℝ (Fin 4)) : toSphere false x ≠ south := fun h => by
  obtain rfl := (eq_of_toSphere_eq (h.trans toSphere_true_barycenter.symm)).1
  exact toSphere_false_barycenter_ne_south h

/-- The denominator of the stereographic projection of a point of the tetrahedron `true`. -/
def denom (x : stdSimplex ℝ (Fin 4)) : ℝ := ‖vec true x.1‖ + least x.1

/-- The denominator of the projection is positive. -/
theorem denom_pos (x : stdSimplex ℝ (Fin 4)) : 0 < denom x := by
  obtain ⟨a, ha⟩ := exists_least_eq x.1
  have := x.2.1 a
  have := norm_pos_iff.2 (vec_ne_zero true x.2)
  simp only [denom]
  linarith

/-- The denominator is continuous. -/
theorem continuous_denom : Continuous denom := by
  refine (continuous_norm.comp ?_).add (continuous_least.comp continuous_subtype_val)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : ∀ j : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  fin_cases i
  exacts [(h 1).sub (h 0), (h 2).sub (h 0), (h 3).sub (h 0),
    continuous_const.mul (continuous_least.comp continuous_subtype_val)]

/-- The tetrahedron `true` is the affine one, rescaled and carried to the sphere. -/
theorem stereoInv_smul_eq_toSphere (x : stdSimplex ℝ (Fin 4)) :
    Knot.stereoInv ((denom x)⁻¹ • SingularSimplex.affine frame x) = toSphere true x := by
  have hn := norm_pos_iff.2 (vec_ne_zero true x.2)
  have hd := denom_pos x
  have hy : ‖(toSphere true x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (toSphere true x).2
  have h3 : (toSphere true x : EuclideanSpace ℝ (Fin 4)) 3 = -least x.1 / ‖vec true x.1‖ := by
    simp [toSphere, vec, sign]; ring
  have hne : (toSphere true x : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
    rw [h3, ne_eq, div_eq_one_iff_eq hn.ne']
    simp only [denom] at hd
    intro h; linarith
  refine Subtype.ext ((congrArg (fun v => (Knot.stereoInv v : EuclideanSpace ℝ (Fin 4))) ?_).trans
    (Knot.stereoInv_stereoProj hy hne))
  have h1 : 1 - (toSphere true x : EuclideanSpace ℝ (Fin 4)) 3 = denom x / ‖vec true x.1‖ := by
    rw [h3, denom]; field_simp; ring
  rw [Knot.stereoProj, h1, inv_div, affine_frame]
  simp only [toSphere]
  ext i
  fin_cases i <;> simp [vec] <;> field_simp <;> rw [mul_div_cancel_right₀ _ (by exact hn.ne')]

/-- The affine tetrahedron around `0`, carried to the sphere. -/
def frameSimplex : C(stdSimplex ℝ (Fin 4), S3) :=
  (⟨Knot.stereoInv, Knot.isOpenEmbedding_stereoInv.continuous⟩ :
    C(EuclideanSpace ℝ (Fin 3), S3)).comp (SingularSimplex.affine frame)

/-- The orientation is at the south pole the class of `frameSimplex`. -/
def AgreesAtSouth (μ : TopManifold.ROrientation ℤ 3 S3) : Prop :=
  relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex =
    (μ.toFun south).val

/-- The straight homotopy from `frameSimplex` to the tetrahedron `true`. -/
def homotopy : C(stdSimplex ℝ (Fin 4) × unitInterval, S3) where
  toFun p := Knot.stereoInv
    (((1 - (p.2 : ℝ)) + (p.2 : ℝ) * (denom p.1)⁻¹) • SingularSimplex.affine frame p.1)
  continuous_toFun := by
    have ht : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine Knot.contMDiff_stereoInv.continuous.comp ((((continuous_const.sub ht).add
      (ht.mul ((continuous_denom.comp continuous_fst).inv₀ fun p => (denom_pos p.1).ne'))).smul
      ((SingularSimplex.affine frame).continuous.comp continuous_fst)))

/-- The values of `frameSimplex`. -/
theorem frameSimplex_eq (x : stdSimplex ℝ (Fin 4)) :
    frameSimplex x = Knot.stereoInv (SingularSimplex.affine frame x) :=
  rfl

/-- The homotopy is at the south pole only at the barycentre. -/
theorem homotopy_eq_south_iff (x : stdSimplex ℝ (Fin 4)) (t : unitInterval) :
    homotopy (x, t) = south ↔ x = stdSimplex.barycenter := by
  have h : 0 < (1 - (t : ℝ)) + (t : ℝ) * (denom x)⁻¹ := by
    rcases t.2.2.eq_or_lt with ht | ht
    · rw [ht]; simpa using denom_pos x
    · have := mul_nonneg t.2.1 (inv_nonneg.2 (denom_pos x).le)
      linarith
  change Knot.stereoInv _ = Knot.stereoInv 0 ↔ _
  rw [Knot.stereoInv_injective.eq_iff, smul_eq_zero, affine_frame_eq_zero_iff]
  simp [h.ne']

/-- The class at `south` of a simplex which meets it only at the barycentre is the image of the
class of the tautological simplex. -/
theorem map_tautological (f : C(stdSimplex ℝ (Fin 4), S3))
    (hf : MapsTo f ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4))) ({south}ᶜ : Set S3)) :
    (relativeHomology.map ℤ f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf 3).hom
      (relativeHomology.ofSimplex ℤ univ ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
        (subset_univ _) 3 (ContinuousMap.id _)) =
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 f :=
  relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 f (subset_univ _) (mapsTo_univ _ _) hf
    (ContinuousMap.id _) (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _)
      fun i x => ne_barycenter ⟨i, stdFace_apply_self i x⟩)

/-- The class of the tetrahedron `true` at the south pole is the class of `frameSimplex`. -/
theorem ofSimplex_cell_true :
    relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 (cell true) =
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex := by
  have h0 : ∀ x, homotopy (x, 0) = frameSimplex x := fun x => by
    rw [frameSimplex_eq]
    simp [homotopy]
  have h1 : ∀ x, homotopy (x, 1) = cell true x := fun x => by
    simpa [homotopy, cell] using stereoInv_smul_eq_toSphere x
  have hH : ∀ x ∈ ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4))), ∀ t,
      homotopy (x, t) ∈ ({south}ᶜ : Set S3) := fun x hx t h =>
    hx ((homotopy_eq_south_iff x t).1 h)
  have hf : MapsTo frameSimplex ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
      ({south}ᶜ : Set S3) := fun x hx => h0 x ▸ hH x hx 0
  have hg : MapsTo (cell true) ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
      ({south}ᶜ : Set S3) := fun x hx => h1 x ▸ hH x hx 1
  rw [← map_tautological _ hf, ← map_tautological _ hg,
    relativeHomology.map_eq_of_homotopy ℤ hf hg homotopy h0 h1 hH 3]

/-- The affine frame is a basis. -/
theorem linearIndependent_frame :
    LinearIndependent ℝ fun i : Fin 3 => frame i.succ - frame 0 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have e := fun j : Fin 3 => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) hg
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp [Fin.sum_univ_three, frame] at e0 e1 e2
  fin_cases i <;> simp <;> linarith

/-- Over a ring whose units are `± 1` a free generator of a module is every generator up to sign
and differs from its negative. -/
theorem sign_of_generators {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] {g : H}
    (hunit : ∀ r s : R, r * s = 1 → r = 1 ∨ r = -1) (h2 : (-1 : R) ≠ 1)
    (hg : Function.Bijective fun r : R => r • g) :
    (∀ μ : H, Submodule.span R {μ} = ⊤ → g = μ ∨ g = -μ) ∧ -g ≠ g := by
  refine ⟨fun μ hμ => ?_, neg_ne_self_of_bijective_smul hg h2⟩
  obtain ⟨r, hr⟩ := hg.2 μ
  simp only at hr
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1
    (hμ ▸ Submodule.mem_top : g ∈ Submodule.span R {μ})
  have hrs : s * r = 1 := hg.1 (by simp only [mul_smul, hr, hs, one_smul])
  rcases hunit s r hrs with rfl | rfl
  · exact Or.inl (hs.symm.trans (one_smul _ _))
  · exact Or.inr (hs.symm.trans ((neg_smul _ _).trans (congrArg _ (one_smul _ _))))

/-- `frameSimplex` generates the local homology at the south pole. -/
theorem frameSimplex_spec :
    (∀ μ : TopManifold.ROrientation ℤ 3 S3,
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex =
        (μ.toFun south).val ∨
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex =
        -(μ.toFun south).val) ∧
    -relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex ≠
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex := by
  let w := basisOfLinearIndependentOfCardEqFinrank linearIndependent_frame (by simp)
  have hw : ∀ i, w i = frame i.succ - frame 0 :=
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  have hz : (0 : EuclideanSpace ℝ (Fin 3)) ∈ openSimplex frame :=
    ⟨stdSimplex.barycenter, fun k => by
      change 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 k
      rw [barycenter_val]; norm_num, (affine_frame_eq_zero_iff _).2 rfl⟩
  have hgen := relativeHomology.bijective_smul_ofSimplex_affine ℤ frame w hw hz
  have hb := homologyAlong.bijective_map ℤ Knot.stereoInv Knot.isOpenEmbedding_stereoInv 0 3
  have h := (bijective_smul_apply_iff _ hb _).2 hgen
  have hm := relativeHomology.map_ofSimplex ℤ (subset_univ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
    3 (⟨Knot.stereoInv, Knot.isOpenEmbedding_stereoInv.continuous⟩ :
      C(EuclideanSpace ℝ (Fin 3), S3)) (subset_univ ({south}ᶜ : Set S3)) (mapsTo_univ _ _)
    (fun _ hy h => hy (Knot.isOpenEmbedding_stereoInv.injective h))
    (SingularSimplex.affine frame) (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) _ 2 _
      (fun _ => mem_univ _)
      fun i x h => ne_barycenter ⟨i, stdFace_apply_self i x⟩ ((affine_frame_eq_zero_iff _).1 h))
  obtain ⟨h1, h2⟩ := sign_of_generators (R := ℤ)
    (fun _ _ => Int.eq_one_or_neg_one_of_mul_eq_one) (by decide) h
  have e := hm.trans (congrArg
    (relativeHomology.ofSimplex ℤ (univ : Set S3) ({south}ᶜ : Set S3) (subset_univ _) 3)
    (ContinuousMap.ext fun x => (frameSimplex_eq x).symm :
      (⟨Knot.stereoInv, Knot.isOpenEmbedding_stereoInv.continuous⟩ :
        C(EuclideanSpace ℝ (Fin 3), S3)).comp (SingularSimplex.affine frame) = frameSimplex))
  rw [← e]
  exact ⟨fun μ => h1 _ (μ.toFun south).span_eq_top, h2⟩

/-- An orientation agrees with the frame at the south pole or its negative does. -/
theorem agrees_or_neg (μ : TopManifold.ROrientation ℤ 3 S3) :
    AgreesAtSouth μ ∨
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex =
        -(μ.toFun south).val :=
  frameSimplex_spec.1 μ

/-- An orientation that does not agree at the south pole has the negative class there. -/
theorem not_agrees_iff (μ : TopManifold.ROrientation ℤ 3 S3) :
    ¬ AgreesAtSouth μ ↔
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex =
        -(μ.toFun south).val := by
  refine ⟨(agrees_or_neg μ).resolve_left, fun h h' => frameSimplex_spec.2 ?_⟩
  exact (neg_eq_iff_eq_neg.2 h).trans h'.symm

/-- The two tetrahedra agree on the boundary. -/
theorem toSphere_eq_of_zero (x : stdSimplex ℝ (Fin 4)) {i : Fin 4} (h : x i = 0) :
    toSphere true x = toSphere false x :=
  toSphere_eq_of_mem_face true false x (a := i) h

/-- The chain `cell true - cell false`, as a chain modulo `∅`. -/
def doubledChain (B : Set S3) :
    (relativeChainComplex ℤ (univ : Set S3) B (subset_univ _)).X 3 :=
  ((toRelativeChainComplex ℤ (univ : Set S3) B (subset_univ _)).f 3).hom
    (singularChainComplexB.ofSimplex ℤ 3 (corestrict (cell true) univ fun _ => mem_univ _) -
      singularChainComplexB.ofSimplex ℤ 3 (corestrict (cell false) univ fun _ => mem_univ _))

/-- The difference of the two tetrahedra is a cycle. -/
theorem isCycle_doubledChain (B : Set S3) :
    IsCycle ℤ (relativeChainComplex ℤ (univ : Set S3) B (subset_univ _)) 3 (doubledChain B) := by
  refine isCycle_map_of_map_eq_d ℤ (S := pairShortComplex ℤ univ B (subset_univ _)) 2 _ 0 ?_
  refine (map_zero _).trans (Eq.symm ((map_sub _ _ _).trans (sub_eq_zero.2 ?_)))
  show ((singularChainComplexB ℤ (univ : Set S3)).d 3 2).hom _ =
    ((singularChainComplexB ℤ (univ : Set S3)).d 3 2).hom _
  rw [singularChainComplexB.d_ofSimplex, singularChainComplexB.d_ofSimplex]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  exact ContinuousMap.ext fun x => Subtype.ext
    (toSphere_eq_of_zero _ (stdFace_apply_self i x))

/-- The family of the restrictions of the class of `cell true - cell false`. -/
def fundamentalFamily (y : S3) : homologyAlong ℤ ({y} : Set S3) 3 :=
  (homologyAlong.restrict ℤ (subset_univ {y}) 3).hom
    (cycleClass ℤ (relativeChainComplex ℤ univ (univ : Set S3)ᶜ (subset_univ _)) 3
      (doubledChain (univ : Set S3)ᶜ))

/-- The family of its restrictions is locally consistent. -/
theorem isLocallyConsistent_fundamentalFamily :
    IsLocallyConsistent ℤ 3 fundamentalFamily :=
  fun _ => ⟨univ, isOpen_univ, mem_univ _, _, fun _ _ => rfl⟩

/-- The member at a point is the class of the cycle there. -/
theorem fundamentalFamily_eq (y : S3) : fundamentalFamily y =
    cycleClass ℤ (relativeChainComplex ℤ univ ({y} : Set S3)ᶜ (subset_univ _)) 3
      (doubledChain ({y} : Set S3)ᶜ) := by
  refine (relativeHomology.map_cycleClass ℤ (subset_univ _) 3 (ContinuousMap.id S3) (subset_univ _)
    (mapsTo_univ _ _) _ _ (isCycle_doubledChain _)).trans ?_
  simp only [doubledChain, map_sub, singularChainComplexB.map_ofSimplex]
  rfl

/-- A tetrahedron inside a set is zero relative to it. -/
theorem toRelative_cell_eq_zero (B : Set S3) (t : Bool) (h : ∀ x, toSphere t x ∈ B) :
    ((toRelativeChainComplex ℤ (univ : Set S3) B (subset_univ _)).f 3).hom
      (singularChainComplexB.ofSimplex ℤ 3 (corestrict (cell t) univ fun _ => mem_univ _)) = 0 := by
  rw [← inclusionChainMap_ofSimplex ℤ univ B (subset_univ _) 3 (cell t) h]
  exact toRelativeChainComplex_inclusionChainMap_apply ℤ _ _ _ 3 _

/-- At the south pole the family is the class of `frameSimplex`. -/
theorem fundamentalFamily_south : fundamentalFamily south =
    relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex := by
  rw [fundamentalFamily_eq, doubledChain, map_sub,
    toRelative_cell_eq_zero _ false toSphere_false_ne_south, sub_zero, ← ofSimplex_cell_true,
    relativeHomology.ofSimplex_of_mem ℤ univ _ (subset_univ _) 3 (cell true) fun _ => mem_univ _]

/-- The tetrahedron `true` misses the north pole. -/
theorem toSphere_true_ne_north (x : stdSimplex ℝ (Fin 4)) :
    toSphere true x ≠ toSphere false stdSimplex.barycenter := fun h => by
  obtain ⟨rfl, ht⟩ := eq_of_toSphere_eq h
  exact ne_barycenter (ht.resolve_left (by decide)) rfl

/-- At the north pole the family is the negative class of the tetrahedron `false`. -/
theorem fundamentalFamily_north : fundamentalFamily (toSphere false stdSimplex.barycenter) =
    -relativeHomology.ofSimplex ℤ univ ({toSphere false stdSimplex.barycenter}ᶜ : Set S3)
      (subset_univ _) 3 (cell false) := by
  rw [fundamentalFamily_eq, doubledChain, map_sub,
    toRelative_cell_eq_zero _ true toSphere_true_ne_north, zero_sub,
    relativeHomology.ofSimplex_of_mem ℤ univ _ (subset_univ _) 3 (cell false) fun _ => mem_univ _]
  refine cycleClass_neg ℤ 3 _ ?_
  exact isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _) fun i x h =>
    ne_barycenter ⟨i, stdFace_apply_self i x⟩ (eq_of_toSphere_eq h).1

/-- Each point of the sphere has a chart. -/
theorem exists_chart (x : S3) :
    ∃ e : OpenPartialHomeomorph S3 (EuclideanSpace ℝ (Fin 3)), x ∈ e.source :=
  ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩

/-- An orientation class is not its own negative. -/
theorem neg_val_ne (μ : TopManifold.ROrientation ℤ 3 S3) (x : S3) :
    -(μ.toFun x).val ≠ (μ.toFun x).val := by
  obtain ⟨e, he⟩ := exists_chart x
  exact TopManifold.LocalOrientation.neg_val_ne e he (μ.toFun x)

/-- At the north pole the class of the tetrahedron `false` is the orientation exactly when the
orientation does not agree with the frame at the south pole. -/
theorem cell_false_eq_iff (μ : TopManifold.ROrientation ℤ 3 S3) :
    relativeHomology.ofSimplex ℤ univ ({toSphere false stdSimplex.barycenter}ᶜ : Set S3)
        (subset_univ _) 3 (cell false) = (μ.toFun (toSphere false stdSimplex.barycenter)).val ↔
      ¬ AgreesAtSouth μ := by
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).isPreconnected
  have hμ : IsLocallyConsistent ℤ 3 fun x => (μ.toFun x).val := μ.isLocallyConsistent
  have hn := fundamentalFamily_north
  rcases agrees_or_neg μ with h | h
  · have hall := IsLocallyConsistent.eq_of_eq exists_chart hμ isLocallyConsistent_fundamentalFamily
      (x₀ := south) (h.symm.trans fundamentalFamily_south.symm)
      (toSphere false stdSimplex.barycenter)
    have e := hall.trans hn
    exact iff_of_false (fun hc => neg_val_ne μ _ (by rw [hc] at e; exact e.symm)) (not_not.2 h)
  · have hall := IsLocallyConsistent.eq_of_eq exists_chart hμ.neg
      isLocallyConsistent_fundamentalFamily (x₀ := south)
      (h.symm.trans fundamentalFamily_south.symm) (toSphere false stdSimplex.barycenter)
    exact iff_of_true (neg_injective (hall.trans hn)).symm ((not_agrees_iff μ).2 h)

/-- The exchange of the first two vertices of a tetrahedron. -/
def swapVertices : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) :=
  ⟨stdSimplex.map (Equiv.swap 0 1), stdSimplex.continuous_map _⟩

/-- Exchanging twice gives the point back. -/
theorem swapVertices_swapVertices (x : stdSimplex ℝ (Fin 4)) :
    swapVertices (swapVertices x) = x := by
  change stdSimplex.map _ (stdSimplex.map _ x) = x
  rw [stdSimplex.map_comp_apply, show (⇑(Equiv.swap (0 : Fin 4) 1) ∘ ⇑(Equiv.swap 0 1)) = id from
    funext fun a => Equiv.swap_apply_self 0 1 a, stdSimplex.map_id_apply]

/-- Permutations of the vertices fix the barycentre. -/
theorem map_barycenter (π : Equiv.Perm (Fin 4)) :
    stdSimplex.map π (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) = stdSimplex.barycenter := by
  refine Subtype.ext (funext fun i => ?_)
  rw [barycenter_val]
  change FunOnFinite.linearMap ℝ ℝ π (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 i = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single (π.symm i)]
  · exact barycenter_val _
  · intro b hb hne
    simp at hb
    exact absurd (by rw [← hb]; simp) hne
  · intro h; simp at h

/-- With its first two vertices exchanged the tetrahedron `true` has the opposite class. -/
theorem ofSimplex_cell_true_swap :
    relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3
        ((cell true).comp swapVertices) =
      -relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex := by
  let H : C(stdSimplex ℝ (Fin 4) × unitInterval, S3) :=
    ⟨fun p => homotopy (swapVertices p.1, p.2),
      homotopy.continuous.comp
        ((swapVertices.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hH : ∀ x ∈ ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4))), ∀ t,
      H (x, t) ∈ ({south}ᶜ : Set S3) := fun x hx t h => hx (by
    have e : swapVertices x = stdSimplex.barycenter := (homotopy_eq_south_iff _ t).1 h
    rw [Set.mem_singleton_iff, ← swapVertices_swapVertices x, e]
    exact map_barycenter _)
  have h0 : ∀ x, H (x, 0) = frameSimplex.comp swapVertices x := fun x => by
    simp [H, homotopy, frameSimplex_eq]
  have h1 : ∀ x, H (x, 1) = (cell true).comp swapVertices x := fun x => by
    simpa [H, homotopy, cell] using stereoInv_smul_eq_toSphere (swapVertices x)
  have hf : MapsTo (frameSimplex.comp swapVertices)
      ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4))) ({south}ᶜ : Set S3) :=
    fun x hx => h0 x ▸ hH x hx 0
  have hg : MapsTo ((cell true).comp swapVertices)
      ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4))) ({south}ᶜ : Set S3) :=
    fun x hx => h1 x ▸ hH x hx 1
  rw [← map_tautological _ hg, ← relativeHomology.map_eq_of_homotopy ℤ hf hg H h0 h1 hH 3,
    map_tautological _ hf]
  let st : C(EuclideanSpace ℝ (Fin 3), S3) :=
    ⟨Knot.stereoInv, Knot.isOpenEmbedding_stereoInv.continuous⟩
  have hst : MapsTo st ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ({south}ᶜ : Set S3) :=
    fun _ hy h => hy (Knot.isOpenEmbedding_stereoInv.injective h)
  have hm : ∀ a : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (∀ (i : Fin 4) x, SingularSimplex.affine a (stdFace i x) ≠ 0) →
      (relativeHomology.map ℤ st (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hst 3).hom
        (relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) (subset_univ _) 3
          (SingularSimplex.affine a)) =
        relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3
          (st.comp (SingularSimplex.affine a)) := fun a ha =>
    relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 st (subset_univ _) (mapsTo_univ _ _) hst _
      (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _) ha)
  have hne : ∀ (i : Fin 4) x, SingularSimplex.affine frame (stdFace i x) ≠ 0 := fun i x h =>
    ne_barycenter ⟨i, stdFace_apply_self i x⟩ ((affine_frame_eq_zero_iff _).1 h)
  have hne' : ∀ (i : Fin 4) x,
      SingularSimplex.affine (frame ∘ Equiv.swap 0 1) (stdFace i x) ≠ 0 := fun i x h => by
    rw [← SingularSimplex.affine_map] at h
    have e := (affine_frame_eq_zero_iff _).1 h
    have e' := congrArg swapVertices e
    rw [show stdSimplex.map _ (stdFace i x) = swapVertices (stdFace i x) from rfl,
      swapVertices_swapVertices, show swapVertices stdSimplex.barycenter = _ from map_barycenter _]
      at e'
    exact ne_barycenter ⟨i, stdFace_apply_self i x⟩ e'
  have es : frameSimplex.comp swapVertices =
      st.comp (SingularSimplex.affine (frame ∘ Equiv.swap 0 1)) := ContinuousMap.ext fun x => by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, frameSimplex_eq,
      ← SingularSimplex.affine_map]
    rfl
  rw [es, ← hm _ hne', show frameSimplex = st.comp (SingularSimplex.affine frame) from
    ContinuousMap.ext frameSimplex_eq, ← hm _ hne, ← map_neg]
  refine congrArg _ (relativeHomology.ofSimplex_affine_swap ℤ frame fun j v hv t h => ?_)
  let w := basisOfLinearIndependentOfCardEqFinrank linearIndependent_frame (by simp)
  refine affine_notMem_openSimplex_of_forall_ne frame w
    (fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i) j v hv t ?_
  rw [show SingularSimplex.affine v t = 0 from h]
  exact ⟨stdSimplex.barycenter, fun k => by
    change 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 k
    rw [barycenter_val]; norm_num, (affine_frame_eq_zero_iff _).2 rfl⟩

/-- The reflection `v₃ ↦ -v₃` of the sphere, which exchanges the two tetrahedra. -/
def flip : C(S3, S3) where
  toFun p := ⟨!₂[p.1 0, p.1 1, p.1 2, -p.1 3], by
    rw [mem_sphere_zero_iff_norm]
    refine Eq.trans ?_ (mem_sphere_zero_iff_norm.1 p.2)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_four]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h : ∀ j : Fin 4, Continuous fun p : S3 => p.1 j := fun j =>
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
    fin_cases i
    exacts [h 0, h 1, h 2, (h 3).neg]

/-- The reflection is an involution. -/
theorem flip_flip (p : S3) : flip (flip p) = p := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [flip]

/-- The reflection carries the tetrahedron `true` to `false`. -/
theorem flip_toSphere (x : stdSimplex ℝ (Fin 4)) : flip (toSphere true x) = toSphere false x := by
  have hn : ‖vec true x.1‖ = ‖vec false x.1‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_four, vec, sign]
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [flip, toSphere, hn] <;> simp [vec, sign]

/-- With its first two vertices exchanged the tetrahedron `false` has the opposite class. -/
theorem ofSimplex_cell_false_swap :
    relativeHomology.ofSimplex ℤ univ ({toSphere false stdSimplex.barycenter}ᶜ : Set S3)
        (subset_univ _) 3 ((cell false).comp swapVertices) =
      -relativeHomology.ofSimplex ℤ univ ({toSphere false stdSimplex.barycenter}ᶜ : Set S3)
        (subset_univ _) 3 (cell false) := by
  have hm : MapsTo flip ({south}ᶜ : Set S3)
      ({toSphere false stdSimplex.barycenter}ᶜ : Set S3) := fun y hy h => hy (by
    have h' : flip y = toSphere false stdSimplex.barycenter := h
    rw [← flip_toSphere, toSphere_true_barycenter] at h'
    rw [Set.mem_singleton_iff, ← flip_flip y, h', flip_flip])
  have hmap : ∀ s : C(stdSimplex ℝ (Fin 4), S3), (∀ (i : Fin 4) x, s (stdFace i x) ≠ south) →
      (relativeHomology.map ℤ flip (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm 3).hom
        (relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 s) =
        relativeHomology.ofSimplex ℤ univ ({toSphere false stdSimplex.barycenter}ᶜ : Set S3)
          (subset_univ _) 3 (flip.comp s) := fun s hs =>
    relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 flip (subset_univ _) (mapsTo_univ _ _) hm s
      (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _) hs)
  have e : flip.comp (cell true) = cell false := ContinuousMap.ext flip_toSphere
  have e' : flip.comp ((cell true).comp swapVertices) = (cell false).comp swapVertices :=
    ContinuousMap.ext fun x => flip_toSphere _
  rw [← e, ← hmap (cell true) fun i x h =>
      ne_barycenter ⟨i, stdFace_apply_self i x⟩ ((toSphere_true_eq_south_iff _).1 h),
    ← map_neg, show flip.comp (cell true) = cell false from e, ← e',
    ← hmap ((cell true).comp swapVertices) fun i x h => ne_barycenter ⟨i, stdFace_apply_self i x⟩
      (by
        have h' := (toSphere_true_eq_south_iff (swapVertices (stdFace i x))).1 h
        rw [← swapVertices_swapVertices (stdFace i x), h']
        exact map_barycenter _),
    ofSimplex_cell_true_swap, ofSimplex_cell_true]

/-- A reflection keeps the sphere. -/
theorem norm_reflect (p : S3) : ‖DoubleModels.reflect 4 (p : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  refine Eq.trans ?_ (mem_sphere_zero_iff_norm.1 p.2)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_four, DoubleModels.reflect]

/-- The reflection `v₀ ↦ -v₀` on the sphere. -/
def mirrorMap (p : S3) : S3 :=
  ⟨DoubleModels.reflect 4 p.1, mem_sphere_zero_iff_norm.2 (norm_reflect p)⟩

/-- The mirror is continuous. -/
theorem continuous_mirrorMap : Continuous mirrorMap :=
  Continuous.subtype_mk ((DoubleModels.continuous_reflect 4).comp continuous_subtype_val) _

/-- The mirror `v₀ ↦ -v₀` of the sphere. -/
def mirror : S3 ≃ₜ S3 where
  toFun := mirrorMap
  invFun := mirrorMap
  left_inv _ := Subtype.ext (DoubleModels.reflect_reflect 4 _)
  right_inv _ := Subtype.ext (DoubleModels.reflect_reflect 4 _)
  continuous_toFun := continuous_mirrorMap
  continuous_invFun := continuous_mirrorMap

/-- The mirror is the reflection of the stereographic coordinates. -/
theorem mirror_stereoInv (v : EuclideanSpace ℝ (Fin 3)) :
    mirror (Knot.stereoInv v) = Knot.stereoInv (DoubleModels.reflect 3 v) := by
  have hn : ‖DoubleModels.reflect 3 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three, Knot.norm_sq_eq_sum_three]
    simp [DoubleModels.reflect]
  refine Subtype.ext ?_
  change DoubleModels.reflect 4 (Knot.stereoInv v : EuclideanSpace ℝ (Fin 4)) = _
  rw [Knot.stereoInv_apply, Knot.stereoInv_apply, hn]
  ext i
  fin_cases i <;> simp [DoubleModels.reflect, neg_div]

/-- The mirror carries every orientation to its negative. -/
theorem map_mirror (μ : TopManifold.ROrientation ℤ 3 S3) (x : S3) :
    (homologyAlong.map ℤ mirror mirror.continuous mirror.injective x 3).hom (μ.toFun x).val =
      -(μ.toFun (mirror x)).val := by
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).isPreconnected
  have hμ : IsLocallyConsistent ℤ 3 fun x => (μ.toFun x).val := μ.isLocallyConsistent
  obtain ⟨κ, hκ⟩ := homologyAlong.exists_map_eq (R := ℤ) mirror mirror.isOpenEmbedding
    fun x => -(μ.toFun x).val
  have hκc := hμ.neg.of_map_eq mirror mirror.isOpenEmbedding hκ
  obtain ⟨ν, hν⟩ := μ.exists_map_eq Knot.stereoInv Knot.isOpenEmbedding_stereoInv
  have hoe : Topology.IsOpenEmbedding (mirror ∘ Knot.stereoInv) :=
    mirror.isOpenEmbedding.comp Knot.isOpenEmbedding_stereoInv
  have key : ∀ (f g : EuclideanSpace ℝ (Fin 3) → S3) (_ : f = g) (hf : Continuous f)
      (hfi : Function.Injective f) (hg : Continuous g) (hgi : Function.Injective g),
      (homologyAlong.map ℤ g hg hgi 0 3).hom (ν.toFun 0).val = -(μ.toFun (g 0)).val →
        (homologyAlong.map ℤ f hf hfi 0 3).hom (ν.toFun 0).val = -(μ.toFun (f 0)).val := by
    rintro f g rfl _ _ _ _ h
    exact h
  have h0 : (homologyAlong.map ℤ mirror mirror.continuous mirror.injective south 3).hom
      (μ.toFun south).val = -(μ.toFun (mirror south)).val := by
    rw [← hν 0, homologyAlong.map_map]
    refine key _ (Knot.stereoInv ∘ DoubleModels.reflect 3) (funext mirror_stereoInv) _ _
      (Knot.isOpenEmbedding_stereoInv.continuous.comp (DoubleModels.continuous_reflect 3))
      (Knot.isOpenEmbedding_stereoInv.injective.comp (reflect_injective 3)) ?_
    rw [← homologyAlong.map_map ℤ (DoubleModels.reflect 3) (DoubleModels.continuous_reflect 3)
      (reflect_injective 3) Knot.stereoInv Knot.isOpenEmbedding_stereoInv.continuous
      Knot.isOpenEmbedding_stereoInv.injective, ν.isLocallyConsistent.map_reflect, map_neg, hν]
    rfl
  have hs : κ south = (μ.toFun south).val :=
    (homologyAlong.bijective_map ℤ mirror mirror.isOpenEmbedding south 3).1
      ((hκ south).trans h0.symm)
  rw [show (μ.toFun x).val = κ x from
    (IsLocallyConsistent.eq_of_eq exists_chart hκc hμ hs x).symm]
  exact hκ x

/-- The three-sphere is orientable. -/
theorem nonempty_orientation : Nonempty (TopManifold.ROrientation ℤ 3 S3) := by
  have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3)
    (M := S3)).1 (Manifold.isOrientable_sphere 3)
  rwa [finrank_euclideanSpace_fin] at h

end SpineCalculus.DoubledSphere
