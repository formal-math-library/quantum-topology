/-
The sign of an open embedding of oriented manifolds.
-/
import Canon.Lemmas.Duality.OrientationSign
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Duality.Oriented.Reflection

/-!
# The sign of an open embedding

A map of oriented manifolds has sign `u` when it carries the first orientation to `u` times the
second.  An open embedding of a connected manifold has exactly one sign, signs multiply, and two
maps that agree on a nonempty open set have the same sign.  A reflection has the sign `-1`.

## Main definitions

* `LowDimensionalTopology.HasOrientationSign`.

## Main results

* `LowDimensionalTopology.exists_hasOrientationSign`: open embeddings of connected manifolds have signs.
* `LowDimensionalTopology.HasOrientationSign.eq`, `LowDimensionalTopology.HasOrientationSign.eq_of_eqOn`: uniqueness.
* `LowDimensionalTopology.hasOrientationSign_neg_of_det_neg`: reflections.
-/

open AlgebraicTopology Set Topology

namespace LowDimensionalTopology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}
  {O : singularChain X n → X → Prop} {P : singularChain Y n → Y → Prop}
  {Q : singularChain Z n → Z → Prop} {u v : ℤˣ}

/-- The map carries the first orientation to `u` times the second. -/
def HasOrientationSign (f : C(X, Y)) (O : singularChain X n → X → Prop)
    (P : singularChain Y n → Y → Prop) (u : ℤˣ) : Prop :=
  MapsOrientation f O (signedOrientation u P)

/-- The identity carries an orientation to itself. -/
theorem mapsOrientation_id (O : singularChain X n → X → Prop) :
    MapsOrientation (ContinuousMap.id X) O O := fun z x hz => by
  have hid : singularSimplexMap n (ContinuousMap.id X) = id :=
    funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
  rwa [singularChainPush, Finsupp.lmapDomain_apply, hid, Finsupp.mapDomain_id]

/-- The identity has sign one. -/
theorem hasOrientationSign_id (O : singularChain X n → X → Prop) :
    HasOrientationSign (ContinuousMap.id X) O O 1 := fun z x hz => by
  show O ((1 : ℤˣ) • _) _
  rw [one_smul]
  exact mapsOrientation_id O z x hz

namespace HasOrientationSign

/-- **Signs multiply.** -/
theorem comp {f : C(X, Y)} {g : C(Y, Z)} (hf : HasOrientationSign f O P u)
    (hg : HasOrientationSign g P Q v) : HasOrientationSign (g.comp f) O Q (v * u) :=
  fun z x hz => by
  have h := (hg.signed u) _ _ (hf z x hz)
  show Q ((v * u) • singularChainPush n (g.comp f) z) (g (f x))
  rw [singularChainPush_comp, ← smul_smul]
  exact h

/-- **The sign is unique.** -/
theorem eq [T2Space Y] [Nonempty X] (hO : IsOrientation O) (hP : IsOrientation P) (hn : n ≠ 0)
    {f : C(X, Y)} (hu : HasOrientationSign f O P u) (hv : HasOrientationSign f O P v) : u = v := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨N, hN, z, -, hz⟩ := hO.exists_nhds x
  have hx := hz x (mem_of_mem_nhds hN)
  exact hP.units_eq hn (hu z x hx) (hv z x hx)

/-- **Maps that agree on a nonempty open set have one sign.** -/
theorem eq_of_eqOn [T1Space X] [T2Space Y] (hO : IsOrientation O) (hP : IsOrientation P)
    (hn : n ≠ 0) {f g : C(X, Y)} (hf : HasOrientationSign f O P u)
    (hg : HasOrientationSign g O P v) {W : Set X} (hW : IsOpen W) (hne : W.Nonempty)
    (hfg : EqOn f g W) : u = v := by
  let ι : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hW.isOpenEmbedding_subtypeVal
  have h1 : HasOrientationSign ι (pullbackOrientation ι O) O 1 := fun z x hz => by
    show O ((1 : ℤˣ) • _) _
    rw [one_smul]
    exact mapsOrientation_pullbackOrientation_self hO hι.injective z x hz
  have hfι := h1.comp hf
  rw [show f.comp ι = g.comp ι from ContinuousMap.ext fun x => hfg x.2] at hfι
  have : Nonempty W := hne.to_subtype
  exact mul_right_cancel ((hfι.eq (hO.pullback hι.isLocalHomeomorph) hP hn (h1.comp hg)))

/-- **The sign is read on pieces**: an injective map has a sign when each point lies in a piece
that keeps the orientation and on which the map has that sign. -/
theorem of_forall_exists_piece [T1Space X] (hO : IsOrientation O) (hP : IsOrientation P)
    {f : C(X, Y)} (hf : Function.Injective f)
    (h : ∀ x, ∃ (A : Type) (_ : TopologicalSpace A) (R : singularChain A n → A → Prop)
      (j : C(A, X)) (a : A), j a = x ∧ IsOrientation R ∧ HasOrientationSign j R O 1 ∧
        HasOrientationSign (f.comp j) R P u) :
    HasOrientationSign f O P u := fun z x hz => by
  obtain ⟨A, _, R, j, a, rfl, hR, hj, hfj⟩ := h x
  obtain ⟨N, hN, w, -, hw⟩ := hR.exists_nhds a
  have hwa := hw a (mem_of_mem_nhds hN)
  have h1 : O ((1 : ℤˣ) • singularChainPush n j w) (j a) := hj w a hwa
  rw [one_smul] at h1
  have h2 : P (u • singularChainPush n (f.comp j) w) (f (j a)) := hfj w a hwa
  rw [singularChainPush_comp] at h2
  have h3 := (hO.homologousRel h1 hz).singularChainPush_compl hf
  rw [image_singleton] at h3
  refine hP.of_homologousRel h2 ?_
  simpa only [Units.smul_def] using h3.zsmul (u : ℤ)

end HasOrientationSign

/-- **An open embedding of a connected manifold has a sign.** -/
theorem exists_hasOrientationSign [T2Space X] [T2Space Y] [PreconnectedSpace X] [Nonempty X]
    (hO : IsOrientation O) (hP : IsOrientation P) (hn : n ≠ 0) {f : C(X, Y)}
    (hf : IsOpenEmbedding f) : ∃ u, HasOrientationSign f O P u := by
  obtain ⟨u, hu⟩ := exists_eq_signedOrientation hO (hP.pullback hf.isLocalHomeomorph) hn
    isPreconnected_univ fun x => ⟨ContinuousMap.id X, mem_univ _, mapsOrientation_id _,
      mapsOrientation_id _⟩
  refine ⟨u, ?_⟩
  rw [HasOrientationSign, hu]
  exact (mapsOrientation_pullbackOrientation_self hP hf.injective).signed u

open Module in
/-- **A reflection has the sign `-1`**: a linear map of negative determinant of a convex open set
reverses each orientation of it. -/
theorem hasOrientationSign_neg_of_det_neg (hn : n ≠ 0) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hconv : Convex ℝ U) {O : singularChain U n → U → Prop}
    (hO : IsOrientation O)
    {R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hdet : LinearMap.det R < 0)
    {r : C(U, U)} (hr : ∀ x : U, (r x : EuclideanSpace ℝ (Fin n)) = R x) :
    HasOrientationSign r O O (-1) := fun z x hz => by
  have hinj : Function.Injective r := fun a b h => Subtype.ext
    ((LinearEquiv.ofIsUnitDet (f := R) (v := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (v' := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (by
        rw [LinearMap.det_toMatrix]
        exact isUnit_iff_ne_zero.2 hdet.ne)).injective
      (by simpa [← hr] using congrArg Subtype.val h))
  show O ((-1 : ℤˣ) • singularChainPush n r z) (r x)
  rw [Units.neg_smul, one_smul]
  refine mapsOrientation_reverse_of_affine hO hn hU.isOpenEmbedding_subtypeVal hinj
    (A := R.toAffineMap) hr hdet (fun y => ⟨Subtype.val ⁻¹' segment ℝ (y : _) (r y), ?_, ?_,
      left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩) z x hz
  · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact segment_eq_image_lineMap ℝ (y : EuclideanSpace ℝ (Fin n)) _ ▸
        isCompact_Icc.image (AffineMap.lineMap_continuous)
    · rw [Subtype.range_coe]
      exact hconv.segment_subset y.2 (r y).2
  · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset]
    · exact (convex_segment _ _).isPreconnected
    · rw [Subtype.range_coe]
      exact hconv.segment_subset y.2 (r y).2

end LowDimensionalTopology
