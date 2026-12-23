/-
The mapping torus of a diffeomorphism as a smooth oriented manifold, and a computed model.
-/
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The smooth structure and the orientation of a mapping torus

Let `S` be a manifold.  The quotient map `S × ℝ → MappingTorusB φ` of the mapping torus of a
homeomorphism `φ` of `S` is a local homeomorphism, so the charts of `S × ℝ` can be pushed forward
to the mapping torus.  When `φ` is a diffeomorphism, the identifications made by the quotient
map are the diffeomorphisms `(x, t) ↦ (φ ^ n x, t + n)`, so the mapping torus is a smooth
manifold and the quotient map is a local diffeomorphism.  When moreover `S` is oriented and `φ`
preserves the orientation, these diffeomorphisms preserve the product orientation of `S × ℝ`,
which therefore descends to the mapping torus.

## Main results

* `MappingTorusB.instChartedSpace`, `MappingTorusB.instIsManifold`: the manifold structure.
* `MappingTorusB.isLocalDiffeomorph_mk`: the quotient map is a local diffeomorphism.
* `MappingTorusB.existsUnique_orientation`: the orientation of the mapping torus of an
  orientation-preserving diffeomorphism.

## A computed model: the real line as the mapping torus of the shift of the integers

The integers form a manifold of dimension zero, and the shift `n ↦ n + 1` is a diffeomorphism
of it.  Its mapping torus is the quotient of `ℤ × ℝ` by `(n, t) ∼ (n + 1, t + 1)`, which the
map `(n, t) ↦ t - n` identifies with the real line.  Every ingredient can be computed, which
makes this a convenient model for checking conventions on mapping tori: direction of the
gluing, and orientation.

The second part of this file (namespace `Manifold3.IntegerModel`) studies the maps
`(n, t) ↦ u * t + v * n` from `ℤ × ℝ` to `ℝ`: they are local diffeomorphisms for `u ≠ 0`,
preserve orientation for `u > 0` and reverse it for `u < 0`, and factor through a homeomorphism
from the mapping torus of the shift exactly when `v = -u`.  The manifold structure of the
integers is not declared as a global instance; a file using these lemmas declares
`Manifold3.IntegerModel.chartedSpace` and `Manifold3.IntegerModel.isManifold` as local
instances.
-/

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace MappingTorusB

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The mapping torus of a homeomorphism of a manifold `S` is locally modelled on `S × ℝ`:
the charts of `S × ℝ` are pushed forward along the quotient map, which is a local
homeomorphism. -/
instance instChartedSpace (φ : S ≃ₜ S) : ChartedSpace (ModelProd H ℝ) (MappingTorusB φ) :=
  (isLocalHomeomorph_mk φ).chartedSpace (mk_surjective φ)

/-- The powers of a diffeomorphism are smooth. -/
theorem contMDiff_zpow (f : S ≃ₘ^∞⟮J, J⟯ S) (n : ℤ) :
    ContMDiff J J ∞ (f.toHomeomorph ^ n : S ≃ₜ S) := by
  induction n using Int.induction_on with
  | zero => exact contMDiff_id
  | succ i ih =>
    rw [zpow_add_one]
    exact ih.comp f.contMDiff
  | pred i ih =>
    rw [zpow_sub_one]
    exact ih.comp f.symm.contMDiff

/-- The integer shifts of `S × ℝ` are smooth. -/
theorem contMDiff_shift (f : S ≃ₘ^∞⟮J, J⟯ S) (n : ℤ) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ (shift f.toHomeomorph n) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t + (n : ℝ)) :=
    (contDiff_id.add contDiff_const).contMDiff
  exact (contMDiff_zpow f n).prodMap h

/-- The identifications made by the quotient map of the mapping torus of a diffeomorphism are
smooth: they are the integer shifts. -/
theorem hasContMDiffTransitions_mk (f : S ≃ₘ^∞⟮J, J⟯ S) :
    Manifold.HasContMDiffTransitions (J.prod 𝓘(ℝ, ℝ)) ∞ (mk f.toHomeomorph) := by
  intro a b hab
  obtain ⟨n, rfl⟩ := (mk_eq_mk_iff _).1 hab
  exact ⟨shift f.toHomeomorph n, (contMDiff_shift f n) a, rfl,
    Filter.Eventually.of_forall fun z => mk_shift _ n z⟩

variable [IsManifold J ∞ S]

/-- The mapping torus of a diffeomorphism of a smooth manifold is a smooth manifold. -/
instance instIsManifold (f : S ≃ₘ^∞⟮J, J⟯ S) :
    IsManifold (J.prod 𝓘(ℝ, ℝ)) ∞ (MappingTorusB f.toHomeomorph) :=
  Manifold.isManifold_chartedSpace (isLocalHomeomorph_mk _) (mk_surjective _)
    (hasContMDiffTransitions_mk f)

/-- The quotient map onto the mapping torus of a diffeomorphism is a smooth local
diffeomorphism. -/
theorem isLocalDiffeomorph_mk (f : S ≃ₘ^∞⟮J, J⟯ S) :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ (mk f.toHomeomorph) :=
  Manifold.isLocalDiffeomorph_chartedSpace (isLocalHomeomorph_mk _) (mk_surjective _)
    (hasContMDiffTransitions_mk f)

/-- The powers of an orientation-preserving diffeomorphism preserve orientation. -/
theorem preserves_zpow {oS : Manifold.Orientation J S} {f : S ≃ₘ^∞⟮J, J⟯ S}
    (hf : oS.Preserves oS f) (n : ℤ) : oS.Preserves oS (f.toHomeomorph ^ n : S ≃ₜ S) := by
  induction n using Int.induction_on with
  | zero => exact fun x => oS.preservesAt_id x
  | succ i ih =>
    rw [zpow_add_one]
    exact fun x => Manifold.Orientation.PreservesAt.comp
      (g := (f.toHomeomorph ^ (i : ℤ) : S ≃ₜ S)) (f := f) (ih (f x)) (hf x)
      (((contMDiff_zpow f i) (f x)).mdifferentiableAt (by simp)) (f.mdifferentiable (by simp) x)
  | pred i ih =>
    rw [zpow_sub_one]
    exact fun x => Manifold.Orientation.PreservesAt.comp
      (g := (f.toHomeomorph ^ (-(i : ℤ)) : S ≃ₜ S)) (f := f.symm) (ih (f.symm x))
      (hf.diffeomorph_symm x) (((contMDiff_zpow f (-i)) (f.symm x)).mdifferentiableAt (by simp))
      (f.symm.mdifferentiable (by simp) x)

variable [FiniteDimensional ℝ E]

/-- The integer shifts of `S × ℝ` preserve the product of an orientation of `S` preserved by
the diffeomorphism with a constant orientation of the real line. -/
theorem preserves_shift {oS : Manifold.Orientation J S} {f : S ≃ₘ^∞⟮J, J⟯ S}
    (hf : oS.Preserves oS f) (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) (n : ℤ) :
    (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)).Preserves
      (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)) (shift f.toHomeomorph n) := by
  intro a
  have hd : HasDerivAt (fun t : ℝ => t + (n : ℝ)) 1 a.2 := (hasDerivAt_id a.2).add_const _
  exact Manifold.Orientation.PreservesAt.prodMap (preserves_zpow hf n a.1)
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd one_pos w)
    (((contMDiff_zpow f n) a.1).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt

/-- The mapping torus of an orientation-preserving diffeomorphism `f` of an oriented manifold
`S` has exactly one orientation to which the quotient map carries the product of the
orientation of `S` and a given constant orientation of the real line. -/
theorem existsUnique_orientation (oS : Manifold.Orientation J S) (f : S ≃ₘ^∞⟮J, J⟯ S)
    (hf : oS.Preserves oS f) (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ∃! oM : Manifold.Orientation (J.prod 𝓘(ℝ, ℝ)) (MappingTorusB f.toHomeomorph),
      (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)).Preserves oM (mk f.toHomeomorph) := by
  refine Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
    (isLocalDiffeomorph_mk f) (mk_surjective _) fun a b hab => ?_
  obtain ⟨n, rfl⟩ := (mk_eq_mk_iff _).1 hab
  exact ⟨shift f.toHomeomorph n, rfl, Filter.Eventually.of_forall fun z => mk_shift _ n z,
    ((contMDiff_shift f n) a).mdifferentiableAt (by simp), preserves_shift hf w n a⟩

end MappingTorusB

namespace Manifold3.IntegerModel

/-- The integers as a manifold of dimension zero. -/
abbrev chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤ :=
  ChartedSpace.ofDiscreteTopology

attribute [local instance] chartedSpace

/-- The integers are a smooth manifold of dimension zero. -/
theorem isManifold : IsManifold (𝓡 0) ∞ ℤ :=
  IsManifold.of_discreteTopology _

attribute [local instance] isManifold

/-- The orientation of the integers in which every point has the sign `+`: the orientation
of the empty basis of the tangent space, which has one element. -/
def orientation : Manifold.Orientation (𝓡 0) ℤ where
  toFun _ := (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation
  locally_const x₀ := by
    rw [nhds_discrete]
    refine Filter.eventually_pure.2 ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
    · exact (tangentCoordChange_self (I := 𝓡 0) (mem_extChartAt_source x₀)).symm
    · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) _) _

/-- The shift `n ↦ n + 1` of the integers, as a diffeomorphism. -/
def shift : ℤ ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ ℤ where
  toEquiv := Equiv.addRight 1
  contMDiff_toFun := contMDiff_of_discreteTopology
  contMDiff_invFun := contMDiff_of_discreteTopology

theorem shift_apply (n : ℤ) : shift n = n + 1 := rfl

theorem shift_symm_apply (n : ℤ) : shift.symm n = n - 1 := by
  have h := shift.apply_symm_apply n
  rw [shift_apply] at h
  omega

/-- The `k`-th power of the shift is the translation by `k`. -/
theorem shift_zpow_apply (k n : ℤ) : (shift.toHomeomorph ^ k) n = n + k := by
  induction k using Int.induction_on generalizing n with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih]
    change (n + 1) + (i : ℤ) = _
    ring
  | pred i ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih]
    change (n - 1) + (-(i : ℤ)) = _
    ring

/-- The map `(n, t) ↦ u * t + v * n` from `ℤ × ℝ` to the real line. -/
def affine (u v : ℝ) (a : ℤ × ℝ) : ℝ := u * a.2 + v * a.1

theorem affine_apply (u v : ℝ) (a : ℤ × ℝ) : affine u v a = u * a.2 + v * a.1 := rfl

/-- The maps `affine u v` are smooth. -/
theorem contMDiff_affine (u v : ℝ) :
    ContMDiff ((𝓡 0).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (affine u v) := by
  have h1 : ContMDiff ((𝓡 0).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun a : ℤ × ℝ => a.2) := contMDiff_snd
  have h2 : ContMDiff ((𝓡 0).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun a : ℤ × ℝ => ((a.1 : ℤ) : ℝ)) :=
    (contMDiff_of_discreteTopology (f := fun n : ℤ => (n : ℝ))).comp contMDiff_fst
  exact (contMDiff_const.mul h1).add (contMDiff_const.mul h2)

/-- On the sheet `{n₀} × ℝ` the map `affine u v`, `u ≠ 0`, is a diffeomorphism onto the
line. -/
def affinePartialDiffeomorph (u v : ℝ) (hu : u ≠ 0) (n₀ : ℤ) :
    PartialDiffeomorph ((𝓡 0).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (ℤ × ℝ) ℝ ∞ where
  toFun := affine u v
  invFun s := (n₀, (s - v * n₀) / u)
  source := {a | a.1 = n₀}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := rfl
  left_inv' := by
    rintro ⟨n, t⟩ hn
    have hn' : n = n₀ := hn
    subst hn'
    simp only [affine, Prod.mk.injEq, true_and]
    field_simp
    ring
  right_inv' s _ := by
    simp only [affine]
    field_simp
    ring
  open_source := (isOpen_discrete {n₀}).preimage continuous_fst
  open_target := isOpen_univ
  contMDiffOn_toFun := (contMDiff_affine u v).contMDiffOn
  contMDiffOn_invFun := by
    have h : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 0).prod 𝓘(ℝ, ℝ)) ∞
        (fun s : ℝ => ((n₀, (s - v * n₀) / u) : ℤ × ℝ)) := by
      refine contMDiff_const.prodMk ?_
      exact (contMDiff_id.sub contMDiff_const).div_const _
    exact h.contMDiffOn

/-- The maps `affine u v` with `u ≠ 0` are local diffeomorphisms. -/
theorem isLocalDiffeomorph_affine {u : ℝ} (v : ℝ) (hu : u ≠ 0) :
    IsLocalDiffeomorph ((𝓡 0).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (affine u v) := fun a =>
  ⟨affinePartialDiffeomorph u v hu a.1, rfl, fun _ _ => rfl⟩

/-- Near the point `a` the map `affine u v` is the projection to the line followed by the
affine function `s ↦ u * s + v * a.1`. -/
theorem affine_eventuallyEq (u v : ℝ) (a : ℤ × ℝ) :
    (fun s : ℝ => u * s + v * a.1) ∘ Prod.snd =ᶠ[𝓝 a] affine u v := by
  have hopen : IsOpen {b : ℤ × ℝ | b.1 = a.1} := (isOpen_discrete {a.1}).preimage continuous_fst
  filter_upwards [hopen.mem_nhds rfl] with b hb
  have hb' : b.1 = a.1 := hb
  simp [affine, hb']

/-- For `u > 0` the map `affine u v` preserves orientation, for every orientation of the
line. -/
theorem preserves_affine_of_pos {u : ℝ} (v : ℝ) (hu : 0 < u)
    (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    (orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o)).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o) (affine u v) := by
  intro a
  have h1 : (orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o)).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o) Prod.snd a :=
    Manifold.Orientation.preservesAt_snd_of_unique _ _ a rfl
  have hd : HasDerivAt (fun s : ℝ => u * s + v * a.1) u a.2 := by
    simpa using ((hasDerivAt_id a.2).const_mul u).add_const (v * a.1)
  have h2 := Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd hu o
  exact (h2.comp h1 hd.differentiableAt.mdifferentiableAt mdifferentiableAt_snd).congr_of_eventuallyEq
    (affine_eventuallyEq u v a)

/-- For `u < 0` the map `affine u v` reverses orientation, for every orientation of the
line. -/
theorem preserves_neg_affine_of_neg {u : ℝ} (v : ℝ) (hu : u < 0)
    (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    (orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o)).Preserves
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o) (affine u v) := by
  intro a
  have h1 : (orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o)).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o) Prod.snd a :=
    Manifold.Orientation.preservesAt_snd_of_unique _ _ a rfl
  have hd : HasDerivAt (fun s : ℝ => u * s + v * a.1) u a.2 := by
    simpa using ((hasDerivAt_id a.2).const_mul u).add_const (v * a.1)
  have h2 := Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd hu o
  exact (h2.comp h1 hd.differentiableAt.mdifferentiableAt mdifferentiableAt_snd).congr_of_eventuallyEq
    (affine_eventuallyEq u v a)

/-- For `u ≠ 0` the map `(n, t) ↦ u * (t - n)` is the quotient map of the mapping torus of the
shift followed by a homeomorphism onto the real line. -/
theorem exists_homeomorph_affine {u : ℝ} (hu : u ≠ 0) :
    ∃ e : MappingTorusB shift.toHomeomorph ≃ₜ ℝ,
      affine u (-u) = e ∘ MappingTorusB.mk shift.toHomeomorph := by
  refine MappingTorusB.exists_homeomorph_comp_mk (MappingTorusB.IsPresentation.of_isOpenMap
    (contMDiff_affine u (-u)).continuous (isLocalDiffeomorph_affine (-u) hu).isOpenMap
    (fun s => ⟨(0, s / u), ?_⟩) fun a b => ?_)
  · simp only [affine]
    field_simp
    simp
  · rw [MappingTorusB.sameOrbit_iff]
    simp only [affine, shift_zpow_apply]
    constructor
    · intro h
      have h' : b.2 - (b.1 : ℝ) = a.2 - (a.1 : ℝ) := by
        have : u * (b.2 - (b.1 : ℝ)) = u * (a.2 - (a.1 : ℝ)) := by linarith
        exact mul_left_cancel₀ hu this
      refine ⟨b.1 - a.1, Prod.ext (by simp) ?_⟩
      simp only [Int.cast_sub]
      linarith
    · rintro ⟨n, rfl⟩
      simp only [Int.cast_add]
      ring

/-- If `v ≠ -u` the map `affine u v` does not factor through the mapping torus of the shift: it
separates the points `(0, 0)` and `(1, 1)`, which the mapping torus identifies. -/
theorem not_exists_homeomorph_affine {u v : ℝ} (h : v ≠ -u) :
    ¬ ∃ e : MappingTorusB shift.toHomeomorph ≃ₜ ℝ,
      affine u v = e ∘ MappingTorusB.mk shift.toHomeomorph := by
  rintro ⟨e, he⟩
  have h1 : MappingTorusB.mk shift.toHomeomorph (shift.toHomeomorph (0 : ℤ), (0 : ℝ) + 1) =
      MappingTorusB.mk shift.toHomeomorph ((0 : ℤ), (0 : ℝ)) :=
    MappingTorusB.mk_apply_add_one _ _ _
  have h2 := congrArg e h1
  have h3 : affine u v (shift.toHomeomorph (0 : ℤ), (0 : ℝ) + 1) = affine u v ((0 : ℤ), (0 : ℝ)) := by
    rw [he]
    exact h2
  have h4 : shift.toHomeomorph (0 : ℤ) = 1 := rfl
  rw [h4] at h3
  simp only [affine] at h3
  apply h
  norm_num at h3
  linarith

/-- The map `(n, t) ↦ u * (t - n)`, `u ≠ 0`, does not factor through the mapping torus of the
inverse of the shift: it separates the points `(0, 0)` and `(-1, 1)`, which that mapping torus
identifies. -/
theorem not_exists_homeomorph_affine_symm {u : ℝ} (hu : u ≠ 0) :
    ¬ ∃ e : MappingTorusB shift.symm.toHomeomorph ≃ₜ ℝ,
      affine u (-u) = e ∘ MappingTorusB.mk shift.symm.toHomeomorph := by
  rintro ⟨e, he⟩
  have h1 : MappingTorusB.mk shift.symm.toHomeomorph
      (shift.symm.toHomeomorph (0 : ℤ), (0 : ℝ) + 1) =
        MappingTorusB.mk shift.symm.toHomeomorph ((0 : ℤ), (0 : ℝ)) :=
    MappingTorusB.mk_apply_add_one _ _ _
  have h2 := congrArg e h1
  have h3 : affine u (-u) (shift.symm.toHomeomorph (0 : ℤ), (0 : ℝ) + 1) =
      affine u (-u) ((0 : ℤ), (0 : ℝ)) := by
    rw [he]
    exact h2
  have h4 : shift.symm.toHomeomorph (0 : ℤ) = -1 := by
    change shift.symm 0 = -1
    rw [shift_symm_apply]
    norm_num
  rw [h4] at h3
  simp only [affine] at h3
  apply hu
  norm_num at h3
  linarith

end Manifold3.IntegerModel
