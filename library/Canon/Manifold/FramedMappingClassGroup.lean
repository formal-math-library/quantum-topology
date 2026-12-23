/-
The framed mapping class group of a framed manifold.
-/
import Canon.Manifold.TangentFraming
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Framed embeddings and the framed mapping class group

Let `M` and `N` be smooth `n`-manifolds with framings `F` and `G`, continuous trivialisations
of their tangent bundles. A framed embedding of `M` in `N` is a smooth embedding `f` together
with a homotopy from the pulled-back framing `f^*G`, which at `x` is `G (f x)` followed by the
inverse of the differential of `f` at `x`, to the framing `F`. A framed diffeomorphism of `M`
is the case of a
diffeomorphism `f` of `M` together with a homotopy from the pulled-back framing `f^*F`,
which at `x` is `F (f x)` followed by the inverse of the differential of `f` at `x`, to the
framing `F`. Framed diffeomorphisms compose, and the framed mapping class group of `M` is the
group of their classes up to isotopy: the group of path components of the space of framed
diffeomorphisms. It acts on the vector space that a framed field theory assigns to `M`.

A homotopy of framings from `f^*F` to `F` is given here by its matrix in the frame `F`: a
continuous family `a (t, x)` of linear automorphisms of the model vector space, for `t` in
the unit interval, such that `F x ∘ a (0, x)` is the pulled-back framing at `x` and `a (1, x)`
is the identity; the framing at time `t` is `F x ∘ a (t, x)`. In this form the composite of
`(f, a)` and `(g, b)` is `f ∘ g` with the family `b (t, x) * a (t, g x)`, and the framed
diffeomorphisms form a group on the nose.

## Main definitions

* `Manifold.FramedEmbedding hF hG`: the framed embeddings of one framed manifold in another.
* `Manifold.FramedDiffeo hF`: the group of framed diffeomorphisms of `M` for the framing `F`.
* `Manifold.FramedDiffeo.Isotopic f g`: two framed diffeomorphisms are isotopic.
* `Manifold.framedIsotopicToOne hF`: the normal subgroup of the framed diffeomorphisms
  isotopic to the identity.
* `Manifold.FramedMCG hF`: the framed mapping class group.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A framed embedding of the smooth `n`-manifold `M` with the framing `F` in the smooth
`n`-manifold `N` with the framing `G`: a smooth embedding `f : M → N` together with a homotopy
between the framing `f^*G` pulled back to `M` and the framing `F`. The homotopy is given by its
matrix in the frame `F`, a continuous family `a (t, x)` of linear automorphisms of `ℝⁿ`, for
`t` in the unit interval and `x` in `M`; the framing at time `t` is `x ↦ F x ∘ a (t, x)`. At
time `0` it is the pulled-back framing: the differential of `f` at `x` carries
`F x (a (0, x) v)` to `G (f x) v`. At time `1` it is `F`: `a (1, x)` is the identity.

See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Convention: manifolds as in Mathlib, with or without boundary; an embedding is a smooth immersion that is a topological embedding; a framing is a continuous trivialisation of the tangent bundle; the homotopy of framings runs from the pulled-back framing to the given one, continuous, given by its matrix in the frame `F`. -/
@[ext]
structure FramedEmbedding {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x}
    {G : (y : N) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace J y}
    (hF : IsTangentFraming F) (hG : IsTangentFraming G) where
  /-- The map. -/
  toFun : M → N
  /-- The map is a smooth embedding. -/
  isSmoothEmbedding : IsSmoothEmbedding I J ∞ toFun
  /-- The matrix `a (t, x)` of the homotopy of framings in the frame `F`. -/
  homotopy : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)
  /-- At time `0` the homotopy is at the pulled-back framing. -/
  homotopy_zero : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)),
    mfderiv I J toFun x (F x ((homotopy (0, x)).val v)) = G (toFun x) v
  /-- At time `1` the homotopy is at the framing `F`. -/
  homotopy_one : ∀ x : M, homotopy (1, x) = 1

variable {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x}

/-- A framed diffeomorphism of the smooth manifold `M` with the framing `F`: a diffeomorphism
`f` of `M`, given as a self-homeomorphism that is smooth with smooth inverse, together with a
homotopy from the pulled-back framing `f^*F` to `F`, given by its matrix `a (t, x)` in the
frame `F` as for a framed embedding (`Manifold.FramedEmbedding`). At time `0` the differential
of `f` at `x` carries `F x (a (0, x) v)` to `F (f x) v`; at time `1` the matrix is the
identity. These are the invertible ones among the framed embeddings of `M` in itself.

See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: brochier-jordan-snyder-dualizability p.10
Convention: the automorphisms among the framed embeddings of the first source, the case `N = M`, `G = F` with `f` a diffeomorphism; its general framed embedding is `Manifold.FramedEmbedding`; the homotopy is continuous, given by its matrix in the frame `F`. -/
@[ext]
structure FramedDiffeo (hF : IsTangentFraming F) where
  /-- The diffeomorphism, as a homeomorphism. -/
  toHomeomorph : M ≃ₜ M
  /-- The matrix `a (t, x)` of the homotopy of framings in the frame `F`. -/
  homotopy : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)
  /-- The homeomorphism is smooth. -/
  smooth : ContMDiff I I ∞ toHomeomorph
  /-- The inverse of the homeomorphism is smooth. -/
  smooth_symm : ContMDiff I I ∞ toHomeomorph.symm
  /-- At time `0` the homotopy is at the pulled-back framing. -/
  homotopy_zero : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)),
    mfderiv I I toHomeomorph x (F x ((homotopy (0, x)).val v)) = F (toHomeomorph x) v
  /-- At time `1` the homotopy is at the framing `F`. -/
  homotopy_one : ∀ x : M, homotopy (1, x) = 1

namespace FramedDiffeo

variable {hF : IsTangentFraming F}

omit [IsManifold I ∞ M] in
/-- The identity map with the constant homotopy satisfies the condition at time `0`. -/
theorem one_zero (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv I I (1 : M ≃ₜ M) x
        (F x ((1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ).val v)) =
      F ((1 : M ≃ₜ M) x) v := by
  change mfderiv I I id x (F x v) = F x v
  rw [mfderiv_id]
  rfl

/-- The constant homotopy satisfies the condition at time `1`. -/
theorem one_one (x : M) :
    (ContinuousMap.const _ 1 :
      C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)) (1, x) =
      1 :=
  rfl

/-- The identity framed diffeomorphism: the identity map with the constant homotopy. -/
instance : One (FramedDiffeo hF) where
  one :=
    { toHomeomorph := 1
      homotopy := ContinuousMap.const _ 1
      smooth := contMDiff_id
      smooth_symm := contMDiff_id
      homotopy_zero := one_zero
      homotopy_one := one_one }

/-- The homotopy of the composite of two framed diffeomorphisms `(f, a)` and `(g, b)`, of
matrix `b (t, x) * a (t, g x)`: the homotopy of `f` pulled back along `g` and read in the
frame that the homotopy of `g` gives at the same time. -/
def mulHomotopy (f g : FramedDiffeo hF) :
    C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) :=
  ⟨fun p => g.homotopy p * f.homotopy (p.1, g.toHomeomorph p.2),
    g.homotopy.continuous.mul (f.homotopy.continuous.comp
      (continuous_fst.prodMk (g.toHomeomorph.continuous.comp continuous_snd)))⟩

/-- The composite homotopy satisfies the condition at time `0` for the composite map. -/
theorem mulHomotopy_zero (f g : FramedDiffeo hF) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv I I (f.toHomeomorph * g.toHomeomorph) x
        (F x ((mulHomotopy f g (0, x)).val v)) =
      F ((f.toHomeomorph * g.toHomeomorph) x) v := by
  have hf : MDifferentiableAt I I f.toHomeomorph (g.toHomeomorph x) :=
    f.smooth.mdifferentiable (by simp) _
  have hg : MDifferentiableAt I I g.toHomeomorph x := g.smooth.mdifferentiable (by simp) _
  change mfderiv I I (f.toHomeomorph ∘ g.toHomeomorph) x
      (F x ((g.homotopy (0, x)).val
        ((f.homotopy (0, g.toHomeomorph x)).val v))) =
    F (f.toHomeomorph (g.toHomeomorph x)) v
  rw [mfderiv_comp x hf hg]
  change mfderiv I I f.toHomeomorph (g.toHomeomorph x)
      (mfderiv I I g.toHomeomorph x (F x ((g.homotopy (0, x)).val
        ((f.homotopy (0, g.toHomeomorph x)).val v)))) = _
  rw [g.homotopy_zero, f.homotopy_zero]

/-- The composite homotopy satisfies the condition at time `1`. -/
theorem mulHomotopy_one (f g : FramedDiffeo hF) (x : M) : mulHomotopy f g (1, x) = 1 := by
  change g.homotopy (1, x) * f.homotopy (1, g.toHomeomorph x) = 1
  rw [g.homotopy_one, f.homotopy_one, one_mul]

/-- The composite of two framed diffeomorphisms `(f, a)` and `(g, b)`: the map `f ∘ g` with
the composite homotopy, of matrix `b (t, x) * a (t, g x)`. -/
instance : Mul (FramedDiffeo hF) where
  mul f g :=
    { toHomeomorph := f.toHomeomorph * g.toHomeomorph
      homotopy := mulHomotopy f g
      smooth := f.smooth.comp g.smooth
      smooth_symm := g.smooth_symm.comp f.smooth_symm
      homotopy_zero := mulHomotopy_zero f g
      homotopy_one := mulHomotopy_one f g }

/-- The homotopy of the inverse of a framed diffeomorphism `(f, a)`, of matrix
`(a (t, f⁻¹ x))⁻¹`. -/
def invHomotopy (f : FramedDiffeo hF) :
    C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) :=
  ⟨fun p => (f.homotopy (p.1, f.toHomeomorph.symm p.2))⁻¹,
    (f.homotopy.continuous.comp
      (continuous_fst.prodMk (f.toHomeomorph.symm.continuous.comp continuous_snd))).inv⟩

/-- The inverse homotopy satisfies the condition at time `0` for the inverse map. -/
theorem invHomotopy_zero (f : FramedDiffeo hF) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv I I f.toHomeomorph.symm x (F x ((invHomotopy f (0, x)).val v)) =
      F (f.toHomeomorph.symm x) v := by
  have key : ∀ (y : M) (w : EuclideanSpace ℝ (Fin n)),
      mfderiv I I f.toHomeomorph.symm (f.toHomeomorph y) (F (f.toHomeomorph y) w) =
        F y ((f.homotopy (0, y)).val w) := by
    intro y w
    have hf : MDifferentiableAt I I f.toHomeomorph y := f.smooth.mdifferentiable (by simp) _
    have hs : MDifferentiableAt I I f.toHomeomorph.symm (f.toHomeomorph y) :=
      f.smooth_symm.mdifferentiable (by simp) _
    have hc : mfderiv I I (f.toHomeomorph.symm ∘ f.toHomeomorph) y =
        (mfderiv I I f.toHomeomorph.symm (f.toHomeomorph y)).comp
          (mfderiv I I f.toHomeomorph y) := mfderiv_comp y hs hf
    have hid : (f.toHomeomorph.symm ∘ f.toHomeomorph : M → M) = id := by
      funext z
      exact f.toHomeomorph.symm_apply_apply z
    rw [hid, mfderiv_id] at hc
    rw [← f.homotopy_zero y w]
    exact (congrArg (fun L => L (F y ((f.homotopy (0, y)).val w))) hc).symm
  have h := key (f.toHomeomorph.symm x)
    ((f.homotopy (0, f.toHomeomorph.symm x))⁻¹.val v)
  rw [f.toHomeomorph.apply_symm_apply] at h
  change mfderiv I I f.toHomeomorph.symm x
      (F x ((f.homotopy (0, f.toHomeomorph.symm x))⁻¹.val v)) =
    F (f.toHomeomorph.symm x) v
  rw [h]
  congr 1
  change (f.homotopy (0, f.toHomeomorph.symm x) *
    (f.homotopy (0, f.toHomeomorph.symm x))⁻¹).val v = v
  rw [mul_inv_cancel]
  rfl

/-- The inverse homotopy satisfies the condition at time `1`. -/
theorem invHomotopy_one (f : FramedDiffeo hF) (x : M) : invHomotopy f (1, x) = 1 := by
  change (f.homotopy (1, f.toHomeomorph.symm x))⁻¹ = 1
  rw [f.homotopy_one, inv_one]

/-- The inverse of a framed diffeomorphism `(f, a)`: the inverse map with the inverse
homotopy, of matrix `(a (t, f⁻¹ x))⁻¹`. -/
instance : Inv (FramedDiffeo hF) where
  inv f :=
    { toHomeomorph := f.toHomeomorph⁻¹
      homotopy := invHomotopy f
      smooth := f.smooth_symm
      smooth_symm := f.smooth
      homotopy_zero := invHomotopy_zero f
      homotopy_one := invHomotopy_one f }

/-- The map of the identity framed diffeomorphism is the identity. -/
@[simp]
theorem one_toHomeomorph : (1 : FramedDiffeo hF).toHomeomorph = 1 :=
  rfl

/-- The homotopy of the identity framed diffeomorphism is constant. -/
@[simp]
theorem one_homotopy (p : unitInterval × M) : (1 : FramedDiffeo hF).homotopy p = 1 :=
  rfl

/-- The map of a composite is the composite of the maps. -/
@[simp]
theorem mul_toHomeomorph (f g : FramedDiffeo hF) :
    (f * g).toHomeomorph = f.toHomeomorph * g.toHomeomorph :=
  rfl

/-- The homotopy of a composite of framed diffeomorphisms. -/
@[simp]
theorem mul_homotopy (f g : FramedDiffeo hF) (p : unitInterval × M) :
    (f * g).homotopy p = g.homotopy p * f.homotopy (p.1, g.toHomeomorph p.2) :=
  rfl

/-- The map of the inverse is the inverse map. -/
@[simp]
theorem inv_toHomeomorph (f : FramedDiffeo hF) : f⁻¹.toHomeomorph = f.toHomeomorph⁻¹ :=
  rfl

/-- The homotopy of the inverse of a framed diffeomorphism. -/
@[simp]
theorem inv_homotopy (f : FramedDiffeo hF) (p : unitInterval × M) :
    f⁻¹.homotopy p = (f.homotopy (p.1, f.toHomeomorph.symm p.2))⁻¹ :=
  rfl

/-- The framed diffeomorphisms of a framed manifold form a group. -/
instance : Group (FramedDiffeo hF) where
  mul_assoc f g h := by
    ext1
    · exact mul_assoc _ _ _
    · ext1 p
      simp only [mul_homotopy, mul_toHomeomorph, mul_assoc]
      rfl
  one_mul f := by
    ext1
    · exact one_mul _
    · ext1 p
      simp
  mul_one f := by
    ext1
    · exact mul_one _
    · ext1 p
      simp only [mul_homotopy, one_homotopy, one_toHomeomorph, one_mul]
      rfl
  inv_mul_cancel f := by
    ext1
    · exact inv_mul_cancel _
    · ext1 p
      simp only [mul_homotopy, inv_homotopy, one_homotopy]
      rw [Homeomorph.symm_apply_apply, mul_inv_cancel]


/-- Two framed diffeomorphisms are isotopic: they are joined by a family of framed
diffeomorphisms, one for each real time, whose diffeomorphisms are smooth in time and point
together and whose homotopies are continuous in time, parameter and point together. -/
def Isotopic (f g : FramedDiffeo hF) : Prop :=
  ∃ Φ : ℝ → FramedDiffeo hF,
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).toHomeomorph p.2) ∧
      Continuous (fun p : ℝ × unitInterval × M => (Φ p.1).homotopy p.2) ∧
        Φ 0 = f ∧ Φ 1 = g

/-- A framed diffeomorphism is isotopic to itself, by the constant family. -/
theorem Isotopic.refl (f : FramedDiffeo hF) : Isotopic f f :=
  ⟨fun _ => f, f.smooth.comp contMDiff_snd, f.homotopy.continuous.comp continuous_snd, rfl, rfl⟩

/-- Isotopy of framed diffeomorphisms is symmetric: run the family backwards. -/
theorem Isotopic.symm {f g : FramedDiffeo hF} (h : Isotopic f g) : Isotopic g f := by
  obtain ⟨Φ, hs, hc, rfl, rfl⟩ := h
  refine ⟨fun t => Φ (1 - t), ?_, ?_, by simp, by simp⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => 1 - p.1) :=
      ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
    exact hs.comp (h1.prodMk contMDiff_snd)
  · exact hc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)

/-- Isotopies of framed diffeomorphisms can be multiplied stage by stage. -/
theorem Isotopic.mul {f g f' g' : FramedDiffeo hF} (h : Isotopic f g) (h' : Isotopic f' g') :
    Isotopic (f * f') (g * g') := by
  obtain ⟨Φ, hs, hc, rfl, rfl⟩ := h
  obtain ⟨Φ', hs', hc', rfl, rfl⟩ := h'
  refine ⟨fun t => Φ t * Φ' t, hs.comp (contMDiff_fst.prodMk hs'), ?_, rfl, rfl⟩
  have h2 : Continuous (fun p : ℝ × unitInterval × M =>
      (p.1, p.2.1, (Φ' p.1).toHomeomorph p.2.2)) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (hs'.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  exact hc'.mul (hc.comp h2)

end FramedDiffeo

variable (hF : IsTangentFraming F)

/-- The subgroup of the framed diffeomorphisms of `M` that are isotopic to the identity: the
path component of the identity. -/
def framedIsotopicToOne : Subgroup (FramedDiffeo hF) where
  carrier := {g | FramedDiffeo.Isotopic g 1}
  one_mem' := FramedDiffeo.Isotopic.refl 1
  mul_mem' := fun {f g} hf hg => by
    have h := FramedDiffeo.Isotopic.mul hf hg
    rwa [mul_one] at h
  inv_mem' := fun {g} hg => by
    have h := (FramedDiffeo.Isotopic.symm hg).mul (FramedDiffeo.Isotopic.refl g⁻¹)
    simpa using h

/-- The framed diffeomorphisms isotopic to the identity form a normal subgroup. -/
instance framedIsotopicToOne_normal : (framedIsotopicToOne hF).Normal where
  conj_mem := fun g hg k => by
    have h := ((FramedDiffeo.Isotopic.refl k).mul hg).mul (FramedDiffeo.Isotopic.refl k⁻¹)
    change FramedDiffeo.Isotopic (k * g * k⁻¹) 1
    simpa using h

/-- The framed mapping class group of a smooth manifold `M` with a framing `F`: the group of
path components of the space of framed diffeomorphisms of `M`, that is, of the
diffeomorphisms `f` of `M` equipped with a homotopy from the pulled-back framing `f^*F` to
the given framing `F`. It is the quotient of the group `Manifold.FramedDiffeo hF` of framed
diffeomorphisms, in which `(f, a)` and `(g, b)` compose to `f ∘ g` with the composite
homotopy, by its normal subgroup of the framed diffeomorphisms isotopic to the identity.
Classes multiply by composing representatives; the class of `(f, a)` maps to the mapping
class of `f`.

See more: brochier-jordan-snyder-dualizability p.10
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Convention: the first source names the group without defining it; here path components are taken by isotopies, families over all real times, smooth in time and point for the maps and continuous for the homotopies of framings, which are given by their matrices in the frame `F`. -/
abbrev FramedMCG : Type _ :=
  (QuotientGroup.con (framedIsotopicToOne hF)).Quotient

end Manifold
