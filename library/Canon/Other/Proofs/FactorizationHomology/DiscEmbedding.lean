import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Manifold.SurfaceOrientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen

/-!
# Spaces of positive embeddings of discs into an oriented surface

The space of open embeddings of `r` discs into an oriented surface which preserve orientation, and
the maps between these spaces given by configurations of smaller round discs inside `r` discs.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace Canon

universe u

/-- The open unit disc of the plane. -/
abbrev PlaneDisc : Type := ball (0 : ℂ) 1

/-- The centre of the disc. -/
def planeDiscCentre : PlaneDisc := ⟨0, by simp⟩

open scoped Classical in
/-- The extension to the plane of a map on the disc, constant outside it. -/
def discToPlane {M : Type*} (f : PlaneDisc → M) (z : ℂ) : M :=
  if h : z ∈ ball (0 : ℂ) 1 then f ⟨z, h⟩ else f planeDiscCentre

theorem discToPlane_coe {M : Type*} (f : PlaneDisc → M) (z : PlaneDisc) : discToPlane f z = f z :=
  dif_pos z.2

variable {M : Type u} [TopologicalSpace M]

/-- A family of discs in an oriented surface is positively embedded when it is an open embedding of
their disjoint union preserving orientation. -/
def IsPositiveEmbedding (o : SurfaceOrientation M) {r : ℕ} (e : C(Fin r × PlaneDisc, M)) : Prop :=
  IsOpenEmbedding e ∧
    ∀ i, ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (discToPlane fun w => e (i, w)) z

/-- The positive embeddings of `r` discs as a topological space, a subspace of the continuous maps
with the compact-open topology. -/
abbrev positiveEmbeddingSpace (o : SurfaceOrientation M) (r : ℕ) : TopCat.{u} :=
  TopCat.of {e : C(Fin r × PlaneDisc, M) // IsPositiveEmbedding o e}

/-- The space of embeddings of `r` discs into an oriented surface: the open embeddings of the
disjoint union of `r` open unit discs of the plane that preserve orientation, with the
compact-open topology.


-/
abbrev DiscEmbeddings (o : SurfaceOrientation M) (r : ℕ) : Type u :=
  positiveEmbeddingSpace o r

/-- The centre of an embedded disc.

-/
def DiscEmbeddings.centrePoint {o : SurfaceOrientation M} (d : DiscEmbeddings o 1) : M :=
  d.1 (0, planeDiscCentre)

/-- An operation from `s` to `r` discs in the category of operations of the framed little discs
operad: `s` round discs inside `r` unit discs, with disjoint interiors, the disc `i` going into the
disc `target i` by `z ↦ centre i + scale i * z`.


-/
@[ext]
structure DiscConfiguration (s r : ℕ) where
  /-- The disc containing a smaller disc. -/
  target : Fin s → Fin r
  /-- The centre of a smaller disc. -/
  centre : Fin s → ℂ
  /-- The complex factor by which the unit disc is shrunk and turned. -/
  scale : Fin s → ℂ
  scale_ne_zero : ∀ i, scale i ≠ 0
  inside : ∀ i, ‖centre i‖ + ‖scale i‖ ≤ 1
  separated : ∀ i j, i ≠ j → target i = target j →
    ‖scale i‖ + ‖scale j‖ ≤ ‖centre i - centre j‖

/-- The space of operations has the topology of targets, centres and scales. -/
instance {s r : ℕ} : TopologicalSpace (DiscConfiguration s r) :=
  .induced (fun c => (c.target, c.centre, c.scale)) inferInstance

namespace DiscConfiguration

variable {s r : ℕ} (c : DiscConfiguration s r)

theorem mem_ball (i : Fin s) (z : PlaneDisc) : c.centre i + c.scale i * z ∈ ball (0 : ℂ) 1 := by
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.2
  have := c.inside i
  have h0 : 0 < ‖c.scale i‖ := norm_pos_iff.2 (c.scale_ne_zero i)
  rw [mem_ball_zero_iff]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul]
  nlinarith

/-- The map of the smaller discs into the unit discs. -/
def toFun (p : Fin s × PlaneDisc) : Fin r × PlaneDisc :=
  (c.target p.1, ⟨c.centre p.1 + c.scale p.1 * p.2, c.mem_ball p.1 p.2⟩)

theorem continuous_toFun : Continuous c.toFun :=
  ((continuous_of_discreteTopology (f := c.target)).comp continuous_fst).prodMk
    (Continuous.subtype_mk (((continuous_of_discreteTopology
        (f := c.centre)).comp continuous_fst).add
      (((continuous_of_discreteTopology (f := c.scale)).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))) _)

theorem injective_toFun : Function.Injective c.toFun := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  have ht : c.target i = c.target j := congrArg Prod.fst h
  have hv : c.centre i + c.scale i * z = c.centre j + c.scale j * w :=
    congrArg (fun p : Fin r × PlaneDisc => (p.2 : ℂ)) h
  rcases eq_or_ne i j with rfl | hij
  · have : (z : ℂ) = w := mul_left_cancel₀ (c.scale_ne_zero i) (add_left_cancel hv)
    rw [Subtype.ext this]
  · exfalso
    have hsep := c.separated i j hij ht
    have hd : c.centre i - c.centre j = c.scale j * w - c.scale i * z := by linear_combination hv
    rw [hd] at hsep
    have := hsep.trans (norm_sub_le _ _)
    rw [norm_mul, norm_mul] at this
    have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.2
    have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
    nlinarith [norm_pos_iff.2 (c.scale_ne_zero i), norm_pos_iff.2 (c.scale_ne_zero j)]

theorem isOpenEmbedding_toFun : IsOpenEmbedding c.toFun := by
  refine .of_continuous_injective_isOpenMap c.continuous_toFun c.injective_toFun fun U hU => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨i, z⟩, hp, rfl⟩
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (hU.preimage (Continuous.prodMk_right i))
  have hz : (z : ℂ) ∈ V ∩ ball (0 : ℂ) 1 :=
    ⟨show z ∈ Subtype.val ⁻¹' V from hVU.symm ▸ hp, z.2⟩
  have hopen : IsOpen ((fun w : ℂ => c.centre i + c.scale i * w) '' (V ∩ ball (0 : ℂ) 1)) :=
    ((Homeomorph.mulLeft₀ (c.scale i) (c.scale_ne_zero i)).trans
      (Homeomorph.addLeft (c.centre i))).isOpenMap (V ∩ ball (0 : ℂ) 1)
        (hV.inter Metric.isOpen_ball)
  refine mem_nhds_iff.2 ⟨{c.target i} ×ˢ
    (Subtype.val ⁻¹' ((fun w : ℂ => c.centre i + c.scale i * w) '' (V ∩ ball (0 : ℂ) 1))), ?_,
    (isOpen_discrete _).prod (hopen.preimage continuous_subtype_val), rfl, ⟨z, hz, rfl⟩⟩
  rintro ⟨t, x⟩ ⟨rfl, w, hw, e⟩
  refine ⟨(i, ⟨w, hw.2⟩), ?_, Prod.ext rfl (Subtype.ext e)⟩
  have : (⟨w, hw.2⟩ : PlaneDisc) ∈ Subtype.val ⁻¹' V := hw.1
  rwa [hVU] at this

variable {o : SurfaceOrientation M}

/-- Smaller discs composed with a positive embedding of discs are positively embedded. -/
theorem isPositive_comp (e : DiscEmbeddings o r) (i : Fin s) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    o.IsPositiveAt (discToPlane fun w => e.1 (c.toFun (i, w))) z := by
  have hq : c.centre i + c.scale i * z ∈ ball (0 : ℂ) 1 := c.mem_ball i ⟨z, hz⟩
  let h := discToPlane fun w => e.1 (c.target i, w)
  have hc : ContinuousOn h (ball (0 : ℂ) 1) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (e.1.continuous.comp (Continuous.prodMk_right (c.target i))).congr fun w => ?_
    exact (discToPlane_coe _ w).symm
  have hi : InjOn h (ball (0 : ℂ) 1) := fun v hv w hw e' => by
    simp only [h, discToPlane, dif_pos hv, dif_pos hw] at e'
    exact congrArg (fun p : Fin r × PlaneDisc => (p.2 : ℂ)) (e.2.1.injective e')
  have hf := (isPlaneOrientationPreservingAt_affine (c.scale_ne_zero i) (c.centre i) z).congr
    (g := fun w => c.centre i + c.scale i * w) (Filter.Eventually.of_forall fun w => add_comm _ _)
  refine ((e.2.2 (c.target i) _ hq).comp (f := fun w => c.centre i + c.scale i * w) hf
      (by fun_prop) (isOpen_ball.mem_nhds hq) hc hi).congr ?_
  refine (isOpen_ball.eventually_mem hz).mono fun w hw => ?_
  simp only [Function.comp_apply, discToPlane, dif_pos hw, dif_pos (c.mem_ball i ⟨w, hw⟩)]
  rfl

/-- The smaller discs inside embedded discs, as a continuous map of spaces of embeddings. -/
def precomp : C(DiscEmbeddings o r, DiscEmbeddings o s) where
  toFun e := ⟨e.1.comp ⟨c.toFun, c.continuous_toFun⟩, e.2.1.comp c.isOpenEmbedding_toFun,
    fun i _ hz => c.isPositive_comp e i hz⟩
  continuous_toFun :=
    (((⟨c.toFun, c.continuous_toFun⟩ : C(_, _)).continuous_precomp).comp
      continuous_subtype_val).subtype_mk _

theorem precomp_apply (e : DiscEmbeddings o r) (p : Fin s × PlaneDisc) :
    (c.precomp e).1 p = e.1 (c.toFun p) :=
  rfl

end DiscConfiguration

/-- A continuous family of configurations of smaller discs over the unit interval, with constant
containing discs: a path in the space of operations of the framed little discs operad, whose
topology is that of centres and scales.


-/
structure DiscMotion (s r : ℕ) where
  /-- The configuration at a time. -/
  config : I → DiscConfiguration s r
  /-- The containing disc of each smaller disc. -/
  target : Fin s → Fin r
  target_eq : ∀ t, (config t).target = target
  continuous_centre : Continuous fun t => (config t).centre
  continuous_scale : Continuous fun t => (config t).scale

namespace DiscMotion

variable {s r : ℕ} (m : DiscMotion s r) {o : SurfaceOrientation M}

theorem continuous_toFun :
    Continuous fun q : I × (Fin s × PlaneDisc) => (m.config q.1).toFun q.2 := by
  have hev : Continuous fun q : (Fin s → ℂ) × Fin s => q.1 q.2 :=
    continuous_prod_of_discrete_right.2 fun i => continuous_apply i
  refine (continuous_congr fun q => ?_).2 (((continuous_of_discreteTopology (f := m.target)).comp
    (continuous_fst.comp continuous_snd)).prodMk (Continuous.subtype_mk
      ((hev.comp ((m.continuous_centre.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).add
        ((hev.comp ((m.continuous_scale.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
      fun q => (m.config q.1).mem_ball q.2.1 q.2.2))
  exact Prod.ext (congrFun (m.target_eq q.1) q.2.1) rfl

/-- The motion of smaller discs inside embedded discs, as a path of embeddings between its ends. -/
def path (e : DiscEmbeddings o r) {x y : DiscEmbeddings o s}
    (hx : (m.config 0).precomp e = x) (hy : (m.config 1).precomp e = y) : Path x y where
  toFun t := (m.config t).precomp e
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    exact ContinuousMap.continuous_of_continuous_uncurry _
      (e.1.continuous.comp m.continuous_toFun)
  source' := hx
  target' := hy

end DiscMotion

end Canon

end
