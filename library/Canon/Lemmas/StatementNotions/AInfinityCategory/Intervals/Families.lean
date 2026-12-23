/-
The differential graded category of intervals and chains on families of embeddings.
-/
import Canon.StatementNotions.OneBall
import Canon.StatementNotions.SimplicialMonoidChains
import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Families of embeddings between intervals

The increasing embeddings of one interval in another form a simplicial set.  The homeomorphisms are
the embeddings that are onto, and the collar maps of an interval are its embeddings in itself; every
embedding of `J` in `J'` is a collar map of `J` followed by a homeomorphism.  So the intervals form
a differential graded category whose morphisms are the chains on the families of embeddings.

## Main definitions

* `PLBlob.OneBall.param J`: the affine homeomorphism of the unit interval to `J`.
* `PLBlob.intervalEmbeddings T J J'`: the simplicial set of the embeddings of `J` in `J'` that
  preserve the points at the parameters in `T`.
* `PLBlob.familyChains K T J J'`: the chains on it.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization ChainFactorization.EilenbergZilber StatementNotions.ChainPairing
open StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace PLBlob

/-- The affine homeomorphism of the unit interval to `J`. -/
def OneBall.param (J : OneBall) : OneBall.unit ⟶ J := by
  have h : 0 < J.1.snd - J.1.fst := sub_pos.2 J.2
  refine ⟨.ofAffine (AffineMap.lineMap J.1.fst J.1.snd)
    ((J.1.snd - J.1.fst)⁻¹ • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ J.1.fst))
    (AffineMap.continuous_of_finiteDimensional _) (AffineMap.continuous_of_finiteDimensional _)
    (fun t ht => ?_) (fun x hx => ?_) (fun t _ => ?_) fun x _ => ?_, fun s t hst => ?_⟩
  · exact (convex_Icc _ _).lineMap_mem (left_mem_Icc.2 J.2.le) (right_mem_Icc.2 J.2.le) ht
  · change (J.1.snd - J.1.fst)⁻¹ * (x - J.1.fst) ∈ Icc (0 : ℝ) 1
    rw [inv_mul_eq_div]
    exact ⟨div_nonneg (sub_nonneg.2 hx.1) h.le, div_le_one_of_le₀ (sub_le_sub_right hx.2 _) h.le⟩
  · change (J.1.snd - J.1.fst)⁻¹ * (AffineMap.lineMap J.1.fst J.1.snd t - J.1.fst) = t
    rw [AffineMap.lineMap_apply_ring', add_sub_cancel_right, mul_comm t, inv_mul_cancel_left₀ h.ne']
  · change AffineMap.lineMap J.1.fst J.1.snd ((J.1.snd - J.1.fst)⁻¹ * (x - J.1.fst)) = x
    rw [AffineMap.lineMap_apply_ring', mul_right_comm, inv_mul_cancel₀ h.ne', one_mul,
      sub_add_cancel]
  · exact (lineMap_le_lineMap_iff_of_lt' J.2).2 hst

theorem OneBall.param_unit (t : Icc (0 : ℝ) 1) : (param .unit).1 t = t := Subtype.ext <| by
  change AffineMap.lineMap (0 : ℝ) 1 (t : ℝ) = t
  rw [AffineMap.lineMap_apply_ring', sub_zero, mul_one, add_zero]

/-- The simplicial set of the increasing **embeddings** of the interval `J` in the interval `J'`
that preserve the points at the parameters in `T`.  Its `n`-simplices are the piecewise-linear
families of such embeddings over the standard `n`-simplex. -/
def intervalEmbeddings (T : Set (Icc (0 : ℝ) 1)) (J J' : OneBall) : SSet.{w} where
  obj n := ULift.{w} {F : stdSimplex ℝ (Fin (n.unop.len + 1)) → J.carrier → J'.carrier //
    IsPLFamily F ∧ (∀ p, StrictMono (F p)) ∧
      ∀ p, ∀ t ∈ T, F p ((OneBall.param J).1 t) = (OneBall.param J').1 t}
  map θ := TypeCat.ofHom fun F => .up ⟨fun p => F.down.1 (stdSimplex.map θ.unop.toOrderHom p),
    F.down.2.1.comp_param (isPL_stdSimplex_map _), fun _ => F.down.2.2.1 _, fun _ => F.down.2.2.2 _⟩
  map_id _ := by
    ext F p x
    exact congrArg (fun q => (F.down.1 q x : ℝ)) (stdSimplex.map_id_apply p)
  map_comp θ η := by
    ext F p x
    exact congrArg (fun q => (F.down.1 q x : ℝ))
      (stdSimplex.map_comp_apply η.unop.toOrderHom θ.unop.toOrderHom p).symm

namespace intervalEmbeddings

variable {T : Set (Icc (0 : ℝ) 1)} {J J' J'' : OneBall} {n : SimplexCategoryᵒᵖ}

/-- The composites of two families, for each parameter. -/
def comp (σ : (intervalEmbeddings.{w} T J' J'').obj n) (τ : (intervalEmbeddings.{w} T J J').obj n) :
    (intervalEmbeddings.{w} T J J'').obj n :=
  ULift.up ⟨fun p => σ.down.1 p ∘ τ.down.1 p, σ.down.2.1.comp τ.down.2.1,
    fun p => (σ.down.2.2.1 p).comp (τ.down.2.2.1 p), fun p t ht =>
      (congrArg (σ.down.1 p) (τ.down.2.2.2 p t ht)).trans (σ.down.2.2.2 p t ht)⟩

/-- The identity of `J`. -/
def id (T : Set (Icc (0 : ℝ) 1)) (J : OneBall) : (intervalEmbeddings.{w} T J J) _⦋0⦌ :=
  ULift.up ⟨fun _ => _root_.id, isPL_id.isPLFamily, fun _ => strictMono_id, fun _ _ _ => rfl⟩

/-- The families of embeddings of the unit interval in itself. -/
def ofUnit (T : Set (Icc (0 : ℝ) 1)) :
    simplices.{0, w}.obj (embeddings T) ⟶ intervalEmbeddings T .unit .unit where
  app _ := TypeCat.ofHom fun F => ULift.up ⟨F.down.1, F.down.2.1, F.down.2.2.1, fun p t ht => by
    have h := OneBall.param_unit t
    exact (congrArg (F.down.1 p) h).trans ((F.down.2.2.2 p t ht).trans h.symm)⟩

end intervalEmbeddings

section Chains

variable (K : Type w) [CommRing K] (T : Set (Icc (0 : ℝ) 1))

/-- The **chains on the families of embeddings** of `J` in `J'` that preserve the points at the
parameters in `T`. -/
abbrev familyChains (J J' : OneBall) : ChainComplex (ModuleCat.{w} K) ℕ :=
  (intervalEmbeddings T J J').chainComplex (ModuleCat.of K K)

/-- An interval, as an object of the differential graded category whose morphisms are the chains on
the families of embeddings that preserve the points at the parameters in `T`. -/
structure FamilyInterval (T : Set (Icc (0 : ℝ) 1)) where
  /-- The interval. -/
  ball : OneBall

/-- A morphism from `J` to `J'` is a chain on the families of embeddings of `J'` in `J`.  Families
are composed for each parameter. -/
instance : EnrichedCategory (ChainComplex (ModuleCat.{w} K) ℕ) (FamilyInterval T) where
  Hom J J' := familyChains K T J'.ball J.ball
  id J := unitHom (simplexChain K (intervalEmbeddings.id T J.ball))
  comp _ _ _ := ezHom K (fun _ σ τ => intervalEmbeddings.comp σ τ) fun _ _ _ => rfl
  id_comp _ _ := (Iso.inv_comp_eq _).2 <| (ezHom_vertex_left K _ _ _ (𝟙 _) fun _ _ _ => rfl).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))
  comp_id _ _ := (Iso.inv_comp_eq _).2 <| (ezHom_vertex_right K _ _ _ (𝟙 _) fun _ _ _ => rfl).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))
  assoc _ _ _ _ := (Iso.inv_comp_eq _).2 (ezHom_assoc K _ _ _ _ _ _ _ _ fun _ _ _ _ => rfl)

end Chains

end PLBlob

end
