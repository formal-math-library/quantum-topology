import Canon.Other.Proofs.FactorizationHomology.DiscEmbedding
import Mathlib.Topology.CompactOpen

/-!
# Discs with a push off them

A marked disc of an oriented surface comes with an isotopy of the identity, through embeddings
preserving orientation, to a push of the surface off the disc.

## Main definitions

* `Canon.PushOffDisc`: a disc with a push of the surface off it.
* `Canon.PushOffDisc.join`: the marked disc followed by a pushed family of discs.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A disc of an oriented surface and an isotopy of the identity, through embeddings preserving
orientation, whose end misses the disc. An interval marked on the boundary, or on the end at a
puncture, gives such a pair, of a disc beside it and a push off that disc; the pair does not record
the interval. -/
def PushOffDisc (o : SurfaceOrientation M) : Type u :=
  {P : DiscEmbeddings o 1 × C(I × M, M) //
    (∀ x, P.2 (0, x) = x) ∧ (∀ t, IsOpenEmbedding fun x => P.2 (t, x)) ∧
      (∀ t {h : ℂ → M} {p : ℂ}, o.IsPositiveAt h p →
        o.IsPositiveAt (fun z => P.2 (t, h z)) p) ∧
      ∀ x z, P.2 (1, x) ≠ P.1.1 (0, z)}

variable {o : SurfaceOrientation M}

/-- Each disc of an embedded family is itself openly embedded. -/
theorem isOpenEmbedding_slice {r : ℕ} (e : DiscEmbeddings o r) (i : Fin r) :
    IsOpenEmbedding fun z : PlaneDisc => e.1 (i, z) :=
  e.2.1.comp <| .of_continuous_injective_isOpenMap (Continuous.prodMk_right i)
    (fun _ _ h => congrArg Prod.snd h) fun U hU => by
      rw [← singleton_prod]
      exact (isOpen_discrete _).prod hU

/-- An injective family of discs, each openly embedded and preserving orientation, is an embedding
preserving orientation. -/
theorem isPositiveEmbedding_of_slices {r : ℕ} {e : C(Fin r × PlaneDisc, M)}
    (hs : ∀ i, IsOpenEmbedding fun z => e (i, z)) (hinj : Function.Injective e)
    (hp : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (discToPlane fun w => e (i, w)) z) :
    IsPositiveEmbedding o e := by
  refine ⟨.of_continuous_injective_isOpenMap e.continuous hinj fun U hU => ?_, hp⟩
  rw [show U = ⋃ i, Prod.mk i '' (Prod.mk i ⁻¹' U) by ext ⟨i, z⟩; simp, image_iUnion]
  refine isOpen_iUnion fun i => ?_
  rw [← image_comp]
  exact (hs i).isOpenMap _ (hU.preimage (Continuous.prodMk_right i))

namespace PushOffDisc

/-- A disc and an isotopy pushing the surface off it. -/
abbrev of (disc : DiscEmbeddings o 1) (pushBy : C(I × M, M)) (pushBy_zero : ∀ x, pushBy (0, x) = x)
    (isOpenEmbedding_pushBy : ∀ t, IsOpenEmbedding fun x => pushBy (t, x))
    (isPositiveAt_pushBy_comp : ∀ t {h : ℂ → M} {p : ℂ}, o.IsPositiveAt h p →
      o.IsPositiveAt (fun z => pushBy (t, h z)) p)
    (pushBy_one_ne : ∀ x z, pushBy (1, x) ≠ disc.1 (0, z)) : PushOffDisc o :=
  ⟨(disc, pushBy), pushBy_zero, isOpenEmbedding_pushBy, isPositiveAt_pushBy_comp, pushBy_one_ne⟩

variable (I₀ : PushOffDisc o)

/-- The marked disc. -/
abbrev disc : DiscEmbeddings o 1 := I₀.1.1

/-- The isotopy pushing the surface off the disc. -/
abbrev pushBy : C(I × M, M) := I₀.1.2

theorem pushBy_zero (x : M) : I₀.pushBy (0, x) = x :=
  I₀.2.1 x

theorem isOpenEmbedding_pushBy (t : I) : IsOpenEmbedding fun x => I₀.pushBy (t, x) :=
  I₀.2.2.1 t

theorem isPositiveAt_pushBy_comp (t : I) {h : ℂ → M} {p : ℂ} (hh : o.IsPositiveAt h p) :
    o.IsPositiveAt (fun z => I₀.pushBy (t, h z)) p :=
  I₀.2.2.2.1 t hh

theorem pushBy_one_ne (x : M) (z : PlaneDisc) : I₀.pushBy (1, x) ≠ I₀.disc.1 (0, z) :=
  I₀.2.2.2.2 x z

@[simp]
theorem disc_of (d : DiscEmbeddings o 1) (q : C(I × M, M)) (h₀ h₁ h₂ h₃) :
    (of d q h₀ h₁ h₂ h₃).disc = d :=
  rfl

@[simp]
theorem pushBy_of (d : DiscEmbeddings o 1) (q : C(I × M, M)) (h₀ h₁ h₂ h₃) :
    (of d q h₀ h₁ h₂ h₃).pushBy = q :=
  rfl

/-- The push of the surface off the disc. -/
def push : C(M, M) :=
  I₀.pushBy.comp ⟨fun x => (1, x), by fun_prop⟩

theorem push_apply (x : M) : I₀.push x = I₀.pushBy (1, x) :=
  rfl

/-- A family of discs moved to a stage of the push. -/
def pushStage (t : I) {r : ℕ} (e : DiscEmbeddings o r) : DiscEmbeddings o r :=
  ⟨(I₀.pushBy.curry t).comp e.1, (I₀.isOpenEmbedding_pushBy t).comp e.2.1, fun i z hz => by
    refine (I₀.isPositiveAt_pushBy_comp t (e.2.2 i z hz)).congr ?_
    filter_upwards [isOpen_ball.eventually_mem hz] with u hu
    simp [discToPlane, hu]⟩

theorem pushStage_one_ne {r : ℕ} (e : DiscEmbeddings o r) (q : Fin r × PlaneDisc) (z : PlaneDisc) :
    (I₀.pushStage 1 e).1 q ≠ I₀.disc.1 (0, z) :=
  I₀.pushBy_one_ne _ z

/-- The marked disc and a pushed family of discs form an embedding preserving orientation. -/
theorem isPositiveEmbedding_join {r : ℕ} (e : DiscEmbeddings o r)
    (h : Continuous fun q : Fin (r + 1) × PlaneDisc =>
      (Fin.cases (I₀.disc.1 (0, q.2)) (fun i => (I₀.pushStage 1 e).1 (i, q.2)) q.1 : M)) :
    IsPositiveEmbedding o ⟨_, h⟩ := by
  refine isPositiveEmbedding_of_slices
    (Fin.cases (isOpenEmbedding_slice I₀.disc 0) fun i => isOpenEmbedding_slice (I₀.pushStage 1 e) i)
    ?_ fun i z hz => Fin.cases (I₀.disc.2.2 0 z hz) (fun i => (I₀.pushStage 1 e).2.2 i z hz) i
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact Prod.ext rfl ((isOpenEmbedding_slice I₀.disc 0).injective h)
    | succ j => exact absurd h.symm (I₀.pushStage_one_ne e (j, w) z)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (I₀.pushStage_one_ne e (i, z) w)
    | succ j =>
      have h' := (I₀.pushStage 1 e).2.1.injective (a₁ := (i, z)) (a₂ := (j, w)) h
      exact Prod.ext (congrArg Fin.succ (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2

/-- The marked disc and a pushed family of discs, as one family with the marked disc first. -/
def joinEmbedding {r : ℕ} (e : DiscEmbeddings o r) : DiscEmbeddings o (r + 1) :=
  ⟨⟨fun q => Fin.cases (I₀.disc.1 (0, q.2)) (fun i => (I₀.pushStage 1 e).1 (i, q.2)) q.1,
    continuous_prod_of_discrete_left.2 <| Fin.cases
      (I₀.disc.1.continuous.comp (Continuous.prodMk_right 0))
      fun i => (I₀.pushStage 1 e).1.continuous.comp (Continuous.prodMk_right i)⟩,
    I₀.isPositiveEmbedding_join e _⟩

/-- Joining the marked disc, as a map of spaces of embeddings. -/
def join (r : ℕ) : C(DiscEmbeddings o r, DiscEmbeddings o (r + 1)) where
  toFun := I₀.joinEmbedding
  continuous_toFun := by
    have : LocallyCompactSpace PlaneDisc := isOpen_ball.locallyCompactSpace
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have h : Continuous fun q : Fin (r + 1) × (DiscEmbeddings o r × PlaneDisc) =>
        (Fin.cases (I₀.disc.1 (0, q.2.2))
          (fun i => I₀.push (q.2.1.1 (i, q.2.2))) q.1 : M) :=
      continuous_prod_of_discrete_left.2 <| Fin.cases
        ((I₀.disc.1.continuous.comp (Continuous.prodMk_right 0)).comp continuous_snd) fun i =>
          I₀.push.continuous.comp (continuous_eval.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_const.prodMk continuous_snd)))
    exact h.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem join_zero {r : ℕ} (e : DiscEmbeddings o r) (z : PlaneDisc) :
    (I₀.join r e).1 (0, z) = I₀.disc.1 (0, z) :=
  rfl

theorem join_succ {r : ℕ} (e : DiscEmbeddings o r) (i : Fin r) (z : PlaneDisc) :
    (I₀.join r e).1 (i.succ, z) = I₀.push (e.1 (i, z)) :=
  rfl

end PushOffDisc

end Canon

end
