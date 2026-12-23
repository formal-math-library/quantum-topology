import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarLoops
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.BoundaryMarking
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Components
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso

/-!
# Moving markings

A boundary marking moves to any boundary point joined to its own, and markings and boundary
relations move along an embedding of pairs with clopen images, as a homeomorphism or the inclusion
of a component.

## Main results

* `Canon.BoundaryMarking.nonempty_of_joined`
* `Canon.BoundaryMarking.nonempty_pushforward`
* `Canon.BoundaryRelation.nonempty_pushforward`
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)

namespace Canon

open AxisPunctures (tie tieHom tieHom_apply tie_tie)

variable {A M A₀ M₀ : Type*} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace A₀]
  [TopologicalSpace M₀] {i : C(A, M)} {i₀ : C(A₀, M₀)} {a : A}

/-- Tying along a path from another base point is an isomorphism. -/
theorem bijective_tieHom {x y : M} (w : Quotient x y) : Bijective (tieHom w) := by
  have hrefl : ∀ {z : M} (c : Quotient z z), tie (.refl z) c = c := fun c => by
    induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
    show ((Quotient.refl _).trans _).trans _ = _
    rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
      ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
  refine bijective_iff_has_inverse.2 ⟨tieHom w.symm, fun c => ?_, fun c => ?_⟩
  · exact (tie_tie w.symm w c).trans (by rw [Path.Homotopic.Quotient.symm_trans]; exact hrefl c)
  · exact (tie_tie w w.symm c).trans (by rw [Path.Homotopic.Quotient.trans_symm]; exact hrefl c)

/-- A marking moves to a boundary point joined to its own. -/
theorem BoundaryMarking.nonempty_of_joined (P : BoundaryMarking i a) {a' : A}
    (h : Joined (i a') (i a)) : Nonempty (BoundaryMarking i a') := by
  let q : Quotient (i a') (i a) := .mk h.somePath
  refine ⟨{
    P with
    equiv := P.equiv.trans (MulEquiv.ofBijective _ (bijective_tieHom q))
    path := fun j => q.trans (P.path j)
    equiv_word := fun j => ?_
    exists_joined := fun y hy => P.exists_joined y (h.symm.trans hy) }⟩
  show tieHom q (P.equiv (FreeGroup.mk (P.word j))) = _
  rw [P.equiv_word]
  exact tie_tie q (P.path j) _

section pushforward

variable {j : C(M, M₀)} {jA : C(A, A₀)}

/-- An embedding of pairs carries tied boundary loops to tied boundary loops. -/
theorem mapOfEq_tie (h : ∀ y, j (i y) = i₀ (jA y)) {a y : A} (w : Quotient (i a) (i y))
    (c : Quotient y y) :
    FundamentalGroup.mapOfEq j (h a) (tie w (c.map i)) =
      tie ((w.map j).cast (h a).symm (h y).symm) ((c.map jA).map i₀) := by
  rw [FundamentalGroup.mapOfEq_apply]
  induction w, c using Path.Homotopic.Quotient.ind₂ with | _ w c => ?_
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply, Path.symm_apply]
  split_ifs <;> first | rfl | exact h _

variable (hj : IsEmbedding j) (hjr : IsClopen (range j))
include hj hjr

theorem bijective_mapOfEq_of_isClopen_range {x : M} {y : M₀} (h : j x = y) :
    Bijective (FundamentalGroup.mapOfEq j h) := by
  subst h
  rw [show ⇑(FundamentalGroup.mapOfEq j (rfl : j x = j x)) = fun c : Quotient x x => c.map j from
    funext fun c => (FundamentalGroup.mapOfEq_apply j rfl c).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)]
  exact bijective_quotient_map_of_isClopen_range hj hjr x x

/-- Points of a clopen part joined in the whole space are joined in the part. -/
theorem joined_of_joined_map {x y : M} (h : Joined (j x) (j y)) : Joined x y := by
  obtain ⟨c, -⟩ := (bijective_quotient_map_of_isClopen_range hj hjr x y).2 (.mk h.somePath)
  obtain ⟨p⟩ := c
  exact ⟨p⟩

end pushforward

section relation

variable {j : C(M, M₀)} {jA : C(A, A₀)}

/-- A boundary relation moves along an embedding of pairs with clopen images. -/
theorem BoundaryRelation.nonempty_pushforward (hjA : IsEmbedding jA) (hjAr : IsClopen (range jA))
    (hcomm : ∀ y, j (i y) = i₀ (jA y)) (R : BoundaryRelation i a) :
    Nonempty (BoundaryRelation i₀ (jA a)) := by
  refine ⟨{
    circles := R.circles
    point := fun c => jA (R.point c)
    loop := fun c => (R.loop c).map jA
    path := fun c => ((R.path c).map j).cast (hcomm a).symm (hcomm _).symm
    coeff := R.coeff
    coeff_ne_zero := R.coeff_ne_zero
    loop_ne_one := fun c h => R.loop_ne_one c ?_
    not_joined := fun c d hcd h => R.not_joined hcd (joined_of_joined_map hjA hjAr h)
    sum_eq_zero := ?_ }⟩
  · exact (bijective_quotient_map_of_isClopen_range hjA hjAr _ _).1
      (h.trans (map_one (FundamentalGroup.map jA (R.point c))).symm)
  · have h := congrArg (MonoidHom.toAdditive (Abelianization.map
      (FundamentalGroup.mapOfEq j (hcomm a)))) R.sum_eq_zero
    rw [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h
    rw [map_zsmul]
    refine congrArg (R.coeff c • ·) ?_
    show Additive.ofMul _ = Additive.ofMul (Abelianization.map _ (Abelianization.of _))
    rw [Abelianization.map_of, mapOfEq_tie hcomm]

end relation

section pushforward

variable {j : C(M, M₀)} {jA : C(A, A₀)} (hj : IsEmbedding j) (hjr : IsClopen (range j))
include hj hjr

variable (hjA : IsEmbedding jA) (hjAr : IsClopen (range jA)) (hcomm : ∀ y, j (i y) = i₀ (jA y))
include hjA hjAr hcomm

/-- A marking moves along an embedding of pairs with clopen images. -/
theorem BoundaryMarking.nonempty_pushforward (hpre : i₀ ⁻¹' range j ⊆ range jA)
    (P : BoundaryMarking i a) : Nonempty (BoundaryMarking i₀ (jA a)) := by
  refine ⟨{
    gen := P.gen
    circles := P.circles
    word := P.word
    isBoundarySystem := P.isBoundarySystem
    equiv := P.equiv.trans
      (MulEquiv.ofBijective _ (bijective_mapOfEq_of_isClopen_range hj hjr (hcomm a)))
    point := fun c => jA (P.point c)
    loop := fun c => (P.loop c).map jA
    path := fun c => ((P.path c).map j).cast (hcomm a).symm (hcomm _).symm
    equiv_word := fun c =>
      (congrArg (FundamentalGroup.mapOfEq j (hcomm a)) (P.equiv_word c)).trans
        (mapOfEq_tie hcomm _ _)
    mem_zpowers := fun c g => ?_
    loop_ne_one := fun c h => P.loop_ne_one c ?_
    not_joined := fun c d hcd h => P.not_joined hcd (joined_of_joined_map hjA hjAr h)
    exists_joined := fun y hy => ?_ }⟩
  · obtain ⟨g, rfl⟩ := (bijective_quotient_map_of_isClopen_range hjA hjAr _ _).2 g
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (P.mem_zpowers c g)
    exact ⟨n, ((map_zpow (FundamentalGroup.map jA _) _ n).symm.trans
      (congrArg (FundamentalGroup.map jA (P.point c)) hn))⟩
  · exact (bijective_quotient_map_of_isClopen_range hjA hjAr _ _).1
      (h.trans (map_one (FundamentalGroup.map jA (P.point c))).symm)
  · have hy' : Joined (j (i a)) (i₀ y) := hcomm a ▸ hy
    obtain ⟨p⟩ := hy'
    obtain ⟨y', rfl⟩ := hpre ((isPreconnected_range p.continuous).subset_isClopen hjr
      ⟨_, ⟨0, rfl⟩, p.source.symm ▸ mem_range_self _⟩ ⟨1, p.target⟩)
    obtain ⟨c, hc⟩ := P.exists_joined y' (joined_of_joined_map hj hjr (by rw [hcomm y']; exact ⟨p⟩))
    exact ⟨c, hc.map jA.continuous⟩

end pushforward

end Canon
