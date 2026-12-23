import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.Kernels.FramedProducts

/-!
# Pairs of points of the affine Grassmannian with one point fixed

A loop over the ground ring gives a point of the affine Grassmannian.  The pairs of points with this
point at one place are a strict pullback of all pairs.

## Main definitions and results

* `SatakeTheory.OneLabel.groundPair`: these pairs.
* `SatakeTheory.OneLabel.isPullback_groundPair`: the pullback.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open DerivedGeometry.ClassicalPrestack (toFinal pointsMap)

namespace SatakeTheory.OneLabel

private theorem ite_inv_mul_mem {G G' : Type*} [Group G] [Group G'] (φ : G →* G') (S : Subgroup G')
    {a b : G} {a' b' : G'} (ha : a'⁻¹ * φ a ∈ S) (hb : φ b = b') (p : Prop) [Decidable p] :
    (if p then a' else b')⁻¹ * φ (if p then a else b) ∈ S := by
  split_ifs
  · exact ha
  · rw [hb, inv_mul_cancel]
    exact one_mem S

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
  (g : LoopGroup k H (CommAlgCat.of k k)) (i : Fin 2)

/-- The pairs of points of the affine Grassmannian with a point at the place `i` and the point of a
loop over the ground ring at the other place. -/
def groundPair : (framedChains k H 1).toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory where
  toFunctor :=
    { obj := fun P : FramedChain k H 1 => (⟨P.base, fun j =>
        if j = i then P.loop 0 else (LoopFamily.ofGround g).loop P.base⟩ : FramedChain k H 2)
      map := fun {P Q : FramedChain k H 1} (f : FramedChain.Hom P Q) => (⟨f.base, fun j =>
        ite_inv_mul_mem _ _ (f.isArc 0)
          ((LoopFamily.ofGround g).loops_loop (Z := ClassicalPrestack.base k) f.base) _⟩ :
        FramedChain.Hom ⟨P.base, fun j => if j = i then P.loop 0 else _⟩
          ⟨Q.base, fun j => if j = i then Q.loop 0 else _⟩) }
  w := rfl

/-- The point at the place `i`. -/
theorem groundPair_framedRestrict_self :
    (groundPair g i).comp (framedRestrict k H ![i]) = BasedFunctor.id _ := by
  have w (P : FramedChain k H 1) : ((groundPair g i).obj P).loop ∘ ![i] = P.loop := by
    funext j
    obtain rfl := Subsingleton.elim j 0
    exact if_pos rfl
  exact based_ext <| CategoryTheory.Functor.hext
    (fun P : FramedChain k H 1 => congrArg (FramedChain.mk P.base) (w P))
    fun (P Q : FramedChain k H 1) _ => FramedChain.hom_heq (w P) (w Q) rfl

/-- The point at the other place. -/
theorem groundPair_framedRestrict_rev : (groundPair g i).comp (framedRestrict k H ![i.rev]) =
    (framedChains k H 1).toFinal.comp (LoopFamily.ofGround g).point := by
  have w (P : FramedChain k H 1) : ((groundPair g i).obj P).loop ∘ ![i.rev] =
      fun _ => (LoopFamily.ofGround g).loop P.base := by
    funext j
    obtain rfl := Subsingleton.elim j 0
    exact if_neg (by fin_cases i <;> decide)
  exact based_ext <| CategoryTheory.Functor.hext
    (fun P : FramedChain k H 1 => congrArg (FramedChain.mk P.base) (w P))
    fun (P Q : FramedChain k H 1) _ => FramedChain.hom_heq (w P) (w Q) rfl

/-- **Pairs with one point fixed** are a strict pullback. -/
theorem isPullback_groundPair : IsPullback (pointsMap (groundPair g i))
    (pointsMap (framedChains k H 1).toFinal) (pointsMap (framedRestrict k H ![i.rev]))
    (pointsMap (LoopFamily.ofGround g).point) := by
  have hi {j : Fin 2} (hj : j ≠ i) : j = i.rev := by
    revert hj
    fin_cases i <;> fin_cases j <;> simp
  refine isPullback_nerveMap_of_existsUnique
    (congrArg BasedFunctor.toFunctor (groundPair_framedRestrict_rev g i))
    (fun (e : FramedChain k H 2) (a : CommAlgCat.{u} k) h => ?_)
    fun {x y : FramedChain k H 1} (f : FramedChain.Hom _ _) (f' : x.base ⟶ y.base) h => ?_
  · obtain ⟨R, l⟩ := e
    obtain ⟨rfl, h⟩ := FramedChain.mk.inj h
    replace h : l i.rev = (LoopFamily.ofGround g).loop R := congrFun (eq_of_heq h) 0
    refine ⟨(⟨R, fun _ => l i⟩ : FramedChain k H 1),
      ⟨congrArg (FramedChain.mk R) (funext fun j => ?_), rfl⟩, fun (d : FramedChain k H 1) hd => ?_⟩
    · by_cases hj : j = i
      · exact (if_pos hj).trans (congrArg l hj.symm)
      · exact (if_neg hj).trans (h.symm.trans (congrArg l (hi hj).symm))
    · obtain ⟨R', l'⟩ := d
      obtain ⟨rfl, h'⟩ := FramedChain.mk.inj hd.1
      refine congrArg (FramedChain.mk R') (funext fun j => ?_)
      obtain rfl := Subsingleton.elim j 0
      exact (if_pos rfl).symm.trans (congrFun (eq_of_heq h') i)
  · obtain rfl : f.base = f' := FramedChain.base_eq _ _ h
    have e (z : FramedChain k H 1) : FramedChain.loop ((groundPair g i).obj z) i = z.loop 0 :=
      if_pos rfl
    refine ⟨(⟨f.base, fun j => ?_⟩ : FramedChain.Hom x y), ⟨rfl, rfl⟩,
      fun t ht => FramedChain.Hom.ext ht.2⟩
    obtain rfl := Subsingleton.elim j 0
    exact (congrArg (· ∈ (ArcGroup.toLoopGroup k H y.base).range) (congrArg₂
      (fun a b => a⁻¹ * (DiscChange.ofUnit f.base 1).loops H b) (e y) (e x))).mp (f.isArc i)

end SatakeTheory.OneLabel

end
