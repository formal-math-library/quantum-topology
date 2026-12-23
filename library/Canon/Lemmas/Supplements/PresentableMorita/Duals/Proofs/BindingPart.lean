import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointDuals
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.NamedDescent

/-!
# Duals of points in a closed set of edges, from binding data

Over a closed set of edges of a Segal diagram, binding data of a cap and of a cup on edges in the
set, with invertible snakes and a horizontal snake, give duals of the family of the object among
the chains with edges in the set.

## Main results

* `HigherCat.GammaFibred.IsClosedSet.exists_duals_of_bindingData`
* `HigherCat.GammaFibred.IsClosedSet.exists_duals_of_pairs`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita SquareData Bridge

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} {hA : IsSegalDiagram A}
  {P : Set (SSet.π₀ (((A.obj ((1 : ℕ) : SegalGamma)) _⦋1⦌) _⦋0⦌))} (hP : IsClosedSet A P)

/-- Binding data of a cap and a cup on edges in a closed set, with invertible snakes and a
horizontal snake, give duals in the set. -/
theorem IsClosedSet.exists_duals_of_bindingData {B σB : (groundCalculus hA).Ob 0}
    {e c : (weakCalculus hA).Mor 0}
    (L : BindingData (groundHom hA).toHom e ((groundCalculus hA).ten B σB)
      ((groundCalculus hA).unit 0))
    (M : BindingData (groundHom hA).toHom c ((groundCalculus hA).unit 0)
      ((groundCalculus hA).ten σB B))
    (es : (weakCalculus hA).src e = (groundHom hA).ob ((groundCalculus hA).ten B σB))
    (et : (weakCalculus hA).tgt e = (weakCalculus hA).unit 0)
    (cs : (weakCalculus hA).src c = (weakCalculus hA).unit 0)
    (ct : (weakCalculus hA).tgt c = (groundHom hA).ob ((groundCalculus hA).ten σB B))
    (hs : ∀ h, (weakCalculus hA).families.IsIso ((weakCalculus hA).families.comp
      ((weakCalculus hA).families.tenM
        ((weakCalculus hA).families.one ((gammaGround hA).U.ob (WeakCalculus.Family.of B)))
        (WeakCalculus.FamilyHom.of c))
      ((weakCalculus hA).families.tenM (WeakCalculus.FamilyHom.of e)
        ((weakCalculus hA).families.one ((gammaGround hA).U.ob (WeakCalculus.Family.of B)))) h))
    (hs' : ∀ h, (weakCalculus hA).families.IsIso ((weakCalculus hA).families.comp
      ((weakCalculus hA).families.tenM (WeakCalculus.FamilyHom.of c)
        ((weakCalculus hA).families.one ((gammaGround hA).U.ob (WeakCalculus.Family.of σB))))
      ((weakCalculus hA).families.tenM
        ((weakCalculus hA).families.one ((gammaGround hA).U.ob (WeakCalculus.Family.of σB)))
        (WeakCalculus.FamilyHom.of e)) h))
    (H : BindingData.HorizontalSnake (groundCalculus hA).families (WeakCalculus.Family.of B)
      (WeakCalculus.Family.of σB) (WeakCalculus.Family.of L.E) (WeakCalculus.Family.of M.E)
      (WeakCalculus.FamilyHom.of L.p) (WeakCalculus.FamilyHom.of M.o))
    (hB : HasTotalsIn hA P (WeakCalculus.Family.of B))
    (hσ : HasTotalsIn hA P (WeakCalculus.Family.of σB))
    (hL : HasTotalsIn hA P (WeakCalculus.Family.of L.E))
    (hM : HasTotalsIn hA P (WeakCalculus.Family.of M.E)) :
    ∃ D : (Ground.part (hP.isPart hA)).Duals ⟨WeakCalculus.Family.of B, hB⟩,
      D.σB.1 = WeakCalculus.Family.of σB ∧ D.duals.e = WeakCalculus.FamilyHom.of e := by
  have hten : ∀ x y : (groundCalculus hA).Ob 0,
      WeakCalculus.Family.of ((groundCalculus hA).ten x y) =
        (WeakCalculus.Family.of x).tensor (WeakCalculus.Family.of y) :=
    fun x y => (WeakCalculus.Family.tensor_of x y).symm
  obtain ⟨L', hLE, hLp, -⟩ := BindingData.exists_of_eq L.families (hten B σB) rfl
  obtain ⟨M', hME, -, hMo⟩ := BindingData.exists_of_eq M.families rfl (hten σB B)
  have key : ∀ x y : (groundCalculus hA).Ob 0,
      WeakCalculus.Family.of ((groundHom hA).ob ((groundCalculus hA).ten x y)) =
        ((groundHom hA).family (WeakCalculus.Family.of x)).tensor
          ((groundHom hA).family (WeakCalculus.Family.of y)) := fun x y => by
    rw [(groundHom hA).family_of, (groundHom hA).family_of, WeakCalculus.Family.tensor_of,
      (groundHom hA).ob_ten]
  obtain ⟨D, h, h'⟩ := Ground.Duals.exists_of_sources (G := Ground.part (hP.isPart hA))
    ((hP.isPart hA).objectSources
      (BindingData.objectSources (C₀ := (gammaGround hA).base) (C := (gammaGround hA).cells)
        L' M' (fun _ => trivial) ((congrArg WeakCalculus.Family.of es).trans (key B σB))
        (congrArg WeakCalculus.Family.of et) (congrArg WeakCalculus.Family.of cs)
        ((congrArg WeakCalculus.Family.of ct).trans (key σB B)) hs hs'
        (by rw [hLE, hME, hLp, hMo]; exact H))
      hB hσ ((congrArg (HasTotalsIn hA P) hLE).mpr hL) ((congrArg (HasTotalsIn hA P) hME).mpr hM))
  exact ⟨D, congrArg Subtype.val h, h'⟩

/-- Duals in a closed set of the family of a point with its cap follow from duals built from both
snakes of its cap and cup. -/
theorem IsClosedSet.exists_duals_of_pairs {σ : (groundCalculus hA).Hom (groundCalculus hA)}
    (K : PointPairs σ) (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) 0)
    (hz : HasTotalsIn hA P (groundFamily hA z))
    (h : (∀ h, (weakCalculus hA).families.IsIso ((weakCalculus hA).families.comp
        ((weakCalculus hA).families.tenM ((weakCalculus hA).families.one
          ((gammaGround hA).U.ob (WeakCalculus.Family.of (groundPoint hA z))))
          (WeakCalculus.FamilyHom.of (K.cup (Nat.zero_le 1) z)))
        ((weakCalculus hA).families.tenM (WeakCalculus.FamilyHom.of (K.cap (Nat.zero_le 1) z))
          ((weakCalculus hA).families.one
            ((gammaGround hA).U.ob (WeakCalculus.Family.of (groundPoint hA z))))) h)) →
      (∀ h, (weakCalculus hA).families.IsIso ((weakCalculus hA).families.comp
        ((weakCalculus hA).families.tenM (WeakCalculus.FamilyHom.of (K.cup (Nat.zero_le 1) z))
          ((weakCalculus hA).families.one
            ((gammaGround hA).U.ob (WeakCalculus.Family.of (σ.ob (groundPoint hA z))))))
        ((weakCalculus hA).families.tenM ((weakCalculus hA).families.one
          ((gammaGround hA).U.ob (WeakCalculus.Family.of (σ.ob (groundPoint hA z)))))
          (WeakCalculus.FamilyHom.of (K.cap (Nat.zero_le 1) z))) h)) →
      ∃ D : (Ground.part (hP.isPart hA)).Duals ⟨groundFamily hA z, hz⟩,
        D.σB.1 = WeakCalculus.Family.of (σ.ob (groundPoint hA z)) ∧
        D.duals.e = WeakCalculus.FamilyHom.of (K.cap (Nat.zero_le 1) z)) :
    ∃ D : (Ground.part (hP.isPart hA)).Duals ⟨groundFamily hA z, hz⟩,
      D.σB.1 = K.reversal.σ.ob (groundFamily hA z) ∧
      D.duals.e = K.reversal.cap (groundFamily hA z) := by
  have hx : K.reversal.IsPoint (n := 0) (groundFamily hA z) := ⟨(Nat.zero_le 1), z, rfl⟩
  have ec : K.reversal.cap (n := 0) (groundFamily hA z) =
      WeakCalculus.FamilyHom.of (K.cap (Nat.zero_le 1) z) :=
        K.capFamily_groundFamily (Nat.zero_le 1) z
  have eu : K.reversal.cup (n := 0) (groundFamily hA z) =
      WeakCalculus.FamilyHom.of (K.cup (Nat.zero_le 1) z) :=
        K.cupFamily_groundFamily (Nat.zero_le 1) z
  have eσ : K.reversal.σ.ob (n := 0) (groundFamily hA z) =
      WeakCalculus.Family.of (σ.ob (groundPoint hA z)) := σ.family_of _
  have k := K.reversal.snake hx
  have k' := K.reversal.snake' hx
  rw [ec, eu] at k k'
  rw [eσ] at k'
  rw [ec, eσ]
  exact h k k'

end HigherCat.GammaFibred
