import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OverPoint

/-!
# Pieces over interior cut boxes

For a framed bordism over the point, the pieces over interior cut boxes are, with their framings,
the pieces of its framed manifold, included into `ℝ^∞ × ℝ^n`.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism.CutBoxes

variable {n : ℕ} {k : MultiSimplex n}
  (b : StructuredFamily (framingStructure n) 1 (fun i ↦ (k i).len) (SimplexCategory.mk 0))

/-- A piece over interior cut boxes is the piece of the framed manifold. -/
theorem member_toFamilyBoxes
    (X : (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory)
    (β : Fin (1 * ∏ i, (X.obj.index i).len)) :
    FamilyBoxes.member b.family (𝟙 (SegalGamma.mk 1))
        ((toFamilyBoxes k b.family.intervals).obj X) β =
      (b.family.isBordismFamily_total.thickenedManifold b.str).overPoint
        (((pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k
          b.family.intervals).obj X.obj).member (Fin.cast (Nat.one_mul _) β)) := by
  have hβ : (finProdFinEquiv.symm β).2 = Fin.cast (Nat.one_mul _) β := Fin.ext <| by
    show (β : ℕ) % _ = β
    exact Nat.mod_eq_of_lt (lt_of_lt_of_eq β.2 (Nat.one_mul _))
  ext p
  constructor
  · rintro ⟨hb, γ, -, hγ⟩
    have hs : TopologicalSimplex.map ((toFamilyBoxes k b.family.intervals).obj X).toParam p.2 =
        point₀ := eq_point₀ _
    rw [hs] at hγ
    have hT : (p.1, point₀) ∈ b.family.total := mem_iUnion.2 ⟨γ, hγ⟩
    obtain ⟨v, hv, e⟩ : p.1 ∈ inclLinear n _ '' b.family.isBordismFamily_total.points := by
      rw [b.family.isBordismFamily_total.image_points]
      exact hT
    refine ⟨v, ⟨⟨v, hv⟩, ?_, rfl⟩, e⟩
    show v.2 ∈ X.obj.box (Fin.cast (Nat.one_mul _) β)
    have e₂ : v.2 = p.1.2 := congrArg Prod.snd e
    rw [← hβ, e₂]
    exact hb
  · rintro ⟨v, ⟨⟨w, hw⟩, hbox, rfl⟩, e⟩
    have e₂ : w.2 = p.1.2 := congrArg Prod.snd e
    refine ⟨?_, ?_⟩
    · intro i
      change w.2 ∈ X.obj.box (Fin.cast (Nat.one_mul _) β) at hbox
      rw [← hβ, e₂] at hbox
      exact hbox i
    · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hw
      refine ⟨γ, congrArg some (Subsingleton.elim (α := Fin 1) _ _), ?_⟩
      rw [← e]
      rw [eq_point₀ (TopologicalSimplex.map _ p.2)]
      exact hγ

/-- The framing of a piece over interior cut boxes is that of the framed manifold. -/
theorem memberFraming_toFamilyBoxes
    (X : (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory)
    (β : Fin (1 * ∏ i, (X.obj.index i).len)) :
    HEq (FamilyBoxes.memberFraming b.str (𝟙 (SegalGamma.mk 1))
        ((toFamilyBoxes k b.family.intervals).obj X) β)
      ((b.family.isBordismFamily_total.thickenedManifold b.str).overPointFraming
        (((pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k
          b.family.intervals).obj X.obj).member (Fin.cast (Nat.one_mul _) β))) := by
  refine Framing.heq_of_vec_eq (member_toFamilyBoxes b X β) fun p hp hp' ↦ funext fun i ↦ ?_
  refine Eq.trans ?_ (b.family.isBordismFamily_total.inclLinear_vec b.str _ i).symm
  refine congrArg (fun q ↦ b.str.vec q i) (Subtype.ext (Prod.ext ?_ ?_))
  · exact (FramedSubmanifold.inclLinear_underPoint _ _ ⟨p, hp'⟩).symm
  · exact eq_point₀ _

end Canon.Bordism.CutBoxes
