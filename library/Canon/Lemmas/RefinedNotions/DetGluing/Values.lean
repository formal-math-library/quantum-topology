/-
Bases adapted to the Mayer–Vietoris sequence in terms of functions on points and paths.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.Coordinates
import Canon.Lemmas.RefinedNotions.DetGluing.MayerVietoris
import Canon.Lemmas.RefinedNotions.DetGluing.Sequence

/-!
# Bases adapted to the Mayer–Vietoris sequence

## Main statements

* `RefinedNotions.DetGluing.exists_of_isExtension`: the connecting homomorphism of the sequence.
-/

open AlgebraicTopology DetCohomology Function Module Set StatementNotions.OpenModuli

universe u

namespace RefinedNotions.DetGluing

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {f : C(S, Z)} {g : C(T, Z)}

/-- The connecting homomorphism of the Mayer–Vietoris sequence: a class `y` of the common part is
extended to a function on the first piece, and its differences are a cocycle that is zero on the
second piece. -/
theorem exists_of_isExtension {y : Cohomology A 0} {z : Cohomology Z 1}
    (h : IsExtension f g (relativeCohomology.connecting ℤ ℤ A ∅ 0 y) z) :
    ∃ F c, (relRestrict ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅)).φ₀ F =
        (relH0Equiv ∅ y).1 ∧
      relCoboundary ∅ F = (relRestrict f (mapsTo_empty f ∅)).φ₁ c ∧
        (relRestrict g (mapsTo_empty g ∅)).φ₁ c = 0 ∧
          (LinearMap.range (relCoboundary ∅)).mkQ c = relH1Equiv ∅ z := by
  obtain ⟨hf, w, hw, rfl⟩ := h
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (relH1Equiv _ w)
  obtain ⟨F, n, hF, hn, hy⟩ := exists_connecting y
  have h := relH1Equiv_map (h := hf) hc
  rw [hw, ← hy] at h
  obtain ⟨G, hG⟩ := (Submodule.Quotient.eq _).1 h
  refine ⟨F + (relRestrict (.id S) (mapsTo_empty _ A)).φ₀ G,
    (relRestrict (.id Z) (mapsTo_empty _ _)).φ₁ c, ?_, ?_, ?_, relH1Equiv_map hc⟩
  · rw [map_add, hF]
    refine add_eq_left.2 (Subtype.ext (funext fun a => G.2 a a.2))
  · rw [map_add, hn, (relRestrict (.id S) (mapsTo_empty _ A)).comm, hG, map_sub,
      add_sub_cancel]
    rfl
  · exact Subtype.ext (funext fun x => funext fun y => funext fun p =>
      c.2.eq_zero _ fun t => .inr ⟨p t, rfl⟩)

namespace MayerVietorisBases

variable {k : C(A, T)} {m l r e : ℕ} (x : MayerVietorisBases f g k m l r e)

theorem toSum_whole₀ (i : Fin m) :
    (toSum (relRestrict g (mapsTo_empty g ∅)) (relRestrict f (mapsTo_empty f ∅))).φ₀
        (x.whole₀.map (relH0Equiv ∅) i) =
      (x.pieces₀.map ((relH0Equiv ∅).prodCongr (relH0Equiv ∅))).map (kerSum _ _) (i.castAdd l) := by
  rw [Basis.map_apply, Basis.map_apply, Basis.map_apply, ← x.restrict₀]
  exact Prod.ext (relH0Equiv_map _).symm (relH0Equiv_map _).symm

theorem difference_pieces₀ (i : Fin l) :
    (DetGluing.difference (relRestrict k (mapsTo_empty k ∅))
      (relRestrict ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅))).φ₀
        ((x.pieces₀.map ((relH0Equiv ∅).prodCongr (relH0Equiv ∅))).map (kerSum _ _) (i.natAdd m)) =
      x.common.map (relH0Equiv ∅) (i.natAdd r) := by
  rw [Basis.map_apply, Basis.map_apply, Basis.map_apply, ← x.difference, map_sub,
    Submodule.coe_sub, relH0Equiv_map, relH0Equiv_map]
  exact neg_add_eq_sub _ _

theorem exists_common (i : Fin r) : ∃ F c,
    (DetGluing.difference (relRestrict k (mapsTo_empty k ∅))
      (relRestrict ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅))).φ₀ F =
        x.common.map (relH0Equiv ∅) (i.castAdd l) ∧
    (relCoboundary ∅).prodMap (relCoboundary ∅) F =
      (toSum (relRestrict g (mapsTo_empty g ∅)) (relRestrict f (mapsTo_empty f ∅))).φ₁ c ∧
    (LinearMap.range (relCoboundary ∅)).mkQ c =
      x.whole₁.map (relH1Equiv ∅) (i.castAdd e) := by
  obtain ⟨F, c, hF, hc, hc', h⟩ := exists_of_isExtension (x.connecting i)
  refine ⟨(0, F), c, ?_, ?_, ?_⟩
  · rw [Basis.map_apply, ← hF]
    simp [DetGluing.difference]
  · exact Prod.ext ((map_zero (relCoboundary ∅)).trans hc'.symm) hc
  · rw [Basis.map_apply, h]

theorem exists_whole₁ (i : Fin e) : ∃ c, (LinearMap.range (relCoboundary ∅)).mkQ c =
      x.whole₁.map (relH1Equiv ∅) (i.natAdd r) ∧
    (LinearMap.range ((relCoboundary ∅).prodMap (relCoboundary ∅))).mkQ
      ((toSum (relRestrict g (mapsTo_empty g ∅)) (relRestrict f (mapsTo_empty f ∅))).φ₁ c) =
        (x.pieces₁.map ((relH1Equiv ∅).prodCongr (relH1Equiv ∅))).map (cokerSum _ _).symm i := by
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (relH1Equiv ∅ (x.whole₁ (i.natAdd r)))
  refine ⟨c, by rw [Basis.map_apply, hc], ?_⟩
  rw [Basis.map_apply, Basis.map_apply, LinearEquiv.eq_symm_apply, cokerSum_mkQ, ← x.restrict₁]
  exact Prod.ext (relH1Equiv_map hc) (relH1Equiv_map hc)

end MayerVietorisBases

end RefinedNotions.DetGluing
