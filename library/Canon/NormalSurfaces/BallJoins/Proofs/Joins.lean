/-
Finitely many balls joined along discs.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.DiscJoins
import Canon.NormalSurfaces.BallJoins.Proofs.Union
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Balls joined along discs

A ball with finitely many disjoint balls attached along discs is a ball.  Two discs that meet in
an arc of both rims make a disc, so balls that close up round an arc are joined by the same rule.

## Main results

* `NormalSurfaces.isBallPair_disc_union`: two discs meeting in an arc.
* `NormalSurfaces.isBallPair_union_of_two_discs`: two balls meeting in two such discs.
* `NormalSurfaces.isBallPair_union_biUnion`: disjoint balls attached to one ball.
-/

open Set Topology BallCut

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Two discs that meet in an arc of both rims make a disc. -/
theorem isBallPair_disc_union {D D' A C C' E : Set X}
    (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C)
    (hD' : IsBallPair (EuclideanSpace ℝ (Fin 2)) D' C') (hA : IsBallPair ℝ A E) (hint : D ∩ D' = A)
    (hAC : A ⊆ C) (hAC' : A ⊆ C') :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (D ∪ D') ((D ∩ C ∪ D' ∩ C') \ (A \ E)) :=
  isBallPair_congr_model Complex.orthonormalBasisOneI.repr
    (isBallPair_union_of_arc (isBallPair_congr_model Complex.orthonormalBasisOneI.repr.symm hD)
      (isBallPair_congr_model Complex.orthonormalBasisOneI.repr.symm hD') hA hint hAC hAC')

/-- Two balls that meet in two discs, which meet in an arc of both rims, make a ball. -/
theorem isBallPair_union_of_two_discs {B B' R R' D D' A C C' E : Set X}
    (hB : IsBallPair (EuclideanSpace ℝ (Fin 3)) B R)
    (hB' : IsBallPair (EuclideanSpace ℝ (Fin 3)) B' R')
    (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C)
    (hD' : IsBallPair (EuclideanSpace ℝ (Fin 2)) D' C')
    (hA : IsBallPair ℝ A E) (hint : B ∩ B' = D ∪ D') (hDD : D ∩ D' = A) (hAC : A ⊆ C)
    (hAC' : A ⊆ C') (hR : D ∪ D' ⊆ R) (hR' : D ∪ D' ⊆ R') :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (B ∪ B')
      ((B ∩ R ∪ B' ∩ R') \ ((D \ C) ∪ (D' \ C') ∪ (A \ E))) := by
  have h := isBallPair_union hB hB' (isBallPair_disc_union hD hD' hA hDD hAC hAC') hint hR hR'
  convert h using 2
  subst hDD
  ext x
  have h1 : x ∈ D → x ∈ D' → x ∈ C := fun h h' => hAC ⟨h, h'⟩
  have h2 : x ∈ D → x ∈ D' → x ∈ C' := fun h h' => hAC' ⟨h, h'⟩
  simp only [mem_union, mem_sdiff, mem_inter_iff]
  tauto

omit [TopologicalSpace X] [T2Space X] in
/-- The sphere of a union from that of the part before it. -/
private theorem rim_union {U Q O B' Q' D C : Set X} (hQ : Q ⊆ U) (hQB : Q' ⊆ B')
    (hO : Disjoint B' O) :
    (U ∩ (Q \ O) ∪ Q') \ (D \ C) = (Q ∪ Q') \ (O ∪ D \ C) := by
  ext x
  have h1 : x ∈ Q → x ∈ U := fun h => hQ h
  have h2 : x ∈ Q' → x ∉ O := fun h => disjoint_left.1 hO (hQB h)
  simp only [mem_union, mem_sdiff, mem_inter_iff]
  tauto

/-- A ball with disjoint balls attached along discs in the spheres is a ball. -/
theorem isBallPair_union_biUnion {ι : Type*} {K R : Set X}
    (hK : IsBallPair (EuclideanSpace ℝ (Fin 3)) K R)
    {s : Finset ι} {B S D C : ι → Set X}
    (hB : ∀ i ∈ s, IsBallPair (EuclideanSpace ℝ (Fin 3)) (B i) (S i))
    (hD : ∀ i ∈ s, IsBallPair (EuclideanSpace ℝ (Fin 2)) (D i) (C i))
    (hint : ∀ i ∈ s, K ∩ B i = D i)
    (hDR : ∀ i ∈ s, D i ⊆ R) (hDS : ∀ i ∈ s, D i ⊆ S i)
    (hdisj : (s : Set ι).PairwiseDisjoint B) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (K ∪ ⋃ i ∈ s, B i)
      ((K ∩ R ∪ ⋃ i ∈ s, B i ∩ S i) \ ⋃ i ∈ s, D i \ C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := hK
    simpa using ⟨a.trans (Homeomorph.refl _), fun x => by simpa [x.2] using ha x⟩
  | insert i s hi ih =>
    simp only [Finset.coe_insert, pairwiseDisjoint_insert_of_notMem (s := (s : Set ι)) hi]
      at hdisj
    simp only [Finset.mem_insert, forall_eq_or_imp] at hB hD hint hDR hDS
    have hdi : ∀ j ∈ s, ∀ x ∈ B i, x ∉ B j := fun j hj x hx =>
      disjoint_left.1 (hdisj.2 j hj) hx
    have hDB : ∀ j ∈ s, D j ⊆ B j := fun j hj => hint.2 j hj ▸ inter_subset_right
    have hDBi : D i ⊆ B i := hint.1 ▸ inter_subset_right
    have hDK : D i ⊆ K := hint.1 ▸ inter_subset_left
    have h0 := ih hB.2 hD.2 hint.2 hDR.2 hDS.2 hdisj.1
    have hinter : (K ∪ ⋃ j ∈ s, B j) ∩ B i = D i := by
      rw [union_inter_distrib_right, hint.1, union_eq_left]
      rintro x ⟨hx, hxi⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      exact absurd hxj (hdi j hj x hxi)
    have hsub : D i ⊆ (K ∩ R ∪ ⋃ j ∈ s, B j ∩ S j) \ ⋃ j ∈ s, D j \ C j :=
      fun x hx => ⟨.inl ⟨hDK hx, hDR.1 hx⟩, fun hx' => by
        obtain ⟨j, hj, hxj, -⟩ := mem_iUnion₂.1 hx'
        exact hdi j hj x (hDBi hx) (hDB j hj hxj)⟩
    have h := isBallPair_union h0 hB.1 hD.1 hinter hsub hDS.1
    convert h using 1
    · simp only [Finset.set_biUnion_insert]; ac_rfl
    · rw [rim_union (union_subset (inter_subset_left.trans subset_union_left)
          ((iUnion₂_mono fun _ _ => inter_subset_left).trans subset_union_right))
        inter_subset_left (disjoint_left.2 fun x hxi hx => ?_)]
      · simp only [Finset.set_biUnion_insert]; ac_rfl
      · obtain ⟨j, hj, hxj, -⟩ := mem_iUnion₂.1 hx
        exact hdi j hj x hxi (hDB j hj hxj)

end NormalSurfaces
