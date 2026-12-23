import Canon.Lemmas.MainEquivalence.Zeros.DivisorMap
import Canon.Lemmas.MainEquivalence.Zeros.ExistsZeros
import Canon.Lemmas.MainEquivalence.Zeros.OrderedZeros

/-!
# The degree of the line of a divisor

A tuple of points of a curve is known, up to its order, from the ideal of their graphs. In
particular so is its length. As a section of a line of degree `d` has `d` zeros, the line of a
divisor has the length of the divisor as its degree.

## Main result

* `MainEquivalence.card_eq_of_hom_divisorMap`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Over an integral base the ideal of the graphs of a tuple of points bounds its length. -/
theorem length_le_of_graphsIdeal_eq [IsIntegral S.left] {m n : ℕ} {x : Fin m → (S ⟶ X)}
    {y : Fin n → (S ⟶ X)} (h : graphsIdeal x = graphsIdeal y) : m ≤ n := by
  induction m generalizing n with
  | zero => exact n.zero_le
  | succ m ih =>
    obtain ⟨j, hj⟩ := exists_eq_of_graphsIdeal_le y (y := x 0)
      (h.symm.trans_le ((graphsIdeal_eq_mul x 0).trans_le (mul_le_left _ _)))
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
    rw [graphsIdeal_eq_mul x 0, graphsIdeal_eq_mul y j, hj] at h
    exact Nat.succ_le_succ (ih (eq_of_graphsIdeal_mul_eq _ h))

variable {ι : Type u} [Fintype ι]

/-- **A line of degree `d` maps to the lines of divisors of degree `d` alone.** -/
theorem card_eq_of_hom_divisorMap {ℓ : BunPoint X (lineUnits k)} {d : ℕ}
    (hd : HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ.algebra))
      (ℓ.torsor.associatedBundle (FDComod.character k (1 : ℤ))) d)
    {b : (pointsStack X ι).obj} [Nontrivial ((pointsStack X ι).p.obj b)]
    (f : ℓ ⟶ (divisorMap X ι).obj b) : Fintype.card ι = d := by
  let S := (algSpec (.of k)).obj (op ((pointsStack X ι).p.obj b))
  let x : ι → (S ⟶ X) := b.2
  let φ : MapOver (X ◁ (algSpec (.of k)).map f.map.op) (divisorLine x) ℓ.torsor := f.torsor
  obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum ((pointsStack X ι).p.obj b)))
  obtain ⟨K, _, _, c, y, -⟩ := S.exists_geometricPoint z
  obtain ⟨c, rfl⟩ : ∃ c', Spec.map c' = c := ⟨_, Spec.map_preimage c⟩
  let := c.hom.toAlgebra
  let T := (algSpec (.of k)).obj (op (.of k K))
  let y : T ⟶ S := y
  let m := (MapOver.ofPullback (divisorLine x) (X ◁ y)).compOver φ
    (MonoidalCategory.whiskerLeft_comp X y _).symm
  have hm := isIso_pullbackComparison m (FDComod.character k (1 : ℤ))
  have hL := (hd K _ (y ≫ (algSpec (.of k)).map f.map.op)).of_iso (@asIso _ _ _ _ _ hm)
  have h := (hasZeros_divisorSection x).pullback y
  have := ((divisorLine x).pullback (X ◁ y)).flat
  have := ((divisorLine x).pullback (X ◁ y)).surjective
  have : IsIntegral T.left := inferInstanceAs (IsIntegral (Spec (.of K)))
  have : IsIntegral (X ⊗ T).left := hL.choose
  have e := graphsIdeal_comp_equiv (Fintype.equivFin ι).symm fun i ↦ y ≫ x i
  obtain ⟨x', hx'⟩ := SectionOfLine.exists_hasZeros_of_hasLineDegree hL _ (h.symm.trans_ne fun h₀ ↦
    graphsIdeal_ne_bot _ (e.trans (le_bot_iff.1
      (Scheme.IdealSheafData.le_of_comap_le _ (h₀.trans_le bot_le)))))
  have h' := e.trans (Scheme.IdealSheafData.eq_of_comap_eq _ (h.trans hx'.symm))
  exact (length_le_of_graphsIdeal_eq h').antisymm (length_le_of_graphsIdeal_eq h'.symm)

end MainEquivalence

end
