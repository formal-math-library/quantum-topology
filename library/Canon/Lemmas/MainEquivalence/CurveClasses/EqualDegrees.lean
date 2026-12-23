import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.MainEquivalence.CurveClasses.BorelWords
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreeForms
import Canon.Lemmas.MainEquivalence.CurveClasses.WordLine
import Canon.Lemmas.MainEquivalence.Parabolic.LeviReduction
import Canon.Lemmas.MainEquivalence.Transversality.RegularPoints
import Canon.MainEquivalence.BundleClass

/-!
# Bundles of equal degree are joined

Two bundles on a curve whose degrees differ by a sum of coroots are members of one family over the
affine line: on suitable charts of the curve their transitions differ by a product of root elements.

## Main results

* `SatakeTheory.MainEquivalence.IsDegree.joined`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands ClassicalLanglands.BunG
  HopfAlgebra LanglandsStatement MonoidalCategory Opposite Polynomial TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {T : TwoChartTorsor H C k} {ψ : k ⊗[k] C.A →ₐ[k] F} {s : T.RationalPoint ψ}
  {x : Place k F} {a c : Points k H F}

/-- A rational point is regular if a translate by an integral point is. -/
theorem IsRegularAt.of_act (h : (s.act a).IsRegularAt x) (ha : a ∈ integralPoints k H x) :
    s.IsRegularAt x := by
  have h := h.act (inv_mem ha)
  rwa [act_act, mul_inv_cancel, IsRegularAt, show (s.act 1).eval = s.eval from T.P.act_one _] at h

/-- A translate of a rational point is regular if one that differs by an integral point is. -/
theorem IsRegularAt.of_inv_mul_mem (h : (s.act a).IsRegularAt x)
    (hc : c⁻¹ * a ∈ integralPoints k H x) : (s.act c).IsRegularAt x :=
  of_act (by rwa [act_act, mul_inv_cancel_left]) hc

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {T T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {ι Λ Y : Type*}
  [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {d d' : Λ →+ ℤ}

/-- **Bundles whose degrees differ by a sum of coroots** are members of one family. -/
theorem IsDegree.joined (h : IsDegree b T d) (h' : IsDegree b T' d')
    (hQ : (AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)).FiniteIndex)
    (hd : d - d' ∈ AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)) :
    BunPoint.Joined (X := X) ⟨.of k k, T⟩ ⟨.of k k, T'⟩ := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  have := CurveBridge.isIntegral X.hom
  obtain ⟨β, rfl, hβ⟩ := h.exists_borelForm
  obtain ⟨β', rfl, hβ'⟩ := h'.exists_borelForm
  obtain ⟨z, p, g, g', w, hz, hg, h₁, h₀, hw⟩ := CellDatum.BorelForm.exists_word hQ hd
  obtain ⟨C, hC₀, hC₁⟩ := Picard.exists_twoChartCover_regular_iff X.hom (t := z) hz
  have hc (x : Place k (FunctionField X)) :
      (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ x.ring ↔ z ∈ x.ring) ∧
        ((FunctionField.ofOverlap C (C.toTwoChartCurve.coord k))⁻¹ ∈ x.ring ↔ z⁻¹ ∈ x.ring) := by
    obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq x
    let y : closedPoints X.left := ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
    exact ⟨(coord_mem_ring_iff C x).1.trans (hC₀ y), (coord_mem_ring_iff C x).2.trans (hC₁ y)⟩
  let B := restriction C ⟨.of k k, T⟩
  let B' := restriction C ⟨.of k k, T'⟩
  obtain ⟨q, hq⟩ := hβ B
  obtain ⟨q', hq'⟩ := hβ' B'
  have h₁' (x : Place k (FunctionField X))
      (hx : (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k))⁻¹ ∈ x.ring) :
      q.IsRegularAt x ∧ (q'.act (D.tor p)).IsRegularAt x :=
    ⟨(hq x).of_act (h₁ x ((hc x).2.1 hx)).1, (hq' x).of_inv_mul_mem (h₁ x ((hc x).2.1 hx)).2⟩
  have h₀' (x : Place k (FunctionField X))
      (hx : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ x.ring) :
      (q.act g).IsRegularAt x ∧ ((q'.act (D.tor p)).act g').IsRegularAt x :=
    ⟨(hq x).of_inv_mul_mem (h₀ x ((hc x).1.1 hx)).1, by
      rw [TwoChartTorsor.RationalPoint.act_act]
      exact (hq' x).of_inv_mul_mem (h₀ x ((hc x).1.1 hx)).2⟩
  obtain ⟨T₁, ⟨m₀⟩, ⟨m₁⟩⟩ := TwoChartTorsor.exists_line_of_word D (isFunctionField_ofOverlap C) hg
    h₁' h₀' fun a ha x hx hx' ↦ hw a ha x ((hc x).1.1 hx) ((hc x).2.1 hx')
  obtain ⟨E, q₀, q₁, hE⟩ := exists_isRealisation_torsor T₁
  let A : Restriction C ⟨.of k k[X], E⟩ := ⟨T₁, q₀, q₁, hE⟩
  obtain ⟨u, -⟩ := A.exists_hom_eq B (f := CommAlgCat.ofHom (aeval (0 : k))) m₀
  obtain ⟨v, -⟩ := A.exists_hom_eq B' (f := CommAlgCat.ofHom (aeval (1 : k))) m₁
  exact ⟨Function.bijective_id, Function.bijective_id, ⟨.of k k[X], E⟩,
    inferInstanceAs (IsDomain k[X]), inferInstanceAs (Algebra.FiniteType k k[X]), ⟨⟨_, u⟩⟩, ⟨⟨_, v⟩⟩⟩

end SatakeTheory.MainEquivalence

end
