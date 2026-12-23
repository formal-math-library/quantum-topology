import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.CechAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootLift

/-!
# Derivations along maps out of the chart of framed bundles

* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart.base_eq_zero`: a derivation of a family of
  torsors that kills the image of the frame, of the coordinates and of the generator of the root
  under a map out of the chart kills the image of every function.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {Q : FrameScheme C.toTwoChartCurve c m a} {w : SquareRootPoint L} {W : Restriction C w.point}
  {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → w.point.algebra}
  {δ : w.root}

/-- **Derivations that kill the frame, the coordinates and the generator** kill the functions of the
chart. -/
theorem IsGerbeChart.base_eq_zero (hc : FDComod.IsComatrix (k := k) c)
    (hw : IsGerbeChart Q W v y δ) {z : SquareRootPoint L} (t : w ⟶ z) (Z : Restriction C z.point)
    {x : Atiyah Z.family} (hv : ∀ i, x.mapPair ((W.hom Z t.point).mapPair (v i)) = 0)
    (hy : ∀ i, x.base (t.point.map.hom (y i)) = 0)
    (hδ : (rootForm Z (span_root_eq_top t hw.span_eq_top)).1 x = 0) (f : w.point.algebra) :
    x.base (t.point.map.hom f) = 0 := by
  have hδ' := span_root_eq_top t hw.span_eq_top
  have hline : (lineForm Z (span_square_self z hδ')).1 x = 0 :=
    (smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero (α := k)))).1 hδ
  obtain ⟨e, s, ε, hε, hinj⟩ := exists_parameter Z.obj
  obtain ⟨e₀, E, rfl⟩ := Restriction.exists_obj_eq e
  obtain ⟨s, rfl⟩ := (Z.arrow_bijective E).surjective s
  obtain ⟨F, hF⟩ := FamilyDerivation.exists_smul_isShift (φ := 𝟙 Z.obj) x (Z.arrow E s) hε
  obtain ⟨F, rfl⟩ := (Z.arrow_bijective E).surjective F
  have hmap := map_eq_lineForm_smul Z E (span_square_self z hδ') (φ := s) (ψ := F) hε (x := x) hF
  rw [hline, map_zero, mul_zero, add_zero, one_smul] at hmap
  obtain ⟨N, hN, sq, hsq, s, rfl⟩ := exists_squareRootPoint_push z (b := e₀) s
  let e₁ : SquareRootPoint L := ⟨e₀, N, hN, sq, hsq⟩
  obtain ⟨F, rfl, hFδ⟩ := exists_hom_of_square_eq (Q := e₁) hδ' F (ε := s.root (t.root δ))
    (by rw [hmap, s.map_square])
  have hbase (r : z.point.algebra) :
      F.point.map.hom r = s.point.map.hom r + ε * s.point.map.hom (x.base r) := hF.apply_eq r
  have hzero (r : z.point.algebra) (hr : x.base r = 0) : F.point.map.hom r = s.point.map.hom r := by
    rw [hbase, hr, map_zero, mul_zero, add_zero]
  have hpair (p : Z.family.P₀.rows c × Z.family.P₁.rows c) (hp : x.mapPair p = 0) :
      (Z.hom E F.point).mapPair p = (Z.hom E s.point).mapPair p := by
    refine Prod.ext (Subtype.ext (funext fun j ↦ (hF.map₀_eq _).trans ?_))
      (Subtype.ext (funext fun j ↦ (hF.map₁_eq _).trans ?_))
    · have h : x.map₀ (p.1.1 j) = 0 := congrFun (congrArg (fun p ↦ p.1.1) hp) j
      exact (congrArg (fun a ↦ _ + _ * (Z.hom E s.point).map₀ a) h).trans (by simp; rfl)
    · have h : x.map₁ (p.2.1 j) = 0 := congrFun (congrArg (fun p ↦ p.2.1) hp) j
      exact (congrArg (fun a ↦ _ + _ * (Z.hom E s.point).map₁ a) h).trans (by simp; rfl)
  have hcomp (g : z ⟶ e₁) : (W.hom E (t ≫ g).point).mapPair ∘ v =
      (Z.hom E g.point).mapPair ∘ (W.hom Z t.point).mapPair ∘ v :=
    W.mapPair_hom_comp Z E t.point g.point v
  have key : t ≫ F = t ≫ s := hw.hom_ext (z := e₁) (g := t ≫ F) (g' := t ≫ s) hc E
    ((hcomp F).trans ((funext fun i ↦ hpair _ (hv i)).trans (hcomp s).symm))
    (fun i ↦ hzero _ (hy i)) hFδ
  have h : F.point.map.hom (t.point.map.hom f) = s.point.map.hom (t.point.map.hom f) :=
    congrArg (fun g : w ⟶ e₁ ↦ g.point.map.hom f) key
  rw [hbase, add_eq_left] at h
  exact hinj _ _ (h.trans (by simp))

end SatakeTheory.CoarseFunctor.Presentation

end
