import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.FrameLength
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.FunctionalPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.LocalPoint

/-!
# The point of the gerbe that detects crystals on a chart

The charts of framed bundles at two twists have maps to a common point of the gerbe of square roots.
Its functions retract locally onto those of the chart at the smaller twist. The Atiyah algebra of
the bundle on the other chart acts on them and kills the functions of the first one.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.exists_detectionPoint`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry LanglandsStatement
open ClassicalLanglands.BunG.TwoChartTorsor (surjective_cech_mono)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open HopfAlgebra (AffineTorsor IsSelfPairing)
open LanglandsSpectral (FrameScheme)
open SatakeTheory.CoarseFunctor.Detect SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Presentation

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Detection

attribute [local instance] AffineTorsor.rowsModule

section Length

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
  {a a' a₁ j : ℕ} {m : ℤ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
  {v' : Fin a' → T.P₀.rows c × T.P₁.rows c} {v₁ : Fin a₁ → T.P₀.rows c × T.P₁.rows c}

/-- The lengths of the frames of three twists. -/
theorem length_eq [Nontrivial R] (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c (m - 1))) (hv₁ : T.IsFrame c (m - 1) v₁)
    (hv : T.IsFrame c m v) (hv' : T.IsFrame c (m + j) v') :
    a = a₁ + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s}) ∧
      a' = a + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s ^ j}) ∧
      a' = a₁ + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s ^ (j + 1)}) := by
  refine ⟨?_, hv.length_add hc (surjective_cech_mono hT (by omega)) hv', ?_⟩
  · have h := hv₁.length_add (j := 1) hc hT (v' := v) (by rwa [Nat.cast_one, sub_add_cancel])
    rwa [pow_one] at h
  · refine hv₁.length_add (j := j + 1) hc hT (v' := v') ?_
    rwa [show m - 1 + ((j + 1 : ℕ) : ℤ) = m + j by push_cast; ring]

end Length

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- **The point of the gerbe over the algebra of functionals.** -/
theorem exists_detectionPoint (hc : FDComod.IsComatrix (k := k) c) {σ : Equiv.Perm (Fin n)}
    (hσ : IsSelfPairing c σ) {m : ℤ} {a : ℕ} {Q : FrameScheme C.toTwoChartCurve c m a}
    {w : SquareRootPoint L} [Nontrivial w.point.algebra] {W : Restriction C w.point}
    {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → w.point.algebra}
    {δ : w.root} (hw : IsGerbeChart Q W v y δ) {m' : ℤ} (hm : m ≤ m') {a' : ℕ}
    (ha' : IsFrameLength C.toTwoChartCurve c m' a')
    {Q' : FrameScheme C.toTwoChartCurve c m' a'} {b : SquareRootPoint L} {B : Restriction C b.point}
    {v' : Fin a' → B.family.P₀.rows c × B.family.P₁.rows c}
    {y' : Fin (Nat.card Q'.ι) → b.point.algebra} {δ' : b.root} (hb : IsGerbeChart Q' B v' y' δ')
    [Algebra.Smooth k b.point.algebra] [Module.Finite b.point.algebra (Atiyah B.family)]
    [Module.Projective b.point.algebra (Atiyah B.family)] {d : ℕ} (hd : 2 * m < d) {a₁ : ℕ}
    (ha₁ : a = a₁ + n * Module.finrank k
      (C.toTwoChartCurve.A₁ ⧸ Ideal.span {C.toTwoChartCurve.s})) :
    ∃ (z : SquareRootPoint L) (s : b ⟶ z) (t : w ⟶ z),
      Algebra.Smooth k z.point.algebra ∧
      letI := s.point.map.hom.toRingHom.toAlgebra
      letI := t.point.map.hom.toRingHom.toAlgebra
      (∀ q : Ideal w.point.algebra, q.IsMaximal → ∃ g ∉ q,
        ∃ ρ : z.point.algebra →ₗ[w.point.algebra] Localization.Away g, ρ 1 = 1) ∧
      ∃ (_ : LieRingModule (Atiyah B.family) z.point.algebra)
        (_ : IsFlatConnection b.point.algebra (Atiyah B.family) z.point.algebra),
        (∀ (x : Atiyah B.family) (f g : z.point.algebra), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) ∧
        (∀ (x : Atiyah B.family) (f : w.point.algebra), ⁅x, t.point.map.hom f⁆ = 0) ∧
        ∀ (K : Type u) [AddCommGroup K] [Module b.point.algebra K]
          [LieRingModule (Atiyah B.family) K] [IsFlatConnection b.point.algebra (Atiyah B.family) K]
          (δ : Module.End b.point.algebra K) (l₀ : ℤ → ℤ → ℕ),
          (∀ (i e : ℤ) (l j : ℕ), l₀ i e ≤ l → (j : ℤ) = e + l * (a₁ + a) →
            IsFormExact (Atiyah B.family) (δ.lTensor (GoodBundle hb.isFrame
              (rootForm B hb.span_eq_top) (Ideal.span {C.toTwoChartCurve.t ^ d}) i l j))) →
              IsFormExact (Atiyah B.family) (δ.lTensor z.point.algebra) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m' = m + j := ⟨(m' - m).toNat, by omega⟩
  -- the lengths of the frames at a common point
  have hlen {p : SquareRootPoint L} [Nontrivial p.point.algebra] (P : Restriction C p.point)
      (f : b ⟶ p) (t : w ⟶ p) {a₂ : ℕ} {v₁ : Fin a₂ → P.family.P₀.rows c × P.family.P₁.rows c}
      (hv₁ : P.family.IsFrame c (m - 1) v₁) :=
    length_eq hc ((W.hom P t.point).surjective_cech hc hw.surjective_cech) hv₁
      ((W.hom P t.point).isFrame hc
        (surjective_cech_mono hw.surjective_cech (by omega : m - 1 ≤ m)) hw.isFrame)
      ((B.hom P f.point).isFrame hc
        (surjective_cech_mono hb.surjective_cech (by omega : m + j - 1 ≤ m + j)) hb.isFrame)
  obtain ⟨q₀, hq₀⟩ := Ideal.exists_maximal w.point.algebra
  have h₀ := exists_localPoint hc hw hm ha' hb hq₀.isPrime
  obtain ⟨-, -, p₀, t₀, -, P₀, f₀, a₂, v₀, hp₀, -, -, hv₀⟩ := h₀
  have h₁ := hlen P₀ f₀ t₀ hv₀
  have h₂ : a₂ = a₁ := by omega
  subst h₂
  have hz := exists_functionalPoint hc hσ hw hb hd h₁.2.1 h₁.2.2
  obtain ⟨z, s, t, hz, hγ, hL⟩ := hz
  refine ⟨z, s, t, hz, fun q hq => ?_, hL⟩
  have h₃ := exists_localPoint hc hw hm ha' hb hq.isPrime
  obtain ⟨g, hg, p, t₁, e, P, f, a₃, v₁, hp, ht₁, hf, hv₁⟩ := h₃
  have h₄ : a₃ = a₂ := by
    have := hlen P f t₁ hv₁
    omega
  subst h₄
  obtain ⟨γ, rfl⟩ := hγ P f t₁ hf v₁ hv₁
  let := t.point.map.hom.toRingHom.toAlgebra
  let ρ : z.point.algebra →ₐ[k] Localization.Away g := e.inv.hom.comp γ.point.map.hom
  have hρ (r : w.point.algebra) : ρ (t.point.map.hom r) = algebraMap _ _ r := by
    have h₅ := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ht₁) r
    exact (congrArg e.inv.hom h₅).trans
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) (algebraMap _ _ r))
  exact ⟨g, hg, { ρ.toLinearMap with
    map_smul' := fun r x => (map_mul ρ _ x).trans
      ((congrArg (· * ρ x) (hρ r)).trans (Algebra.smul_def r (ρ x)).symm) }, map_one ρ⟩

end SatakeTheory.CoarseFunctor.Detection
