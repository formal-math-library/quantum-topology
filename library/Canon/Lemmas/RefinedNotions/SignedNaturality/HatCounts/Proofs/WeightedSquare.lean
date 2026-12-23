/-
Lemmas only: weighted signed discs that avoid the basepoint square to zero.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.BlockedEnds
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitEndDiagram
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.RestrictedCounts

/-!
# Weighted squares

Weight each signed disc that avoids the basepoint by a number of its class, such that the numbers
multiply where classes are joined.  On a set of generators with an antichain of domains the matrix
of the weighted discs squares to zero, for any system of coherent orientations.

## Main results

* `RefinedNotions.SignedNaturality.finsum_levelCount_mul_levelCount_eq_zero`: the square.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerAnalysis.Degeneration (Disc Cls)
open FloerAnalysis.MinusDifferential (BrokenPair)
open FloerTheory.SignedRectangles (levelCount)
open FurtherProofs.FloerNaturality (IsDiscSetting)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {m : Fin D.k} {S : Set D.Generator}

/-- **The weighted signed discs of multiplicity zero square to zero** on a diagram with one
basepoint. -/
theorem finsum_levelCount_mul_levelCount_eq_zero (hk : D.k = 1) (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J) {f : Flavour} (hS : IsDiscSetting D f S)
    {κ : ∀ {x y : D.Generator}, Cls D.lower D.upper x y → ℤ}
    (hκ : ∀ {x y z : D.Generator} (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y z),
      κ (x := x) (y := z) (juxtapose φ ψ) = κ φ * κ ψ) {x z : D.Generator} (hx : x ∈ S)
    (hz : z ∈ S) :
    ∑ᶠ y : D.Generator, levelCount (fun t : Disc D.lower D.upper J x y =>
        κ t.1.1 * o.diskSign (x := x) (y := y) J t.1.1 t.2.1)
          (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1) 0 *
      levelCount (fun t : Disc D.lower D.upper J y z =>
        κ t.1.1 * o.diskSign (x := y) (y := z) J t.1.1 t.2.1)
          (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1) 0 =
      0 := by
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  obtain ⟨q, w, hw⟩ := A.exists_range_eq_marked
  have hfin : ∀ {a b : D.Generator}, (a ∈ S ∨ b ∈ S) → Finite {t : Disc D.lower D.upper J a b //
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0} := fun {a b} h => by
    by_cases hab : Nonempty (Cls D.lower D.upper a b)
    · have hc := hS.closed a b hab
      exact A.finite_levelDisc hp hp' hJ hreg hk m hw hS.antichain (h.elim id hc.2)
        (h.elim hc.1 id) 0
    · have : IsEmpty {t : Disc D.lower D.upper J a b //
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0} :=
        ⟨fun t => hab ⟨t.1.1.1⟩⟩
      infer_instance
  have := fun y => hfin (a := x) (b := y) (Or.inl hx)
  have := fun y => hfin (a := y) (b := z) (Or.inr hz)
  rw [finsum_eq_sum_of_fintype]
  refine sum_finsum_mul_finsum_eq_zero (fun y (t : {t : Disc D.lower D.upper J x y //
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0}) =>
        κ t.1.1.1 * o.diskSign (x := x) (y := y) J t.1.1.1 t.1.2.1)
    (fun y (t : {t : Disc D.lower D.upper J y z //
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0}) =>
        κ t.1.1.1 * o.diskSign (x := y) (y := z) J t.1.1.1 t.1.2.1)
    (fun y s t => (juxtapose s.1.1.1 t.1.1.1 : Cls D.lower D.upper x z)) fun c => ?_
  by_cases hc : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) c 2 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) c 0
  · have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
    have hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w c :=
      (isWFree_iff D.w_notMem).2 fun n => Subsingleton.elim m n ▸ hc.2
    have h := finsum_diskSign_mul_eq_zero_of_isWFree (x := x) (z := z) A h𝒥 o hp hp' hJ
      (fun a b u hu hne => A.isRegularDisc_of_isMinusRegular hJ hreg hu hne) hc.1 hfree
    have hsplit (b : BrokenPair D J c) :
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) b.2.1.1 0 ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) b.2.2.1.1 0 := by
      obtain ⟨y, φ, ⟨ψ, hψ, hj⟩, ⟨O, u, hu, -⟩, O', u', hu', -⟩ := b
      exact isClassMultiplicity_zero_of_juxtapose (D.w_notMem m)
        (fun n hn => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m)
          hn)
        (fun n hn => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu' (D.w_notMem m)
          hn) (hj ▸ hc.2)
    let e : BrokenPair D J c ≃ {t : Σ y : D.Generator, {t : Disc D.lower D.upper J x y //
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0} ×
        {t : Disc D.lower D.upper J y z //
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0} //
        (juxtapose t.2.1.1.1.1 t.2.2.1.1.1 : Cls D.lower D.upper x z) = c} :=
      { toFun := fun b => ⟨⟨b.1, ⟨⟨b.2.1, b.2.2.2.1⟩, (hsplit b).1⟩,
          ⟨⟨⟨b.2.2.1.1, b.2.2.1.2.1⟩, b.2.2.2.2⟩, (hsplit b).2⟩⟩, b.2.2.1.2.2⟩
        invFun := fun t => ⟨t.1.1, t.1.2.1.1.1, ⟨t.1.2.2.1.1.1, t.1.2.2.1.1.2, t.2⟩, t.1.2.1.1.2,
          t.1.2.2.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (finsum_comp_equiv e).symm.trans (Eq.trans (finsum_congr fun b => ?_)
      ((mul_finsum (fun b : BrokenPair D J c => o.diskSign (x := x) (y := b.1) J b.2.1.1
        b.2.2.2.1.1 * o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1)
          (κ (x := x) (y := z) c)).symm.trans (by rw [h, mul_zero])))
    have hb := hκ (x := x) (y := b.1) (z := z) b.2.1.1 b.2.2.1.1
    rw [b.2.2.1.2.2] at hb
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) hb.symm)
  · refine finsum_eq_zero_of_forall_eq_zero ?_
    rintro ⟨⟨y, ⟨⟨⟨φ, hφ⟩, O⟩, h⟩, ⟨⟨ψ, hψ⟩, O'⟩, h'⟩, rfl⟩
    refine absurd ⟨?_, ?_⟩ hc
    · exact (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
        y.2 z.2 hφ hψ _).2 (by norm_num)
    · have h₀ := isClassMultiplicity_juxtapose (D.w_notMem m) x.2 y.2 z.2 h h'
      rwa [add_zero] at h₀

end RefinedNotions.SignedNaturality
