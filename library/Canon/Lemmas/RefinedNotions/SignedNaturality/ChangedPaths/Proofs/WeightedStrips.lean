/-
Lemmas only: weighted signed strips that avoid the basepoint are a chain map.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedContinuation
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.RestrictedCounts

/-!
# Weighted strips

Weight the signed discs of two regular paths and the signed strips of a regular family between them
by a number of their class, such that the numbers multiply where classes are joined.  On a set of
generators with an antichain of domains the weighted strips of multiplicity zero commute with the
weighted discs.

## Main results

* `RefinedNotions.SignedNaturality.finsum_levelCount_mul_levelCount_comm`: the chain map.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerAnalysis.Continuation (IsPathJoining IsRegularMember)
open FloerAnalysis.Degeneration (Disc Cls Point familyPoints)
open FloerTheory.SignedRectangles (levelCount)
open FurtherProofs.FloerNaturality (IsDiscSetting)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The convolution at multiplicity zero, over a set that contains the support. -/
theorem convolve_coe_zero {G G' G'' : Type*} {S : Set G'} {c : G → G' → ℤ → ℤ}
    {d : G' → G'' → ℤ → ℤ} {x : G} {z : G''} (h : ∀ y, c x y 0 * d y z 0 ≠ 0 → y ∈ S) :
    FlavourLevels.convolve (fun x (y : S) => c x y.1) (fun y => d y.1) x z 0 =
      ∑ᶠ y, c x y 0 * d y z 0 := by
  simp only [FlavourLevels.convolve, Finset.Icc_self, Finset.sum_singleton, sub_zero]
  rw [finsum_set_coe_eq_finsum_mem (f := fun y => c x y 0 * d y z 0), finsum_mem_def,
    indicator_eq_self.2 h]

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (o : TamedOrientations D) {m : Fin D.k} {S : Set D.Generator}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The weighted signed strips of multiplicity zero are a chain map** on a diagram with one
basepoint. -/
theorem finsum_levelCount_mul_levelCount_comm (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀) (hJ₁ : A.IsPath J₁)
    (hr₁ : D.IsMinusRegular p J₁) (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
      ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
        IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)
    {f : Flavour} (hS : IsDiscSetting D f S)
    {κ : ∀ {x y : D.Generator}, Cls D.lower D.upper x y → ℤ}
    (hκ : ∀ {x y z : D.Generator} (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y z),
      κ (x := x) (y := z) (juxtapose φ ψ) = κ φ * κ ψ) {x z : D.Generator} (hx : x ∈ S)
    (hz : z ∈ S) :
    ∑ᶠ y : D.Generator, levelCount (fun t : Disc D.lower D.upper J₀ x y =>
        κ t.1.1 * o.diskSign (x := x) (y := y) J₀ t.1.1 t.2.1)
          (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1) 0 *
      levelCount (fun t : Point (familyPoints K) y z =>
        κ t.1.1 * memberSign (a := y) (b := z) o K t.1.1 t.2.1)
          (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1) 0 =
      ∑ᶠ y : D.Generator, levelCount (fun t : Point (familyPoints K) x y =>
        κ t.1.1 * memberSign (a := x) (b := y) o K t.1.1 t.2.1)
          (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1) 0 *
      levelCount (fun t : Disc D.lower D.upper J₁ y z =>
        κ t.1.1 * o.diskSign (x := y) (y := z) J₁ t.1.1 t.2.1)
          (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1) 0 := by
  classical
  obtain ⟨F₀, hF₀⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hJS := Degeneration.isStraightJoining_of_family A hjoin hK
  have hN := A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hS.antichain
  have := D.finite_generator
  have : Finite S := Subtype.finite
  have hnn : ∀ {J}, A.IsPath J → ∀ (x y : D.Generator) (t : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n → 0 ≤ n := by
    rintro J hJ x y ⟨_, _, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  have hnnN : ∀ x y (t : Point (familyPoints K) x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n → 0 ≤ n :=
    fun x y t => hN.nonneg x y _ ⟨_, t.2.2⟩
  have hfin : ∀ {J}, A.IsPath J → D.IsMinusRegular p J → ∀ x ∈ S, ∀ y ∈ S, ∀ n,
      Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n) :=
    fun hJ hr x hx y hy n => A.finite_levelDisc hp hp' hJ hr hk m hw hS.antichain hx hy n
  have hclosed : ∀ x y : D.Generator, x ∈ S → Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun x y hx hc => (hS.closed x y hc).1 hx
  have hends : ∀ χ : Cls D.lower D.upper x z,
      ∑ᶠ t : {t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y z //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o.diskSign (x := x) (y := t.1.1) J₀ t.1.2.1.1.1 t.1.2.1.2.1 *
          memberSign (a := t.1.1) (b := z) o K t.1.2.2.1.1 t.1.2.2.2.1 =
      ∑ᶠ t : {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y z //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        memberSign (a := x) (b := t.1.1) o K t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := z) J₁ t.1.2.2.1.1 t.1.2.2.2.1 := fun χ => by
    by_cases hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1
    · exact finsum_diskSign_memberSign_eq hk A hp hp' (isTamedPath_complexPath D) hF₀ hJS hJ₀ hr₀
        (isTamedPath_of_isPath hJ₀) (fun c hc => isTamedPath_scaledPath A hJ₀ hc) hJ₁ hr₁
        (isTamedPath_of_isPath hJ₁) (fun c hc => isTamedPath_scaledPath A hJ₁ hc) hjoin hK hreg hχ
    · have hsum : ∀ {y : D.Generator} (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y z)
          (i j : ℤ), i + j = 1 → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ j → juxtapose φ ψ ≠ χ := by
        rintro y φ ψ i j hij hi hj rfl
        exact hχ ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
          x.2 y.2 z.2 hi hj 1).2 hij.symm)
      have h₀ : IsEmpty {t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y z //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        ⟨fun t => hsum t.1.2.1.1.1 t.1.2.2.1.1 1 0 rfl t.1.2.1.1.2 t.1.2.2.1.2 t.2⟩
      have h₁ : IsEmpty {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y z //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        ⟨fun t => hsum t.1.2.1.1.1 t.1.2.2.1.1 0 1 rfl t.1.2.1.1.2 t.1.2.2.1.2 t.2⟩
      exact (@finsum_of_isEmpty _ _ _ h₀ _).trans (@finsum_of_isEmpty _ _ _ h₁ _).symm
  have hmul : ∀ {y : D.Generator} {φ : Cls D.lower D.upper x y} {ψ : Cls D.lower D.upper y z}
      {χ : Cls D.lower D.upper x z} (a b : ℤ), juxtapose φ ψ = χ →
      κ φ * a * (κ ψ * b) = κ χ * (a * b) := by
    rintro y φ ψ _ a b rfl
    rw [hκ (x := x) (y := y) (z := z), mul_mul_mul_comm]
  let W : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      D.Generator → D.Generator → ℤ → ℤ := fun J => DiscLevels.weightCount (fun _ _ t => t.1.1)
    (fun a b (t : Disc D.lower D.upper J a b) =>
      κ t.1.1 * o.diskSign (x := a) (y := b) J t.1.1 t.2.1) (D.w m)
  let V : D.Generator → D.Generator → ℤ → ℤ := DiscLevels.weightCount (fun _ _ t => t.1.1)
    (fun a b (t : Point (familyPoints K) a b) =>
      κ t.1.1 * memberSign (a := a) (b := b) o K t.1.1 t.2.1) (D.w m)
  have hcomm : FlavourLevels.convolve (fun p q : S => W J₀ p.1 q.1) (fun p q : S => V p.1 q.1)
      ⟨x, hx⟩ ⟨z, hz⟩ 0 = FlavourLevels.convolve (fun p q : S => V p.1 q.1)
        (fun p q : S => W J₁ p.1 q.1) ⟨x, hx⟩ ⟨z, hz⟩ 0 :=
    DiscLevels.convolve_weightCount_comm (D.w_notMem m) (hnn hJ₀) hnnN hclosed (hfin hJ₀ hr₀)
      hN.finite hnnN (hnn hJ₁) hN.finite (hfin hJ₁ hr₁) fun χ _ =>
        Eq.trans (finsum_congr fun t => hmul (y := t.1.1) _ _ t.2) ((mul_finsum _ (κ χ)).symm.trans
          ((congrArg (κ χ * ·) (hends χ)).trans ((mul_finsum _ (κ χ)).trans
            (finsum_congr fun t => (hmul (y := t.1.1) _ _ t.2).symm))))
  exact (convolve_coe_zero (c := fun (p : S) y => W J₀ p.1 y) (d := fun y (q : S) => V y q.1)
    fun y hy => hclosed x y hx ((DiscLevels.nonempty_of_weightCount_ne_zero
      (left_ne_zero_of_mul hy)).map fun t => t.1.1.1)).symm.trans (hcomm.trans
    (convolve_coe_zero (c := fun (p : S) y => V p.1 y) (d := fun y (q : S) => W J₁ y q.1)
      fun y hy => hclosed x y hx ((DiscLevels.nonempty_of_weightCount_ne_zero
        (left_ne_zero_of_mul hy)).map fun t => t.1.1.1)))

end RefinedNotions.SignedNaturality
