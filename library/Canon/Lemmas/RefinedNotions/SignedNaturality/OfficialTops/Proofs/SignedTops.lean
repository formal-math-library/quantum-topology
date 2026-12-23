/-
Top generators over the integers as hat tops.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.EvenWindings
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.TopCycles
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TriangleCounts
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ReducedMap
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TurnedChoice

/-!
# Top generators over the integers as hat tops

A top generator over the integers is formed with some system of orientations.  Between the torsion
generators of two related families this system has the absolute signs, up to signs of the points,
and the part of level zero of the top generator is a hat top for them.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasAbsoluteSigns`: any system of orientations.
* `RefinedNotions.SignedNaturality.isHatTop_zeroPart`: hat tops for twisted signs.
* `RefinedNotions.SignedNaturality.exists_isHatTop_zeroPart_of_even`,
  `RefinedNotions.SignedNaturality.exists_isHatTop_zeroPart`: hat tops for the absolute signs.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence FarFloer.Signs Bruschlinsky FurtherTheory.FloerNaturality
open FurtherProofs.ContactClass (discCount count_eq_weightCount)
open FurtherProofs.FloerNaturality hiding zeroPart
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Every system of orientations** of a diagram is the absolute one, twisted by a map to the
circle, up to signs of the points. -/
theorem exists_hasAbsoluteSigns {D : PointedDiagram} {A : AnalyticData D} (hk : D.k = 1)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {ha : IsSmoothFamily D.lower} {hb : IsSmoothFamily D.upper} {G : Set D.Generator}
    (hG : ∀ x ∈ G, ∀ y ∈ G, Nonempty (Degeneration.Cls D.lower D.upper x y)) :
    ∃ W ε, HasAbsoluteSigns ha hb D.crosses o (classTwist W {D.lower}) G ε := by
  obtain ⟨õ, hõ⟩ := exists_tamedExtension o
  obtain ⟨W, ε, h⟩ := exists_isTwistedBy hk õ hG
  exact ⟨W, ε, fun x hx y hy φ J hJ r β hr hβ => (hõ φ J r β hJ hr hβ).symm.trans
    (h x hx y hy φ J r (isTamedPath_of_isPath (A := A) hJ) hr β hβ)⟩

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {i j : Fin N}
  {o : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {J : D.PathOn} {χ : ClassCharacter D.Surface D.d}

/-- **The numbers of discs** of a system with the absolute signs. -/
theorem HasAbsoluteSigns.discCount_eq {hij : i ≠ j} {G : Set (D.Generator i j)}
    {ε : D.Generator i j → ℤˣ} (h : HasAbsoluteSigns (isSmoothFamily_curve D i)
      (isSmoothFamily_curve D j) (D.transverse i j hij) o χ G ε)
    (hJ : Δ.IsRegularPath 3 i j hij J) {x y : D.Generator i j} (hx : x ∈ G) (hy : y ∈ G)
    (hfin : Finite (DiscLevels.LevelDisc (D.curve i) (D.curve j) (D.w m) J x y 0)) :
    discCount (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) o J x y 0 =
      (ε x * ε y : ℤˣ) * ((absoluteRule _ _).twist χ).discs m J x y := by
  refine (count_eq_weightCount (P := D.pair i j hij) (A := Δ.pairData i j hij) o hJ.path m x y 0
    hfin).trans (Eq.trans (finsum_congr ?_) (mul_finsum _ _).symm)
  intro t
  exact h.diskSign_eq (fun _ hK => isTamedPath_of_isPath (A := Δ.pairData i j hij) hK) hJ.path hx hy
    t.1

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The part of level zero** of a top generator over the integers is a hat top for the signs of
its system of orientations. -/
theorem isHatTop_zeroPart (hk : D.k = 1) (hij : i ≠ j) (hadm : (D.pair i j hij).IsAdmissible)
    {q : D.Generator i j → ℤˣ} (h : HasAbsoluteSigns (isSmoothFamily_curve D i)
      (isSmoothFamily_curve D j) (D.transverse i j hij) o χ (torsionGenerators D m i j) q)
    {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) Δ.marked o J θ) :
    ((absoluteRule _ _).twist χ).IsHatTop m J (zeroPart m q θ) := by
  have hfin : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hJ : Δ.IsRegularPath 3 i j hij J := FurtherProofs.OpenBook.isRegularPath_of_isTransverse Δ
    (by norm_num) ENNReal.ofNat_ne_top hij hθ.1.1.1 hθ.1.2
  have hS : FlavourLevels.RespectsBlock
      (discCount (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) o J) (torsionGenerators D m i j)
      (torsionGenerators D m i j) := fun x y n hne => by
    unfold discCount AnalyticDiagram.integralHomology.count at hne
    split_ifs at hne
    · exact absurd rfl hne
    obtain ⟨φ, -⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
    exact isClassClosed_torsionGenerators m hij x y ⟨φ⟩
  let t : torsionGenerators D m i j →₀ ℤ :=
    Finsupp.equivFunOnFinite.symm fun x => θ (x.1, ⟨0, mem_Iic.2 le_rfl⟩)
  obtain ⟨M, e, hM, ht⟩ := isGradedTop_of_isIntegralTopGenerator (fun y => Iff.rfl) hS
    (FurtherProofs.OpenBook.convolve_discCount_self (P := D.pair i j hij)
      (A := Δ.pairData i j hij) hk ⟨hJ.path, hJ.isMinusRegular⟩ m
      (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ) o) hθ (t := t) fun x => rfl
  refine ⟨hθ.2.1, M, e, hM, ?_⟩
  have hsum : signedChains id (fun x : torsionGenerators D m i j => q x.1) t = zeroPart m q θ :=
    Finsupp.ext fun x => by
      rw [zeroPart_apply, mul_comm]
      exact signedChains_apply injective_id _ t x
  rw [← hsum]
  obtain ⟨l, w, hw⟩ := (Δ.pairData i j hij).exists_range_eq_marked
  refine ht.signedChains bijective_id ⟨1, fun x y => ?_⟩
  have hc := h.discCount_eq hJ x.2 y.2 ((Δ.pairData i j hij).finite_levelDisc (by norm_num)
    ENNReal.ofNat_ne_top hJ.path hJ.isMinusRegular hk m hw
    (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ) (mem_univ _) (mem_univ _) 0)
  rw [hc, Units.val_one, one_mul, ← Units.val_mul, ← mul_assoc, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_mul]
  rfl

/-- **Top generators over the integers are hat tops** for the absolute signs, up to signs of the
points, if their systems differ from the absolute one by a map with even windings. -/
theorem exists_isHatTop_zeroPart_of_even (hk : D.k = 1) (hij : i ≠ j)
    (hadm : (D.pair i j hij).IsAdmissible) {W : C(D.Surface, Circle)} {ε : D.Generator i j → ℤˣ}
    (h : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) o (classTwist W {D.curve i}) (torsionGenerators D m i j) ε)
    (hW : ∀ l ∈ windingSpan (range (range ∘ D.curve i)) ⊓ windingSpan (range (range ∘ D.curve j)),
      Even (l (cls W))) {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) Δ.marked o J θ) :
    ∃ q, HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) o 1 (torsionGenerators D m i j) q ∧
        (absoluteRule _ _).IsHatTop m J (zeroPart m q θ) := by
  obtain ⟨μ, hμ⟩ := exists_disc_classTwist_of_even (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) hW (mem_singleton _) (upper_notMem (D.pair i j hij))
  have h' := h.mul_of_disc_eq (χ' := 1) fun φ => (hμ φ).trans (mul_one _).symm
  refine ⟨ε * μ, h', ?_⟩
  have := isHatTop_zeroPart hk hij hadm h' hθ
  rwa [SignRule.twist_one] at this

/-- **Top generators over the integers are hat tops** for the absolute signs, up to signs of the
points. -/
theorem exists_isHatTop_zeroPart (hk : D.k = 1) (H : IsSide D m {i, j}) {l : Fin N} (hij : i ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) Δ.marked o J θ) :
    ∃ q, HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) o 1 (torsionGenerators D m i j) q ∧
        (absoluteRule _ _).IsHatTop m J (zeroPart m q θ) := by
  have hJ : Δ.IsRegularPath 3 i j hij J := FurtherProofs.OpenBook.isRegularPath_of_isTransverse Δ
    (by norm_num) ENNReal.ofNat_ne_top hij hθ.1.1.1 hθ.1.2
  have hadm := H.isAdmissible_pair hij (by simp) (by simp)
  obtain ⟨W, ε, h⟩ := exists_hasAbsoluteSigns (D := D.pair i j hij) (A := Δ.pairData i j hij) hk o
    (ha := isSmoothFamily_curve D i) (hb := isSmoothFamily_curve D j)
    (G := torsionGenerators D m i j) fun x hx y hy => ⟨(hθ.2.1 x y hx hy).choose⟩
  refine exists_isHatTop_zeroPart_of_even hk hij hadm h (fun l hl => ?_) hθ
  obtain ⟨p, rfl⟩ := exists_circleSum_eq (fun k => (D.curve_isSmoothEmbedding i k).isEmbedding) hl.1
  rw [FloerTheory.AbsoluteGrading.circleSum, LinearMap.sum_apply]
  exact Finset.even_sum _ fun k _ => (even_degree_of_isHatTop hk H hli hlj hJ
    (isHatTop_zeroPart hk hij hadm h hθ) k).mul_left _

end RefinedNotions.SignedNaturality

end
