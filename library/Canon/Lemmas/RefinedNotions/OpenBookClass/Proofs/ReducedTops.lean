/-
Top generators over the integers reduce to top generators modulo two.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.TopCycles
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ReducedMap

/-!
# Reduction of top generators

The signed counts of discs at a regular path reduce to the counts modulo two.  So a top generator
over the integers of two families of circles that are admissible together reduces to one modulo two,
as soon as there is one.

## Main results

* `RefinedNotions.OpenBookClass.cast_discCount`: the counts of discs.
* `RefinedNotions.OpenBookClass.isTopGenerator_of_isIntegralTopGenerator`: top generators.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower
open FarFloer.ContactIndependence FurtherTheory.FloerNaturality RefinedNotions.SignedNaturality
open FloerAnalysis.Degeneration
open FloerTheory.CorrectionTerm (reduceTwo)
open FurtherProofs.ContactClass (discCount count_eq_weightCount)
open FurtherProofs.FloerNaturality (torsionGenerators isClassClosed_torsionGenerators
  IsTopCycle.shift)
open FurtherProofs.OpenBook (cast_finsum_of_sign convolve_discCount_self isTopCycle_reduceTwo)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

section Pair

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- A top generator over the integers reduces to the top generator modulo two, when the signed
counts of discs, which square to zero, reduce to the counts modulo two and keep the torsion
generators and the other ones apart. -/
theorem isTopGenerator_reduceTwo [Finite ↥(torus a ∩ torus b)]
    (hS : RespectsBlock (discCount a b z o J) {y | IsTorsionGenerator a b z y}
      {y | IsTorsionGenerator a b z y})
    (hmod : ∀ (x y : ↥(torus a ∩ torus b)) n, (discCount a b z o J x y n : ZMod 2) =
      levelCount SymmetricProductSpace.mk a b z J x.1 y.1 n)
    (hsq : convolve (discCount a b z o J) (discCount a b z o J) = 0)
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} (hθ : IsIntegralTopGenerator a b z B o J θ)
    {θ₂ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (h₂ : IsTopGenerator a b z J θ₂) :
    IsTopGenerator a b z J (reduceTwo _ θ) := by
  have hS₂ : RespectsBlock (fun x y : ↥(torus a ∩ torus b) =>
      levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S d) y)
      {y | IsTorsionGenerator a b z y} {y | IsTorsionGenerator a b z y} := fun x y n hne =>
    hS x y n fun h0 =>
    hne ((hmod x y n).symm.trans ((congrArg Int.cast h0).trans Int.cast_zero))
  obtain ⟨M, e, u, hM, rfl, H, hcc, hu, hfree⟩ :=
    exists_isTopCycle_of_isIntegralTopGenerator (fun _ => Iff.rfl) hS hsq hθ
  obtain ⟨hone, M₂, e₂, u₂, hM₂, hu₂, -⟩ := (isTopGenerator_iff hS₂).1 h₂
  obtain ⟨k, hk⟩ : ∃ k, ∀ x : {y | IsTorsionGenerator a b z y}, M x.1 = M₂ x.1 + k := by
    rcases isEmpty_or_nonempty {y | IsTorsionGenerator a b z y} with h | ⟨⟨x⟩⟩
    · exact ⟨0, fun x => h.elim x⟩
    · refine ⟨M x - M₂ x, fun y => ?_⟩
      obtain ⟨φ, μ, n, hμ, hn⟩ := hone x y x.2 y.2
      have := hM x y x.2 y.2 φ μ n hμ hn
      have := hM₂ x y x.2 y.2 φ μ n hμ hn
      omega
  refine (isTopGenerator_iff hS₂).2 ⟨hone, M, e, reduceTwo _ u, hM,
    isTopCycle_reduceTwo H (fun x y n => hmod x.1 y.1 n) hcc hu hfree (IsTopCycle.shift hu₂ hk), ?_⟩
  exact Finsupp.mapDomain_mapRange _ _ _ Int.cast_zero Int.cast_add

end Pair

/-- **Signed counts of discs reduce** to the counts modulo two, at a regular path of a diagram whose
domains have no infinite antichains. -/
theorem cast_discCount {P : PointedDiagram} {A : AnalyticData P}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)} (hk : P.k = 1)
    (hJ : IsPlusRegular A J) (m : Fin P.k) (h : HasDomainAntichain P univ)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.lower)) (torus (range ∘ P.upper)))
    (x y : P.Generator) (n : ℤ) :
    (discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J x y n : ZMod 2) =
      levelCount SymmetricProductSpace.mk (range ∘ P.lower) (range ∘ P.upper) (P.w m) J x.1 y.1
        n := by
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hfin := A.finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 hk m hw h
    (mem_univ x) (mem_univ y) n
  have hnn : ∀ (x y : P.Generator) (t : Disc P.lower P.upper J x y) k,
      IsClassMultiplicity (range ∘ P.lower) (range ∘ P.upper) (P.w m) t.1.1 k → 0 ≤ k := by
    rintro x y ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ k hk
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ.1 hu (P.w_notMem m) hk
  refine (congrArg Int.cast (count_eq_weightCount o hJ.1 m x y n hfin)).trans ?_
  rcases lt_or_ge n 0 with hn | hn
  · rw [DiscLevels.weightCount_of_neg hnn x y hn, Int.cast_zero]
    exact (DiscLevels.count_of_neg x y hn).symm
  · refine Eq.trans ?_ (DiscLevels.levelCount_eq_natCard P.isCurveFamily_lower
      P.isCurveFamily_upper P.crosses (P.w_notMem m) hn hfin).symm
    refine cast_finsum_of_sign fun t => FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc A
      (by norm_num) ENNReal.ofNat_ne_top (fun _ hK => hK) o hJ.1 t.1.1.2
      (fun u hu => hJ.2 x y _ u hu ?_) t.1.2.2
    obtain ⟨c, c', hne⟩ := GLUA.exists_ne_of_isMaslovIndex P.isCurveFamily_lower
      P.isCurveFamily_upper P.crosses x.2 t.1.1.2 one_ne_zero hu.2.choose hu.2.choose_spec.1
    by_contra! h
    exact hne ((h c).trans (h c').symm)

/-- **Top generators over the integers reduce** to top generators modulo two, for two families that
are admissible together. -/
theorem isTopGenerator_of_isIntegralTopGenerator [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ}
    {D : MultiDiagram N} {Δ : MultiAnalyticData D} (hk : D.k = 1) (m : Fin D.k) {i j : Fin N}
    (hij : i ≠ j) (hadm : (D.pair i j hij).IsAdmissible)
    {o : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))} {J : D.PathOn}
    (hJ : Δ.IsRegularPath 3 i j hij J) {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) Δ.marked o J θ)
    {θ₂ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (h₂ : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) J θ₂) :
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) J (reduceTwo _ θ) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hanti := hasDomainAntichain_of_isAdmissible hadm univ
  have hJ' : IsPlusRegular (Δ.pairData i j hij) J := ⟨hJ.path, hJ.isMinusRegular⟩
  refine isTopGenerator_reduceTwo (fun x y n hne => ?_)
    (cast_discCount (P := D.pair i j hij) (A := Δ.pairData i j hij) hk hJ' m hanti o)
    (convolve_discCount_self (P := D.pair i j hij) (A := Δ.pairData i j hij) hk hJ' m hanti o)
    hθ h₂
  unfold discCount AnalyticDiagram.integralHomology.count at hne
  split_ifs at hne
  · exact absurd rfl hne
  · obtain ⟨φ, -⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
    exact isClassClosed_torsionGenerators m hij x y ⟨φ⟩

end RefinedNotions.OpenBookClass
