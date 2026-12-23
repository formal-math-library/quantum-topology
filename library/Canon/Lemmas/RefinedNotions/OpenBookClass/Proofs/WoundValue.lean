/-
The value of the map of a wound triple at the homogeneous generator.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedTriple
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TripleValues
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundCounts
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.BumpAdmissible

/-!
# The value of the map of a wound triple

Let the lower circles, the wound family and the cores of a winding frame be placed at a side of a
surgered manifold, over a rational homology sphere.  In the structure of the first generator let the
plus group over the integers be infinite cyclic, and let the hat group at the basepoint before the
first turn of the returning longitude be trivial.  Then a map whose coefficients count triangles
carries the homogeneous classes over a generator of the plus group to the class of the generator of
the least tuple, up to sign.

## Main results

* `RefinedNotions.OpenBookClass.exists_base_degree`: low cycles on the manifold of the knot are
  boundaries.
* `RefinedNotions.OpenBookClass.exists_isGeneratorClass_wound`: **the value**.
-/

open scoped Manifold ContDiff Topology Polynomial
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis Finsupp
open FloerAnalysis.Degeneration FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.DiscLevels (weightCount)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherProofs.OpenBook FurtherProofs.ContactClass
open FarFloer.ContactIndependence
open SingularHomology (integralH1)
open StatementNotions (HasCoefficients)

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The diagram with another basepoint. -/
def rebased {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (z : D.Surface)
    (hz : ∀ i, z ∉ range (D.lower i) ∧ z ∉ range (D.upper i)) (hm : z ∈ D.marked) :
    AnalyticDiagram o :=
  { D with
    basepoint := z
    isDiagram := isComplexHeegaardDiagram_basepoint D.isDiagram hz
    basepoint_mem_marked := hm }

section Admissible

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} (hn : 3 ≤ n)
  (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1})
include hn hadm

/-- The lower circles and the wound family are admissible for the basepoint after the first turn of
the returning longitude. -/
private theorem isAdmissibleDiagram_one :
    IsAdmissibleDiagram univ F.lower (F.wound (bumpShift n)) {F.bumpPoint n 1} := by
  have := (F.isAdmissible_bump (hw := F.bumpPoint_notMem (j := 1) (by omega)) one_pos (by omega)
    hadm).pair (show (0 : Fin 3) ≠ 1 by decide)
  exact range_const (ι := Fin 1) (c := F.bumpPoint n 1) ▸ this

/-- The lower circles and the wound family are admissible for the basepoint before the first turn of
the returning longitude. -/
private theorem isAdmissibleDiagram_zero :
    IsAdmissibleDiagram univ F.lower (F.wound (bumpShift n)) {F.bumpPoint n 0} := by
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 0) (by omega)
  obtain ⟨ht', -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
  exact F.isAdmissibleDiagram_bump_zero (n := n) (by omega) (isAdmissibleDiagram_radius
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hadm)

end Admissible

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {F : WindingFrame S d} {n : ℕ} {i₀ : Fin d} {A₀ : C(S, Circle)}
  {c : Fin d → Circle}
  {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  {U : Set X₀.carrier} {e : S → X₀.carrier}
  (hD : IsTurnedTriple E (F.bumpTriple n hw) U e)
  (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
  (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
  (hY : IsGeneric (F.bumpTriple n hw) (.refl _)) (Δ : MultiAnalyticData (F.bumpTriple n hw))

/-- **Low cycles on the manifold of the knot.**  Degrees of the generators of the cores, for which
low cycles are boundaries. -/
theorem exists_base_degree (hX₁ : Finite (integralH1 X.carrier))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {o : (baseDiagram hD hX hY Δ).Orientations} {s : ℤ}
    (hspread : ∀ (t : X.SpinClass) (M : (baseDiagram hD hX hY Δ).Generator → ℤ),
      (baseDiagram hD hX hY Δ).IsRelativeGrading ((baseDiagram hD hX hY Δ).spinGenerators t) M →
      ∀ (v v' : (baseDiagram hD hX hY Δ).spinGenerators t × Flavour.hat.levels →₀ ℤ) (e e' : ℤ),
        IsEssentialCycle (X := reversed X) o J M v e →
        IsEssentialCycle (X := reversed X) o J M v' e' → |e - e'| < s) :
    ∃ M : SymmetricProductSpace S d → ℤ,
      (∀ (v v' : SymmetricProductSpace S d)
        (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) v v') (μ m : ℤ),
        IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
          IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) (F.bumpPoint n 1) φ m →
            M v - M v' = μ - 2 * m) ∧
      ∀ v₀ : (univ : Set (baseDiagram hD hX hY Δ).Generator),
        levelDifferential (signedCoefficients o J univ) Flavour.hat.levels
          (single (v₀, ⟨0, rfl⟩) 1) = 0 →
        (∀ b, levelDifferential (signedCoefficients o J univ) Flavour.hat.levels b ≠
          single (v₀, ⟨0, rfl⟩) 1) →
        ∀ (v : ↥(univ : Set (baseDiagram hD hX hY Δ).Generator) × Flavour.hat.levels →₀ ℤ) (e : ℤ),
          e < M v₀.1.1 → e ≡ M v₀.1.1 [ZMOD s] →
          levelDifferential (signedCoefficients o J univ) Flavour.hat.levels v = 0 →
          (∀ y, v y ≠ 0 → M y.1.1.1 = e ∧ Nonempty (Cls F.lower F.core v₀.1 y.1.1)) →
          ∃ b, levelDifferential (signedCoefficients o J univ) Flavour.hat.levels b = v := by
  have hXs : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, hX₁⟩
  obtain ⟨M, hM, hMG⟩ := exists_degree (D := baseDiagram hD hX hY Δ) hXs F.μ.pos
  refine ⟨M, hM, fun v₀ h0 hne v e he hes hv hve => ?_⟩
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators (baseDiagram hD hX hY Δ) v₀.1
  exact exists_signed_hat_eq (X := reversed X) (D := baseDiagram hD hX hY Δ) (M := fun x => M x.1)
    ht (hspread t _ (hMG _)) h0 hne he hes hv hve

section Surgered

variable {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hJ₀ : IsRegular (surgeredDiagram hD hU hY Δ) F.μ.pos J₀)
include hJ₀

/-- The classes of discs of the lower circles and the wound family have no negative
multiplicities. -/
theorem areDiscClasses :
    AreDiscClasses fun x y (t : Disc F.lower (F.wound (bumpShift n)) J₀ x y) => t.1.1 :=
  fun _ _ t => ⟨t.1.2, fun _ hp _ hm => GLUA.isClassMultiplicity_nonneg
    (data (surgeredDiagram hD hU hY Δ) F.μ.pos).toNearlySymmetricData hJ₀.1 t.2.2.choose_spec.1
      hp hm⟩

/-- The signs of the discs are units. -/
theorem isUnit_diskSign (o : (surgeredDiagram hD hU hY Δ).Orientations)
    (x y : Gen F.lower (F.wound (bumpShift n))) (t : Disc F.lower (F.wound (bumpShift n)) J₀ x y) :
    IsUnit (CoherentOrientation.diskSign o (x := x) (y := y) J₀ t.1.1 t.2.1) := by
  rcases FloerTheory.CorrectionTerm.diskSign_eq_one_or hJ₀ o x y t with h | h <;> rw [h]
  exacts [isUnit_one, isUnit_one.neg]

end Surgered

/-- The hat complex of a class of generators at the first basepoint, with trivial homology. -/
theorem exists_hat_eq_rebased {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsRegular (surgeredDiagram hD hU hY Δ) F.μ.pos J₀)
    (h0 : IsAdmissibleDiagram univ F.lower (F.wound (bumpShift n)) {F.bumpPoint n 0})
    {hz : ∀ i, F.bumpPoint n 0 ∉ range ((surgeredDiagram hD hU hY Δ).lower i) ∧
      F.bumpPoint n 0 ∉ range ((surgeredDiagram hD hU hY Δ).upper i)}
    {hmark : F.bumpPoint n 0 ∈ Δ.marked} {k' : X₀.SpinClass}
    (o₀ : (surgeredDiagram hD hU hY Δ).Orientations)
    (hvan : Subsingleton ((rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz
      hmark).integralHomology o₀ J₀ Flavour.hat ((rebased (surgeredDiagram hD hU hY Δ)
        (F.bumpPoint n 0) hz hmark).spinGenerators k')))
    {G : Set (Gen F.lower (F.wound (bumpShift n)))}
    (hG : (rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark).spinGenerators k' =
      G) :
    (∀ v, levelDifferential (fun x y : G => signedCoefficients
        (D := rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark) o₀ J₀ univ
          ⟨x.1, trivial⟩ ⟨y.1, trivial⟩) Flavour.hat.levels
      (levelDifferential (fun x y : G => signedCoefficients
        (D := rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark) o₀ J₀ univ
          ⟨x.1, trivial⟩ ⟨y.1, trivial⟩) Flavour.hat.levels v) = 0) ∧
    ∀ v, levelDifferential (fun x y : G => signedCoefficients
        (D := rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark) o₀ J₀ univ
          ⟨x.1, trivial⟩ ⟨y.1, trivial⟩) Flavour.hat.levels v = 0 →
      ∃ b, levelDifferential (fun x y : G => signedCoefficients
        (D := rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark) o₀ J₀ univ
          ⟨x.1, trivial⟩ ⟨y.1, trivial⟩) Flavour.hat.levels b = v := by
  subst hG
  exact ⟨signed_hat_eq_zero (D := rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark)
    (hd := F.μ.pos) hJ₀ h0 o₀, fun v hv => exists_hat_eq_of_subsingleton hvan hv⟩

open Classical in
/-- **The value at the homogeneous generator.** -/
theorem exists_isGeneratorClass_wound (hn : 3 ≤ n) (hdn : d < n) (hfar : F.HasFarData)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1}) (hA₀ : IsFrameAngle F i₀ A₀)
    (hc : IsLeastTuple F A₀ c)
    (hH : IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) F.μ) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.wound (bumpShift n)))
      {F.bumpPoint n 1} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0) {s : ℤ}
    (hs : 3 ≤ s) (hs' : Even s)
    (hθ : IsTorsionGenerator (range ∘ F.wound (bumpShift n)) (range ∘ F.core) (F.bumpPoint n 1)
      ⟨_, F.woundTheta_mem (bumpShift n)⟩)
    (hX₁ : Finite (integralH1 X.carrier))
    -- the class of the first generator
    {k : X₀.SpinClass} {p₀ : Gen F.lower (F.wound (bumpShift n))}
    (hp₀ : p₀.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j))
    (hk : p₀ ∈ (surgeredDiagram hD hU hY Δ).spinGenerators k)
    (hloop : ∀ x : Gen F.lower (F.wound (bumpShift n)),
      x ∈ (surgeredDiagram hD hU hY Δ).spinGenerators k →
        HasLoopIndex F.lower (F.wound (bumpShift n)) (F.bumpPoint n 1) F.μ (-s) x.1)
    -- the paths and the systems of orientations
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J : (baseDiagram hD hX hY Δ).StructurePath}
    (hJ₀ : IsRegular (surgeredDiagram hD hU hY Δ) F.μ.pos J₀)
    (hone : ∀ q₀ : Gen F.lower (F.wound (bumpShift n)), (q₀.1 = SymmetricProductSpace.mk fun j =>
        F.wound (bumpShift n) j (F.returnTuple n c 0 j)) →
      (⋃ (ψ : Cls F.lower (F.wound (bumpShift n)) p₀ q₀)
        (_ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ
          (lensMultiplicity F n (F.s₀ - 2 * Real.pi * F.turnsAt (c F.μ) 0))),
          Orbits F.lower (F.wound (bumpShift n)) J₀ ψ).ncard = 1)
    {o₀ : (surgeredDiagram hD hU hY Δ).Orientations} {o : (baseDiagram hD hX hY Δ).Orientations}
    (hcyc : Nonempty ((surgeredDiagram hD hU hY Δ).integralHomology o₀ J₀ Flavour.plus
      ((surgeredDiagram hD hU hY Δ).spinGenerators k) ≃+ ℤ))
    {hz : ∀ i, F.bumpPoint n 0 ∉ range ((surgeredDiagram hD hU hY Δ).lower i) ∧
      F.bumpPoint n 0 ∉ range ((surgeredDiagram hD hU hY Δ).upper i)}
    {hmark : F.bumpPoint n 0 ∈ Δ.marked} {k' : X₀.SpinClass}
    (hk' : p₀ ∈ (rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark).spinGenerators k')
    (hvan : Subsingleton ((rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz
      hmark).integralHomology o₀ J₀ Flavour.hat ((rebased (surgeredDiagram hD hU hY Δ)
        (F.bumpPoint n 0) hz hmark).spinGenerators k')))
    (hspread : ∀ (t : X.SpinClass) (M : (baseDiagram hD hX hY Δ).Generator → ℤ),
      (baseDiagram hD hX hY Δ).IsRelativeGrading ((baseDiagram hD hX hY Δ).spinGenerators t) M →
      ∀ (v v' : (baseDiagram hD hX hY Δ).spinGenerators t × Flavour.hat.levels →₀ ℤ) (e e' : ℤ),
        IsEssentialCycle (X := reversed X) o J M v e →
        IsEssentialCycle (X := reversed X) o J M v' e' → |e - e'| < s)
    -- the map
    {φ : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower F.core → ℤ} (hφ : IsTriangleCount F n φ)
    {m : (surgeredDiagram hD hU hY Δ).integralHomology o₀ J₀ Flavour.hat univ →ₗ[ℤ[X]]
      (baseDiagram hD hX hY Δ).integralHomology o J Flavour.hat univ}
    (hm : InducesOnHomology (levelMap (fun (x : (univ : Set (surgeredDiagram hD hU hY Δ).Generator))
      (y : (univ : Set (baseDiagram hD hX hY Δ).Generator)) (_ : ℤ) => φ x.1 y.1)
        Flavour.hat.levels) m)
    {v₀ : (univ : Set (baseDiagram hD hX hY Δ).Generator)}
    (hv₀ : v₀.1.1 = SymmetricProductSpace.mk fun j => F.core j (c j))
    {a : (surgeredDiagram hD hU hY Δ).integralHomology o₀ J₀ Flavour.hat
      ((surgeredDiagram hD hU hY Δ).spinGenerators k)}
    (ha : (surgeredDiagram hD hU hY Δ).IsHomogeneousGenerator o₀ J₀ _ a)
    {ι : (surgeredDiagram hD hU hY Δ).integralHomology o₀ J₀ Flavour.hat
      ((surgeredDiagram hD hU hY Δ).spinGenerators k) →ₗ[ℤ[X]]
        (surgeredDiagram hD hU hY Δ).integralHomology o₀ J₀ Flavour.hat univ}
    (hι : HasCoefficients (X := reversed X₀) (X' := reversed X₀)
      (fun x y k => if x.1 = y.1 ∧ k = 0 then 1 else 0) ι) :
    ∃ b, IsGeneratorClass v₀ b ∧ (m (ι a) = b ∨ m (ι a) = -b) := by
  have h1 := isAdmissibleDiagram_one hn hadm
  have h0 := isAdmissibleDiagram_zero hn hadm
  refine (exists_base_degree hD hX hY Δ hX₁ hspread).elim fun M hM => ?_
  have hG (x : Gen F.lower (F.wound (bumpShift n))) :
      x ∈ (surgeredDiagram hD hU hY Δ).spinGenerators k ↔
        Nonempty (Cls F.lower (F.wound (bumpShift n)) p₀ x) :=
    SpinClass.mem_spinGenerators_iff_joined (surgeredDiagram hD hU hY Δ) hk
  have hG' (x : Gen F.lower (F.wound (bumpShift n))) :
      x ∈ (rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark).spinGenerators k' ↔
        Nonempty (Cls F.lower (F.wound (bumpShift n)) p₀ x) :=
    SpinClass.mem_spinGenerators_iff_joined
      (rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark) hk'
  have hG₀ : (rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark).spinGenerators k' =
      (surgeredDiagram hD hU hY Δ).spinGenerators k := Set.ext fun x => (hG' x).trans (hG x).symm
  have hex := exists_hat_eq_rebased hD hU hY Δ hJ₀ h0 o₀ hvan hG₀
  refine hcyc.elim fun ε => ?_
  exact exists_isGeneratorClass_of_counts hn hdn hfar hadm hA₀ hc hH hP hne hs hs' hθ hM.1 hp₀ hk hG
    hloop (J := J₀)
    (w := fun x y t => CoherentOrientation.diskSign o₀ (x := x) (y := y) J₀ t.1.1 t.2.1)
    (isUnit_diskSign hD hU hY Δ hJ₀ o₀) (areDiscClasses hD hU hY Δ hJ₀) hone
    (κ := fun x y => signedCoefficients (D := surgeredDiagram hD hU hY Δ) o₀ J₀ univ
      ⟨x, trivial⟩ ⟨y, trivial⟩)
    (κ₀ := fun x y => signedCoefficients
      (D := rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark) o₀ J₀ univ
        ⟨x, trivial⟩ ⟨y, trivial⟩)
    (κ' := fun x y => signedCoefficients (D := baseDiagram hD hX hY Δ) o J univ
      ⟨x, trivial⟩ ⟨y, trivial⟩)
    (fun x y => signedCoefficients_eq_sums (D := surgeredDiagram hD hU hY Δ) (hd := F.μ.pos)
      (G := univ) hJ₀ h1 o₀ ⟨x, trivial⟩ ⟨y, trivial⟩ 0)
    (fun x y => signedCoefficients_eq_sums
      (D := rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark) (hd := F.μ.pos)
        (G := univ) hJ₀ h0 o₀ ⟨x, trivial⟩ ⟨y, trivial⟩ 0)
    (fun x y k h => exists_class_of_signedCoefficients_ne_zero
      (D := surgeredDiagram hD hU hY Δ) (G := univ) h)
    (fun x y k h => if_pos h)
    (levelDifferential_plus_comp_self_of_antichain (D := surgeredDiagram hD hU hY Δ)
      (hd := F.μ.pos) hJ₀ (hasDomainAntichain h1 _) o₀) ε hex.1 hex.2
    (fun x y h => exists_class_of_signedCoefficients_ne_zero
      (D := baseDiagram hD hX hY Δ) (G := univ) h) hv₀ (hM.2 v₀) hφ
    (fun v => LinearMap.congr_fun hm.1 v) (m := m ∘ₗ ι)
    (inducesOnHomology_comp_summand hm hι)
    (fun x y h => h) ha

end RefinedNotions.OpenBookClass

end
