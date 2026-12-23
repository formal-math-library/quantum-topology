/-
The map of the zero-framed unknot over the integers.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap.Sanity
import Canon.FloerAnalysis.Naturality.Vertex.Sanity
import Canon.FloerAnalysis.TurnedTwoHandle.Sanity
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.FloerAnalysis.Naturality.InducedReduction
import Canon.Lemmas.Links5.RegularTriangle
import Canon.Lemmas.FurtherNotions.SignedEdges.RegularSigns
import Canon.Models.StatementNotions.SignedTriangleMap.LowerFinger

/-!
# The map of the zero-framed unknot over the integers

The two-handle cobordism of the zero-framed unknot, turned around, leads from `S² × S¹` to `S³`.  On
the torus about the knot the two bigons between the first two circles cancel for suitable systems
of orientations, and one triangle is counted, with a sign.  So the map is onto `ℤ` and has a kernel.

## Main results

* `FarFloer.ContactIndependence.UnknotMap.exists_isMap`: the map.
-/

open scoped Manifold ContDiff Polynomial Real ENNReal
open Set Metric HeegaardFloer FloerAnalysis StatementNotions
open FarFloer.Signs (offTriple offTriple_subset)
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory FloerTheory.FingerTriangle
open FloerTheory.CliffordMoves FloerAnalysis.TurnedUnknot FurtherNotions.GenusOneTriangles
open FloerAnalysis.TurnedTwoHandleSanity (unknotTriple)
open FloerAnalysis.FingerSteps (lowerData)

noncomputable section

namespace FarFloer.ContactIndependence.UnknotMap

/-- The three-sphere of the surgery with its orientation reversed. -/
abbrev reversedSphere : BasedThreeManifold :=
  TurnedTwoHandleTriple.reversed UnknotTrace.sphereBased

section Cancel

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {z w : N.Surface} {x y : SymmetricProductSpace N.Surface N.d}
  {φ : Bool → WhitneyClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) x y}
  {O : Bool → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}

include hij hjl hil in
/-- **Systems in which two bigons of the first pair cancel**, if each of the two has a sign in every
system. -/
theorem exists_systems_of_signs
    (hz : z ∈ offTriple (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l))
    (hw : w ∈ offTriple (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l))
    (hab : ∀ J ∈ 𝒥ab, Orientation.IsTamedPath (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) J)
    (hbc : ∀ J ∈ 𝒥bc, Orientation.IsTamedPath (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) J)
    (hac : ∀ J ∈ 𝒥ac, Orientation.IsTamedPath (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve l)) J)
    (P : IsBigonPair (range ∘ N.curve i) (range ∘ N.curve j) z w φ O)
    (hx : x ∈ torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j))
    (hy : y ∈ torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j))
    (hs : ∀ (o : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (s : Bool), o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
          (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ s) (O s) = 1 ∨
        o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
          (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ s) (O s) = -1) :
    ∃ (oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
      (oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))),
      HaveTriangles Δ oab obc oac ∧
        oab.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
            (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ true) (O true) +
          oab.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
            (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ false) (O false) = 0 :=
      by
  obtain ⟨o, obc, oac, h⟩ := exists_systems_of_data Δ hij hjl hil hab hbc hac
  have hpar : ∀ s, PointTwist.parity z w (φ s) = bif s then -1 else 1 := fun s => by
    obtain ⟨f, hf⟩ := exists_isDomain (φ s)
    rw [PointTwist.parity_eq (offTriple_subset.1 hz) (offTriple_subset.1 hw) hf,
      (P.multiplicity s _).1 ((hf z (offTriple_subset.1 hz) _).2 rfl),
      (P.multiplicity' s _).1 ((hf w (offTriple_subset.1 hw) _).2 rfl)]
    cases s <;> rfl
  have hne : ∀ s, o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ s) (O s) ≠ 0 := fun s => by
    rcases hs o s with h | h <;> rw [h] <;> norm_num
  by_cases h0 : o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ true) (O true) +
    o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ false) (O false) = 0
  · exact ⟨o, obc, oac, h, h0⟩
  have hc : CurveFamily.Crosses (N.curve i) (N.curve j) := N.transverse i j hij
  refine ⟨_, _, _, h.twist Δ hz hw hc (N.transverse j l hjl) (N.transverse i l hil), ?_⟩
  rw [PointTwist.diskSign_twist _ _ _ _ _ (hne true), PointTwist.diskSign_twist _ _ _ _ _
    (hne false), hpar, hpar]
  rcases hs o true with h1 | h1 <;> rcases hs o false with h2 | h2 <;> simp_all

end Cancel

/-- **Systems of orientations** for the triangles of the unknot in which the two bigons between the
first two circles cancel. -/
theorem exists_systems : ∃ (o₀ : sideDiagram.Orientations)
    (oβ : CoherentOrientation (nearlySymmetricFor countData.nearDiagonal countData.metric)
      (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle)))
    (oγ : CoherentOrientation (nearlySymmetricFor countData.nearDiagonal countData.metric)
      (torus (range ∘ finger')) (torus (range ∘ upperCircle))),
    HaveTriangles countData (i := 2) (j := 0) (l := 1) o₀ oβ oγ ∧ ∀ x y n,
      discCount (X := reversedSide) sideDiagram o₀ (complexStructurePath sideDiagram.SymProduct)
        x y n = 0 := by
  have hd : 0 < sideDiagram.genus + 1 - 1 := one_pos
  obtain ⟨y, φ, O, P⟩ := exists_isBigonPair_finger'
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep (φ true)
  obtain ⟨hx, hy⟩ := hu.mem_inter
  let N := TriangleEdges.triple lowerData one_pos
  have hoff : ∀ q : AngleTorus, (∀ k, q ∉ range (lowerCircle k) ∧ q ∉ range (upperCircle k) ∧
      q ∉ range (finger' k)) →
        q ∈ offTriple (range ∘ N.curve 2) (range ∘ N.curve 0) (range ∘ N.curve 1) := fun q hq => by
    refine ⟨fun e => e.elim (fun h => ?_) fun h => ?_,
      fun e => e.elim (fun h => ?_) fun h => ?_⟩ <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [(hq k).2.2 hk, (hq k).1 hk, (hq k).1 hk, (hq k).2.1 hk]
  have hs : ∀ c : Circle → AngleTorus, fingerPoint ∉ range c →
      swap fingerPoint ∉ range (swap ∘ c) := fun c h => by
    rintro ⟨t, ht⟩
    exact h ⟨t, swap.injective ht⟩
  let 𝒥 : Set sideDiagram.StructurePath := {J |
    IsNearlySymmetricPathFor SymmetricProductSpace.mk sideDiagram.nearDiagonal sideDiagram.metric J}
  obtain ⟨o₀, oβ, oγ, h, h0⟩ := exists_systems_of_signs countData (i := 2) (j := 0) (l := 1)
    (by decide) (by decide) (by decide) (𝒥ab := 𝒥)
    (𝒥bc := nearlySymmetricFor countData.nearDiagonal countData.metric)
    (𝒥ac := nearlySymmetricFor countData.nearDiagonal countData.metric)
    (hoff (swap point) (notMem_of_mem_swap_markedPoints (mem_image_of_mem swap
      (Or.inl rfl : point ∈ markedPoints))))
    (hoff (swap fingerPoint) fun k => ⟨hs _ (fingerPoint_notMem k).2.1,
      hs _ (fingerPoint_notMem k).1, hs _ (fingerPoint_notMem k).2.2⟩)
    (fun _ h => sideDiagram.isTamedPath h) (fun _ => isTamedPath_of_mem countData (by decide))
    (fun _ => isTamedPath_of_mem countData (by decide)) P hx hy fun o s => by
      have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      have hp : (2 : ℝ≥0∞) < 3 := by norm_num
      exact FurtherTheory.FloerCount.diskSign_eq_one_or_of_isRegularDisc
        (AnalyticBridge.data sideDiagram hd) hp (by norm_num) (fun _ h => h) o
        (AnalyticBridge.data sideDiagram hd).isPath_complexStructurePath (x := ⟨_, hx⟩)
        (y := ⟨_, hy⟩) (φ := φ s) ((P.index s 1).2 rfl)
        (fun u hu => P.regular s u hu hp (by norm_num)) (P.moduli_eq s ▸ rfl)
  refine ⟨o₀, oβ, oγ, h, ?_⟩
  rintro ⟨x', hx'⟩ ⟨y', hy'⟩ n
  by_cases hxy : x' = lowerThetaCorner ∧ y' = y
  · obtain ⟨rfl, rfl⟩ := hxy
    refine (P.count_eq _ n).trans ?_
    split_ifs
    exacts [h0, rfl]
  · exact P.count_eq_zero hx' hy' hxy _ n

section Top

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- With one crossing, whose classes of discs have index zero, no disc is counted. -/
theorem signedNonPositiveDifferential_eq_zero {x : ↥(torus a ∩ torus b)} (hx : ∀ y, y = x)
    (hμ : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) μ,
      IsMaslovIndex a b φ μ ↔ μ = 0) :
    signedNonPositiveDifferential a b z o J = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  have hc : ∀ (y y' : ↥(torus a ∩ torus b)) n, AnalyticDiagram.integralHomology.count
      SymmetricProductSpace.mk a b z J (y : SymmetricProductSpace S d) y'
      (fun φ O => CoherentOrientation.diskSign o (x := y) (y := y') J φ O) n = 0 := fun y y' n => by
    obtain rfl := hx y
    obtain rfl := hx y'
    unfold AnalyticDiagram.integralHomology.count
    split_ifs
    · rfl
    exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      one_ne_zero ((hμ φ 1).1 ((h.1 1).2 rfl))
  rw [signedNonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
  simp [hc]

/-- **One crossing is a top generator** over the integers, if its classes of discs have index and
multiplicity zero. -/
theorem isIntegralTopGenerator_of_subsingleton (hJ : Published2.RegularPath.IsRegular a b B V g J)
    {x : ↥(torus a ∩ torus b)}
    (hx : ∀ y, y = x)
    (hμ : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) μ,
      IsMaslovIndex a b φ μ ↔ μ = 0)
    (hn : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) n,
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ n ↔ n = 0)
    (hφ : Nonempty (WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x)) :
    IsIntegralTopGenerator a b z B o J (Finsupp.single (x, ⟨0, self_mem_Iic⟩) 1) := by
  have ht : IsTorsionGenerator a b z x := fun φ μ n h h' => by
    rw [(hμ φ μ).1 h, (hn φ n).1 h', mul_zero]
  have h0 : signedNonPositiveDifferential a b z o J = 0 :=
    signedNonPositiveDifferential_eq_zero hx hμ
  have hdeg : ∀ {e : ℤ} {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ},
      IsHomogeneousTorsionChain a b z (fun _ => 0) e θ → ∀ p ∈ θ.support, 2 * (p.2 : ℤ) = e :=
    fun hθ p hp => (zero_add _).symm.trans (hθ p hp).2
  obtain ⟨φ⟩ := hφ
  refine ⟨hJ, fun y y' _ _ => ?_, fun _ => 0, 0, fun y y' _ _ ψ μ n h h' => ?_, fun p hp => ?_,
    by rw [h0, LinearMap.zero_apply], fun k hk => ?_, fun θ' hθ' _ => ?_,
    fun e' θ' he' hθ' _ => ?_⟩
  · rw [hx y, hx y']
    exact ⟨φ, 0, 0, (hμ φ 0).2 rfl, (hn φ 0).2 rfl⟩
  · obtain rfl := hx y
    obtain rfl := hx y'
    rw [(hμ ψ μ).1 h, (hn ψ n).1 h', mul_zero]
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    exact ⟨ht, rfl⟩
  · rw [h0, LinearMap.range_zero, Submodule.mem_bot, Finsupp.smul_single_one,
      Finsupp.single_eq_zero] at hk
    exact hk
  · have hsub : θ'.support ⊆ {(x, ⟨0, self_mem_Iic⟩)} := fun p hp =>
      Finset.mem_singleton.2 (Prod.ext (hx p.1) (Subtype.ext (by linarith [hdeg hθ' p hp])))
    obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsub
    exact ⟨r, by rw [Finsupp.smul_single_one, sub_self]; exact zero_mem _⟩
  · have h : θ' = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun p hp => by
      have := hdeg hθ' p hp
      have : (p.2 : ℤ) ≤ 0 := p.2.2
      omega)
    exact h ▸ zero_mem _

/-- Up to sign it is the only one. -/
theorem exists_eq_single_of_isIntegralTopGenerator {x : ↥(torus a ∩ torus b)} (hx : ∀ y, y = x)
    (hμ : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) μ,
      IsMaslovIndex a b φ μ ↔ μ = 0)
    (hn : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) n,
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ n ↔ n = 0)
    (hφ : Nonempty (WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x))
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} (h : IsIntegralTopGenerator a b z B o J θ) :
    ∃ δ : ℤˣ, θ = Finsupp.single (x, ⟨0, self_mem_Iic⟩) (δ : ℤ) := by
  obtain ⟨k, hk, hθ⟩ := IntegralTriangleMapSanity.exists_sign_of_isIntegralTopGenerator
    (isIntegralTopGenerator_of_subsingleton h.1 hx hμ hn hφ) h
  rw [signedNonPositiveDifferential_eq_zero hx hμ, LinearMap.range_zero, Submodule.mem_bot,
    sub_eq_zero, Finsupp.smul_single_one] at hθ
  rcases hk with rfl | rfl
  exacts [⟨1, hθ⟩, ⟨-1, hθ⟩]

end Top

/-- The two crossings of the finger and the meridian, with the one crossing of the other pairs. -/
def corners : (↥(torus (range ∘ finger') ∩ torus (range ∘ lowerCircle)) ×
      ↥(torus (range ∘ finger') ∩ torus (range ∘ lowerCircle))) ×
    ↥(torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle)) ×
      ↥(torus (range ∘ finger') ∩ torus (range ∘ upperCircle)) :=
  ((⟨lowerThetaCorner, triangleCorners_mem.1⟩, ⟨lowCorner, lowCorner_mem⟩),
    ⟨xCorner, triangleCorners_mem.2.1⟩, ⟨lowerVCorner, triangleCorners_mem.2.2⟩)

/-- The complex structure as a family over the triangle. -/
abbrev family : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
  fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)

section Signs

variable {𝒥ab 𝒥bc 𝒥ac : Set lowerBase.StructurePath}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ finger')) (torus (range ∘ lowerCircle))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ finger')) (torus (range ∘ upperCircle))}
  {Jab Jbc Jac : lowerBase.StructurePath}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk countData.nearDiagonal
    countData.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk countData.nearDiagonal
    countData.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk countData.nearDiagonal
    countData.metric Jac)
  {T : ℝ} (hfam : IsTriangleFamily (S := lowerBase.Surface) (range ∘ finger')
    (range ∘ lowerBase.lower) (range ∘ lowerBase.upper) countData.marked countData.nearDiagonal
    countData.metric Jab Jbc Jac T family)
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
  {G : Set ↥(torus (range ∘ finger') ∩ torus (range ∘ lowerCircle))}
  (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (hK : family ∈ 𝒦)

include hab hbc hac hfam hK in
/-- **The signed count**: one triangle at the first crossing, none at the second. -/
theorem exists_levelCount : ∃ ε : ℤˣ, ∀ n,
    τ.levelCount (swap point) family corners.1.1 corners.2.1 corners.2.2 n =
        (if n = 0 then (ε : ℤ) else 0) ∧
      τ.levelCount (swap point) family corners.1.2 corners.2.1 corners.2.2 n = 0 := by
  obtain ⟨ε, hε⟩ := exists_levelCount_eq τ (z := swap point) (K := family) (x := corners.1.1)
    (y := corners.2.1) (v := corners.2.2) ((triangleLevelCount_lowerFinger 0).trans (if_pos rfl))
    (fun _ _ u ⟨h, _, hs, he⟩ u' ⟨h', _, hs', he'⟩ =>
      eq_of_holomorphic_lower rfl corners.2.1.2 corners.2.2.2 h ⟨hs, he⟩ h' ⟨hs', he'⟩)
    fun ψ u hu => by
      obtain ⟨ε, hε, -, h⟩ := exists_hasTriangleSign_finger' (σ := lowerData) rfl countData hab hbc
        hac hfam τ hK hu
      rwa [← h] at hε
  refine ⟨ε, fun n => ⟨hε n, ?_⟩⟩
  unfold TriangleOrientation.levelCount TriangleOrientation.signedCount
  refine finsum_eq_zero_of_forall_eq_zero fun ψ => ?_
  split_ifs
  · exact (congrArg (fun A : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) =>
      ∑ᶠ u ∈ A, τ.triangleSign family ψ u) (eq_empty_of_forall_notMem fun u hu =>
        lowCorner_ne (exists_eq_exchanged corners.2.1.2 corners.2.2.2 hu).1)).trans finsum_mem_empty
  · rfl

include hab hbc hac in
/-- For every family with regular triangles the signed count is odd at the first crossing and zero
at the second. -/
theorem odd_levelCount_and_eq_zero {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ)
      (SymmetricProductSpace AngleTorus 1)}
    (hfam : IsTriangleFamily (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) countData.marked countData.nearDiagonal countData.metric Jab Jbc Jac
      T K) (hK : K ∈ 𝒦)
    (hreg : Published5.HasRegularTriangles K (torus (range ∘ finger')) (torus (range ∘ lowerCircle))
      (torus (range ∘ upperCircle))) :
    Odd (τ.levelCount (swap point) K corners.1.1 corners.2.1 corners.2.2 0) ∧
      τ.levelCount (swap point) K corners.1.2 corners.2.1 corners.2.2 0 = 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hreg' := (Links5.hasRegularTriangles_iff countData (i := 2) (j := 0) (l := 1) (by decide)
    (by decide) (by decide) hab hbc hac hfam (p := 4) (by norm_num) (by norm_num)).1 hreg
  have hL : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk countData.nearDiagonal
      countData.metric ((![Jab, Jbc, Jac] : Fin 3 → lowerBase.StructurePath) m) :=
    Fin.forall_fin_succ.2 ⟨hab, Fin.forall_fin_succ.2 ⟨hbc, Fin.forall_fin_one.2 hac⟩⟩
  refine ⟨FurtherNotions.SignedEdges.odd_levelCount τ ((triangleLevelCount_lower _ _ _ _ _ _ _ _
    countData (p := 4) (by norm_num) (by norm_num) hL hfam hreg' 0).trans (if_pos rfl))
      fun ψ hψ u hu => ?_, ?_⟩
  · obtain ⟨ε, hε, -, h⟩ := FurtherNotions.SignedEdges.exists_hasTriangleSign_of_regular countData
      (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide) (p := 4) (by norm_num)
      (by norm_num) hab hbc hac hfam τ hK hψ hu (hreg' _ _ _ _ u hu)
    exact hε.imp h.trans h.trans
  · unfold TriangleOrientation.levelCount TriangleOrientation.signedCount
    refine finsum_eq_zero_of_forall_eq_zero fun ψ => ?_
    split_ifs
    · refine (congrArg (fun A : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) =>
        ∑ᶠ u ∈ A, τ.triangleSign K ψ u) (eq_empty_of_forall_notMem fun u hu => ?_)).trans
          finsum_mem_empty
      obtain ⟨p, hp, m, hm, hψ⟩ := exists_multiplicity_neg ψ
      exact hm.not_ge (countData.multiplicity_nonneg_of_triangle (i := 2) (j := 0) (l := 1)
        (x := corners.1.2) (y := corners.2.1) (v := corners.2.2) hfam hu (notMem_familySet hp) hψ).1
    · rfl

/-- **The coefficients** of the map are these counts, with the sign of the top generator. -/
theorem middleCoefficient_eq (K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ)
      (SymmetricProductSpace AngleTorus 1)) (δ : ℤ) (x : sideDiagram.Generator)
    (y : sphereDiagram.Generator) (n : ℤ) :
    middleCoefficient τ (swap point) K (Homeomorph.refl AngleTorus)
        (Finsupp.single (corners.2.1, ⟨0, self_mem_Iic⟩) δ) 1 x y.1 n =
      δ * τ.levelCount (swap point) K x corners.2.1 corners.2.2 n := by
  refine (finsum_eq_single _ corners.2.2 fun v hne => absurd (Subtype.ext (eq_lowerVCorner v.2))
    hne).trans ((if_pos ((DiagramImageSanity.carries_id_iff _ _).2 (eq_lowerVCorner y.2))).trans ?_)
  refine (one_mul _).trans ((Finsupp.sum_single_index (zero_mul _)).trans ?_)
  rw [add_zero]

end Signs

/-- The diagram of the sphere has one region, so no disc is counted. -/
theorem discCount_sphereDiagram (o : sphereDiagram.Orientations) (J : sphereDiagram.StructurePath)
    (x y : sphereDiagram.Generator) (n : ℤ) :
    discCount (X := reversedSphere) sphereDiagram o J x y n = 0 := by
  have hc : IsPreconnected (offCurves (range ∘ finger') (range ∘ upperCircle)) := by
    rw [offCurves, compl_eq_univ_sdiff]
    exact isPreconnected_compl_finger'
  exact discCount_eq_zero_of_isPreconnected (X := reversedSphere) (D := sphereDiagram) one_pos hc o
    J x y

/-- The discs between the meridian and the longitude are transverse for the complex structure. -/
theorem isTransverseStripFamily_standard : IsTransverseStripFamily
    (fun r _ => complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1) r)
    (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle)) := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact (StripTransversalitySanity.isTransverseStripFamily_const_iff SymmetricProductSpace.mk _ _
    _).2 fun x hx y hy => (VertexSanity.complexStructurePath_mem_genericPaths_clifford hι).2.2
      ⟨x, hx⟩ ⟨y, hy⟩

/-- Their crossing is the top generator. -/
theorem isIntegralTopGenerator_standard
    (o : CoherentOrientation (nearlySymmetricFor countData.nearDiagonal countData.metric)
      (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))) :
    IsIntegralTopGenerator (S := lowerBase.Surface) (d := lowerBase.genus + 1 - 1)
      (range ∘ lowerCircle) (range ∘ upperCircle) (swap point) countData.marked o
      (complexStructurePath lowerBase.SymProduct)
      (Finsupp.single (corners.2.1, ⟨0, self_mem_Iic⟩) 1) := by
  obtain ⟨hμ, hn, hφ⟩ := standard_class corners.2.1.2
  exact isIntegralTopGenerator_of_subsingleton (S := lowerBase.Surface) (x := corners.2.1)
    (isRegular_complexStructurePath (Δ := countData) (i := 0) (j := 1)
      isTransverseStripFamily_standard) (fun y => Subtype.ext (eq_xCorner y.2)) hμ hn hφ

/-- The signed maps `ĤF(S² × S¹) → ĤF(S³)` of the triple of the zero-framed unknot. -/
abbrev IsMap (o₀ : sideDiagram.Orientations) (o : sphereDiagram.Orientations)
    (m : sideDiagram.integralHomology o₀ (complexStructurePath _) Flavour.hat univ →ₗ[ℤ[X]]
      sphereDiagram.integralHomology o (complexStructurePath _) Flavour.hat univ) : Prop :=
  IsSignedUpperMap.ofTriple (X := reversedSide)
    (X' := reversedSphere) unknotTriple.toTripleData
    unknotTriple.output unknotTriple.surfaceEquiv.1 o₀ o m

/-- **Every map** has an odd coefficient at the first crossing and none at the second. -/
theorem exists_odd_of_isMap {o₀ : sideDiagram.Orientations} {o : sphereDiagram.Orientations} {m}
    (h : IsMap o₀ o m) :
    ∃ F : ↥(univ : Set sideDiagram.Generator) → ↥(univ : Set sphereDiagram.Generator) → ℤ → ℤ,
      (∀ y, Odd (F ⟨corners.1.1, trivial⟩ y 0) ∧ F ⟨corners.1.2, trivial⟩ y 0 = 0) ∧
        HasCoefficients (X := reversedSide) (X' := reversedSphere) F m := by
  obtain ⟨J₂, oβ, oγ, θ, τ, K, F, hθ, hK, hreg, -, -, hm⟩ := h
  refine ⟨fun x y => middleCoefficient τ (swap point) K (Homeomorph.refl AngleTorus) θ 1 x.1 y.1.1,
    fun y => ?_, ?_⟩
  · obtain ⟨hμ, hn, hφ⟩ := standard_class corners.2.1.2
    obtain ⟨δ, rfl⟩ := exists_eq_single_of_isIntegralTopGenerator (x := corners.2.1)
      (fun y => Subtype.ext (eq_xCorner y.2)) hμ hn hφ hθ
    have hJ := complexStructurePath_mem_nearlySymmetricFor countData 0
    obtain ⟨T, hT⟩ := id hK
    obtain ⟨h1, h2⟩ := odd_levelCount_and_eq_zero hJ hθ.1.1.1 hJ τ hT hK hreg
    have hδ : Odd (δ : ℤ) := by rcases Int.units_eq_one_or δ with rfl | rfl <;> decide
    exact ⟨(congrArg Odd (middleCoefficient_eq τ K δ corners.1.1 y.1 0)).mpr (hδ.mul h1),
      (middleCoefficient_eq τ K δ corners.1.2 y.1 0).trans (mul_eq_zero_of_right _ h2)⟩
  · exact hm

/-- **Maps of hat complexes** without differential, from two generators to one: if the first has a
sign as coefficient and the second zero, the map of the homologies is surjective and not injective,
its multiples differ, and every map with an odd coefficient and zero is an odd multiple of it. -/
theorem exists_inducesOnHomology_of_sign {G G' : Type*} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
    (h : levelDifferential c Flavour.hat.levels = 0)
    (h' : levelDifferential c' Flavour.hat.levels = 0) {x₀ x₁ : G} {y₀ : G'}
    (hx : ∀ x, x = x₀ ∨ x = x₁) (hy : ∀ y, y = y₀) {F : G → G' → ℤ → ℤ} {ε : ℤˣ}
    (h₀ : F x₀ y₀ 0 = ε) (h₁ : F x₁ y₀ 0 = 0) :
    ∃ m : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels,
      InducesOnHomology (levelMap F Flavour.hat.levels) m ∧ Function.Surjective m ∧
        ¬ Function.Injective m ∧ (∀ k : ℤ, k • m = 0 → k = 0) ∧ ∀ F' m', Odd (F' x₀ y₀ 0) →
          F' x₁ y₀ 0 = 0 → InducesOnHomology (levelMap F' Flavour.hat.levels) m' →
            ∃ k : ℤ, Odd k ∧ m' = k • m := by
  obtain ⟨m, -, hsurj, hinj, hm⟩ := exists_inducesOnHomology_of_unit h h' hy h₀ h₁
  have hsmul : ∀ k : ℤ, InducesOnHomology (k • levelMap F Flavour.hat.levels) (k • m) := fun k =>
    (ScalarMaps.inducesOnHomology_smul_id k).comp ((hm m).2 rfl)
  refine ⟨m, (hm m).2 rfl, hsurj, hinj, fun k hk => ?_, fun F' m' h₀' h₁' hm' => ?_⟩
  · obtain ⟨m₂, -, -, h0, hm₂⟩ :=
      exists_forall_inducesOnHomology_iff h h' (k • levelMap F Flavour.hat.levels)
    have := LinearMap.congr_fun (h0.1 (((hm₂ _).1 (hsmul k)).symm.trans hk))
      (Finsupp.single (x₀, ⟨0, rfl⟩) 1)
    rw [LinearMap.smul_apply, levelMap_hat_single hy, h₀, one_mul, Finsupp.smul_single, smul_eq_mul,
      LinearMap.zero_apply, Finsupp.single_eq_zero] at this
    exact (mul_eq_zero.1 this).resolve_right ε.ne_zero
  have hk : ∀ x, F' x y₀ 0 = F' x₀ y₀ 0 * ε * F x y₀ 0 := fun x => by
    rcases hx x with rfl | rfl
    · rw [h₀, mul_assoc, Int.units_coe_mul_self, mul_one]
    · rw [h₁, h₁', mul_zero]
  have e : levelMap F' Flavour.hat.levels =
      (F' x₀ y₀ 0 * ε) • levelMap F Flavour.hat.levels := Finsupp.lhom_ext fun ⟨x, i⟩ r => by
    rw [LinearMap.smul_apply, levelMap_hat_single hy, levelMap_hat_single hy, Finsupp.smul_single,
      smul_eq_mul, hk, mul_left_comm]
  refine ⟨F' x₀ y₀ 0 * ε, h₀'.mul ?_, hm'.unique (e ▸ hsmul _)⟩
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

/-- For suitable systems of orientations every map with certain coefficients, a sign at the first
crossing and zero at the second, is one, and no disc is counted for the first diagram. -/
theorem exists_forall_isMap : ∃ (o₀ : sideDiagram.Orientations) (o : sphereDiagram.Orientations)
    (ε : ℤˣ) (F : ↥(univ : Set sideDiagram.Generator) → ↥(univ : Set sphereDiagram.Generator) →
      ℤ → ℤ),
    (∀ x y n, discCount (X := reversedSide) sideDiagram o₀
      (complexStructurePath sideDiagram.SymProduct) x y n = 0) ∧
    (∀ y, F ⟨corners.1.1, trivial⟩ y 0 = ε ∧ F ⟨corners.1.2, trivial⟩ y 0 = 0) ∧
      ∀ m, HasCoefficients (X := reversedSide) (X' := reversedSphere) F m → IsMap o₀ o m := by
  obtain ⟨o₀, oβ, oγ, h, h0⟩ := exists_systems
  have hJ := complexStructurePath_mem_nearlySymmetricFor countData 0
  obtain ⟨τ⟩ := h _ hJ _ hJ (complexStructurePath lowerBase.SymProduct) ∅ subsingleton_empty
  obtain ⟨o, ho⟩ := exists_isImageOrientation_id (D := sphereDiagram) one_pos rfl rfl hJ oγ
  have hfam := isTriangleFamily_complexStructure countData 2 0 1
  obtain ⟨ε, hε⟩ := exists_levelCount hJ hJ hJ hfam τ ⟨1, hfam⟩
  refine ⟨o₀, o, ε, fun x _ n => τ.levelCount (swap point) family x.1 corners.2.1 corners.2.2 n, h0,
    fun y => ⟨(hε 0).1.trans (if_pos rfl), (hε 0).2⟩, fun m hm => ⟨complexStructurePath _, oβ, oγ,
      Finsupp.single (corners.2.1, ⟨0, self_mem_Iic⟩) 1, τ, family, .refl _ _ _,
      isIntegralTopGenerator_standard oβ, ⟨1, hfam⟩, ?_,
      fun x => (DiagramImageSanity.carries_id_iff _ _).2 rfl, ho, ?_⟩⟩
  · exact Published5.hasRegularTriangles_of_hasTriangleSign countData (i := 2) (j := 0) (l := 1)
      (by decide) (by decide) (by decide) hJ hJ hJ hfam τ fun x y v ψ u hu =>
      (exists_hasTriangleSign_finger' (σ := lowerData) rfl countData hJ hJ hJ hfam τ ⟨1, hfam⟩
        hu).imp fun ε h => h.2.1
  · exact (congrArg (fun c => InducesOnHomology (levelMap c Flavour.hat.levels) m) (funext fun x =>
      funext fun y => funext fun n => (middleCoefficient_eq τ family 1 x.1 y.1 n).trans
        (one_mul _))).mpr hm

/-- **The maps of the zero-framed unknot over the integers**: for suitable systems of orientations
the cobordism turned around has a map `ĤF(S² × S¹) → ĤF(S³)` that is surjective and not injective,
and all others are odd multiples of it. -/
theorem exists_isMap : ∃ (o₀ : sideDiagram.Orientations) (o : sphereDiagram.Orientations) (m : _),
    IsMap o₀ o m ∧ Function.Surjective m ∧ ¬ Function.Injective m ∧ (∀ k : ℤ, k • m = 0 → k = 0) ∧
      ∀ m', IsMap o₀ o m' → ∃ k : ℤ, Odd k ∧ m' = k • m := by
  obtain ⟨o₀, o, ε, F, h0, hF, h⟩ := exists_forall_isMap
  obtain ⟨m, hm, hsurj, hinj, hfree, hodd⟩ := exists_inducesOnHomology_of_sign
    (c := fun x y : ↥(univ : Set sideDiagram.Generator) => discCount (X := reversedSide) sideDiagram
      o₀ (complexStructurePath sideDiagram.SymProduct) x.1 y.1)
    (c' := fun x y : ↥(univ : Set sphereDiagram.Generator) => discCount
      (X := reversedSphere) sphereDiagram o
      (complexStructurePath sphereDiagram.SymProduct) x.1 y.1)
    (levelDifferential_hat_eq_zero fun x y => h0 x.1 y.1 0)
    (levelDifferential_hat_eq_zero fun x y => discCount_sphereDiagram o _ x.1 y.1 0)
    (fun x => (eq_lowerThetaCorner_or_eq_lowCorner x.1.2).imp
      (fun h => Subtype.ext (Subtype.ext h)) fun h => Subtype.ext (Subtype.ext h))
    (fun y => Subtype.ext (Subtype.ext (eq_lowerVCorner y.1.2)))
    (hF ⟨corners.2.2, trivial⟩).1 (hF _).2
  refine ⟨o₀, o, m, h m hm, hsurj, hinj, hfree, fun m' h' => ?_⟩
  obtain ⟨F', hF', hm'⟩ := exists_odd_of_isMap h'
  exact hodd F' m' (hF' _).1 (hF' _).2 hm'

/-- **Modulo two** every map reduces to the map of the triple over the field with two elements. -/
theorem reducesModTwo_of_isMap {o₀ : sideDiagram.Orientations} {o : sphereDiagram.Orientations} {m}
    (h : IsMap o₀ o m)
    {m₂ : sideDiagram.homology (complexStructurePath _) Flavour.hat univ →ₗ[(ZMod 2)[X]]
      sphereDiagram.homology (complexStructurePath _) Flavour.hat univ}
    (h₂ : unknotTriple.IsMap univ univ m₂)
    {a : sideDiagram.integralHomology o₀ (complexStructurePath _) Flavour.hat univ}
    {g : sideDiagram.homology (complexStructurePath _) Flavour.hat univ}
    (ha : AnalyticDiagram.ReducesModTwo a g) : AnalyticDiagram.ReducesModTwo (m a) (m₂ g) := by
  classical
  obtain ⟨s₀, hs₀⟩ := TurnedTwoHandleSanity.isMap_unknotTriple_iff
  obtain ⟨F, hF, hm⟩ := exists_odd_of_isMap h
  have := AnalyticBridge.finite_generator sphereDiagram
  refine isModTwoReduction_of_inducesOnHomology (fun x y => ?_) hm
    ((hs₀ none (.inl rfl) m₂).1 h₂) ha
  rcases eq_lowerThetaCorner_or_eq_lowCorner x.1.2 with hx | hx
  · obtain rfl : x = ⟨corners.1.1, trivial⟩ := Subtype.ext (Subtype.ext hx)
    exact (ZMod.intCast_eq_one_iff_odd.2 (hF y).1).trans (if_pos ⟨rfl, rfl⟩).symm
  · obtain rfl : x = ⟨corners.1.2, trivial⟩ := Subtype.ext (Subtype.ext hx)
    exact (congrArg Int.cast (hF y).2).trans (Int.cast_zero.trans
      (if_neg fun h => lowCorner_ne h.1).symm)

end FarFloer.ContactIndependence.UnknotMap

end
