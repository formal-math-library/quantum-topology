/-
The counts of discs and triangles for the zero-framed unknot.
-/
import Canon.Lemmas.FloerTheory.HatBoundary.StraightCircles
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.FloerAnalysis.TurnedUnknot.Data
import Canon.Models.FloerAnalysis.TurnedUnknot.Discs
import Canon.Models.FurtherNotions.GenusOneTriangles.StepValues

/-!
# Counts for the zero-framed unknot

The circles `y = π` and `x = π` cross once, so the crossing is their top generator for every path.
The finger `y = π + cos x` and the meridian `y = π` cross twice.  The triangles with the top
generator in the middle corner are counted once at the first of these crossings; the second has
none, since with the two bigons a triangle would give two positive classes at the first.  Without
differentials the counts are the map of the homology.

## Main results

* `FloerAnalysis.TurnedUnknot.isTopGenerator_standard_iff`: the top generator.
* `FloerAnalysis.TurnedUnknot.exists_spinClass_holdsForGenericPath`: the counts of triangles.
* `FloerAnalysis.TurnedUnknot.levelDifferential_eq_zero`: the differentials.
* `FloerAnalysis.TurnedUnknot.exists_forall_inducesOnHomology_iff`: maps of hat complexes without
  differential.
-/

open scoped Manifold ContDiff Real ENNReal Polynomial
open Set HeegaardFloer
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves
open FloerTheory.FingerTriangle
open FurtherNotions.GenusOneTriangles FloerAnalysis.FingerSteps
open FloerTheory.TriangleEdges
open FurtherNotions.UnbrokenTriangles

noncomputable section

namespace FloerAnalysis.TurnedUnknot

/-- **No class of triangles at the second crossing is positive**: with the classes of the two
bigons it gives two classes at the first crossing, of which one alone is positive. -/
theorem exists_multiplicity_neg (ψ : TriangleClass (torus (range ∘ finger'))
      (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle)) lowCorner xCorner lowerVCorner) :
    ∃ p, (∀ k, p ∉ range (finger' k) ∧ p ∉ range (lowerCircle k) ∧ p ∉ range (upperCircle k)) ∧
      ∃ m < 0, IsTriangleMultiplicity p ψ m := by
  by_contra! hψ
  obtain ⟨φ, f, hφ, q, hq, hqu, hne⟩ := exists_bigonClasses
  have key : ∀ b p, (∀ k, p ∉ range (finger' k) ∧ p ∉ range (lowerCircle k) ∧
      p ∉ range (upperCircle k)) → ∃ m, IsTriangleMultiplicity p ψ m ∧ 0 ≤ f b p + m ∧
        ∀ n, IsTriangleMultiplicity p (spliceFirst (φ b) ψ) n ↔ n = f b p + m := fun b p hp => by
    obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity (fun k => (hp k).1)
      (fun k => (hp k).2.1) (fun k => (hp k).2.2) ψ
    obtain ⟨h0, h1⟩ := hφ b p (by
      rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exacts [(hp k).1 hk, (hp k).2.1 hk])
    have h2 := isTriangleMultiplicity_spliceFirst (fun k => (hp k).1) (fun k => (hp k).2.1)
      (fun k => (hp k).2.2) h1 hm
    exact ⟨m, hm, add_nonneg h0 (not_lt.1 fun h => hψ p hp m h hm), fun n =>
      ⟨fun h => isTriangleMultiplicity_unique (fun k => hp k) h h2, fun h => h ▸ h2⟩⟩
  have hnn : ∀ b, ∀ p ∈ swap '' markedPoints, ∀ n,
      IsTriangleMultiplicity p (spliceFirst (φ b) ψ) n → 0 ≤ n := fun b p hp n hn => by
    obtain ⟨m, -, h0, h1⟩ := key b p fun k =>
      let h := notMem_of_mem_swap_markedPoints hp k
      ⟨h.2.2, h.1, h.2.1⟩
    exact (h1 n).1 hn ▸ h0
  have hq' : ∀ k, q ∉ range (finger' k) ∧ q ∉ range (lowerCircle k) ∧ q ∉ range (upperCircle k) :=
    fun k => ⟨fun h => hq (Or.inl (mem_iUnion_of_mem k h)),
      fun h => hq (Or.inr (mem_iUnion_of_mem k h)), hqu k⟩
  obtain ⟨m, hm, -, h1⟩ := key true q hq'
  obtain ⟨m', hm', -, h2⟩ := key false q hq'
  obtain rfl := isTriangleMultiplicity_unique hq' hm hm'
  have := (h2 _).1 ((eq_of_lower_multiplicities_nonneg (hnn true) (hnn false)).1 ▸ (h1 _).2 rfl)
  exact hne (add_right_cancel this)

/-- **One generator is the top generator**: if two families have one crossing, with one class of
discs of index and multiplicity zero, it is the only representative of the top generator. -/
theorem isTopGenerator_iff_of_subsingleton {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S}
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {x : ↥(torus a ∩ torus b)} (hx : ∀ y, y = x)
    (hμ : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) μ,
      IsMaslovIndex a b φ μ ↔ μ = 0)
    (hn : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) n,
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ n ↔ n = 0)
    (hφ : Nonempty (WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x))
    (θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    IsTopGenerator a b z J θ ↔ θ = Finsupp.single (x, ⟨0, self_mem_Iic⟩) 1 := by
  have ht : IsTorsionGenerator a b z x := fun φ μ n h h' => by
    rw [(hμ φ μ).1 h, (hn φ n).1 h', mul_zero]
  have h0 : nonPositiveDifferential a b z J = 0 := by
    refine Finsupp.lhom_ext fun p r => ?_
    have hc : ∀ y n, levelCount SymmetricProductSpace.mk a b z J p.1.1 (y : ↥(torus a ∩ torus b)).1
        n = 0 := fun y n => by
      rw [hx p.1, hx y]
      unfold levelCount diskCount
      split_ifs
      · rfl
      exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => one_ne_zero ((hμ φ 1).1 h.1)
    rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
    simp [hc]
  have hhom : ∀ {e : ℤ} {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2},
      IsHomogeneousTorsion a b z (fun _ => 0) e θ → ∀ p ∈ θ.support, 2 * (p.2 : ℤ) = e :=
    fun hθ p hp => (zero_add _).symm.trans (hθ p hp).2
  have htop : IsTopGenerator a b z J (Finsupp.single (x, ⟨0, self_mem_Iic⟩) 1) := by
    obtain ⟨φ⟩ := hφ
    refine ⟨fun y y' _ _ => ?_, fun _ => 0, 0, fun y y' _ _ ψ μ n h h' => ?_, fun p hp => ?_,
      by rw [h0, LinearMap.zero_apply], ?_, fun θ' hθ' _ => ?_, fun e' θ' he' hθ' _ => ?_⟩
    · rw [hx y, hx y']
      exact ⟨φ, 0, 0, (hμ φ 0).2 rfl, (hn φ 0).2 rfl⟩
    · obtain rfl := hx y
      obtain rfl := hx y'
      rw [(hμ ψ μ).1 h, (hn ψ n).1 h', mul_zero]
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
      exact ⟨ht, rfl⟩
    · rw [h0, LinearMap.range_zero, Submodule.mem_bot]
      simp
    · have hsub : θ'.support ⊆ {(x, ⟨0, self_mem_Iic⟩)} := fun p hp =>
        Finset.mem_singleton.2 (Prod.ext (hx p.1) (Subtype.ext (by linarith [hhom hθ' p hp])))
      obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsub
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
    · have h : θ' = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun p hp => by
        have := hhom hθ' p hp
        have : (p.2 : ℤ) ≤ 0 := p.2.2
        omega)
      exact h ▸ zero_mem _
  refine ⟨fun hθ => ?_, fun hθ => hθ ▸ htop⟩
  obtain ⟨-, gr, e, -, hh, -, hne, -, hmax⟩ := hθ
  rw [h0, LinearMap.range_zero, Submodule.mem_bot] at hne
  have hsub : θ.support ⊆ {(x, ⟨0, self_mem_Iic⟩)} := fun p hp => by
    have h1 : gr p.1 + 2 * (p.2 : ℤ) = e := (hh p hp).2
    rw [hx p.1] at h1
    have h2 : (p.2 : ℤ) ≤ 0 := p.2.2
    have h3 : (p.2 : ℤ) = 0 := by
      by_contra h3
      have h4 := hmax (gr x) (Finsupp.single (x, ⟨0, self_mem_Iic⟩) 1) (by omega)
        (fun q hq => by
          rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hq)]
          exact ⟨ht, by simp⟩)
        (by rw [h0, LinearMap.zero_apply])
      rw [h0, LinearMap.range_zero, Submodule.mem_bot] at h4
      simp at h4
    exact Finset.mem_singleton.2 (Prod.ext (hx p.1) (Subtype.ext h3))
  obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsub
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · exact absurd (Finsupp.single_zero _) hne
  · rfl

/-- The circles `x = π` and `y = π` have one class of discs, of index and multiplicity zero. -/
theorem standard_class (hx : xCorner ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle)) :
    (∀ (φ : WhitneyClass (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle)) xCorner
      xCorner) μ, IsMaslovIndex (range ∘ lowerCircle) (range ∘ upperCircle) φ μ ↔ μ = 0) ∧
    (∀ (φ : WhitneyClass (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle)) xCorner
      xCorner) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCircle)
        (range ∘ upperCircle) (swap point) φ n ↔ n = 0) ∧
    Nonempty (WhitneyClass (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle)) xCorner
      xCorner) := by
  have hl : ∀ i, LensDiagram.IsStraight (lowerCircle i) 1 := fun i => ⟨⟨0, π⟩, fun θ => by
    simp [lowerCircle, AngleTorus.proj]⟩
  have hu : ∀ i, LensDiagram.IsStraight (upperCircle i) Complex.I := fun i => ⟨⟨π, 0⟩, fun θ => by
    simp [upperCircle, AngleTorus.proj]⟩
  have hs := FloerTheory.HatBoundary.subsingleton_whitneyClass hl hu (x := xCorner) (y := xCorner)
    (by simp)
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses lowerBase.isDiagram
    (a := lowerBase.lower) (b := lowerBase.upper) fun _ _ => ⟨rfl, rfl⟩
  have hz := notMem_of_mem_swap_markedPoints
    (mem_image_of_mem swap (Or.inl rfl : point ∈ markedPoints))
  let φ₀ : WhitneyClass (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle)) xCorner
    xCorner := (WhitneyPath.classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _)
  have h0 : IsMaslovIndex (range ∘ lowerCircle) (range ∘ upperCircle) φ₀ 0 :=
    MaslovSplice.maslovIndex_refl ha hb hab hx
  have h1 : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCircle)
      (range ∘ upperCircle) (swap point) φ₀ 0 :=
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff (fun k => (hz k).1) hx
      (Equiv.apply_symm_apply _ _)
  refine ⟨fun φ μ => ?_, fun φ n => ?_, ⟨φ₀⟩⟩
  · obtain rfl := hs.elim φ φ₀
    exact ⟨fun h => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab _).unique h h0,
      fun h => h ▸ h0⟩
  · obtain rfl := hs.elim φ φ₀
    exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (fun k => (hz k).1)
      (fun k => (hz k).2.1) h h1, fun h => h ▸ h1⟩

/-- So their crossing at level zero is the one top generator. -/
theorem isTopGenerator_standard_iff
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    (hx : xCorner ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle))
    (θ : ↥(torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    IsTopGenerator (range ∘ lowerCircle) (range ∘ upperCircle) (swap point) J θ ↔
      θ = Finsupp.single (⟨xCorner, hx⟩, ⟨0, self_mem_Iic⟩) 1 := by
  obtain ⟨hμ, hn, hφ⟩ := standard_class hx
  exact isTopGenerator_iff_of_subsingleton J (fun y => Subtype.ext (eq_xCorner y.2)) hμ hn hφ θ

/-- The data for triangles of the finger, the meridian and the longitude. -/
abbrev countData : MultiAnalyticData (triple lowerData one_pos) := tripleData lowerData one_pos

/-- A point off the three circles is off those of the triple. -/
theorem notMem_familySet {p : AngleTorus}
    (hp : ∀ k, p ∉ range (finger' k) ∧ p ∉ range (lowerCircle k) ∧ p ∉ range (upperCircle k)) :
    p ∉ ⋃ a, familySet (triple lowerData one_pos).curve a := fun h => by
  obtain ⟨a, ha⟩ := mem_iUnion.1 h
  obtain ⟨k, hk⟩ := mem_iUnion.1 ha
  match a with
  | 0 => exact (hp k).2.1 hk
  | 1 => exact (hp k).2.2 hk
  | 2 => exact (hp k).1 hk

section Count

variable {J : Fin 3 → lowerBase.StructurePath} {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ) lowerBase.SymProduct}
  (hK : IsTriangleFamily (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
    (range ∘ lowerBase.upper) countData.marked countData.nearDiagonal countData.metric (J 0) (J 1)
    (J 2) T K)

include hK in
/-- **No triangle is counted at the second crossing.** -/
theorem triangleLevelCount_lowCorner (n : ℤ) (s) :
    triangleLevelCount (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) (swap point) K lowCorner xCorner lowerVCorner n s = 0 := by
  have key : ∀ (ψ : TriangleClass (torus (range ∘ finger')) (torus (range ∘ lowerBase.lower))
      (torus (range ∘ lowerBase.upper)) lowCorner xCorner lowerVCorner),
      ∀ u, u ∉ triangleModuli 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ) K ψ := fun ψ u hu => by
    obtain ⟨p, hp, m, hm, hψ⟩ := exists_multiplicity_neg ψ
    obtain ⟨hx, hy, hv⟩ := hu.1.vertices_mem
    exact hm.not_ge (countData.multiplicity_nonneg_of_triangle (i := 2) (j := 0) (l := 1)
      (x := ⟨lowCorner, hx⟩) (y := ⟨xCorner, hy⟩) (v := ⟨lowerVCorner, hv⟩) hK hu
        (notMem_familySet hp) hψ).1
  have h0 : ∀ A : Set C(Metric.closedBall (0 : ℂ) 1, lowerBase.SymProduct), (∀ u, u ∉ A) →
      (A.ncard : ZMod 2) = 0 := fun A hA => by
    rw [eq_empty_of_forall_notMem hA, ncard_empty, Nat.cast_zero]
  cases s with
  | none => exact h0 _ fun u ⟨ψ, _, _, hu⟩ => key ψ u hu
  | some s => exact h0 _ fun u ⟨ψ, _, _, _, hu⟩ => key ψ u hu

end Count

/-- **The triangles at the first crossing** are counted once, off the basepoint and in one
`Spin^c` structure, for all families whose triangles are regular. -/
theorem exists_spinClass : ∃ s₀ : TriangleSpinClass (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper), ∀ {J : Fin 3 → lowerBase.StructurePath},
    (∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk countData.nearDiagonal
      countData.metric (J m)) → ∀ {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ) lowerBase.SymProduct},
    IsTriangleFamily (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) countData.marked countData.nearDiagonal countData.metric (J 0) (J 1)
      (J 2) T K →
    HasRegularTriangles (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) 4 K → ∀ (n : ℤ), ∀ s ∈ ({none, some s₀} : Set (Option _)),
    triangleLevelCount (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) (swap point) K lowerThetaCorner xCorner lowerVCorner n s =
        if n = 0 then 1 else 0 := by
  obtain ⟨u, k, hk, -, hm⟩ := exists_unique_triangle_finger'
  refine ⟨.mk k, fun {J} hJ {T K} hK hreg n s hs => ?_⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h0 := triangleLevelCount_lower _ _ _ _ _ _ _ _ countData (p := 4) (by norm_num)
    (by norm_num) hJ hK hreg n
  rcases hs with rfl | rfl
  · exact h0
  refine Eq.trans (congrArg (fun A : Set C(Metric.closedBall (0 : ℂ) 1, lowerBase.SymProduct) =>
    (A.ncard : ZMod 2)) (Set.ext fun w => exists_congr fun ψ => and_iff_right_of_imp ?_)) h0
  rintro ⟨-, -, hw⟩
  obtain ⟨hx, hy, hv⟩ := hw.1.vertices_mem
  have hoff : ∀ p ∈ swap '' markedPoints, ∀ k, p ∉ range (finger' k) ∧ p ∉ range (lowerCircle k) ∧
      p ∉ range (upperCircle k) := fun p hp k =>
    let h := notMem_of_mem_swap_markedPoints hp k
    ⟨h.2.2, h.1, h.2.1⟩
  refine congrArg _ (eq_of_lower_multiplicities_nonneg (fun p hp m hψ =>
    (countData.multiplicity_nonneg_of_triangle (i := 2) (j := 0) (l := 1)
      (x := ⟨lowerThetaCorner, hx⟩) (y := ⟨xCorner, hy⟩) (v := ⟨lowerVCorner, hv⟩) hK hw
        (notMem_familySet (hoff p hp)) hψ).1) fun p hp m hψ => ?_).1
  have h1 := hp
  obtain ⟨q, hq, rfl⟩ := h1
  exact (isTriangleMultiplicity_unique (hoff _ hp) (hm q (notMem_curvedTriangle hq)) hψ).le

/-- The corners of the triangle are crossings. -/
theorem triangleCorners_mem :
    lowerThetaCorner ∈ torus (range ∘ finger') ∩ torus (range ∘ lowerCircle) ∧
    xCorner ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle) ∧
    lowerVCorner ∈ torus (range ∘ finger') ∩ torus (range ∘ upperCircle) := by
  obtain ⟨u, k, hk, -⟩ := exists_unique_triangle_finger'
  exact ((hk k u).2 ⟨rfl, rfl⟩).1.vertices_mem

/-- **The coefficients of the map**: for generic choices the crossing of the standard circles is the
one top generator, the triangles with it in their middle corner are counted once at the first
crossing of the finger and the meridian, off the basepoint, and not at the second. -/
theorem exists_spinClass_holdsForGenericPath {J₀ J₁ : sideDiagram.StructurePath}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk triangleData.nearDiagonal
      triangleData.metric J₀)
    (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk triangleData.nearDiagonal
      triangleData.metric J₁) :
    ∃ s₀ : TriangleSpinClass (range ∘ sideDiagram.lower) (range ∘ sideDiagram.upper)
        (range ∘ triangleData.third),
      HoldsForGenericPath (a := range ∘ sideDiagram.upper) (b := range ∘ triangleData.third)
        (B := triangleData.marked) (V := triangleData.nearDiagonal) (g := triangleData.metric)
        (triangleData.exists_isNearlySymmetric.imp fun _ h => h.2.1) fun J₂ =>
          (∃ θ, IsTopGenerator (range ∘ sideDiagram.upper) (range ∘ triangleData.third)
            sideDiagram.basepoint J₂ θ) ∧
          ∀ θ, IsTopGenerator (range ∘ sideDiagram.upper) (range ∘ triangleData.third)
              sideDiagram.basepoint J₂ θ →
            HoldsForGenericTriangleFamily (range ∘ sideDiagram.lower) (range ∘ sideDiagram.upper)
              (range ∘ triangleData.third) triangleData.marked triangleData.nearDiagonal
              triangleData.metric J₀ J₂ J₁ fun A =>
                θ = Finsupp.single (⟨xCorner, triangleCorners_mem.2.1⟩, ⟨0, self_mem_Iic⟩) 1 ∧
                (∀ n, ∀ s ∈ ({none, some s₀} : Set (Option _)),
                  triangleLevelCount (range ∘ sideDiagram.lower) (range ∘ sideDiagram.upper)
                    (range ∘ triangleData.third) sideDiagram.basepoint A lowerThetaCorner xCorner
                    lowerVCorner n s = if n = 0 then 1 else 0) ∧
                ∀ n s, triangleLevelCount (range ∘ sideDiagram.lower) (range ∘ sideDiagram.upper)
                  (range ∘ triangleData.third) sideDiagram.basepoint A lowCorner xCorner
                  lowerVCorner n s = 0 := by
  obtain ⟨s₀, h₀⟩ := exists_spinClass
  refine ⟨s₀, univ, IsGδ.univ, dense_univ, fun J₂ _ =>
    ⟨⟨_, (isTopGenerator_standard_iff J₂.1 triangleCorners_mem.2.1 _).2 rfl⟩, fun θ hθ T hT => ?_⟩⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hL : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk countData.nearDiagonal
      countData.metric ((![J₀, J₂.1, J₁] : Fin 3 → lowerBase.StructurePath) m) :=
    Fin.forall_fin_succ.2 ⟨hJ₀, Fin.forall_fin_succ.2 ⟨J₂.2.1, Fin.forall_fin_one.2 hJ₁⟩⟩
  obtain ⟨hex, G, hG, hGd, hGP⟩ := holdsForGenericTriangleFamily_regular countData (i := 2)
    (j := 0) (l := 1) (by decide) (by decide) (by decide) (p := 4) (by norm_num) (by norm_num) hL T
    hT
  refine ⟨hex, G, hG, hGd, fun A hA => ?_⟩
  obtain ⟨T', hA', hreg⟩ := hGP A hA
  exact ⟨(isTopGenerator_standard_iff J₂.1 triangleCorners_mem.2.1 θ).1 hθ, h₀ hL hA' hreg,
    triangleLevelCount_lowCorner hA'⟩

/-- The discs of the diagram of the sphere are constant. -/
theorem hasConstantDiscs_sphereDiagram : HasConstantDiscs sphereDiagram := fun _ _ _ hu hh z z' =>
  eq_of_symmetric (α := range ∘ sphereDiagram.lower) (β := range ∘ sphereDiagram.upper)
    (fun {x y _} hu => eq_of_lower (x := x) (y := y) (fun _ _ _ => rfl) hu) hu hh z z'

/-- **Without differential**: for the complex structure no disc of the two diagrams is counted. -/
theorem levelDifferential_eq_zero (G₀ : Set sideDiagram.Generator) (G : Set sphereDiagram.Generator)
    (L : Set ℤ) :
    levelDifferential (fun x y : G₀ => levelCount SymmetricProductSpace.mk
      (range ∘ sideDiagram.lower) (range ∘ sideDiagram.upper) sideDiagram.basepoint
      (complexStructurePath sideDiagram.SymProduct) x.1.1 y.1.1) L = 0 ∧
    levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk
      (range ∘ sphereDiagram.lower) (range ∘ sphereDiagram.upper) sphereDiagram.basepoint
      (complexStructurePath sphereDiagram.SymProduct) x.1.1 y.1.1) L = 0 := by
  refine ⟨?_, levelDifferential_eq_zero_of_const hasConstantDiscs_sphereDiagram G L⟩
  rw [show (fun x y : G₀ => levelCount SymmetricProductSpace.mk (range ∘ sideDiagram.lower)
    (range ∘ sideDiagram.upper) sideDiagram.basepoint (complexStructurePath sideDiagram.SymProduct)
      x.1.1 y.1.1) = fun _ _ _ => 0 from
        funext fun x => funext fun y => funext fun k => levelCount_side x.1.2 y.1.2 k]
  exact Finsupp.lhom_ext fun q r => by simp [levelDifferential]

section Hat

variable {R : Type*} [CommRing R]

variable (R) in
/-- On the hat complex `U` is zero. -/
theorem lowerLevel_hat (G : Type*) : lowerLevel R G Flavour.hat.levels = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  have hp : (p.2 : ℤ) = 0 := p.2.2
  have h : ¬ ((p.2 : ℤ) - 1 ∈ Flavour.hat.levels) := fun h => by
    have : (p.2 : ℤ) - 1 = 0 := h
    omega
  rw [lowerLevel, Finsupp.linearCombination_single, dif_neg h, smul_zero, LinearMap.zero_apply]

/-- Without differential the hat complex is its own homology: the elements are cycles, and only zero
is a boundary. -/
theorem eq_zero_of_mk_eq_zero {G : Type*} {c : G → G → ℤ → R}
    (h : levelDifferential c Flavour.hat.levels = 0) {v : G × Flavour.hat.levels →₀ R}
    {hv : Module.AEval'.of (lowerLevel R G Flavour.hat.levels) v ∈
      stableCycles (lowerLevel R G Flavour.hat.levels)
        (levelDifferential c Flavour.hat.levels)}
    (h0 : (Submodule.Quotient.mk ⟨_, hv⟩ : levelHomology c Flavour.hat.levels) = 0) : v = 0 := by
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
  have h2 : Module.AEval'.of (lowerLevel R G Flavour.hat.levels) v ∈
      Submodule.span R[X] (Module.AEval'.of (lowerLevel R G Flavour.hat.levels) ''
        (LinearMap.range (levelDifferential c Flavour.hat.levels) :
          Set (G × Flavour.hat.levels →₀ R))) := h1
  rw [h, LinearMap.range_zero] at h2
  simpa using h2

/-- **Hat complexes without differential**: every linear map of them induces one map of their
homologies, which is surjective if it is, injective only if it is, and zero just when it is. -/
theorem exists_forall_inducesOnHomology_iff {G G' : Type*} {c : G → G → ℤ → R}
    {c' : G' → G' → ℤ → R} (h : levelDifferential c Flavour.hat.levels = 0)
    (h' : levelDifferential c' Flavour.hat.levels = 0)
    (f : (G × Flavour.hat.levels →₀ R) →ₗ[R] (G' × Flavour.hat.levels →₀ R)) :
    ∃ m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels,
      (Function.Surjective f → Function.Surjective m) ∧
      (Function.Injective m → Function.Injective f) ∧ (m = 0 ↔ f = 0) ∧
      ∀ m', InducesOnHomology f m' ↔ m' = m := by
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := c) (cG' := c') (f := f)
    (by rw [h, h', LinearMap.comp_zero, LinearMap.zero_comp])
    (by rw [lowerLevel_hat, lowerLevel_hat, LinearMap.comp_zero, LinearMap.zero_comp])
  have hv : ∀ v : G × Flavour.hat.levels →₀ R, Module.AEval'.of (lowerLevel R G
      Flavour.hat.levels) v ∈ stableCycles (lowerLevel R G Flavour.hat.levels)
        (levelDifferential c Flavour.hat.levels) := fun v P => by rw [h]; rfl
  refine ⟨m, fun hf q => ?_, fun hi => ?_, ⟨fun h0 => ?_, fun h0 => ?_⟩, fun m' =>
    ⟨fun hm' => hm'.unique hm, fun h => h ▸ hm⟩⟩
  · obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨w, rfl⟩ := (Module.AEval'.of (lowerLevel R G' Flavour.hat.levels)).surjective w
    obtain ⟨v, rfl⟩ := hf w
    exact ⟨_, (hm.2.2 v (hv v)).2⟩
  · refine (injective_iff_map_eq_zero f).2 fun v hv0 => eq_zero_of_mk_eq_zero h (hv := hv v) ?_
    obtain ⟨h2, h3⟩ := hm.2.2 v (hv v)
    refine hi (h3.trans (Eq.trans ?_ (map_zero m).symm))
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [hv0] : Module.AEval'.of
      (lowerLevel R G' Flavour.hat.levels) (f v) = 0))
  · refine LinearMap.ext fun v => ?_
    obtain ⟨h2, h3⟩ := hm.2.2 v (hv v)
    exact eq_zero_of_mk_eq_zero h' (h3.symm.trans (LinearMap.congr_fun h0 _))
  · refine LinearMap.ext fun q => ?_
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v, rfl⟩ := (Module.AEval'.of (lowerLevel R G Flavour.hat.levels)).surjective w
    obtain ⟨h2, h3⟩ := hm.2.2 v hw
    exact h3.trans (congrArg Submodule.Quotient.mk (Subtype.ext (by simp [h0] : Module.AEval'.of
      (lowerLevel R G' Flavour.hat.levels) (f v) = 0)))

/-- The map of hat complexes given by coefficients, for one generator in the target. -/
theorem levelMap_hat_single {G G' : Type*} {y₀ : G'} (hy : ∀ y, y = y₀)
    (c : G → G' → ℤ → R) (x : G) (i : Flavour.hat.levels) (r : R) :
    levelMap c Flavour.hat.levels (Finsupp.single (x, i) r) =
      Finsupp.single (y₀, i) (r * c x y₀ 0) := by
  have hi : ∀ j : Flavour.hat.levels, j = i := fun j => Subtype.ext (j.2.trans i.2.symm)
  rw [levelMap, Finsupp.linearCombination_single, finsum_eq_single _ (y₀, i) fun p hp =>
    absurd (Prod.ext (hy p.1) (hi p.2)) hp, sub_self, Finsupp.smul_single, smul_eq_mul]

/-- **From two generators to one**: if the first has a unit as coefficient and the second zero, the
map of the homologies is surjective, not injective and not zero. -/
theorem exists_inducesOnHomology_of_unit [Nontrivial R] {G G' : Type*} {c : G → G → ℤ → R}
    {c' : G' → G' → ℤ → R} (h : levelDifferential c Flavour.hat.levels = 0)
    (h' : levelDifferential c' Flavour.hat.levels = 0) {x₀ x₁ : G} {y₀ : G'} (hy : ∀ y, y = y₀)
    {F : G → G' → ℤ → R} {u : Rˣ} (h₀ : F x₀ y₀ 0 = u) (h₁ : F x₁ y₀ 0 = 0) :
    ∃ m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels,
      m ≠ 0 ∧ Function.Surjective m ∧ ¬ Function.Injective m ∧
        ∀ m', InducesOnHomology (levelMap F Flavour.hat.levels) m' ↔ m' = m := by
  obtain ⟨m, hsurj, hinj, hzero, hm⟩ :=
    exists_forall_inducesOnHomology_iff h h' (levelMap F Flavour.hat.levels)
  have hf : ∀ i r, levelMap F Flavour.hat.levels (Finsupp.single (x₀, i) (r * ↑u⁻¹)) =
      Finsupp.single (y₀, i) r := fun i r => by
    rw [levelMap_hat_single hy, h₀, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨m, fun h => ?_, hsurj fun w => ?_, fun h => ?_, hm⟩
  · exact one_ne_zero (α := R) (Finsupp.single_eq_zero.1
      ((hf ⟨0, rfl⟩ 1).symm.trans (LinearMap.congr_fun (hzero.1 h) _)))
  · induction w using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add v w hv hw =>
      obtain ⟨v, rfl⟩ := hv
      obtain ⟨w, rfl⟩ := hw
      exact ⟨v + w, map_add _ v w⟩
    | single p r => exact ⟨_, (hf p.2 r).trans (by rw [← hy p.1])⟩
  · refine one_ne_zero (α := R) (Finsupp.single_eq_zero.1 (hinj h (((levelMap_hat_single hy F x₁
      ⟨0, rfl⟩ 1).trans ?_).trans (map_zero _).symm)))
    rw [h₁, mul_zero, Finsupp.single_zero]

end Hat

end FloerAnalysis.TurnedUnknot

end
