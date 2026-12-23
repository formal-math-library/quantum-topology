/-
Universality of the corrected series, reduced to families of propagators in pieces.
-/
import Canon.Jacobi.Connected
import Canon.Jacobi.ConnectedClass
import Canon.Lemmas.Jacobi.PropagatorSeries
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.Jacobi.Vacuum.LogConnected
import Canon.Lemmas.Manifold3.KKT.Reduction
import Canon.Lemmas.Manifold3.KKT.Universality.Alternating
import Canon.Lemmas.Manifold3.YBracketExists
import Canon.Manifold3.KKTInvariant
import Canon.Manifold3.RationalHomologySphere

/-!
# Universality reduced to families of propagators in pieces

If the manifolds of every alternating sum of `k` Y-graphs carry propagators which split into
pieces, with framing numbers whose alternating sum vanishes for `k ≥ 2`, the term of degree `n` of
the logarithm of the corrected series vanishes on alternating sums of more than `2n` members; and
if on the realisations of graphs the propagators have the normal form, it takes the value of the
connected class up to a universal sign.

## Main results

* `Manifold3.SplitPropagators.alternatingSum_component_log_eq_zero`;
* `Manifold3.SplitPropagators.alternatingSum_component_log_eq_class`;
* `Manifold3.universality_of`.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open Jacobi Jacobi.Diagram

/-- The model space of a three-manifold. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

/-- A family in pieces whose forms are propagators of framings with framing numbers `number`, the
alternating sum of which vanishes when there are at least two members. -/
structure SplitPropagators (k : ℕ) extends SplitFamily k where
  /-- The framing numbers. -/
  number : Finset (Fin k) → ℝ
  /-- The forms are propagators of framings with these numbers. -/
  exists_framing : ∀ I, ∃ e r τ,
    Manifold.IsPropagator (manifold I).orientation e r τ (form I) ∧
      Manifold.IsAsymptoticFramingNumber (manifold I).orientation e r τ (number I)
  /-- The alternating sum of the numbers vanishes. -/
  sum_number : 2 ≤ k → ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card * number I = 0

/-- Off closed null sets the form at pairs of points of two members is `lam` times the contraction
of `E` with three forms of degree one at each member, and a change of a member changes the
integral of the product of its three forms by `s`. -/
def SplitFamily.HasNormalForm {k : ℕ} (P : SplitFamily k) (E : Diagram (Fin k) Empty)
    (lam s : ℝ) : Prop :=
  ∃ (α : ∀ I, Fin k → (P.manifold I).carrier → Fin 3 → 𝔼 →ₗ[ℝ] ℝ) (μ : Fin k → Bool → ℝ)
    (ρ : ∀ I, SmoothPartitionOfUnity (P.manifold I).carrier (𝓡 3) (P.manifold I).carrier Set.univ),
    (∀ I, (ρ I).IsSubordinate fun c => (chartAt 𝔼 c).source) ∧
    (∃ Z : ∀ I, Set (P.manifold I).carrier,
      (∀ I, IsClosed (Z I) ∧ ∀ c, MeasureTheory.volume (chartPiece c (Z I)) = 0) ∧
    ∀ I i j, i ≠ j → ∀ z ∈ P.piece I (some i) \ Z I, ∀ w ∈ P.piece I (some j) \ Z I, z ≠ w →
      ∀ a b : 𝔼 × 𝔼, P.form I (z, w) ![a, b] =
        lam * ∑ p, ∑ q, if E.slotPair (i, p) = (j, q) then
          α I i z p a.1 * α I j w q b.2 - α I i z p b.1 * α I j w q a.2 else 0) ∧
    (∀ I i, regionSum (P.manifold I).orientation
      (vertexProduct fun _ : Fin 1 => tripleForm (α I i)) (ρ I)
        (fun _ => P.piece I (some i)) = μ i (decide (i ∈ I))) ∧
    ∀ i, μ i false - μ i true = s

namespace SplitPropagators

variable {k n : ℕ} (P : SplitPropagators k) {δ : Space.Completed ℝ}
  (hnum : ∀ I e r τ, Manifold.IsStandardAtInfinity (P.manifold I).orientation e r τ →
    ∃! p, Manifold.IsAsymptoticFramingNumber (P.manifold I).orientation e r τ p)
  (hvar : ∀ I, KKT.HasVariation δ (P.manifold I))
  (z : Finset (Fin k) → Space.Completed ℝ) (hz : ∀ I, IsKKTValue δ (P.manifold I) (z I))

include hnum hvar hz

/-- The term of degree `n` of the logarithm of a value, for the propagator of the family. -/
theorem exists_series_component_log (I : Finset (Fin k)) (n : ℕ) :
    ∃ Z, Space.IsConfigurationSeries (P.manifold I).orientation (P.form I) Z ∧
      GradedCompletion.component (Space.degreePart ℝ) n (GradedCompletion.log (z I)) =
        -(P.number I / 4) • GradedCompletion.component (Space.degreePart ℝ) n δ +
          Vacuum.connectedSum (Vacuum.integralValue (P.manifold I).orientation (P.form I)) n := by
  obtain ⟨e, r, τ, hη, hp⟩ := P.exists_framing I
  obtain ⟨Z, hZ, -⟩ :=
    Jacobi.PropagatorSeries.existsUnique_isConfigurationSeries hη
  refine ⟨Z, hZ, ?_⟩
  rw [KKT.eq_correctedSeries_of (hz I) (hvar I) (hnum I) hη hp hZ,
    KKT.log_correctedSeries (hz I).2.1.component_zero, map_sub, map_smul,
    Vacuum.component_log hZ, neg_smul, sub_eq_neg_add]

/-- The alternating sum of the terms of degree `n` is the sum over connected graphs of the
alternating sums of the integrals. -/
theorem alternatingSum_component_log (hk : n = 0 ∨ 2 ≤ k) :
    ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card •
        GradedCompletion.component (Space.degreePart ℝ) n (GradedCompletion.log (z I)) =
      Vacuum.connectedSum (fun m D => ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card *
        Vacuum.integralValue (P.manifold I).orientation (P.form I) m D) n := by
  have h := fun I => (P.exists_series_component_log hnum hvar z hz I n).choose_spec.2
  simp only [h, smul_add, Finset.sum_add_distrib]
  have hzero : ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card •
      -(P.number I / 4) • GradedCompletion.component (Space.degreePart ℝ) n δ = 0 := by
    rcases hk with rfl | hk
    · simp [(hz ∅).2.1.component_zero]
    · simp only [smul_smul, ← Finset.sum_smul]
      rw [show ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card * -(P.number I / 4) =
          -(∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card * P.number I) / 4 by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun I _ => by ring]
      rw [P.sum_number hk, neg_zero, zero_div, zero_smul]
  rw [hzero, zero_add]
  simp only [Vacuum.connectedSum, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun I _ => by congr 1; ring

theorem isConfigurationIntegral (I : Finset (Fin k)) {m : ℕ} {D : Diagram (Fin m) Empty}
    (hD : D.IsLoopFree) :
    D.IsConfigurationIntegral (P.manifold I).orientation (P.form I)
      (Vacuum.integralValue (P.manifold I).orientation (P.form I) m D) :=
  Vacuum.exists_integral (P.exists_series_component_log hnum hvar z hz I 0).choose_spec.1 hD

/-- On more than `2n` members the alternating sum of the terms of degree `n` vanishes. -/
theorem alternatingSum_component_log_eq_zero (hk : 2 * n < k) :
    ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card •
      GradedCompletion.component (Space.degreePart ℝ) n (GradedCompletion.log (z I)) = 0 := by
  rw [P.alternatingSum_component_log hnum hvar z hz (by omega)]
  choose ρ hρ using fun I =>
    SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) (P.manifold I).carrier
  rw [Vacuum.connectedSum, Finset.sum_eq_zero, smul_zero]
  intro D hD
  rw [P.toSplitFamily.alternatingSum_eq_zero hρ
    (fun I => P.isConfigurationIntegral hnum hvar z hz I (Vacuum.mem_connected.1 hD).1) hk,
    zero_smul]

omit hnum hvar hz in
/-- With `2n` members in normal form the alternating sum of the terms of degree `n` is a multiple
of the connected class. -/
theorem alternatingSum_component_log_eq_class (P : SplitPropagators (2 * n))
    (hnum : ∀ I e r τ, Manifold.IsStandardAtInfinity (P.manifold I).orientation e r τ →
      ∃! p, Manifold.IsAsymptoticFramingNumber (P.manifold I).orientation e r τ p)
    (hvar : ∀ I, KKT.HasVariation δ (P.manifold I)) (z : Finset (Fin (2 * n)) → Space.Completed ℝ)
    (hz : ∀ I, IsKKTValue δ (P.manifold I) (z I)) (hn : 1 ≤ n)
    {E : Diagram (Fin (2 * n)) Empty} {lam s : ℝ}
    (hnf : P.toSplitFamily.HasNormalForm E lam s) :
    ∑ I : Finset (Fin (2 * n)), (-1 : ℝ) ^ I.card •
        GradedCompletion.component (Space.degreePart ℝ) n (GradedCompletion.log (z I)) =
      (lam ^ (3 * n) * s ^ (2 * n)) •
        (connectedProjection ℝ (Space.of ℝ _ E) : Jacobi.Space ℝ Empty) := by
  obtain ⟨α, μ, ρ, hρ, ⟨Z, hZ, hform⟩, hμ, hs⟩ := hnf
  rw [P.alternatingSum_component_log hnum hvar z hz (by omega)]
  refine Vacuum.connectedSum_slotSum E _ _ fun D hD => ?_
  have hc := Vacuum.two_mul_card_tailSlots D
  rw [P.toSplitFamily.alternatingSum_eq_product hρ
    (fun I => P.isConfigurationIntegral hnum hvar z hz I (Vacuum.mem_connected.1 hD).1) α μ Z
      (fun I => (hZ I).1) (fun I => (hZ I).2) hform hμ,
    show D.tailSlots.card = 3 * n by omega, Finset.prod_congr rfl fun i _ => hs i]
  simp

end SplitPropagators

/-- An integral homology sphere is a rational homology sphere. -/
theorem IsIntegralHomologySphere.isRationalHomologySphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace 𝔼 M] (h : IsIntegralHomologySphere (𝓡 3) M) :
    IsRationalHomologySphere (𝓡 3) M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, Finite.of_subsingleton⟩

/-- **Universality reduced to families in pieces.** Let the anomaly be connected, let the logarithm
of the series move by it with the framing, and let the value be one for each rational homology
sphere, the same for diffeomorphic ones.  If every alternating sum of Y-graphs has propagators in
pieces, and for every realisation of a graph in the sphere there are solid tori whose surgeries have
propagators in pieces in normal form with the universal signs `lam` and `s`, then the corrected
series is universal, with the sign `lam ^ 3n`. -/
theorem universality_of {δ : Space.Completed ℝ}
    (hnum : ∀ (M : BordismB.ClosedOrientedManifold 3) e r τ,
      Manifold.IsStandardAtInfinity M.orientation e r τ →
        ∃! p, Manifold.IsAsymptoticFramingNumber M.orientation e r τ p)
    (hvar : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      KKT.HasVariation δ M)
    (hδc : ∀ n, GradedCompletion.component (Space.degreePart ℝ) n δ ∈ connSubmodule ℝ Empty)
    (hone : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃! z, IsKKTValue δ M z)
    (hinv : ∀ M N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
      M.orientation.Diffeomorphic N.orientation →
      ∀ z z', IsKKTValue δ M z → IsKKTValue δ N z' → z = z')
    (lam s : ℤˣ)
    (hfam : ∀ (M : BordismB.ClosedOrientedManifold 3) (k : ℕ)
      (S : Fin k → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
      (U : Fin k → Set M.carrier) (W : Finset (Fin k) → BordismB.ClosedOrientedManifold 3),
      IsIntegralHomologySphere (𝓡 3) M.carrier →
      (∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i)) →
      Pairwise (fun i j => Disjoint (U i) (U j)) →
      (∀ t, IsIntegralHomologySphere (𝓡 3) (W t).carrier) →
      (∀ t : Finset (Fin k), Clasper.IsTubeSurgery M.orientation
        (fun p : (Σ i : t, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W t).orientation) →
      ∃ P : SplitPropagators k, ∀ t, P.manifold t = W t)
    (hnf : ∀ (M : BordismB.ClosedOrientedManifold 3),
      M.orientation.Diffeomorphic (Manifold.sphereOrientation 3) →
      ∀ (k : ℕ) (D : Diagram (Fin k) Empty)
        (S : Fin k → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)),
        Clasper.IsGraphRealisation D S →
        ∃ (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (U : Fin k → Set M.carrier)
          (P : SplitPropagators k),
          (∀ i, (S i).IsSurgeryTube (U i) (κ i)) ∧
          Pairwise (fun i j => Disjoint (U i) (U j)) ∧
          (∀ t, IsIntegralHomologySphere (𝓡 3) (P.manifold t).carrier) ∧
          (∀ t : Finset (Fin k), Clasper.IsTubeSurgery M.orientation
            (fun p : (Σ i : t, Fin (S i).numEdges × Bool) => κ p.1 p.2)
            (P.manifold t).orientation) ∧
          P.toSplitFamily.HasNormalForm D ((lam : ℤ) : ℝ) ((s : ℤ) : ℝ)) :
    (∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      (∃! z, IsKKTValue δ M z) ∧
        ∀ z, IsKKTValue δ M z → ∀ n,
          GradedCompletion.component (Space.degreePart ℝ) n (GradedCompletion.log z) ∈
            connSubmodule ℝ Empty) ∧
    ∀ n : ℕ, ∃ L : (HomologySphereClass →₀ ℝ) →ₗ[ℝ] Jacobi.Space ℝ Empty,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℝ),
        IsKKTValue δ M z → L (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1) =
          GradedCompletion.component (Space.degreePart ℝ) n (GradedCompletion.log z)) ∧
      yFiltration ℝ (2 * n + 1) ≤ LinearMap.ker L ∧
      (1 ≤ n → ∃ ε : ℤˣ, ∀ (M : BordismB.ClosedOrientedManifold 3),
        M.orientation.Diffeomorphic (Manifold.sphereOrientation 3) →
        ∀ (D : Diagram (Fin (2 * n)) Empty)
          (S : Fin (2 * n) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)),
          Clasper.IsGraphRealisation D S →
            (∃ κ x, IsYBracket ℝ S κ x) ∧
            ∀ κ x, IsYBracket ℝ S κ x → L x = ((ε : ℤ) : ℝ) •
              (connectedProjection ℝ (Space.of ℝ _ D) : Jacobi.Space ℝ Empty)) := by
  refine ⟨fun M hM => ⟨hone M hM, fun z hz n => ?_⟩, fun n => ?_⟩
  · obtain ⟨-, hδ, e, r, τ, η, p, Z, -, -, hZ, rfl⟩ := hz
    rw [KKT.log_correctedSeries hδ.component_zero, map_sub, map_smul]
    exact Submodule.sub_mem _ (Vacuum.component_log_mem_connSubmodule hZ n)
      (Submodule.smul_mem _ _ (hδc n))
  let val : {M : BordismB.ClosedOrientedManifold 3 //
      IsIntegralHomologySphere (𝓡 3) M.carrier} → Space.Completed ℝ := fun M =>
    (hone M.1 M.2.isRationalHomologySphere).choose
  have hval : ∀ M, IsKKTValue δ M.1 (val M) := fun M =>
    (hone M.1 M.2.isRationalHomologySphere).choose_spec.1
  have hvalu : ∀ M z, IsKKTValue δ M.1 z → z = val M := fun M =>
    (hone M.1 M.2.isRationalHomologySphere).choose_spec.2
  let f : HomologySphereClass → Jacobi.Space ℝ Empty :=
    Quot.lift (fun M => GradedCompletion.component (Space.degreePart ℝ) n
        (GradedCompletion.log (val M)))
      fun M N hMN => by
        rw [hinv M.1 N.1 M.2.isRationalHomologySphere N.2.isRationalHomologySphere hMN _ _
          (hval M) (hval N)]
  let L := Finsupp.linearCombination ℝ f
  have hL : ∀ {k : ℕ} (W : Finset (Fin k) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ t, IsIntegralHomologySphere (𝓡 3) (W t).carrier),
      L (∑ t : Finset (Fin k),
          (-1 : ℝ) ^ t.card • Finsupp.single (HomologySphereClass.mk (W t) (hW t)) 1) =
        ∑ t : Finset (Fin k), (-1 : ℝ) ^ t.card •
          GradedCompletion.component (Space.degreePart ℝ) n
            (GradedCompletion.log (val ⟨W t, hW t⟩)) := fun W hW => by
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun t _ => congrArg _
      ((Finsupp.linearCombination_single ℝ _ _).trans (one_smul ℝ _))
  refine ⟨L, fun M hM z hz => ?_, Submodule.span_le.2 ?_, fun hn => ⟨lam ^ (3 * n), ?_⟩⟩
  · rw [hvalu ⟨M, hM⟩ z hz]
    exact (Finsupp.linearCombination_single ℝ _ _).trans (one_smul ℝ _)
  · rintro x ⟨M, S, κ, hM, U, W, hW, hS, hU, hsurg, rfl⟩
    obtain ⟨P, hPW⟩ := hfam M _ S κ U W hM hS hU hW hsurg
    change L _ = 0
    rw [hL W hW]
    have hP : ∀ t, IsKKTValue δ (P.manifold t) (val ⟨W t, hW t⟩) := fun t =>
      (congrArg (fun N => IsKKTValue δ N _) (hPW t)).mpr (hval ⟨W t, hW t⟩)
    exact P.alternatingSum_component_log_eq_zero (fun _ => hnum _) (fun t => hvar _ (hP t).1)
      (fun t => val ⟨W t, hW t⟩) hP (Nat.lt_succ_self _)
  · intro M hM D S hS
    refine ⟨exists_isYBracket_of_isGraphRealisation ℝ hM hS, ?_⟩
    rintro κ x ⟨U, W, hW, hY, hU, hsurg, rfl⟩
    obtain ⟨κ', U', P, hκ', hU', hW', hsurg', hnf'⟩ := hnf M hM _ D S hS
    have hd : ∀ t, (W t).orientation.Diffeomorphic (P.manifold t).orientation := fun t =>
      Clasper.GraphClasper.diffeomorphic_of_isTubeSurgery_family
        (G := fun i : t => S i) (fun i => (hY i).2) (fun i => hκ' i)
        (fun i j hij => hU fun h => hij (Subtype.ext h))
        (fun i j hij => hU' fun h => hij (Subtype.ext h)) (hsurg t) (hsurg' t)
    have hP : ∀ t, IsKKTValue δ (P.manifold t) (val ⟨W t, hW t⟩) := fun t => by
      obtain ⟨w, hw, -⟩ := hone _ (hW' t).isRationalHomologySphere
      exact (hinv _ _ (hW t).isRationalHomologySphere (hW' t).isRationalHomologySphere (hd t) _ _
        (hval ⟨W t, hW t⟩) hw) ▸ hw
    rw [hL W hW, P.alternatingSum_component_log_eq_class (fun _ => hnum _)
      (fun t => hvar _ (hP t).1) (fun t => val ⟨W t, hW t⟩) hP hn hnf']
    refine congrArg (· • (connectedProjection ℝ (Space.of ℝ _ D) : Jacobi.Space ℝ Empty)) ?_
    have hs : ((s : ℤ) : ℝ) ^ (2 * n) = 1 := by
      rw [pow_mul]
      rcases Int.units_eq_one_or s with h | h <;> simp [h]
    rw [hs, mul_one]
    push_cast
    rfl

end Manifold3
