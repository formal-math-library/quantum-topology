/-
The sign of the frames kills the torsion classes modulo two, from integrality on a double.
-/
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.Manifold.SpincFour.Existence.ColouredLift
import Canon.Lemmas.Manifold.SpincFour.Existence.DoubleSpinc
import Canon.Lemmas.Manifold.SpincFour.Existence.ParityValue

/-!
# The product of the sign with a torsion class

Let `n` be an integral lift of the sign of frame lifts over an open set `W` and `x` a cocycle of
finite order which vanishes outside a closed part `K` of `W`.  A function with regular zero,
positive on `K` and negative outside `W`, gives a double with two spin-c structures whose Chern
squares differ by `4 ∫ ω ∧ ξ`.  If such differences are multiples of eight, the integral is even,
so the sign kills the torsion classes modulo two.

## Main results

* `Manifold.exists_regularZero_separating`: the function.
* `Manifold.SpincStructureFour.Existence.exists_two_mul_integral_eq`: the integral is even.
* `Manifold.SpincStructureFour.Existence.exists_cupTwo_eq_zero`: the value modulo two is zero.
* `Manifold.SpincStructureFour.Existence.exists_cupTwo_sign_eq_zero`: the same for every torsion
  cocycle and the sign of a system of frame lifts.
-/

open Bundle Set Metric AlgebraicTopology CechDeRham
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- **A function with regular zero that separates a closed set from the outside of an open one.** -/
theorem exists_regularZero_separating {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
    {K W : Set M} (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (f : M → ℝ) (c : ℝ), RegularZero n f ∧ 0 < c ∧ (∀ p ∈ K, c ≤ f p) ∧
      ∀ p, 0 ≤ f p → p ∈ W := by
  obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n) (n := ⊤)
    hW.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKW)
  obtain ⟨a, ha, hreg⟩ := exists_mem_Ioo_forall_mfderiv_ne_zero (I := 𝓡 n)
    (fun _ => BoundarylessManifold.isInteriorPoint) φ.contMDiff
    (show (1 : ℝ) / 3 < 2 / 3 by norm_num)
  refine ⟨fun p => φ p - a, 1 / 4, ⟨φ.contMDiff.sub contMDiff_const, fun p hp => ?_⟩,
    by norm_num, fun p hp => ?_, fun p hp => ?_⟩
  · have hd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) (fun q => φ q - a) p _ :=
      ((φ.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const a p)
    have hne := hreg p (sub_eq_zero.1 hp)
    rw [← hd.mfderiv.trans (sub_zero _)] at hne
    intro h
    exact hne (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
  · have h := h1 hp
    simp only [Pi.one_apply] at h
    show (1 : ℝ) / 4 ≤ φ p - a
    rw [h]
    linarith [ha.2]
  · by_contra hp'
    have h := h0 hp'
    simp only [Pi.zero_apply] at h
    change 0 ≤ φ p - a at hp
    rw [h] at hp
    linarith [ha.1]

namespace SpincStructureFour.Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {ι : Type} [Fintype ι]
  (hidx : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y]
    [IsManifold (𝓡 4) ∞ Y] (g' : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun y : Y => TangentSpace (𝓡 4) y)) (o' : Orientation (𝓡 4) Y)
    (S S' : SpincStructureFour g' o') (A : DeterminantConnection S)
    (A' : DeterminantConnection S') (q q' : ℝ),
    A.lineConnection.IsChernSquare o' q → A'.lineConnection.IsChernSquare o' q' →
      ∃ k : ℤ, q' - q = 8 * k)
include hidx

/-- **The product with a torsion class supported in the region of a lift is even.** -/
theorem exists_two_mul_integral_eq {L : FrameLifts g o ι} {ρ : ι → M → ℝ} {W K : Set M}
    {n x : ι → ι → ι → ℤ} (hn : IsLift L ρ W n) (hK : IsClosed K) (hKW : K ⊆ W)
    (hx : ∀ i j k l, ∀ p, p ∈ L.baseSet i → p ∈ L.baseSet j → p ∈ L.baseSet k →
      p ∈ L.baseSet l → x j k l - x i k l + x i j l - x i j k = 0)
    (hoff : ∀ i j k p, p ∈ L.baseSet i → p ∈ L.baseSet j → p ∈ L.baseSet k → p ∉ K → x i j k = 0)
    {m : ℝ} (hm : m ≠ 0) {y : (Fin 2 → ι) → ℝ}
    (hxy : ∀ p, ∀ a : Fin 3 → ι, (∀ i, p ∈ tsupport (ρ (a i))) →
      m * realCochain x a = coboundary y a) :
    ∃ k : ℤ, integral (𝓡 4) o (wedgeForms (cochainForm (𝓡 4) ρ 2 (realCochain n))
      (cochainForm (𝓡 4) ρ 2 (realCochain x))) = 2 * k := by
  obtain ⟨f, c, hf, hc, hcK, hfW⟩ := exists_regularZero_separating (n := 4) hK hn.isOpen hKW
  have htwist : IsLift L ρ W (twist n x) :=
    { partition := hn.partition
      tsupport_subset := hn.tsupport_subset
      isOpen := hn.isOpen
      parity := fun i j k p hp hi hj hk => by
        rw [twist, Int.cast_add, Int.cast_mul, hn.parity i j k p hp hi hj hk,
          show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, add_zero]
      cocycle := fun i j k l p hp hi hj hk hl => by
        have h1 := hn.cocycle i j k l p hp hi hj hk hl
        have h2 := hx i j k l p hi hj hk hl
        simp only [twist]
        linarith }
  obtain ⟨g', R, S, S', A, A', q, q', hq, hq', hdiff⟩ := exists_double_chernSquares hn htwist hf hc
    hfW fun i j k p hi hj hk hp => hoff i j k p hi hj hk fun hpK => (hcK p hpK).not_gt hp
  have hclosed : extDeriv (𝓡 4) (cochainForm (𝓡 4) ρ 2 (realCochain x)) = 0 := by
    refine hn.partition.extDeriv_cochainForm_eq_zero fun p a ha => ?_
    have hb : ∀ i, p ∈ L.baseSet (a i) := fun i => hn.tsupport_subset _ (ha i)
    have h : ((x (a 1) (a 2) (a 3) - x (a 0) (a 2) (a 3) + x (a 0) (a 1) (a 3) -
        x (a 0) (a 1) (a 2) : ℤ) : ℝ) = 0 := by
      rw [hx _ _ _ _ p (hb 0) (hb 1) (hb 2) (hb 3), Int.cast_zero]
    rw [show a = ![a 0, a 1, a 2, a 3] by funext i; fin_cases i <;> rfl, coboundary_four]
    push_cast at h
    simpa [realCochain] using h
  have hsq : integral (𝓡 4) o (wedgeForms (cochainForm (𝓡 4) ρ 2 (realCochain x))
      (cochainForm (𝓡 4) ρ 2 (realCochain x))) = 0 :=
    integral_wedgeForms_cochainForm_eq_zero o (finrank_euclideanSpace_fin) hn.partition hm hxy
      (hn.partition.isSmoothForm_cochainForm _) hclosed
  obtain ⟨k, hk⟩ := hidx hf.Double g' R S S' A A' q q' hq hq'
  exact ⟨k, by linarith⟩

/-- **The sign kills a torsion class modulo two**, given a lift over a region that supports it. -/
theorem exists_cupTwo_eq_zero (R : Retract 4 M) {δ : ℝ} (hδ : 0 < δ)
    {ε : (Fin 3 → M) → ZMod 2} (hε : ∀ v, R.Near δ v → coboundary ε v = 0)
    {x : (Fin 3 → M) → ℤ} (hx : ∀ v, R.Near δ v → coboundary x v = 0)
    {B : ι → Set M} {pt q : ι → M} {σ : ι → M → ℝ} (hσ : IsPartition (𝓡 4) σ)
    (hσB : ∀ i, tsupport (σ i) ⊆ B i)
    (hB : ∀ i, ∀ y ∈ B i,
      dist (R.emb y) (R.emb (pt i)) < δ / 8 ∧ dist (R.emb y) (R.emb (q i)) < δ / 8)
    (L : FrameLifts g o ι) (hLB : L.baseSet = B)
    (hLsgn : ∀ (v : Fin 3 → ι), (∃ p, ∀ i, p ∈ B (v i)) →
      L.sign (v 0) (v 1) (v 2) = ε (pt ∘ v))
    {W K : Set M} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W) {n x₂ : (Fin 3 → ι) → ℤ}
    (hpar : ∀ (v : Fin 3 → ι) (p : M), p ∈ W → (∀ i, p ∈ B (v i)) →
      (n v : ZMod 2) = ε (pt ∘ v))
    (hn : ∀ (v : Fin 4 → ι) (p : M), p ∈ W → (∀ i, p ∈ B (v i)) → coboundary n v = 0)
    (hx₂ : ∀ (v : Fin 4 → ι) (p : M), (∀ i, p ∈ B (v i)) → coboundary x₂ v = 0)
    {h : (Fin 2 → ι) → ℤ}
    (hclass : ∀ (v : Fin 3 → ι) (p : M), (∀ i, p ∈ B (v i)) →
      x₂ v = x (q ∘ v) + coboundary h v)
    (hoff : ∀ (v : Fin 3 → ι) (p : M), (∀ i, p ∈ B (v i)) → p ∉ K → x₂ v = 0)
    {m : ℤ} (hm : m ≠ 0) {y : (Fin 2 → ι) → ℤ}
    (htor : ∀ (v : Fin 3 → ι) (p : M), (∀ i, p ∈ B (v i)) → m * x₂ v = coboundary y v) :
    ∃ η, 0 < η ∧ ∀ z : singularChain M 4, IsFundamentalCycle o z →
      (∀ τ ∈ z.support, R.IsSmallSimplex η τ) →
        Finsupp.linearCombination ℤ
          (toSingular (k := 4) (cupTwo ε fun v => (x v : ZMod 2))) z = 0 := by
  obtain ⟨η, hη, hval⟩ := R.exists_parity_value o hδ hε hx hσ hσB hB hKW hpar hn hx₂ hclass hoff
  refine ⟨η, hη, fun z hz hzs => ?_⟩
  obtain ⟨N, hN, hmod⟩ := hval z hz hzs
  subst hLB
  have hreal : ∀ c : (Fin 3 → ι) → ℤ,
      realCochain (fun i j k => c ![i, j, k]) = fun v => (c v : ℝ) := fun c => funext fun v => by
    rw [realCochain]
    congr 2
    funext i
    fin_cases i <;> rfl
  have hlift : IsLift L σ W (fun i j k => n ![i, j, k]) :=
    { partition := hσ
      tsupport_subset := hσB
      isOpen := hW
      parity := fun i j k p hp hi hj hk => by
        have hv : ∀ l : Fin 3, p ∈ L.baseSet (![i, j, k] l) := by
          intro l; fin_cases l <;> assumption
        rw [hpar _ p hp hv, ← hLsgn _ ⟨p, hv⟩]
        rfl
      cocycle := fun i j k l p hp hi hj hk hl => by
        have hv : ∀ r : Fin 4, p ∈ L.baseSet (![i, j, k, l] r) := by
          intro r; fin_cases r <;> assumption
        have h' := hn _ p hp hv
        rwa [coboundary_four] at h' }
  obtain ⟨k, hk⟩ := exists_two_mul_integral_eq hidx (x := fun i j k => x₂ ![i, j, k]) hlift hK hKW
    (fun i j k l p hi hj hk hl => by
      have hv : ∀ r : Fin 4, p ∈ L.baseSet (![i, j, k, l] r) := by
        intro r; fin_cases r <;> assumption
      have h' := hx₂ _ p hv
      rwa [coboundary_four] at h')
    (fun i j k p hi hj hk hp => by
      refine hoff _ p ?_ hp
      intro r; fin_cases r <;> assumption)
    (m := (m : ℝ)) (by exact_mod_cast hm) (y := fun v => (y v : ℝ))
    (fun p a ha => by
      have h' := congrArg (fun r : ℤ => (r : ℝ)) (htor a p fun i => hσB _ (ha i))
      rw [hreal x₂]
      simpa [coboundary] using h')
  rw [hreal n, hreal x₂, hN] at hk
  rw [← hmod, show N = 2 * k by exact_mod_cast hk, Int.cast_mul,
    show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]

omit [Fintype ι] in
/-- **The sign of a system of frame lifts kills the torsion classes modulo two.** -/
theorem exists_cupTwo_sign_eq_zero (R : Retract 4 M) {δ : ℝ} (hδ : 0 < δ)
    {U : M → Set M} {sgn : M → M → M → ZMod 2}
    (hlift : ∀ (κ : Type) (pt : κ → M) (O : κ → Set M), (∀ i, IsOpen (O i)) →
      (∀ i, ∃ z, pt i ∈ U z ∧ O i ⊆ U z) →
        ∃ L : FrameLifts g o κ, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k))
    (hball : ∀ p, ∃ z, R.emb ⁻¹' ball (R.emb p) δ ⊆ U z)
    (hsgn : ∀ v, R.Near δ v → coboundary (fun w : Fin 3 → M => sgn (w 0) (w 1) (w 2)) v = 0)
    {x : (Fin 3 → M) → ℤ} (hx : ∀ v, R.Near δ v → coboundary x v = 0)
    {m : ℤ} (hm : m ≠ 0) {y : (Fin 2 → M) → ℤ}
    (hy : ∀ v, R.Near δ v → m * x v = coboundary y v) :
    ∃ η, 0 < η ∧ ∀ z : singularChain M 4, IsFundamentalCycle o z →
      (∀ τ ∈ z.support, R.IsSmallSimplex η τ) →
        Finsupp.linearCombination ℤ (toSingular (k := 4)
          (cupTwo (fun v => sgn (v 0) (v 1) (v 2)) fun v => (x v : ZMod 2))) z = 0 := by
  obtain ⟨κ, _, B, pt, q, σ, W, K, n, x₂, h, hBo, hσ, hσB, hB, hW, hK, hKW, hpar, hn, hx₂, hclass,
    ⟨e, he⟩, hoff⟩ := R.exists_coloured_lift hδ hsgn hx hy
  obtain ⟨L, hLB, hLs⟩ := hlift κ pt B hBo fun i => by
    obtain ⟨z, hz⟩ := hball (pt i)
    refine ⟨z, hz (mem_ball_self hδ), fun p hp => hz ?_⟩
    exact mem_ball.2 ((hB i p hp).1.trans (by linarith))
  exact exists_cupTwo_eq_zero hidx R hδ hsgn hx hσ hσB hB L hLB
    (fun v ⟨p, hp⟩ => hLs _ _ _ ⟨p, ⟨hp 0, hp 1⟩, hp 2⟩) hW hK hKW hpar hn hx₂ hclass hoff hm he

end SpincStructureFour.Existence

end Manifold

end
