/-
The elliptic estimate on a closed manifold.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Manifold.EllipticGlobal.Setup

/-!
# The global elliptic estimate

In an adapted atlas the size of order `k + m` of a section is bounded by that of order `k` of its
image and by its own size of order `k + m - 1`: a piece obeys the estimate of its patch and the
commutator with the weight has one order less.

## Main results

* `EllipticPatch.exists_cutoff_eq_one`: cut-offs equal to one on a compact part of a patch.
* `EllipticPatch.Atlas.IsAdapted.exists_estimate`: the estimate.
-/

open Bundle Set Function EllipticTorus Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- A compact part of an open set has a cut-off equal to one on it with support in the set. -/
theorem exists_cutoff_eq_one {K O : Set M} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, (∀ x ∈ K, θ x = 1) ∧ tsupport θ ⊆ O := by
  obtain ⟨U, hU, hKU, hUO⟩ := normal_exists_closure_subset hK hO hKO
  obtain ⟨θ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n) (n := ⊤)
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKU)
  refine ⟨θ, fun x hx => h1 hx, (closure_mono fun x hx => ?_).trans hUO⟩
  by_contra hxU
  exact hx (h0 hxU)

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] in
/-- A cut-off equal to one where a section does not vanish changes nothing. -/
theorem smulFun_eq_self {θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯} {s : contMDiffSections (𝓡 n) 𝕜 F V}
    (h : ∀ x, θ x = 1 ∨ s.1 x = 0) : contMDiffSections.smulFun θ s = s := by
  refine Subtype.ext (funext fun x => ?_)
  rw [contMDiffSections.smulFun_apply]
  rcases h x with h | h <;> simp [h]

omit [CompactSpace M] in
/-- The image of a section supported in a closed set is supported there. -/
theorem apply_eq_zero_of_notMem {m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) {s : contMDiffSections (𝓡 n) 𝕜 F V} {K : Set M}
    (hK : IsClosed K) (h : ∀ x, x ∉ K → s.1 x = 0) {x : M} (hx : x ∉ K) : (D s).1 x = 0 :=
  hD.apply_eq_zero_of_eventuallyEq ((hK.isOpen_compl.eventually_mem hx).mono h)

variable [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [FiniteDimensional 𝕜 F'] [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

/-- The global elliptic estimate. -/
theorem Atlas.IsAdapted.exists_estimate {A : Atlas n M} {m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (h : A.IsAdapted (m + 1) D) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s,
      A.size ((k + (m + 1) : ℕ) : ℤ) s ≤
        C * (A.size k (D s) + A.size ((k + m : ℕ) : ℤ) s) := by
  classical
  suffices key : ∀ i, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s,
      sobNorm ((k + (m + 1) : ℕ) : ℤ) (A.pieceCoeffs i s) ≤
        C * (A.size k (D s) + A.size ((k + m : ℕ) : ℤ) s) by
    choose C hC hle using key
    exact ⟨∑ i, C i, ENNReal.sum_ne_top.2 fun i _ => hC i, fun s => by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hle i s⟩
  intro i
  obtain ⟨Q, hQ, hfr⟩ := h.frozen i
  obtain ⟨C₁, hC₁, hest⟩ := Q.exists_estimate (k : ℤ)
  have hρ := A.tsupport_subset i
  obtain ⟨θ, hθ1, hθ⟩ := exists_cutoff_eq_one (n := n) (isClosed_tsupport (A.weight i))
    (A.patch i).chart.open_source hρ
  set E := commutatorFun D (A.weight i)
  have hE : IsDifferentialOperator m E := h.isDifferentialOperator (A.weight i)
  obtain ⟨C₂, hC₂, hcut⟩ := h.cutoff' i θ hθ k
  obtain ⟨C₃, hC₃, hop⟩ := h.bounded m E hE k
  refine ⟨C₁ * (1 + C₂ * C₃ + 1), ENNReal.mul_ne_top hC₁ (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hC₂ hC₃⟩,
      ENNReal.one_ne_top⟩), fun s => ?_⟩
  set u := A.piece i s
  have hu : (A.patch i).SupportedIn u.1 := supportedIn_smulFun _ _ hρ s
  have hu0 : ∀ x, x ∉ tsupport (A.weight i) → u.1 x = 0 := fun x hx => by
    simp [u, Atlas.piece, image_eq_zero_of_notMem_tsupport hx]
  have hDu : D u = A.piece i (D s) + E s := by
    simp [u, E, commutatorFun, Atlas.piece]
  have hEs0 : ∀ x, x ∉ tsupport (A.weight i) → (E s).1 x = 0 := fun x hx => by
    have h1 := apply_eq_zero_of_notMem h.isDifferentialOperator (isClosed_tsupport _) hu0 hx
    rw [hDu] at h1
    simpa [Atlas.piece, image_eq_zero_of_notMem_tsupport hx] using h1
  have hEθ : contMDiffSections.smulFun θ (E s) = E s := smulFun_eq_self fun x => by
    by_cases hx : x ∈ tsupport (A.weight i)
    exacts [Or.inl (hθ1 x hx), Or.inr (hEs0 x hx)]
  set eW := trivializationAt F' W (A.center i)
  have hEsupp : (A.patch i).SupportedIn (E s).1 :=
    ⟨_, (isClosed_tsupport _).isCompact, hρ, hEs0⟩
  have hcoef : Q.apply (A.pieceCoeffs i s) =
      A.pieceCoeffs i (D s) + (A.patch i).coeffs 𝕜 eW (E s).1 := by
    rw [Atlas.pieceCoeffs, hfr u hu, hDu, Submodule.coe_add]
    exact (A.patch i).coeffs_add (h.fits' i) (A.piece i (D s)).2
      (supportedIn_smulFun _ _ hρ (D s)) (E s).2 hEsupp
  set a := A.size k (D s)
  set b := A.size ((k + m : ℕ) : ℤ) s
  have hb : sobNorm k ((A.patch i).coeffs 𝕜 eW (E s).1) ≤ C₂ * C₃ * b := by
    have := hcut (E s)
    rw [hEθ] at this
    exact this.trans ((mul_le_mul' le_rfl (hop s)).trans_eq (mul_assoc _ _ _).symm)
  have hlow : sobNorm ((k + m : ℕ) : ℤ) (A.pieceCoeffs i s) ≤ b :=
    Finset.single_le_sum (f := fun j => sobNorm ((k + m : ℕ) : ℤ) (A.pieceCoeffs j s))
      (fun _ _ => bot_le) (Finset.mem_univ i)
  have hfin : sobNorm ((k : ℤ) + Q.order) (A.pieceCoeffs i s) ≠ ⊤ :=
    (A.patch i).sobNorm_coeffs_ne_top (h.fits i) u.2 hu _
  have key := hest _ hfin
  rw [hQ, hcoef] at key
  push_cast at key hlow ⊢
  rw [show (k : ℤ) + (m + 1) - 1 = k + m by ring] at key
  refine key.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((add_le_add ((sobNorm_add_le _ _ _).trans (add_le_add
    (Finset.single_le_sum (f := fun j => sobNorm (k : ℤ) (A.pieceCoeffs j (D s)))
      (fun _ _ => bot_le) (Finset.mem_univ i)) hb)) hlow).trans ?_)
  calc a + C₂ * C₃ * b + b ≤ a + C₂ * C₃ * (a + b) + (a + b) := by
        gcongr <;> exact le_add_self
    _ ≤ (a + b) + C₂ * C₃ * (a + b) + (a + b) := by
        gcongr
        exact le_self_add
    _ = _ := by ring

end EllipticPatch
