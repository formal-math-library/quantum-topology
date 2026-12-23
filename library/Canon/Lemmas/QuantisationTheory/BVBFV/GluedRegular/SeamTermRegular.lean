/-
One term of a contraction along a seam is a regular functional of the glued fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Geometry
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.PieceKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.TailKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Linear
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.KernelExpansion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.SeamMaps
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.SeamTerm

/-!
# One term of the contraction of two pieces

If each piece depends on its fields through terms with one field at each point, kernels for the
seam are fibre integrals over the points of the glued boundary.  Their products summed over the
degrees at the seam are integrals of single forms, so a term of the contraction is a sum of terms
with one field at each point, also times a function of the total degree on the first piece.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.hasLogTerms_seamTerm`
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k m m₁ m₂ : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}

variable {G} in
/-- Kernels for a functional given by integrals of forms with fields. -/
theorem exists_sumKernel {T : ℕ} {D : Fin T → ℕ}
    (δ : ∀ t, (Fin (k + m) → G.S ⊕ P.N) → PowerVector n (k + m) [⋀^Fin (D t)]→L[ℝ] ℝ)
    (hδ : ∀ t, IsLogForm (δ t)) {q : Fin m → ℕ}
    {α : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hα : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α a)) {u deg : Fin k → ℕ}
    (h : ∀ r, u r + deg r = n) (z : Fin T → ℂ) :
    ∃ κ : SeamKernel G k, IsBlockHomogeneous G κ deg ∧
      (∀ θ : ∀ r, (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (u r)]→L[ℝ] ℝ,
        (∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) →
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ) ∧
          configurationIntegral P.orientation G.seamOrientation
              (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ) =
            ∑ t, z t * formIntegral (G.seamOrientation.sum P.boundaryOrientation) (δ t) (fun y =>
              List.ofFn (fun a => ⟨u a, pointForm (Fin.castAdd m a) (seamHead (θ a)) y⟩) ++
              List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (boundaryTail (α a)) y⟩)) ∧
      ∀ μ x y w,
        kernelProduct G κ μ x y w = ∑ t, z t * ((-1) ^ (((∑ a, u a) + ∑ a, q a) * D t) *
          (frameConstant n k 0 m : ℂ)) * kernelProduct G (tailKernel G (δ t) α deg) μ x y w ∧
        kernelProduct G μ κ x y w = ∑ t, z t * ((-1) ^ (((∑ a, u a) + ∑ a, q a) * D t) *
          (frameConstant n k 0 m : ℂ)) * kernelProduct G μ (tailKernel G (δ t) α deg) x y w := by
  obtain ⟨κ, hhom, hfs, hprod⟩ := exists_kernel_sum Finset.univ
    (fun t => z t * ((-1) ^ (((∑ a, u a) + ∑ a, q a) * D t) * (frameConstant n k 0 m : ℂ)))
    (fun t => tailKernel G (δ t) α deg) fun t _ => isBlockHomogeneous_tailKernel G deg
  refine ⟨κ, hhom, fun θ hθ => ?_, hprod⟩
  obtain ⟨h1, h2⟩ := configurationIntegral_weightedSum Finset.univ
    (fun t => z t * ((-1) ^ (((∑ a, u a) + ∑ a, q a) * D t) * (frameConstant n k 0 m : ℂ)))
    (fun t => kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y)
      (tailKernel G (δ t) α deg))
    fun t _ => (configurationIntegral_tailKernel G (hδ t) hα h hθ).1
  rw [hfs]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun t _ => ?_)⟩
  rw [(configurationIntegral_tailKernel G (hδ t) hα h hθ).2]
  ring

variable {G} in
/-- The constant of a pair of fibre integrals in a signed sum of products of kernels. -/
def pairConstant {D₁ D₂ : ℕ} (C : ℕ → ℂ) (z₁ z₂ : ℕ → ℂ) (Q₁ Q₂ : ℕ) (n k m₁ m₂ : ℕ) : ℂ :=
  C (k * n - tailDegree n k m₁ D₁ Q₁) *
    (z₁ (k * n - tailDegree n k m₁ D₁ Q₁) *
      ((-1) ^ ((k * n - tailDegree n k m₁ D₁ Q₁ + Q₁) * D₁) * (frameConstant n k 0 m₁ : ℂ))) *
    (z₂ (tailDegree n k m₁ D₁ Q₁) *
      ((-1) ^ ((tailDegree n k m₁ D₁ Q₁ + Q₂) * D₂) * (frameConstant n k 0 m₂ : ℂ)))

/-- **The signed sum of the products of the kernels is made of products of fibre integrals.** -/
theorem signedKernelSum_eq_tailPairs {T₁ T₂ : ℕ} {D₁ : Fin T₁ → ℕ} {D₂ : Fin T₂ → ℕ}
    (δ₁ : ∀ t, (Fin (k + m₁) → G.S ⊕ P.N) → PowerVector n (k + m₁) [⋀^Fin (D₁ t)]→L[ℝ] ℝ)
    (δ₂ : ∀ t, (Fin (k + m₂) → G.S ⊕ P.N) → PowerVector n (k + m₂) [⋀^Fin (D₂ t)]→L[ℝ] ℝ)
    {q₁ : Fin m₁ → ℕ} (α₁ : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ)
    {q₂ : Fin m₂ → ℕ} (α₂ : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ)
    (z₁ : Fin T₁ → ℕ → ℂ) (z₂ : Fin T₂ → ℕ → ℂ) (o₁ o₂ : ℂ) (d : ℤ) {C : ℕ → ℂ}
    (hC : ∀ p : Fin k → Fin (n + 1), contractionSign n p d * interleavingSign n p *
      (degreePairSign n false (fun r => (p r : ℕ)) *
        degreePairSign n true fun r => n - (p r : ℕ)) = C (∑ r, (p r : ℕ)))
    {κ μ : (Fin k → Fin (n + 1)) → SeamKernel G k}
    (hκ : ∀ p ν x y w, kernelProduct G (κ p) ν x y w = ∑ t, z₁ t (∑ r, (p r : ℕ)) *
      degreePairSign n false (fun r => (p r : ℕ)) * o₁ *
      ((-1) ^ (((∑ r, (p r : ℕ)) + ∑ a, q₁ a) * D₁ t) * (frameConstant n k 0 m₁ : ℂ)) *
        kernelProduct G (tailKernel G (δ₁ t) α₁ fun r => n - (p r : ℕ)) ν x y w)
    (hμ : ∀ p ν x y w, kernelProduct G ν (μ p) x y w = ∑ t, z₂ t (∑ r, (n - (p r : ℕ))) *
      degreePairSign n true (fun r => n - (p r : ℕ)) * o₂ *
      ((-1) ^ (((∑ r, (n - (p r : ℕ))) + ∑ a, q₂ a) * D₂ t) * (frameConstant n k 0 m₂ : ℂ)) *
        kernelProduct G ν (tailKernel G (δ₂ t) α₂ fun r => (p r : ℕ)) x y w) :
    signedKernelSum G d κ μ = fun x y w => ∑ t : Fin T₁ × Fin T₂,
      o₁ * o₂ * pairConstant (D₁ := D₁ t.1) (D₂ := D₂ t.2) C (z₁ t.1) (z₂ t.2) (∑ a, q₁ a)
        (∑ a, q₂ a) n k m₁ m₂ * tailPair G (δ₁ t.1) (δ₂ t.2) α₁ α₂ x y w := by
  funext x y w
  simp only [signedKernelSum, hκ, hμ, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  simp only [← mul_assoc]
  refine sum_kernelProduct_tailKernel G _ _ (fun p hp => ?_) x y w
  have hp' : ∑ r, (p r : ℕ) = k * n - tailDegree n k m₁ (D₁ t) (∑ a, q₁ a) := by
    have : (∑ r, (n - (p r : ℕ))) + ∑ r, (p r : ℕ) = k * n := by
      rw [← Finset.sum_add_distrib]
      simp [Nat.sub_add_cancel (Nat.le_of_lt_succ (p _).2)]
    omega
  simp only [pairConstant, ← hp', ← hC p]
  rw [hp]
  ring

/-- The degree of residual variables followed by fields. -/
theorem listDegree_variableList {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {aPart : Set N}
    {ρ : Type} {deg : ρ → ℕ} (r : List ((Bool × ι × ρ) × ℝ)) (c : Fin m → WordKind ι)
    (q : Fin m → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    (compositeSpace n N ι ρ aPart deg).listDegree
        (variableList r (fun a => (c a).inDegree (q a)) β) =
      (compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable) +
        ((∑ a, compositeDegree n (c a).1 (c a).2.1.length) - ∑ a, (q a : ℤ)) := by
  rw [variableList]
  simp only [GradedSpace.listDegree]
  erw [List.map_append, List.sum_append]
  refine congrArg (_ + ·) ?_
  rw [List.map_ofFn, List.sum_ofFn, ← Finset.sum_sub_distrib]
  rfl

/-- Only products of top degree have an integral. -/
theorem configurationIntegral_productForms_eq_zero {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    (oN : Manifold.Orientation (𝓡 n) N) {D₁ D₂ : ℕ}
    (δ₁ : (Fin (k + m₁) → N) → PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ)
    (δ₂ : (Fin (k + m₂) → N) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ)
    {q₁ : Fin m₁ → ℕ} (α₁ : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ)
    {q₂ : Fin m₂ → ℕ} (α₂ : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ)
    (h : (∑ a, q₁ a) + D₁ + ((∑ a, q₂ a) + D₂) ≠ (k + m₁ + m₂) * n) :
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (evalForms (productForms δ₁ δ₂ α₁ α₂) y) (fun a => (w a).2) : ℂ)) = 0 := by
  unfold configurationIntegral
  split_ifs
  swap
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun ce =>
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun v _ => ?_
  simp only [configurationIntegrand]
  rw [wedgeValue_of_degreeSum_ne]
  · simp
  · rw [degreeSum_evalForms]
    simpa [productForms, pullForms, tailForms, Function.comp_def, List.sum_ofFn, add_assoc] using h

/-- **Sums of integrals of pairs of fibre integrals are terms with one field at each point.** -/
theorem hasLogTerms_tailPairs (hn : 1 ≤ n) {U : Set P.N} (hU : IsClopen U) {T₁ T₂ : ℕ}
    {D₁ : Fin T₁ → ℕ} {D₂ : Fin T₂ → ℕ}
    {δ₁ : ∀ t, (Fin (k + m₁) → G.S ⊕ P.N) → PowerVector n (k + m₁) [⋀^Fin (D₁ t)]→L[ℝ] ℝ}
    (hδ₁ : ∀ t, IsLogForm (δ₁ t) ∧ ∀ y, δ₁ t y ≠ 0 → IsHeadTail (fun _ => U) y)
    {δ₂ : ∀ t, (Fin (k + m₂) → G.S ⊕ P.N) → PowerVector n (k + m₂) [⋀^Fin (D₂ t)]→L[ℝ] ℝ}
    (hδ₂ : ∀ t, IsLogForm (δ₂ t) ∧ ∀ y, δ₂ t y ≠ 0 → IsHeadTail (fun _ => Uᶜ) y)
    (c : Fin (m₁ + m₂) → WordKind ι) (F : Fin T₁ × Fin T₂ → ℕ → ℕ → ℂ) :
    HasLogTerms (aPart := P.aPart) P.boundaryOrientation c fun q β => ∑ p : Fin T₁ × Fin T₂,
      F p (∑ a : Fin m₁, q (Fin.castAdd m₂ a)) (∑ a : Fin m₂, q (Fin.natAdd m₁ a)) *
        (signParity (orderExponent n (fun a => c (Fin.castAdd m₂ a))
            fun a => q (Fin.castAdd m₂ a)) *
          signParity (orderExponent n (fun a => c (Fin.natAdd m₁ a))
            fun a => q (Fin.natAdd m₁ a)) *
          configurationIntegral P.orientation G.seamOrientation (tailPair G (δ₁ p.1) (δ₂ p.2)
            (fun a => (β (Fin.castAdd m₂ a)).1) fun a => (β (Fin.natAdd m₁ a)).1)) := by
  refine hasLogTerms_finsetSum Finset.univ fun p _ => ?_
  obtain ⟨g, hg⟩ := exists_integral_tailPair n k m₁ m₂ (D₁ p.1) (D₂ p.2) G hn
  have hsep := hasLogTerms_separated (oA := G.seamOrientation) (oB := P.boundaryOrientation)
    (aPart := P.aPart) hU (hδ₁ p.1).1 (hδ₁ p.1).2 (hδ₂ p.2).1 (hδ₂ p.2).2
    (fun Q₁ => F p Q₁ ((k + m₁ + m₂) * n - (D₁ p.1 + D₂ p.2) - Q₁) *
      g Q₁ ((k + m₁ + m₂) * n - (D₁ p.1 + D₂ p.2) - Q₁)) c
  refine cast (congrArg _ (funext fun q => funext fun β => ?_)) hsep
  rw [(hg _ _ (hδ₁ p.1).1 (fun y hy => ((hδ₁ p.1).2 y hy).1) (hδ₂ p.2).1
    _ _ _ _ (fun a => (β (Fin.castAdd m₂ a)).2.1) fun a => (β (Fin.natAdd m₁ a)).2.1).2]
  by_cases htop : (∑ a : Fin m₁, q (Fin.castAdd m₂ a)) + D₁ p.1 +
      ((∑ a : Fin m₂, q (Fin.natAdd m₁ a)) + D₂ p.2) = (k + m₁ + m₂) * n
  · rw [show (k + m₁ + m₂) * n - (D₁ p.1 + D₂ p.2) - (∑ a : Fin m₁, q (Fin.castAdd m₂ a)) =
      ∑ a : Fin m₂, q (Fin.natAdd m₁ a) by omega]
    ring
  · rw [configurationIntegral_productForms_eq_zero _ _ _ _ _ htop]
    simp

/-- **A term of the contraction is a sum of terms with one field at each point.** -/
theorem hasLogTerms_seamTerm (hn : 1 ≤ n)
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    (hf₁ : f₁ ∈ formalFunctionals (c₁.gaugeData.variables ι) StateRing)
    (hf₂ : f₂ ∈ formalFunctionals (c₂.gaugeData.variables ι) StateRing)
    (hlog₁ : ∀ (l : ℕ) (c : Fin l → WordKind ι) (K : ℕ) (e : ℤ)
      (r : List ((Bool × ι × c₁.gaugeData.Res) × ℝ)),
      HasLogTerms (aPart := P₁.aPart) P₁.boundaryOrientation c fun q β => (PowerSeries.coeff K
        (f₁ (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e)
    (hlog₂ : ∀ (l : ℕ) (c : Fin l → WordKind ι) (K : ℕ) (e : ℤ)
      (r : List ((Bool × ι × c₂.gaugeData.Res) × ℝ)),
      HasLogTerms (aPart := P₂.aPart) P₂.boundaryOrientation c fun q β => (PowerSeries.coeff K
        (f₂ (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e)
    (i : Fin k → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ) (r₁ : List ((Bool × ι × c₁.gaugeData.Res) × ℝ))
    (r₂ : List ((Bool × ι × c₂.gaugeData.Res) × ℝ)) (c : Fin (m₁ + m₂) → WordKind ι)
    (s : ℕ → ℂ) :
    HasLogTerms (aPart := P.aPart) P.boundaryOrientation c fun q β =>
      s (∑ a : Fin m₁, q (Fin.castAdd m₂ a)) * seamTerm G f₁ f₂
        (variableList r₁ (fun a => (c (Fin.castAdd m₂ a)).inDegree (q (Fin.castAdd m₂ a)))
          fun a => leftKind G _ (β (Fin.castAdd m₂ a)))
        (variableList r₂ (fun a => (c (Fin.natAdd m₁ a)).inDegree (q (Fin.natAdd m₁ a)))
          fun a => rightKind G _ (β (Fin.natAdd m₁ a))) i K₁ K₂ e₁ e₂ := by
  classical
  have hU : IsClopen (G.outer ⁻¹' range (Sum.inl : P₁.N → P₁.N ⊕ P₂.N)) :=
    isClopen_preimage_range_inl G
  obtain ⟨T₁, D₁, δ₁, z₁, hδ₁, hv₁⟩ := exists_pieceTerms G hn (isSeamMap_seam₁ G)
    (j := Sum.inl) Sum.inl_injective
    (isPointMap_inl _ _ (isCompact_range G.seam₁_spec.1.continuous).isClosed.isOpen_compl)
    (fun z v => DFunLike.congr_fun
      (mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (p := Sum.inl z)) v)
    hU (image_compl_seam₁ G) (inA := false) G.seam₁_spec.2.2.2.2
    (R := leftKind G) (fun _ β s => (leftKind_spec G β).1 s)
    (fun _ β => (leftKind_spec G β).2) hf₁ hlog₁ i K₁ e₁ r₁ fun a => c (Fin.castAdd m₂ a)
  obtain ⟨T₂, D₂, δ₂, z₂, hδ₂, hv₂⟩ := exists_pieceTerms G hn (isSeamMap_seam₂ G)
    (j := Sum.inr) Sum.inr_injective
    (isPointMap_inr _ _ (isCompact_range G.seam₂_spec.1.continuous).isClosed.isOpen_compl)
    (fun z v => DFunLike.congr_fun
      (mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (q' := z)) v)
    (preimage_range_inr G ▸ hU.compl) (image_compl_seam₂ G) (inA := true)
    G.seam₂_spec.2.2.2.2
    (R := rightKind G) (fun _ β s => (rightKind_spec G β).1 s)
    (fun _ β => (rightKind_spec G β).2) hf₂ hlog₂ i K₂ e₂ r₂ fun a => c (Fin.natAdd m₁ a)
  have hδ₂' : ∀ t, IsLogForm (δ₂ t) ∧ ∀ y, δ₂ t y ≠ 0 →
      IsHeadTail (fun _ => (G.outer ⁻¹' range (Sum.inl : P₁.N → P₁.N ⊕ P₂.N))ᶜ) y :=
    preimage_range_inr G ▸ hδ₂
  choose C hC using exists_contractionSign_mul_degreePairSign n k
  -- the degree of the variables of the first piece, and the constants of a pair of terms
  set dres : ℤ := (c₁.gaugeData.variables ι).listDegree (r₁.map residualVariable)
  set dd : ℕ → ℤ := fun Q₁ =>
    dres + ((∑ a : Fin m₁, compositeDegree n (c (Fin.castAdd m₂ a)).1
      (c (Fin.castAdd m₂ a)).2.1.length) - Q₁)
  have hsum := hasLogTerms_tailPairs G hn hU hδ₁ hδ₂' c fun p Q₁ Q₂ => s Q₁ *
    pairConstant (D₁ := D₁ p.1) (D₂ := D₂ p.2) (C (dd Q₁)) (fun U => z₁ p.1 U Q₁)
      (fun U => z₂ p.2 U Q₂) Q₁ Q₂ n k m₁ m₂
  refine cast (congrArg _ ?_) hsum
  funext q β
  set Q₁ := ∑ a : Fin m₁, q (Fin.castAdd m₂ a) with hQ₁
  set Q₂ := ∑ a : Fin m₂, q (Fin.natAdd m₁ a) with hQ₂
  set α₁ := fun a : Fin m₁ => (β (Fin.castAdd m₂ a)).1
  set α₂ := fun a : Fin m₂ => (β (Fin.natAdd m₁ a)).1
  set o₁ := signParity (orderExponent n (fun a => c (Fin.castAdd m₂ a))
    fun a => q (Fin.castAdd m₂ a))
  set o₂ := signParity (orderExponent n (fun a => c (Fin.natAdd m₁ a))
    fun a => q (Fin.natAdd m₁ a))
  have hle : ∀ (p : Fin k → Fin (n + 1)) r, (p r : ℕ) ≤ n := fun p r => Nat.le_of_lt_succ (p r).2
  choose κ hκhom hκval hκprod using fun p : Fin k → Fin (n + 1) =>
    exists_sumKernel δ₁ (fun t => (hδ₁ t).1) (fun a => (β (Fin.castAdd m₂ a)).2.1)
      (u := fun r => (p r : ℕ)) (deg := fun r => n - (p r : ℕ))
      (fun r => Nat.add_sub_cancel' (hle p r))
      (fun t => z₁ t (∑ r, (p r : ℕ)) Q₁ * degreePairSign n false (fun r => (p r : ℕ)) * o₁)
  choose μ hμhom hμval hμprod using fun p : Fin k → Fin (n + 1) =>
    exists_sumKernel δ₂ (fun t => (hδ₂ t).1) (fun a => (β (Fin.natAdd m₁ a)).2.1)
      (u := fun r => n - (p r : ℕ)) (deg := fun r => (p r : ℕ))
      (fun r => Nat.sub_add_cancel (hle p r))
      (fun t => z₂ t (∑ r, (n - (p r : ℕ))) Q₂ *
        degreePairSign n true (fun r => n - (p r : ℕ)) * o₂)
  symm
  refine (congrArg (s Q₁ * ·) (seamTerm_eq (κ := κ) (μ := μ) (fun p => ⟨hκhom p, fun βs =>
      ⟨(hκval p _ fun r => (βs r).2.1.pullback G.seam₁_spec.1).1,
        (hv₁ _ βs _ fun a => β (Fin.castAdd m₂ a)).trans
          (hκval p _ fun r => (βs r).2.1.pullback G.seam₁_spec.1).2.symm⟩⟩)
    fun p => ⟨hμhom p, fun βs =>
      ⟨(hμval p _ fun r => (βs r).2.1.pullback G.seam₂_spec.1).1,
        (hv₂ _ βs _ fun a => β (Fin.natAdd m₁ a)).trans
          (hμval p _ fun r => (βs r).2.1.pullback G.seam₂_spec.1).2.symm⟩⟩)).trans ?_
  refine (congrArg (fun d : ℤ => s Q₁ * configurationIntegral P.orientation G.seamOrientation
    (signedKernelSum G d κ μ)) (show _ = dd Q₁ from (listDegree_variableList r₁
      (fun a => c (Fin.castAdd m₂ a)) (fun a => q (Fin.castAdd m₂ a))
      fun a => leftKind G _ (β (Fin.castAdd m₂ a))).trans (by rw [← Nat.cast_sum]; rfl))).trans ?_
  set w₀ : Fin T₁ × Fin T₂ → ℂ := fun p => o₁ * o₂ * pairConstant (D₁ := D₁ p.1)
    (D₂ := D₂ p.2) (C (dd Q₁)) (fun U => z₁ p.1 U Q₁) (fun U => z₂ p.2 U Q₂) Q₁ Q₂ n k m₁ m₂
  have hsigned : signedKernelSum G (dd Q₁) κ μ = fun x y w =>
      ∑ p : Fin T₁ × Fin T₂, w₀ p * tailPair G (δ₁ p.1) (δ₂ p.2) α₁ α₂ x y w :=
    signedKernelSum_eq_tailPairs G δ₁ δ₂ α₁ α₂ (fun t U => z₁ t U Q₁) (fun t U => z₂ t U Q₂)
      o₁ o₂ (dd Q₁) (hC (dd Q₁)) (fun p ν x y w => (hκprod p ν x y w).1)
      fun p ν x y w => (hμprod p ν x y w).2
  refine (congrArg (s Q₁ * ·) ((congrArg _ hsigned).trans (configurationIntegral_weightedSum
    Finset.univ w₀ (fun p => tailPair G (δ₁ p.1) (δ₂ p.2) α₁ α₂) fun p _ => ?_).2)).trans
      ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun p _ => ?_))
  · obtain ⟨g, hg⟩ := exists_integral_tailPair n k m₁ m₂ (D₁ p.1) (D₂ p.2) G hn
    exact (hg _ _ (hδ₁ p.1).1 (fun y hy => ((hδ₁ p.1).2 y hy).1) (hδ₂ p.2).1 _ α₁ _ α₂
      (fun a => (β (Fin.castAdd m₂ a)).2.1) fun a => (β (Fin.natAdd m₁ a)).2.1).1
  · ring

end QuantisationTheory.BVBFV.GluedRegular

end
