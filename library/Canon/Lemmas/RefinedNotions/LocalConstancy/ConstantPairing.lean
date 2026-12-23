/-
Invariance of a constant pairing under brackets of first order with constant coefficients.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Vanishing
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.RefinedNotions.LocalConstancy.ConstantCoefficients

/-!
# Invariant pairings for brackets with constant coefficients

The integral of a bracket of first order with constant coefficients against one more field is given
by a list of terms, each a derivative in one place. It is graded symmetric if, for every exchange of
neighbouring places, the exchanged list with the first one taken away cancels, once the derivatives
in the last place are replaced by minus those in the others, which changes the integrand by a total
derivative.

## Main results

* `RefinedNotions.LocalConstancy.isSymmetric_pairingFunctional`: the functional is symmetric.
-/

open scoped Manifold ContDiff
open MeasureTheory BVTheory FurtherNotions.PolyDifferential
open FurtherTheory.BVExamples (euclideanBundle)

noncomputable section

namespace RefinedNotions.LocalConstancy

variable {n N k m : ℕ} {deg : Fin N → ℤ}

/-- The components of the arguments of a first derivative, its place and its direction. -/
abbrev FirstOrderKey (n N m : ℕ) : Type := (Fin m → Fin N) × Fin m × Fin n

/-- A first derivative of an array on the diagonal. -/
def firstDeriv (s : Kernel (euclideanBundle n deg) m) (x : EuclideanSpace ℝ (Fin n))
    (u : FirstOrderKey n N m) : ℝ :=
  slotDeriv u.2.1 (EuclideanSpace.single u.2.2 1) s (fun _ => x) u.1

/-- The terms of an operator whose values are paired with one more field. -/
def pairedTerms (om : Fin N → Fin N → ℤ) (L : Fin N → List (FirstOrderTerm n N k)) :
    List (FirstOrderKey n N (k + 1) × ℤ) :=
  (List.finRange N).flatMap fun a => (List.finRange N).flatMap fun b =>
    if om a b = 0 then [] else (L a).map fun t =>
      ((Fin.append t.word ![b], Fin.castAdd 1 t.place, t.dir), om a b * t.coeff)

/-- The terms after a permutation of the places, with the first terms taken away. -/
def defectTerms (deg : Fin N → ℤ) (π : Equiv.Perm (Fin m)) (M : List (FirstOrderKey n N m × ℤ)) :
    List (FirstOrderKey n N m × ℤ) :=
  (M.map fun u => ((u.1.1 ∘ π, π.symm u.1.2.1, u.1.2.2), wordSign deg π u.1.1 * u.2)) ++
    M.map fun u => (u.1, -u.2)

/-- The terms with the derivatives in the last place replaced by minus those in the others. -/
def eliminateLast (M : List (FirstOrderKey n N (k + 1) × ℤ)) :
    List (FirstOrderKey n N (k + 1) × ℤ) :=
  M.flatMap fun u => if u.1.2.1 = Fin.last k then
    (List.finRange k).map fun j => ((u.1.1, j.castSucc, u.1.2.2), -u.2) else [u]

/-- The sum over a list made of lists. -/
theorem sum_map_flatMap {ι κ : Type*} (M : List ι) (g : ι → List κ) (f : κ → ℝ) :
    ((M.flatMap g).map f).sum = (M.map fun t => ((g t).map f).sum).sum := by
  induction M with
  | nil => rfl
  | cons t M ih => simp [ih]

/-- The integral of the values of an operator against one more field, by its terms. -/
theorem pairingFunctional_firstOrderOp (om : Fin N → Fin N → ℤ)
    (L : Fin N → List (FirstOrderTerm n N k)) {s : Kernel (euclideanBundle n deg) (k + 1)}
    (hs : IsSmoothKernel s) :
    pairingFunctional volume (fun _ => Matrix.of fun a b => (om a b : ℝ)) (firstOrderOp L) s =
      ∫ x, ((pairedTerms om L).map fun u => u.2 • firstDeriv s x u.1).sum := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h : ∀ a b : Fin N, applyFirst (firstOrderOp L) s (fun _ => x) (Fin.append ![a] ![b]) =
      ((L a).map fun t => (t.coeff : ℝ) *
        firstDeriv s x (Fin.append t.word ![b], Fin.castAdd 1 t.place, t.dir)).sum := fun a b => by
    have hx : (diagFirst k fun _ : Fin (1 + 1) => x) = fun _ => x := funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [diagFirst]
    have hb : (Fin.append ![a] ![b] : Fin (1 + 1) → Fin N) ∘ Fin.natAdd 1 = ![b] :=
      funext fun i => Fin.append_right ![a] ![b] i
    rw [applyFirst_firstOrderOp L hs, hx, hb]
    rfl
  show ∑ a : Fin N, ∑ b : Fin N, (om a b : ℝ) *
    applyFirst (firstOrderOp L) s (fun _ => x) (Fin.append ![a] ![b]) = _
  simp only [h]
  rw [pairedTerms, sum_map_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_map_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · simp [hab]
  · rw [← List.sum_map_mul_left, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp [mul_assoc]

/-- The terms of an array with permuted places. -/
theorem sum_firstDeriv_reindex (π : Equiv.Perm (Fin m)) (M : List (FirstOrderKey n N m × ℤ))
    {s : Kernel (euclideanBundle n deg) m} (hs : IsSmoothKernel s) (x : EuclideanSpace ℝ (Fin n)) :
    (M.map fun u => u.2 • firstDeriv (reindex π s) x u.1).sum =
      (M.map fun u => u.2 • firstDeriv s x u.1).sum +
        ((defectTerms deg π M).map fun u => u.2 • firstDeriv s x u.1).sum := by
  have h : ∀ u : FirstOrderKey n N m, firstDeriv (reindex π s) x u =
      wordSign deg π u.1 * firstDeriv s x (u.1 ∘ π, π.symm u.2.1, u.2.2) := fun u => by
    rw [firstDeriv, slotDeriv_reindex hs, reindex, ← cast_wordSign (n := n)]
    rfl
  rw [defectTerms, List.map_append, List.sum_append, List.map_map, List.map_map]
  induction M with
  | nil => simp
  | cons u M ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Function.comp_apply, h, zsmul_eq_mul, Int.cast_mul, Int.cast_neg]
    ring

/-- The derivative of an array along the diagonal. -/
theorem fderiv_diagonal {s : Kernel (euclideanBundle n deg) m} (hs : IsSmoothKernel s)
    (w : Fin m → Fin N) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x => s (fun _ => x) w) x (EuclideanSpace.single i 1) =
      ∑ p, firstDeriv s x (w, p, i) := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have h : HasFDerivAt (fun x => s (P x) w) _ x :=
    (((contDiff_pi.1 (contMDiff_pow_iff_contDiff.1 hs) w).differentiable (by simp)
      (P x)).hasFDerivAt).comp x P.hasFDerivAt
  refine (congrArg (· (EuclideanSpace.single i 1)) h.fderiv).trans ?_
  show fderiv ℝ (fun y => s y w) (P x) (P (EuclideanSpace.single i 1)) = _
  rw [← Finset.univ_sum_single (P (EuclideanSpace.single i 1)), map_sum]
  exact Finset.sum_congr rfl fun p _ => (slotDeriv_apply hs p _ _ w).symm

/-- Replacing the derivatives in the last place changes a sum by derivatives along the diagonal. -/
theorem sum_firstDeriv_eliminateLast (M : List (FirstOrderKey n N (k + 1) × ℤ))
    {s : Kernel (euclideanBundle n deg) (k + 1)} (hs : IsSmoothKernel s)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M.map fun u => u.2 • firstDeriv s x u.1).sum =
      ((eliminateLast M).map fun u => u.2 • firstDeriv s x u.1).sum +
        (M.map fun u => if u.1.2.1 = Fin.last k then u.2 •
          fderiv ℝ (fun x => s (fun _ => x) u.1.1) x (EuclideanSpace.single u.1.2.2 1)
            else 0).sum := by
  rw [eliminateLast, sum_map_flatMap]
  induction M with
  | nil => simp
  | cons u M ih =>
    have hu : u.2 • firstDeriv s x u.1 = ((if u.1.2.1 = Fin.last k then
        (List.finRange k).map fun j => ((u.1.1, j.castSucc, u.1.2.2), -u.2) else [u]).map
          fun u => u.2 • firstDeriv s x u.1).sum + if u.1.2.1 = Fin.last k then u.2 • fderiv ℝ
            (fun x => s (fun _ => x) u.1.1) x (EuclideanSpace.single u.1.2.2 1) else 0 := by
      obtain ⟨⟨w, p, i⟩, c⟩ := u
      dsimp only
      split_ifs with hp
      · subst hp
        rw [fderiv_diagonal hs, List.map_map, ← Fin.sum_univ_def, Fin.sum_univ_castSucc]
        simp [Finset.sum_neg_distrib, Finset.mul_sum]
      · simp
    simp only [List.map_cons, List.sum_cons]
    rw [ih, hu]
    ring

/-- A sum of derivatives along the diagonal of a test array has integral zero. -/
theorem integral_sum_fderiv_diagonal (M : List (FirstOrderKey n N (k + 1) × ℤ))
    {s : Kernel (euclideanBundle n deg) (k + 1)} (hs : IsTestKernel s) :
    Integrable (fun x => (M.map fun u => if u.1.2.1 = Fin.last k then u.2 •
      fderiv ℝ (fun x => s (fun _ => x) u.1.1) x (EuclideanSpace.single u.1.2.2 1) else 0).sum) ∧
    ∫ x, (M.map fun u => if u.1.2.1 = Fin.last k then u.2 •
      fderiv ℝ (fun x => s (fun _ => x) u.1.1) x (EuclideanSpace.single u.1.2.2 1) else 0).sum =
        0 := by
  have hd : ∀ w : Fin (k + 1) → Fin N,
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => s (fun _ => x) w) := fun w =>
    (contDiff_pi.1 (contMDiff_pow_iff_contDiff.1 hs.1) w).comp (contDiff_pi.2 fun _ => contDiff_id)
  have hc : ∀ w : Fin (k + 1) → Fin N,
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => s (fun _ => x) w) := fun w =>
    HasCompactSupport.intro (hs.2.image (continuous_apply (0 : Fin (k + 1)))) fun x hx =>
      congrFun (image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩) w
  have hi : ∀ (w : Fin (k + 1) → Fin N) (v : EuclideanSpace ℝ (Fin n)),
      Integrable (fun x => fderiv ℝ (fun x => s (fun _ => x) w) x v) := fun w v =>
    (((hd w).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hc w).fderiv_apply ℝ v)
  induction M with
  | nil => simp
  | cons u M ih =>
    simp only [List.map_cons, List.sum_cons]
    have hu : Integrable (fun x => if u.1.2.1 = Fin.last k then u.2 • fderiv ℝ
          (fun x => s (fun _ => x) u.1.1) x (EuclideanSpace.single u.1.2.2 1) else 0) ∧
        ∫ x, (if u.1.2.1 = Fin.last k then u.2 • fderiv ℝ
          (fun x => s (fun _ => x) u.1.1) x (EuclideanSpace.single u.1.2.2 1) else 0) = 0 := by
      split_ifs
      · simp only [zsmul_eq_mul]
        refine ⟨(hi _ _).const_mul _, ?_⟩
        rw [integral_const_mul, AngularForm.integral_fderiv_apply_eq_zero ((hd _).of_le (by simp))
          (hc _), mul_zero]
      · simp
    exact ⟨hu.1.add ih.1, by rw [integral_add hu.1 ih.1, hu.2, ih.2, add_zero]⟩

/-- A numbering of the first derivatives. -/
def firstKeyEquiv : FirstOrderKey n N m ≃ Fin (N ^ m * (m * n)) :=
  (finFunctionFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The terms of a pairing cancel against those with two neighbouring places exchanged, up to
derivatives along the diagonal. -/
def exchangeCancels (deg : Fin N → ℤ) (M : List (FirstOrderKey n N (k + 1) × ℤ)) (i : Fin k) :
    Bool :=
  cancels (fun h => h * 48271 % 65537) ((eliminateLast
    (defectTerms deg (Equiv.swap i.castSucc i.succ) M)).map fun u =>
      ((firstKeyEquiv u.1 : ℕ), u.2))

/-- **Invariance of a constant pairing**: the integral of the values of an operator against one more
field is graded symmetric if its terms cancel under the exchanges of neighbouring places. -/
theorem isSymmetric_pairingFunctional (om : Fin N → Fin N → ℤ)
    (L : Fin N → List (FirstOrderTerm n N k))
    (h : ∀ i, exchangeCancels deg (pairedTerms om L) i = true) :
    IsSymmetric (pairingFunctional volume (fun _ => Matrix.of fun a b => (om a b : ℝ))
      (firstOrderOp (deg := deg) L)) := by
  have hrei : ∀ (π : Equiv.Perm (Fin (k + 1))) {s : Kernel (euclideanBundle n deg) (k + 1)},
      IsTestKernel s → IsTestKernel (reindex π s) := fun π s hs =>
    ⟨hs.1.reindex π, (hs.2.image (f := fun y : Fin (k + 1) → EuclideanSpace ℝ (Fin n) =>
      y ∘ (π⁻¹ : Equiv.Perm _)) (by fun_prop)).of_isClosed_subset (isClosed_tsupport _)
        fun x hx => ⟨x ∘ π, tsupport_reindex_subset π s hx, funext fun i => by simp⟩⟩
  have hgen : ∀ (i : Fin k) (s : Kernel (euclideanBundle n deg) (k + 1)), IsTestKernel s →
      pairingFunctional volume (fun _ => Matrix.of fun a b => (om a b : ℝ)) (firstOrderOp L)
          (reindex (Equiv.swap i.castSucc i.succ) s) =
        pairingFunctional volume (fun _ => Matrix.of fun a b => (om a b : ℝ)) (firstOrderOp L) s :=
    fun i s hs => by
    obtain ⟨hB, hB0⟩ := integral_sum_fderiv_diagonal
      (defectTerms deg (Equiv.swap i.castSucc i.succ) (pairedTerms om L)) hs
    have h0 : ∀ x, ((eliminateLast (defectTerms deg (Equiv.swap i.castSucc i.succ)
        (pairedTerms om L))).map fun u => u.2 • firstDeriv s x u.1).sum = 0 := fun x =>
      sum_eq_zero_of_cancels_code (Fin.val_injective.comp firstKeyEquiv.injective) _ (h i)
    rw [pairingFunctional_firstOrderOp om L (hs.1.reindex _),
      pairingFunctional_firstOrderOp om L hs.1]
    simp only [sum_firstDeriv_reindex _ _ hs.1,
      sum_firstDeriv_eliminateLast (defectTerms _ _ _) hs.1, h0, zero_add]
    by_cases hA : Integrable fun x => ((pairedTerms om L).map fun u => u.2 • firstDeriv s x u.1).sum
    · rw [integral_add hA hB, hB0, add_zero]
    · rw [integral_undef hA,
        integral_undef fun h => hA ((integrable_add_iff_integrable_left' hB).1 h)]
  intro π
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) :=
    Equiv.Perm.mclosure_swap_castSucc_succ k ▸ Submonoid.mem_top π
  induction hπ using Submonoid.closure_induction with
  | mem π hπ =>
    obtain ⟨i, rfl⟩ := hπ
    exact hgen i
  | one => exact fun s _ => by rw [reindex_one]
  | mul π ρ _ _ hπ hρ => exact fun s hs => by rw [← reindex_reindex, hπ _ (hrei ρ hs), hρ s hs]

end RefinedNotions.LocalConstancy
