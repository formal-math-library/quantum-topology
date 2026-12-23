/-
Operators on the fields of Euclidean space, extended to one more coordinate and its differential.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.Fibrewise
import Canon.Lemmas.RefinedNotions.LocalConstancy.OddDerivative

/-!
# Operators and one more coordinate

Fields on `ℝⁿ⁺¹` with values in `Λ[ε, θ]`, for odd variables `ε` of degree `-1` and `θ` of degree
`1`, carry the operators of the fields on `ℝⁿ`, acting in every level of the last coordinate `t`,
and the operator `θ ∂_t`.

## Main definitions

* `BVTheory.lineOp`: an operator in the levels together with a multiple of `θ ∂_t`.

## Main results

* `BVTheory.compositeFamily_lineOp_add`: anticommutators.
* `BVTheory.compositeFamily_lineOp_oddDerivative`: the anticommutator with `∂/∂θ`.
-/

open scoped Manifold ContDiff Topology
open Function Finset
open FurtherTheory.BVExamples (euclideanBundle)

noncomputable section

namespace BVTheory

attribute [-simp] Fin.natAdd_eq_addNat

section Derivative

variable {n N : ℕ} {deg : Fin N → ℤ} {d : ℤ}

/-- The derivative of fields with values in `Λ[θ]`. -/
theorem superOp_partialFamily (v : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    {s : Kernel (euclideanBundle n (superDegree deg d)) k} (hs : IsSmoothKernel s) :
    superOp 0 (partialFamily v k) 0 s = partialFamily v k s := by
  funext x c
  rcases eq_or_ne k 1 with rfl | hk
  · rcases exists_castAdd_or_natAdd c with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (superOp_castAdd _ _ _).trans ((hs.constCoeff.fderiv_apply _ _ _).trans
        (hs.fderiv_apply _ _ _).symm)
    · have h : (fun z => thetaCoeff s z fun _ => a) = fun z => s z fun _ => Fin.natAdd N a :=
        funext fun z => thetaCoeff_one s z _
      refine (superOp_natAdd _ _ _).trans ?_
      rw [zpow_zero, one_mul]
      refine (add_zero _).trans ((hs.thetaCoeff.fderiv_apply _ _ _).trans ?_)
      rw [h]
      exact (hs.fderiv_apply _ _ _).symm
  · rw [partialFamily_of_ne v hk, partialFamily_of_ne v hk]
    exact Fin.addCases (fun c => by simp) (fun c => by simp) c

/-- Sums of operators that are linear over `Λ[θ]`. -/
theorem superOp_add {k : ℕ} (e : ℤ) (A B : MultiOp (euclideanBundle n deg) k)
    (s : Kernel (euclideanBundle n (superDegree deg d)) k) (x : EuclideanSpace ℝ (Fin n))
    (c : Fin (N + N)) :
    superOp e A 0 s x c + superOp e B 0 s x c = superOp e (fun v => A v + B v) 0 s x c := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) c
  · simp
  · simp [mul_add]

/-- The zero operator with the variable. -/
theorem superOp_zero {k : ℕ} (e : ℤ) :
    (superOp e 0 0 : MultiOp (euclideanBundle n (superDegree deg d)) k) = 0 :=
  funext fun s => funext fun x => funext fun c =>
    Fin.addCases (fun a => by simp) (fun a => by simp) c

/-- Operators with the variable depend only on the values on smooth arrays. -/
theorem superOp_congr {k : ℕ} {e : ℤ} {B B' : MultiOp (euclideanBundle n deg) k}
    (hB : ∀ s, IsSmoothKernel s → B s = B' s) {s : Kernel (euclideanBundle n (superDegree deg d)) k}
    (hs : IsSmoothKernel s) : superOp e B 0 s = superOp e B' 0 s := by
  funext x
  simp only [superOp, hB _ hs.constCoeff, hB _ hs.thetaCoeff]

/-- An operator that vanishes on smooth arrays does so with the variable. -/
theorem superOp_eq_zero_of_forall {k : ℕ} {e : ℤ} {B : MultiOp (euclideanBundle n deg) k}
    (hB : ∀ s, IsSmoothKernel s → B s = 0) {s : Kernel (euclideanBundle n (superDegree deg d)) k}
    (hs : IsSmoothKernel s) : superOp e B 0 s = 0 :=
  (superOp_congr (B' := 0) hB hs).trans (congrFun (superOp_zero e) s)

variable {e f : ℤ} {P Q : (k : ℕ) → MultiOp (euclideanBundle n deg) k}

/-- Composites of operators that are linear over `Λ[θ]`. -/
theorem compositeFamily_superOp_zero (hd : d = 1 ∨ d = -1) (hP : ∀ k, IsInsertion e (P k))
    (hQ : ∀ k, IsInsertion f (Q k)) (q : ℕ) {s : Kernel (euclideanBundle n (superDegree deg d)) q}
    (hs : IsSmoothKernel s) :
    compositeFamily (fun k => superOp e (P k) 0) (fun k => superOp f (Q k) 0) q s =
      superOp (e + f) (compositeFamily P Q q) 0 s := by
  have hP0 : ∀ k, P k 0 = 0 := fun k => by
    simpa using (hP k).map_smul 0 (s := 0) contMDiff_const
  rw [compositeFamily_superOp hd (R := fun _ => 0) (R' := fun _ => 0) hP hQ
    (fun k => isInsertion_zero 0 k) hs]
  have h : (fun v => compositeFamily (fun _ => 0) Q q v + (-1 : ℝ) ^ e •
      compositeFamily P (fun _ => 0) q v) = (0 : MultiOp (euclideanBundle n deg) q) :=
    funext fun v => by
      have h1 : compositeFamily (fun _ => 0) Q q v = 0 :=
        sum_eq_zero fun p _ => sum_eq_zero fun π _ => rfl
      have h2 : compositeFamily P (fun _ => 0) q v = 0 :=
        sum_eq_zero fun p _ => sum_eq_zero fun π _ => hP0 _
      rw [h1, h2, smul_zero, add_zero]
      rfl
  rw [h]

/-- Composites depend only on the values on smooth arrays. -/
theorem compositeFamily_congr {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M}
    {P P' Q Q' : (k : ℕ) → MultiOp E k}
    (hP : ∀ k s, IsSmoothKernel s → P k s = P' k s) (hQ : ∀ k s, IsSmoothKernel s → Q k s = Q' k s)
    (hQ' : ∀ k, IsInsertion e (Q k)) {q : ℕ} {s : Kernel E q} (hs : IsSmoothKernel s) :
    compositeFamily P Q q s = compositeFamily P' Q' q s :=
  sum_congr rfl fun p _ => sum_congr rfl fun π _ => by
    have h := (hs.castKernel (mem_antidiagonal.1 p.2).symm).reindex π
    rw [hP _ _ ((hQ' _).isSmoothKernel_applyFirst h)]
    exact congrArg _ (funext fun y => funext fun γ =>
      congrFun (congrFun (hQ _ _ (h.firstSlice _ _)) _) _)

/-- Operators that are linear over `Λ[θ]` commute with a derivative if they do so before. -/
theorem compositeFamily_superOp_partialFamily (hd : d = 1 ∨ d = -1) (hP : ∀ k, IsInsertion e (P k))
    (hPD : ∀ k, IsPolyDifferentialOperator (P k)) (v : EuclideanSpace ℝ (Fin n)) (q : ℕ)
    (h : ∀ s, IsSmoothKernel s →
      compositeFamily P (partialFamily v) q s = compositeFamily (partialFamily v) P q s)
    {s : Kernel (euclideanBundle n (superDegree deg d)) q} (hs : IsSmoothKernel s) :
    compositeFamily (fun k => superOp e (P k) 0) (partialFamily v) q s =
      compositeFamily (partialFamily v) (fun k => superOp e (P k) 0) q s := by
  have hv : ∀ k, IsInsertion 0 (partialFamily v k : MultiOp (euclideanBundle n deg) k) :=
    isInsertion_partialFamily v fun _ => rfl
  have hX : ∀ k, IsInsertion e (superOp (d := d) e (P k) 0) := fun k =>
    isInsertion_superOp hd (hP k) (isInsertion_zero _ k) (hPD k) isPolyDifferentialOperator_zero
  rw [compositeFamily_congr (fun _ _ _ => rfl) (fun k s hs => (superOp_partialFamily v k hs).symm)
      (isInsertion_partialFamily v fun _ => rfl) hs,
    compositeFamily_congr (fun k s hs => (superOp_partialFamily v k hs).symm) (fun _ _ _ => rfl)
      hX hs, compositeFamily_superOp_zero hd hP hv q hs, compositeFamily_superOp_zero hd hv hP q hs,
    add_zero, zero_add]
  funext x
  simp only [superOp, h _ hs.constCoeff, h _ hs.thetaCoeff]

/-- The derivative is polydifferential. -/
theorem isPolyDifferentialOperator_partialFamily {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
    (v : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    IsPolyDifferentialOperator (partialFamily v k : MultiOp E k) := by
  rcases eq_or_ne k 1 with rfl | hk
  · exact isPolyDifferentialOperator_partialFamily_one v
  · rw [partialFamily_of_ne v hk]
    exact isPolyDifferentialOperator_zero

/-- The derivative in the direction zero. -/
theorem partialFamily_zero {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    (partialFamily 0 k : MultiOp E k) = 0 := by
  rcases eq_or_ne k 1 with rfl | hk
  · funext s x a
    simp [partialFamily, FurtherNotions.PolyDifferential.slotDeriv]
  · exact partialFamily_of_ne 0 hk

/-- The derivative in the opposite direction. -/
theorem partialFamily_neg {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
    (v : EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : Kernel E k) :
    partialFamily (-v) k s = -partialFamily v k s := by
  rcases eq_or_ne k 1 with rfl | hk
  · funext x a
    simp [partialFamily, FurtherNotions.PolyDifferential.slotDeriv, Pi.single_neg]
  · rw [partialFamily_of_ne _ hk, partialFamily_of_ne _ hk]
    exact neg_zero.symm

end Derivative

theorem joinPoint_zero_zero {n : ℕ} : joinPoint (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext i
  induction i using Fin.lastCases <;> simp [joinPoint]

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {e f : ℤ} {r r' : ℝ}
  {P Q : (k : ℕ) → MultiOp E k}

/-- The operators `P` in the levels of the last coordinate `t`, together with `r θ ∂_t`, on fields
with values in `Λ[ε, θ]`. -/
def lineOp (e : ℤ) (r : ℝ) (P : (k : ℕ) → MultiOp E k) (k : ℕ) :
    MultiOp (euclideanBundle (n + 1) (superDegree (superDegree E.degree (-1)) 1)) k :=
  superOp e (superOp e (fibreOp (P k)) 0) (partialFamily (joinPoint 0 r) k)

/-- **Anticommutators of operators of odd degree** are taken in the levels. -/
theorem compositeFamily_lineOp_add (he : Odd e) (hf : Odd f) (hP : ∀ k, IsInsertion e (P k))
    (hQ : ∀ k, IsInsertion f (Q k)) (hPD : ∀ k, IsPolyDifferentialOperator (P k))
    (hQD : ∀ k, IsPolyDifferentialOperator (Q k)) (q : ℕ)
    {s : Kernel (euclideanBundle (n + 1) (superDegree (superDegree E.degree (-1)) 1)) q}
    (hs : IsSmoothKernel s) :
    compositeFamily (lineOp e r P) (lineOp f r' Q) q s +
        compositeFamily (lineOp f r' Q) (lineOp e r P) q s =
      superOp (e + f) (superOp (e + f)
        (fibreOp fun v => compositeFamily P Q q v + compositeFamily Q P q v) 0) 0 s := by
  let X : (k : ℕ) → MultiOp (euclideanBundle (n + 1) (superDegree E.degree (-1))) k := fun k =>
    superOp e (fibreOp (P k)) 0
  let Y : (k : ℕ) → MultiOp (euclideanBundle (n + 1) (superDegree E.degree (-1))) k := fun k =>
    superOp f (fibreOp (Q k)) 0
  have hX : ∀ k, IsInsertion e (X k) := fun k => isInsertion_superOp (.inr rfl)
    ((hP k).fibreOp (hPD k)) (isInsertion_zero _ k) (hPD k).fibreOp isPolyDifferentialOperator_zero
  have hY : ∀ k, IsInsertion f (Y k) := fun k => isInsertion_superOp (.inr rfl)
    ((hQ k).fibreOp (hQD k)) (isInsertion_zero _ k) (hQD k).fibreOp isPolyDifferentialOperator_zero
  have hv : ∀ r k, IsInsertion 0 (partialFamily (joinPoint 0 r) k :
      MultiOp (euclideanBundle (n + 1) (superDegree E.degree (-1))) k) := fun r =>
    isInsertion_partialFamily _ fun _ => rfl
  have hcomp : ∀ {e f : ℤ} {P Q : (k : ℕ) → MultiOp E k}, (∀ k, IsInsertion e (P k)) →
      (∀ k, IsInsertion f (Q k)) → (∀ k, IsPolyDifferentialOperator (P k)) →
        (∀ k, IsPolyDifferentialOperator (Q k)) →
          ∀ w : Kernel (euclideanBundle (n + 1) (superDegree E.degree (-1))) q, IsSmoothKernel w →
            compositeFamily (fun k => superOp e (fibreOp (P k)) 0)
              (fun k => superOp f (fibreOp (Q k)) 0) q w =
                superOp (e + f) (fibreOp (compositeFamily P Q q)) 0 w :=
    fun {e f P Q} hP hQ hPD hQD w hw => by
      rw [compositeFamily_superOp_zero (.inr rfl) (fun k => (hP k).fibreOp (hPD k))
        (fun k => (hQ k).fibreOp (hQD k)) q hw, funext (compositeFamily_fibreOp P Q q)]
  have hcomm : ∀ {e : ℤ} {P : (k : ℕ) → MultiOp E k}, (∀ k, IsInsertion e (P k)) →
      (∀ k, IsPolyDifferentialOperator (P k)) → ∀ (r : ℝ)
        (w : Kernel (euclideanBundle (n + 1) (superDegree E.degree (-1))) q), IsSmoothKernel w →
          compositeFamily (fun k => superOp e (fibreOp (P k)) 0)
              (partialFamily (joinPoint 0 r)) q w =
            compositeFamily (partialFamily (joinPoint 0 r))
              (fun k => superOp e (fibreOp (P k)) 0) q w :=
    fun hP hPD r w hw => compositeFamily_superOp_partialFamily (.inr rfl)
      (fun k => (hP k).fibreOp (hPD k)) (fun k => (hPD k).fibreOp) _ q
        (fun s hs => compositeFamily_fibreOp_partialFamily hP hPD r hs) hw
  have h1 := compositeFamily_superOp (R := partialFamily (joinPoint 0 r)) (.inl rfl) hX hY
    (hv r') hs
  have h2 := compositeFamily_superOp (R := partialFamily (joinPoint 0 r')) (.inl rfl) hY hX
    (hv r) hs
  refine (congrArg₂ (· + ·) h1 h2).trans (funext fun x => funext fun c => ?_)
  rcases exists_castAdd_or_natAdd c with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp only [Pi.add_apply, superOp_castAdd, X, Y, hcomp hP hQ hPD hQD _ hs.constCoeff,
      hcomp hQ hP hQD hPD _ hs.constCoeff, add_comm f e]
    exact superOp_add _ _ _ _ _ _
  · simp only [Pi.add_apply, superOp_natAdd, X, Y, hcomp hP hQ hPD hQD _ hs.thetaCoeff,
      hcomp hQ hP hQD hPD _ hs.thetaCoeff, hcomm hP hPD _ _ hs.constCoeff,
      hcomm hQ hQD _ _ hs.constCoeff, he.neg_one_zpow, hf.neg_one_zpow, add_comm f e]
    refine Eq.trans ?_ (congrArg (fun z => (-1 : ℝ) ^ (e + f) * z + 0) (superOp_add (e + f)
      (fibreOp (compositeFamily P Q q)) (fibreOp (compositeFamily Q P q)) _ x a))
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The operators are polydifferential. -/
theorem isPolyDifferentialOperator_lineOp (hPD : ∀ k, IsPolyDifferentialOperator (P k)) (k : ℕ) :
    IsPolyDifferentialOperator (lineOp e r P k) :=
  isPolyDifferentialOperator_superOp e
    (isPolyDifferentialOperator_superOp e (hPD k).fibreOp isPolyDifferentialOperator_zero)
      (isPolyDifferentialOperator_partialFamily _ k)

/-- **The operators keep their degree**, where `θ ∂_t` has it or does not occur. -/
theorem isInsertion_lineOp (her : e = 1 ∨ r = 0) (hP : ∀ k, IsInsertion e (P k))
    (hPD : ∀ k, IsPolyDifferentialOperator (P k)) (k : ℕ) : IsInsertion e (lineOp e r P k) := by
  refine isInsertion_superOp (.inl rfl) (isInsertion_superOp (.inr rfl) ((hP k).fibreOp (hPD k))
    (isInsertion_zero _ k) (hPD k).fibreOp isPolyDifferentialOperator_zero) ?_
      (isPolyDifferentialOperator_superOp e (hPD k).fibreOp isPolyDifferentialOperator_zero)
        (isPolyDifferentialOperator_partialFamily _ k)
  rcases her with rfl | rfl
  · exact isInsertion_partialFamily _ (fun _ => rfl) k
  · rw [joinPoint_zero_zero, partialFamily_zero]
    exact isInsertion_zero _ k

/-- **The anticommutator with the derivative** `∂/∂θ`. -/
theorem compositeFamily_lineOp_oddDerivative (he : Odd e) (hP : ∀ k, IsInsertion e (P k))
    (hPD : ∀ k, IsPolyDifferentialOperator (P k)) (q : ℕ)
    {s : Kernel (euclideanBundle (n + 1) (superDegree (superDegree E.degree (-1)) 1)) q}
    (hs : IsSmoothKernel s) :
    compositeFamily (lineOp e r P) oddDerivative q s +
      compositeFamily oddDerivative (lineOp e r P) q s = partialFamily (joinPoint 0 r) q s :=
  (compositeFamily_oddDerivative (.inl rfl) he (fun k => isInsertion_superOp (.inr rfl)
    ((hP k).fibreOp (hPD k)) (isInsertion_zero _ k) (hPD k).fibreOp
      isPolyDifferentialOperator_zero) (isInsertion_partialFamily _ fun _ => rfl) q hs).trans
        (superOp_partialFamily _ q hs)

end BVTheory
