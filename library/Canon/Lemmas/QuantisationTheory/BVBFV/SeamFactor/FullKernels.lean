/-
Kernels cut out of forms of every degree.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Expansion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.SlotKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.KernelExpansion

/-!
# Kernels cut out of full forms

The kernels of a dependence on seam fields for all degrees of the fields are the parts of one
complex form in each total degree, with the sign of the degrees of the fields.  Of the products
of two such families only the signed sums over the degrees are products of the whole forms.

## Main definitions

* `QuantisationTheory.BVBFV.fullPair`: the whole form of one degree.
* `QuantisationTheory.BVBFV.fullKernelB`, `QuantisationTheory.BVBFV.fullKernelA`: its parts.

## Main results

* `QuantisationTheory.BVBFV.sum_kernelProduct_fullKernel`
* `QuantisationTheory.BVBFV.sum_kernelProduct_slotKernel`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- The sign of the parity of an integer, a real number. -/
def realSign (a : ℤ) : ℝ :=
  ((a.negOnePow : ℤˣ) : ℤ)

/-- It is the sign of the parity. -/
theorem ofReal_realSign (a : ℤ) : ((realSign a : ℝ) : ℂ) = signParity a := by
  simp [realSign, signParity]

/-- The exponent of the sign of the degrees of fields of one letter. -/
def pairExponent {k : ℕ} (n : ℕ) (inA : Bool) (u : Fin k → ℕ) : ℤ :=
  ∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y),
    (u x : ℤ) * (compositeDegree n inA 1 - (u y : ℤ))

/-- The sign of the degrees of fields of one letter. -/
theorem degreePairSign_eq {k : ℕ} (n : ℕ) (inA : Bool) (u : Fin k → ℕ) :
    degreePairSign n inA u = signParity (pairExponent n inA u) :=
  rfl

variable {n k p : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

variable (G) in
/-- The kernel of the degrees `deg` cut out of full forms, times a real number. -/
def blockKernel (A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) (c : ℝ)
    (deg : Fin k → ℕ) : SeamKernel G k :=
  ⟨∑ j, deg j, fun y => c • blockPart deg (A false _ y), fun y => c • blockPart deg (A true _ y)⟩

variable (G) in
/-- The whole complex form of degree `D` of full forms. -/
def fullPair (A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) (D : ℕ) :
    SeamKernel G k :=
  ⟨D, A false D, A true D⟩

variable (G) in
/-- The kernel of fields of degrees `q` on the seam of the first piece, of full forms. -/
def fullKernelB (A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (q : Fin k → Fin (n + 1)) : SeamKernel G k :=
  blockKernel G A (realSign (pairExponent n false fun j => (q j : ℕ))) fun j => n - (q j : ℕ)

variable (G) in
/-- The kernel paired with fields of degrees `q` on the seam of the second piece, of full forms. -/
def fullKernelA (A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (q : Fin k → Fin (n + 1)) : SeamKernel G k :=
  blockKernel G A (realSign (pairExponent n true fun j => n - (q j : ℕ))) fun j => (q j : ℕ)

variable {A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ}

/-- The parts are homogeneous in the blocks. -/
theorem isBlockHomogeneous_blockKernel (c : ℝ) (deg : Fin k → ℕ) :
    IsBlockHomogeneous G (blockKernel G A c deg) deg := fun y s w =>
  ⟨(congrArg (c * ·) (blockPart_scale deg (A false _ y) s w)).trans (mul_left_comm _ _ _),
    (congrArg (c * ·) (blockPart_scale deg (A true _ y) s w)).trans (mul_left_comm _ _ _)⟩

/-- The parts of zero vanish. -/
theorem blockPart_zero {D : ℕ} (deg : Fin k → ℕ) :
    blockPart deg (0 : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) = 0 :=
  ContinuousAlternatingMap.ext fun v => by simp [blockPart_apply]

/-- **Against fields of complementary degrees a part is the whole form.** -/
theorem kernelIntegrand_blockKernel {u deg : Fin k → ℕ} (h : ∀ j, u j + deg j = n) (c : ℝ)
    {D : ℕ} (hD : ∑ j, deg j = D)
    (θ : ∀ j, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (u j)]→L[ℝ] ℝ) :
    kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y)
        (blockKernel G A c deg) = fun x y w => (c : ℂ) *
      kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y)
        (fullPair G A D) x y w := by
  subst hD
  funext x y w
  have hb : ∀ b : Bool, wedgeValue ((List.ofFn fun j => seamFactor G (θ j) j y) ++
      [(⟨∑ j, deg j, c • blockPart deg (A b _ y)⟩ : HomForm (PowerVector n k))])
        (fun a => (w a).2) = c * wedgeValue ((List.ofFn fun j => seamFactor G (θ j) j y) ++
          [⟨∑ j, deg j, A b _ y⟩]) fun a => (w a).2 := fun b => by
    rw [wedgeValue_smul _ [] c]
    exact congrArg (c * ·) (wedgeValue_front_blockPart h (fun j => θ j (y j)) (A b _ y) _)
  simp only [kernelIntegrand, blockKernel, fullPair, hb]
  push_cast
  ring

/-- A product with a multiple of a kernel. -/
theorem kernelIntegrand_smul {D : ℕ} (fs : (Fin k → G.S) → List (HomForm (PowerVector n k)))
    (c : ℝ) (a b : (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) (x : Fin 0 → P.M)
    (y : Fin k → G.S) (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelIntegrand G fs ⟨D, fun y => c • a y, fun y => c • b y⟩ x y w =
      (c : ℂ) * kernelIntegrand G fs ⟨D, a, b⟩ x y w := by
  simp only [kernelIntegrand, wedgeValue_smul _ [] c]
  push_cast
  ring

/-- A product of a kernel with a multiple of a kernel. -/
theorem kernelProduct_smul {D : ℕ} (κ : SeamKernel G k) (c : ℝ)
    (a b : (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    kernelProduct G κ ⟨D, fun y => c • a y, fun y => c • b y⟩ = fun x y w =>
      (c : ℂ) * kernelProduct G κ ⟨D, a, b⟩ x y w := by
  funext x y w
  simp only [kernelProduct, kernelIntegrand_smul]
  ring

/-- Weighted sums of integrable integrands. -/
theorem configurationIntegral_weightedSum {J : Type*} (S : Finset J) (c : J → ℂ)
    (F : J → (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ)
    (hF : ∀ j ∈ S, IsConfigurationIntegrable P.orientation G.seamOrientation (F j)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (fun x y w => ∑ j ∈ S, c j * F j x y w) ∧
      configurationIntegral P.orientation G.seamOrientation
          (fun x y w => ∑ j ∈ S, c j * F j x y w) =
        ∑ j ∈ S, c j * configurationIntegral P.orientation G.seamOrientation (F j) := by
  have hc : ∀ j ∈ S, IsConfigurationIntegrable P.orientation G.seamOrientation
      (fun x y w => c j * F j x y w) := fun j hj => by
    have h := hF j hj
    first
      | exact h.const_mul (c j)
      | exact h.mul_left (c j)
      | exact (h.const_mul (c j)).congr (Filter.Eventually.of_forall fun u => by
          simp only [configurationIntegrand]; ring)
      | exact ⟨fun e e' => ((h.1 e e').const_mul (c j)).congr
          (Filter.Eventually.of_forall fun u => by simp only [configurationIntegrand]; ring)⟩
      | (rcases h with ⟨h1, h2⟩
         refine ⟨?_, ?_⟩)
  obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := P.orientation)
    (oN := G.seamOrientation) S (fun j x y w => c j * F j x y w) hc
  exact ⟨h1, h2.trans (Finset.sum_congr rfl fun j _ => configurationIntegral_mul_left _ _ _ _)⟩

/-- The product of two parts. -/
theorem kernelProduct_blockKernel
    {M : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ} (c c' : ℝ)
    {deg deg' : Fin k → ℕ} {D D' : ℕ} (hD : ∑ j, deg j = D) (hD' : ∑ j, deg' j = D')
    (x : Fin 0 → P.M) (y : Fin k → G.S)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelProduct G (blockKernel G A c deg) (blockKernel G M c' deg') x y w = (c : ℂ) * c' *
      kernelProduct G ⟨D, fun y => blockPart deg (A false D y), fun y => blockPart deg (A true D y)⟩
        ⟨D', fun y => blockPart deg' (M false D' y), fun y => blockPart deg' (M true D' y)⟩
        x y w := by
  subst hD hD'
  have hb : ∀ b b' : Bool, wedgeValue
      [(⟨∑ j, deg j, c • blockPart deg (A b _ y)⟩ : HomForm (PowerVector n k)),
        ⟨∑ j, deg' j, c' • blockPart deg' (M b' _ y)⟩] (fun a => (w a).2) =
      c * (c' * wedgeValue [(⟨∑ j, deg j, blockPart deg (A b _ y)⟩ : HomForm (PowerVector n k)),
        ⟨∑ j, deg' j, blockPart deg' (M b' _ y)⟩] fun a => (w a).2) := fun b b' => by
    refine (wedgeValue_smul [] [_] c _ _).trans (congrArg (c * ·) ?_)
    exact wedgeValue_smul [_] [] c' _ _
  simp only [kernelProduct, kernelIntegrand, blockKernel, List.cons_append, List.nil_append, hb]
  push_cast
  ring

/-- **The signed sum of the products of the parts is made of the products of the whole forms.** -/
theorem sum_kernelProduct_fullKernel
    {M : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ}
    (z : (Fin k → Fin (n + 1)) → ℂ) (C : ℕ → ℂ)
    (hC : ∀ q : Fin k → Fin (n + 1), z q * signParity (pairExponent n false fun j => (q j : ℕ)) *
      signParity (pairExponent n true fun j => n - (q j : ℕ)) = C (∑ j, (q j : ℕ)))
    (x : Fin 0 → P.M) (y : Fin k → G.S)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    ∑ q, z q * kernelProduct G (fullKernelB G A q) (fullKernelA G M q) x y w =
      ∑ s ∈ Finset.range (k * n + 1),
        C s * kernelProduct G (fullPair G A (k * n - s)) (fullPair G M s) x y w := by
  have hle : ∀ q : Fin k → Fin (n + 1), ∀ j, (q j : ℕ) ≤ n := fun q j => Nat.le_of_lt_succ (q j).2
  have hsum : ∀ q : Fin k → Fin (n + 1),
      (∑ j, (n - (q j : ℕ))) = k * n - ∑ j, (q j : ℕ) := fun q => by
    have h : (∑ j, (n - (q j : ℕ))) + ∑ j, (q j : ℕ) = k * n := by
      rw [← Finset.sum_add_distrib]
      simp [Nat.sub_add_cancel (hle q _)]
    omega
  have hmem : ∀ q ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))),
      (∑ j, (q j : ℕ)) ∈ Finset.range (k * n + 1) := fun q _ => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.sum_le_sum fun j _ => hle q j).trans (by simp)
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  refine Finset.sum_congr rfl fun s _ => ?_
  set W : (Fin k → Fin (n + 1)) → ℂ := fun q => kernelProduct G
    ⟨k * n - s, fun y => blockPart (fun j => n - (q j : ℕ)) (A false _ y),
      fun y => blockPart (fun j => n - (q j : ℕ)) (A true _ y)⟩
    ⟨s, fun y => blockPart (fun j => (q j : ℕ)) (M false s y),
      fun y => blockPart (fun j => (q j : ℕ)) (M true s y)⟩ x y w with hW
  rw [Finset.sum_congr rfl (g := fun q => C s * W q) fun q hq => ?_]
  swap
  · obtain rfl := (Finset.mem_filter.1 hq).2
    rw [← hC q, fullKernelB, fullKernelA, kernelProduct_blockKernel _ _ (hsum q) rfl x y w,
      ofReal_realSign, ofReal_realSign]
    ring
  rw [Finset.sum_filter_of_ne (p := fun q : Fin k → Fin (n + 1) => ∑ j, (q j : ℕ) = s)
    fun q _ hne => by_contra fun h => hne ?_, ← Finset.mul_sum]
  swap
  · simp only [hW, kernelProduct, kernelIntegrand, List.cons_append, List.nil_append,
      blockPart_eq_zero_of_sum_ne (deg := fun j => (q j : ℕ)) (D := s) (fun h' => h h'.symm)]
    rw [wedgeValue_eq_zero_of_mem (q := s) (l := [_, ⟨s, 0⟩]) (by simp),
      wedgeValue_eq_zero_of_mem (q := s) (l := [_, ⟨s, 0⟩]) (by simp)]
    simp
  refine congrArg (C s * ·) ?_
  simp only [hW, kernelProduct, kernelIntegrand, fullPair, List.cons_append, List.nil_append,
    ← wedgeValue_pair_blockPart (A false (k * n - s) y), ← wedgeValue_pair_blockPart (A true (k * n - s) y)]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

section Slot

/-- A homogeneous form on the other points is homogeneous. -/
theorem isBlockForm_slotRest {D : ℕ} {deg : Fin k → ℕ} {a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ}
    (ha : IsBlockForm deg (⟨D, a⟩ : HomForm (PowerVector n k))) (r : Fin (k + 1)) :
    IsBlockForm (Fin.insertNth r 0 deg)
      (⟨D, a.compContinuousLinearMap (slotRest r)⟩ : HomForm (PowerVector n (k + 1))) := fun c => by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := congrArg (fun f : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ => f fun i => slotRest r (v i))
    (ha (c ∘ r.succAbove))
  rw [Fin.prod_univ_succAbove _ r]
  simpa [slotRest, blockScale, comp_def] using h

/-- **A product with a form at one point is the sum over the degrees of the products of the
parts.** -/
theorem wedgeValue_slot_blockPart {D D₂ : ℕ}
    (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) (χ : EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ)
    (m : PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ) (r : Fin (k + 1))
    (w : Fin (0 * (n + 1) + (k + 1) * n) → PowerVector n (k + 1)) :
    wedgeValue [(⟨D, a.compContinuousLinearMap (slotRest r)⟩ : HomForm (PowerVector n (k + 1))),
        ⟨p, χ.compContinuousLinearMap (ContinuousLinearMap.proj r)⟩, ⟨D₂, m⟩] w =
      ∑ q : Fin (k + 1) → Fin (n + 1), if (q r : ℕ) + p = n then
        wedgeValue [(⟨D, (blockPart (fun j => n - (q (r.succAbove j) : ℕ)) a).compContinuousLinearMap
            (slotRest r)⟩ : HomForm (PowerVector n (k + 1))),
          ⟨p, χ.compContinuousLinearMap (ContinuousLinearMap.proj r)⟩,
          ⟨D₂, blockPart (fun j => (q j : ℕ)) m⟩] w else 0 := by
  classical
  set X : HomForm (PowerVector n (k + 1)) :=
    ⟨p, χ.compContinuousLinearMap (ContinuousLinearMap.proj r)⟩
  set f : (Fin k → ℕ) × (Fin (k + 1) → ℕ) → ℝ := fun d => wedgeValue
    [(⟨D, (blockPart d.1 a).compContinuousLinearMap (slotRest r)⟩ :
      HomForm (PowerVector n (k + 1))), X, ⟨D₂, blockPart d.2 m⟩] w with hf
  have hlhs : wedgeValue [(⟨D, a.compContinuousLinearMap (slotRest r)⟩ :
      HomForm (PowerVector n (k + 1))), X, ⟨D₂, m⟩] w =
      ∑ d ∈ blockDegrees k D ×ˢ blockDegrees (k + 1) D₂, f d := by
    rw [Finset.sum_product]
    have ha : a.compContinuousLinearMap (slotRest r) =
        ∑ d ∈ blockDegrees k D, (blockPart d a).compContinuousLinearMap (slotRest r) := by
      conv_lhs => rw [← sum_blockPart a]
      exact ContinuousAlternatingMap.ext fun v => by simp
    rw [ha]
    conv_lhs => rw [← sum_blockPart m]
    refine (wedgeValue_sum [] _ _ _ w).trans (Finset.sum_congr rfl fun d _ => ?_)
    exact wedgeValue_sum [(⟨D, (blockPart d a).compContinuousLinearMap (slotRest r)⟩ :
      HomForm (PowerVector n (k + 1))), X] [] _ _ w
  have hsupp : ∀ d, f d ≠ 0 → (∀ j, d.1 j + d.2 (r.succAbove j) = n) ∧ d.2 r + p = n ∧
      d ∈ blockDegrees k D ×ˢ blockDegrees (k + 1) D₂ := by
    intro d hd
    have hdeg : ∀ s, Fin.insertNth (α := fun _ => ℕ) r 0 d.1 s + ((Pi.single r p : Fin (k + 1) → ℕ) + d.2) s = n := by
      intro s
      refine by_contra fun hs => hd ?_
      have h := wedgeValue_eq_zero_of_blockForms [some true, some false, none]
        (fun o => match o with
          | some true => (⟨D, (blockPart d.1 a).compContinuousLinearMap (slotRest r)⟩ :
              HomForm (PowerVector n (k + 1)))
          | some false => X
          | none => ⟨D₂, blockPart d.2 m⟩)
        (fun o => match o with
          | some true => Fin.insertNth (α := fun _ => ℕ) r 0 d.1
          | some false => Pi.single r p
          | none => d.2)
        (fun o _ => by
          rcases o with _ | _ | _
          · exact isBlockForm_blockPart _ _
          · exact isBlockForm_proj _ _
          · exact isBlockForm_slotRest (isBlockForm_blockPart _ _) r) (r := s)
        (by simpa using hs) w
      simpa [hf] using h
    refine ⟨fun j => ?_, ?_, Finset.mem_product.2 ⟨by_contra fun h => hd ?_, by_contra fun h => hd ?_⟩⟩
    · simpa [Pi.single_eq_of_ne (Fin.succAbove_ne r j)] using hdeg (r.succAbove j)
    · simpa [add_comm] using hdeg r
    · exact wedgeValue_eq_zero_of_mem (q := D) (by
        simp [blockPart_eq_zero_of_notMem h, show (0 : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ
          ).compContinuousLinearMap (slotRest (n := n) r) = 0 from
            ContinuousAlternatingMap.ext fun _ => rfl]) w
    · exact wedgeValue_eq_zero_of_mem (q := D₂) (by simp [blockPart_eq_zero_of_notMem h]) w
  set φ : (Fin (k + 1) → Fin (n + 1)) ↪ (Fin k → ℕ) × (Fin (k + 1) → ℕ) :=
    ⟨fun q => (fun j => n - (q (r.succAbove j) : ℕ), fun j => (q j : ℕ)),
      fun q q' h => funext fun j => Fin.ext (congrFun (congrArg Prod.snd h) j)⟩
  rw [hlhs, ← Finset.sum_filter]
  refine Eq.trans ?_ (Finset.sum_map (Finset.univ.filter
    (fun q : Fin (k + 1) → Fin (n + 1) => (q r : ℕ) + p = n)) φ f)
  refine Finset.sum_congr_of_eq_on_inter (fun d _ hd => ?_) (fun d _ hd => ?_) fun d _ _ => rfl
  · refine by_contra fun h => hd (Finset.mem_map.2 ?_)
    obtain ⟨h1, h2, -⟩ := hsupp d h
    have hle : ∀ s, d.2 s ≤ n := fun s => by
      induction s using Fin.succAboveCases r with
      | x => omega
      | p j => have := h1 j; omega
    refine ⟨fun s => ⟨d.2 s, Nat.lt_succ_of_le (hle s)⟩, by simp [h2], Prod.ext ?_ rfl⟩
    funext j
    show n - d.2 (r.succAbove j) = d.1 j
    have := h1 j
    omega
  · exact by_contra fun h => hd (hsupp d h).2.2

/-- **The signed sum of the products of parts with a slot added is made of the products of the
whole forms.** -/
theorem sum_kernelProduct_slotKernel
    (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ) (r : Fin (k + 1))
    {M : Bool → ∀ D, (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D]→L[ℝ] ℝ}
    (z : (Fin (k + 1) → Fin (n + 1)) → ℂ) (a b : (Fin (k + 1) → Fin (n + 1)) → ℝ) (C : ℕ → ℂ)
    (hC : ∀ q : Fin (k + 1) → Fin (n + 1), (q r : ℕ) + p = n →
      z q * a q * b q = C (∑ j, (q (r.succAbove j) : ℕ)))
    (x : Fin 0 → P.M) (y : Fin (k + 1) → G.S)
    (w : Fin (0 * (n + 1) + (k + 1) * n) → ConfigurationVector n 0 (k + 1)) :
    (∑ q : Fin (k + 1) → Fin (n + 1), if (q r : ℕ) + p = n then z q *
        kernelProduct G (slotKernel χ
            (blockKernel G A (a q) fun j => n - (q (r.succAbove j) : ℕ)) r)
          (blockKernel G M (b q) fun j => (q j : ℕ)) x y w else 0) =
      ∑ s ∈ Finset.range (k * n + 1), C s *
        kernelProduct G (slotKernel χ (fullPair G A (k * n - s)) r)
          (fullPair G M (n - p + s)) x y w := by
  classical
  have hle : ∀ q : Fin (k + 1) → Fin (n + 1), ∀ j, (q j : ℕ) ≤ n :=
    fun q j => Nat.le_of_lt_succ (q j).2
  have hsum : ∀ q : Fin (k + 1) → Fin (n + 1), (∑ j, (n - (q (r.succAbove j) : ℕ))) =
      k * n - ∑ j, (q (r.succAbove j) : ℕ) := fun q => by
    have h : (∑ j, (n - (q (r.succAbove j) : ℕ))) + ∑ j, (q (r.succAbove j) : ℕ) = k * n := by
      rw [← Finset.sum_add_distrib]
      simp [Nat.sub_add_cancel (hle q _)]
    omega
  have hmem : ∀ q ∈ Finset.univ.filter
      (fun q : Fin (k + 1) → Fin (n + 1) => (q r : ℕ) + p = n),
      (∑ j, (q (r.succAbove j) : ℕ)) ∈ Finset.range (k * n + 1) := fun q _ => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.sum_le_sum fun j _ => hle q _).trans (by simp)
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmem]
  refine Finset.sum_congr rfl fun s _ => ?_
  set D := k * n - s
  set D₂ := n - p + s
  set T : Bool → Bool → (Fin (k + 1) → Fin (n + 1)) → ℝ := fun i i' q => wedgeValue
    [(⟨D, (blockPart (fun j => n - (q (r.succAbove j) : ℕ))
        (A i D (y ∘ r.succAbove))).compContinuousLinearMap (slotRest r)⟩ :
        HomForm (PowerVector n (k + 1))),
      ⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
        χ (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩,
      ⟨D₂, blockPart (fun j => (q j : ℕ)) (M i' D₂ y)⟩] (fun l => (w l).2) with hT
  set W : (Fin (k + 1) → Fin (n + 1)) → ℂ := fun q => (-1 : ℂ) ^ (p * D) *
    ((T false false q : ℂ) + Complex.I * T false true q +
      Complex.I * ((T true false q : ℂ) + Complex.I * T true true q)) with hW
  rw [Finset.sum_congr rfl (g := fun q => C s * W q) fun q hq => ?_]
  swap
  · obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    rw [← hq2, ← hC q (Finset.mem_filter.1 hq1).2]
    have hD : (∑ j, (n - (q (r.succAbove j) : ℕ))) = D := by rw [hsum, hq2]
    have hD₂ : ∑ j, (q j : ℕ) = D₂ := by
      rw [Fin.sum_univ_succAbove _ r, hq2]
      have := (Finset.mem_filter.1 hq1).2
      omega
    have key : kernelProduct G (slotKernel χ
          (blockKernel G A (a q) fun j => n - (q (r.succAbove j) : ℕ)) r)
        (blockKernel G M (b q) fun j => (q j : ℕ)) x y w = (a q : ℂ) * b q * W q := by
      rw [kernelProduct_slotKernel]
      simp only [hW, hT, slotIntegrand, slotForms, blockKernel, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, HomForm.comp]
      generalize ∑ j, (n - (q (r.succAbove j) : ℕ)) = D' at hD ⊢
      generalize ∑ j, (q j : ℕ) = D'' at hD₂ ⊢
      subst hD hD₂
      have hlin : ∀ i i' : Bool, wedgeValue
          [(⟨D, (a q • blockPart (fun j => n - (q (r.succAbove j) : ℕ))
              (A i D (y ∘ r.succAbove))).compContinuousLinearMap (slotRest r)⟩ :
              HomForm (PowerVector n (k + 1))),
            ⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
              χ (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩,
            ⟨D₂, b q • blockPart (fun j => (q j : ℕ)) (M i' D₂ y)⟩] (fun l => (w l).2) =
          a q * (b q * T i i' q) := fun i i' => by
        rw [show (a q • blockPart (fun j => n - (q (r.succAbove j) : ℕ))
            (A i D (y ∘ r.succAbove))).compContinuousLinearMap (slotRest (n := n) r) =
          a q • (blockPart (fun j => n - (q (r.succAbove j) : ℕ))
            (A i D (y ∘ r.succAbove))).compContinuousLinearMap (slotRest (n := n) r) from
              ContinuousAlternatingMap.ext fun _ => rfl]
        refine (wedgeValue_smul [] [_, _] (a q) _ _).trans (congrArg (a q * ·) ?_)
        exact wedgeValue_smul [_, _] [] (b q) _ _
      simp only [hlin]
      push_cast
      ring
    rw [key]
    ring
  rw [← Finset.mul_sum]
  refine congrArg (C s * ·) ?_
  have hexp : ∀ i i' : Bool, slotIntegrand χ (M i' D₂) r (fun y => [⟨D, A i D y⟩]) x y w =
      ((∑ q, if (q r : ℕ) + p = n then T i i' q else 0 : ℝ) : ℂ) := fun i i' =>
    congrArg Complex.ofReal (wedgeValue_slot_blockPart (A i D (y ∘ r.succAbove))
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from χ (y r)) (M i' D₂ y) r _)
  rw [kernelProduct_slotKernel]
  simp only [fullPair, hexp]
  rw [Finset.filter_filter, hW]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr_of_eq_on_inter (fun q hq hq' => absurd (Finset.mem_univ q) hq')
    (fun q _ hq => ?_) fun q hq _ => ?_
  · by_cases hr : (q r : ℕ) + p = n
    swap
    · simp [hr]
    have hs : ∑ j, (q (r.succAbove j) : ℕ) ≠ s := fun h => hq (by simp [hr, h])
    have h0 : ∀ i : Bool, blockPart (fun j => (q j : ℕ)) (M i D₂ y) = 0 := fun i => by
      refine blockPart_eq_zero_of_sum_ne ?_ _
      rw [Fin.sum_univ_succAbove _ r]
      omega
    have hT0 : ∀ i i', T i i' q = 0 := fun i i' => by
      simp only [hT]
      exact wedgeValue_eq_zero_of_mem (q := D₂) (by simp [h0]) _
    simp [hr, hT0]
  · have hr := (Finset.mem_filter.1 hq).2.1
    simp only [if_pos hr, hT]

end Slot

end QuantisationTheory.BVBFV

end
