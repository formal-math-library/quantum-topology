import Canon.Lemmas.Soergel.TwistedRing
import Mathlib.LinearAlgebra.Prod

/-!
# Chain maps and corrected homotopies

Let a map `f` commute with the variables, and let maps `P i` and `K` witness that it intertwines
the dot-sliding homotopies and the higher homotopy up to homotopy. Then it intertwines the higher
homotopies corrected for a cycle up to homotopy. The proof applies the relation of the corrected
homotopy to lower triangular operators on the product of the two modules, the cone of `f`.

## Main results

* `Soergel.exists_cycleCorrection_homotopy`.
-/

noncomputable section

namespace Soergel

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The operator `(v, w) ↦ (a v, b v + c w)`. -/
def coneEnd (a : Module.End k V) (b : V →ₗ[k] W) (c : Module.End k W) :
    Module.End k (V × W) :=
  LinearMap.prod (a ∘ₗ LinearMap.fst k V W) (b ∘ₗ LinearMap.fst k V W + c ∘ₗ LinearMap.snd k V W)

theorem coneEnd_apply (a : Module.End k V) (b : V →ₗ[k] W) (c : Module.End k W) (z : V × W) :
    coneEnd a b c z = (a z.1, b z.1 + c z.2) :=
  rfl

theorem coneEnd_mul (a a' : Module.End k V) (b b' : V →ₗ[k] W) (c c' : Module.End k W) :
    coneEnd a b c * coneEnd a' b' c' = coneEnd (a * a') (b ∘ₗ a' + c ∘ₗ b') (c * c') :=
  LinearMap.ext fun z => by simp [coneEnd_apply, add_assoc]

theorem coneEnd_add (a a' : Module.End k V) (b b' : V →ₗ[k] W) (c c' : Module.End k W) :
    coneEnd a b c + coneEnd a' b' c' = coneEnd (a + a') (b + b') (c + c') :=
  LinearMap.ext fun z => by simp [coneEnd_apply, add_add_add_comm]

theorem coneEnd_sub (a a' : Module.End k V) (b b' : V →ₗ[k] W) (c c' : Module.End k W) :
    coneEnd a b c - coneEnd a' b' c' = coneEnd (a - a') (b - b') (c - c') :=
  LinearMap.ext fun z => by simp [coneEnd_apply, add_sub_add_comm]

theorem coneEnd_sum {ι : Type*} (s : Finset ι) (a : ι → Module.End k V) (b : ι → V →ₗ[k] W)
    (c : ι → Module.End k W) :
    ∑ i ∈ s, coneEnd (a i) (b i) (c i) =
      coneEnd (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) :=
  LinearMap.ext fun z => Prod.ext (by simp [coneEnd_apply, Prod.fst_sum])
    (by simp [coneEnd_apply, Prod.snd_sum, Finset.sum_add_distrib])

theorem eq_of_coneEnd_eq {a a' : Module.End k V} {b b' : V →ₗ[k] W} {c c' : Module.End k W}
    (h : coneEnd a b c = coneEnd a' b' c') : b = b' :=
  LinearMap.ext fun v => by
    simpa [coneEnd_apply] using congrArg Prod.snd (LinearMap.congr_fun h (v, 0))

theorem coneEnd_zero_eq (a : Module.End k V) (c : Module.End k W) :
    coneEnd a 0 c = LinearMap.prodMapRingHom k V W (a, c) :=
  LinearMap.ext fun z => by simp [coneEnd_apply]

theorem hTwo_coneEnd_zero (l : ℕ) (a a' : Module.End k V) (c c' : Module.End k W) :
    hTwo l (coneEnd a 0 c) (coneEnd a' 0 c') = coneEnd (hTwo l a a') 0 (hTwo l c c') := by
  simp only [coneEnd_zero_eq, ← map_hTwo]
  exact congrArg _ (Prod.ext (map_hTwo (RingHom.fst _ _) l _ _) (map_hTwo (RingHom.snd _ _) l _ _))

theorem hThree_coneEnd_zero (l : ℕ) (a a' a'' : Module.End k V) (c c' c'' : Module.End k W) :
    hThree l (coneEnd a 0 c) (coneEnd a' 0 c') (coneEnd a'' 0 c'') =
      coneEnd (hThree l a a' a'') 0 (hThree l c c' c'') := by
  simp only [coneEnd_zero_eq, ← map_hThree]
  exact congrArg _
    (Prod.ext (map_hThree (RingHom.fst _ _) l _ _ _) (map_hThree (RingHom.snd _ _) l _ _ _))

variable {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}

/-- A map that commutes with the variables and intertwines the dot-sliding homotopies and a higher
homotopy up to homotopy intertwines the corrected homotopies up to homotopy, with the defect
`l x' r ^ (l - 1) ∑ i, P i`. -/
theorem exists_cycleCorrection_homotopy {r : ι} {l : ℕ} {x ξ : ι → Module.End k V}
    {d u : Module.End k V} {x' ξ' : ι → Module.End k W} {e u' : Module.End k W}
    (hxx : ∀ i j, Commute (x i) (x j)) (hxd : ∀ i, Commute (x i) d)
    (hxξ : ∀ i j, Commute (x i) (ξ j)) (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (σ i))
    (hdu : d * u - u * d = ∑ i, hTwo l (x i) (x (σ i)) * ξ i)
    (hxx' : ∀ i j, Commute (x' i) (x' j)) (hxd' : ∀ i, Commute (x' i) e)
    (hxξ' : ∀ i j, Commute (x' i) (ξ' j)) (hdξ' : ∀ i, e * ξ' i + ξ' i * e = x' i - x' (σ i))
    (hdu' : e * u' - u' * e = ∑ i, hTwo l (x' i) (x' (σ i)) * ξ' i)
    (hσ : ∀ i, σ.SameCycle r i) {f K : V →ₗ[k] W} {P : ι → V →ₗ[k] W}
    (hfx : ∀ i, f ∘ₗ x i = x' i ∘ₗ f)
    (hPx : ∀ i j, P i ∘ₗ x j = x' j ∘ₗ P i)
    (hP : ∀ i, ξ' i ∘ₗ f + e ∘ₗ P i = P i ∘ₗ d + f ∘ₗ ξ i)
    (hK : ∑ i, hTwo l (x' i) (x' (σ i)) ∘ₗ P i + (u' ∘ₗ f - f ∘ₗ u) = e ∘ₗ K + K ∘ₗ d) :
    ∃ Q : V →ₗ[k] W,
      (u' + cycleCorrection σ x' ξ' r l) ∘ₗ f - f ∘ₗ (u + cycleCorrection σ x ξ r l) +
        ((l : Module.End k W) * x' r ^ (l - 1)) ∘ₗ ∑ i, P i = e ∘ₗ Q + Q ∘ₗ d := by
  set X : ι → Module.End k (V × W) := fun i => coneEnd (x i) 0 (x' i) with hX
  set Ξ : ι → Module.End k (V × W) := fun i => coneEnd (ξ i) (P i) (-ξ' i) with hΞ
  obtain ⟨Q, hQ⟩ : ∃ Q, cycleCorrection σ X Ξ r l =
      coneEnd (cycleCorrection σ x ξ r l) Q (cycleCorrection σ x' ξ' r l) := by
    simp only [cycleCorrection, hX, hΞ, hThree_coneEnd_zero, coneEnd_sum, coneEnd_mul, neg_mul,
      mul_neg, neg_neg, Finset.sum_neg_distrib]
    exact ⟨_, rfl⟩
  have hu : coneEnd d f (-e) * coneEnd u (-K) u' - coneEnd u (-K) u' * coneEnd d f (-e) =
      ∑ i, hTwo l (X i) (X (σ i)) * Ξ i := by
    simp only [hX, hΞ, hTwo_coneEnd_zero, coneEnd_mul, coneEnd_sum, coneEnd_sub]
    congr 1
    · refine LinearMap.ext fun v => ?_
      have h := LinearMap.congr_fun hK v
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.zero_apply, map_neg, zero_add,
        neg_neg] at h ⊢
      linear_combination (norm := abel) -h
    · simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, ← hdu']
      abel
  have key := mul_add_cycleCorrection_sub (r := r) (σ := σ) (x := X) (ξ := Ξ)
    (fun i j => by
      simp only [hX, commute_iff_eq, coneEnd_mul, (hxx i j).eq, (hxx' i j).eq,
        LinearMap.zero_comp, LinearMap.comp_zero])
    (d := coneEnd d f (-e))
    (fun i => by
      simp only [hX, commute_iff_eq, coneEnd_mul, (hxd i).eq, neg_mul, mul_neg, (hxd' i).eq,
        LinearMap.zero_comp, LinearMap.comp_zero, zero_add, add_zero, hfx i])
    (fun i j => by
      simp only [hX, hΞ, commute_iff_eq, coneEnd_mul, (hxξ i j).eq, neg_mul, mul_neg,
        (hxξ' i j).eq, LinearMap.zero_comp, LinearMap.comp_zero, zero_add, add_zero, hPx j i])
    (fun i => by
      simp only [hX, hΞ, coneEnd_mul, coneEnd_add, coneEnd_sub, hdξ i, neg_mul_neg, hdξ' i,
        sub_zero]
      congr 1
      refine LinearMap.ext fun v => ?_
      have h := LinearMap.congr_fun (hP i) v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
        LinearMap.zero_apply] at h ⊢
      linear_combination (norm := abel) -h)
    hu hσ
  have hS : (l : Module.End k (V × W)) * X r ^ (l - 1) =
      coneEnd ((l : Module.End k V) * x r ^ (l - 1)) 0 ((l : Module.End k W) * x' r ^ (l - 1)) := by
    simp only [hX, coneEnd_zero_eq]
    rw [← map_pow, ← map_natCast (LinearMap.prodMapRingHom k V W) l, ← map_mul]
    rfl
  rw [hS, hQ] at key
  simp only [hΞ, coneEnd_add, coneEnd_mul, coneEnd_sub, coneEnd_sum] at key
  refine ⟨-(-K + Q), LinearMap.ext fun v => ?_⟩
  have h := LinearMap.congr_fun (eq_of_coneEnd_eq key) v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    LinearMap.sum_apply, LinearMap.zero_apply, map_neg, map_add, zero_add] at h ⊢
  linear_combination (norm := abel) -h

end Soergel
