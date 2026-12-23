import Canon.StableMappingClass.FibreIntegral
import Canon.Lemmas.GroupCohomology.TrivialCup

/-!
# Cocycles evaluated on the chains of a fibre

Evaluation turns the boundary of the chains into the differential of cochains, so the value of a
class on a cycle does not depend on the cocycle, and a transfer determines the integral along
the fibre.

## Main results

* `StableMappingClass.chainEval_fibreBoundary`: evaluation and boundary are adjoint.
* `StableMappingClass.IsFibreValue.unique`, `StableMappingClass.IsTransferIntegral.unique`:
  values and integrals are unique.
-/

universe u

open groupCohomology CategoryTheory

namespace StableMappingClass

variable {k G E : Type u} [CommRing k] [Group G] [Group E] (p : E →* G)

omit [Group G] [Group E] in
/-- The value of a cochain on a basis chain times a scalar. -/
theorem chainEval_single {n : ℕ} (f : (Fin n → E) → k) (b : G × (Fin n → E)) (r : k) :
    chainEval f (Finsupp.single b r : FibreChain k G E n) = r * f b.2 := by
  simp [chainEval, LinearMap.toSpanSingleton_apply]

omit [Group E] in
/-- Evaluation ignores translations. -/
theorem chainEval_translate {n : ℕ} (f : (Fin n → E) → k) (h : G) (c : FibreChain k G E n) :
    chainEval f (translate h c) = chainEval f c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r => simp [translate, chainEval_single]

omit [Group G] [Group E] in
/-- Evaluation is additive in the cochain. -/
theorem chainEval_add {n : ℕ} (a b : (Fin n → E) → k) (c : FibreChain k G E n) :
    chainEval (a + b) c = chainEval a c + chainEval b c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; ring
  | single b' r => simp [chainEval_single, mul_add]

omit [Group G] [Group E] in
/-- The zero cochain has value zero. -/
theorem chainEval_zero {n : ℕ} (c : FibreChain k G E n) :
    chainEval (0 : (Fin n → E) → k) c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single b r => simp [chainEval_single]

/-- The boundary of a basis chain times a scalar. -/
theorem fibreBoundary_single {n : ℕ} (γ : G) (x : Fin (n + 1) → E) (r : k) :
    fibreBoundary p n (Finsupp.single (γ, x) r) =
      Finsupp.single (γ * p (x 0), fun i => x i.succ) r +
        ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
          Finsupp.single (γ, Fin.contractNth j (· * ·) x) r := by
  simp [fibreBoundary, LinearMap.toSpanSingleton_apply, smul_add, Finset.smul_sum, mul_comm]

/-- Evaluation on a boundary is evaluation of the differential. -/
theorem chainEval_fibreBoundary {n : ℕ} (f : (Fin n → E) → k) (c : FibreChain k G E (n + 1)) :
    chainEval f (fibreBoundary p n c) =
      chainEval (inhomogeneousCochains.d (Rep.trivial k E k) n f) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    rw [fibreBoundary_single, chainEval_single, inhomogeneousCochains.d_hom_apply]
    simp only [map_add, map_sum, map_smul, chainEval_single, smul_eq_mul]
    simp [mul_add, Finset.mul_sum, mul_left_comm]

/-- Cocycles of one class differ by a coboundary. -/
theorem exists_eq_add_d {H : Type u} [Group H] {n : ℕ} {f f' : cocycles (Rep.trivial k H k) (n + 1)}
    (h : π (Rep.trivial k H k) (n + 1) f = π (Rep.trivial k H k) (n + 1) f') :
    ∃ v : (Fin n → H) → k, iCocycles (Rep.trivial k H k) (n + 1) f =
      iCocycles (Rep.trivial k H k) (n + 1) f' +
        inhomogeneousCochains.d (Rep.trivial k H k) n v := by
  have h0 : π (Rep.trivial k H k) (n + 1) (f - f') = 0 := by rw [map_sub, h, sub_self]
  rw [TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ] at h0
  obtain ⟨v, hv⟩ := h0
  refine ⟨v, ?_⟩
  have e := congrArg (iCocycles (Rep.trivial k H k) (n + 1)) hv
  rw [map_sub] at e
  have e' : iCocycles (Rep.trivial k H k) (n + 1)
      (toCocycles (Rep.trivial k H k) n (n + 1) v) =
      inhomogeneousCochains.d (Rep.trivial k H k) n v := by
    refine (ConcreteCategory.congr_hom ((inhomogeneousCochains _).toCycles_i n (n + 1)) v).trans ?_
    rw [inhomogeneousCochains.d_def]
  rw [← e', e]
  abel

variable {p}

/-- A class takes at most one value on a cycle. -/
theorem IsFibreValue.unique {e : groupCohomology (Rep.trivial k E k) 2} {z : FibreChain k G E 2}
    {r r' : k} (h : IsFibreValue p e z r) (h' : IsFibreValue p e z r') : r = r' := by
  obtain ⟨hz, f, rfl, rfl⟩ := h
  obtain ⟨-, f', hf, rfl⟩ := h'
  obtain ⟨v, hv⟩ := exists_eq_add_d hf.symm
  rw [hv]
  have h1 : chainEval (inhomogeneousCochains.d (Rep.trivial k E k) 1 v) z = 0 := by
    rw [← chainEval_fibreBoundary p, hz, map_zero]
  refine (chainEval_add _ _ z).trans ?_
  rw [h1, add_zero]

variable {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}

/-- Pulling a cochain back along a transfer commutes with the differentials. -/
theorem IsTransfer.d_eval (hT : IsTransfer p T) {n : ℕ} (f : (Fin (n + 2) → E) → k)
    (g : Fin (n + 1) → G) :
    inhomogeneousCochains.d (Rep.trivial k G k) n (fun h => chainEval f (T n h)) g =
      chainEval (inhomogeneousCochains.d (Rep.trivial k E k) (n + 2) f) (T (n + 1) g) := by
  rw [← chainEval_fibreBoundary p, hT.2 n g, map_add, map_sum, chainEval_translate,
    inhomogeneousCochains.d_hom_apply]
  simp [Rep.trivial]

/-- A transfer has an integral of every class. -/
theorem IsTransfer.exists_isTransferIntegral (hT : IsTransfer p T) {n : ℕ}
    (a : groupCohomology (Rep.trivial k E k) (n + 2)) :
    ∃ b, IsTransferIntegral p T a b := by
  induction a using groupCohomology_induction_on with
  | h f =>
    have hd : inhomogeneousCochains.d (Rep.trivial k G k) n
        (fun g => chainEval (iCocycles (Rep.trivial k E k) (n + 2) f) (T n g)) = 0 := by
      funext g
      rw [hT.d_eval, TrivialCup.d_iCocycles]
      exact chainEval_zero _
    exact ⟨_, hT, f, cocyclesMk _ hd, rfl, rfl, fun g => by rw [iCocycles_mk]⟩

/-- A transfer has at most one integral of each class. -/
theorem IsTransferIntegral.unique {n : ℕ} {a : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b b' : groupCohomology (Rep.trivial k G k) n} (h : IsTransferIntegral p T a b)
    (h' : IsTransferIntegral p T a b') : b = b' := by
  obtain ⟨hT, f, w, rfl, rfl, hw⟩ := h
  obtain ⟨-, f', w', hf, rfl, hw'⟩ := h'
  obtain ⟨v, hv⟩ := exists_eq_add_d hf.symm
  apply eq_of_sub_eq_zero
  rw [← map_sub, TrivialCup.π_eq_zero_iff]
  cases n with
  | zero =>
    have e : w = w' := by
      apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
      funext g
      rw [hw, hw', hv, chainEval_add, ← chainEval_fibreBoundary p, hT.1, map_zero, add_zero]
    exact ⟨0, by rw [e, sub_self, map_zero]⟩
  | succ n =>
    rw [CochainComplex.prev_nat_succ]
    refine ⟨fun g => chainEval v (T n g), ?_⟩
    apply (ModuleCat.mono_iff_injective (iCocycles _ (n + 1))).1 inferInstance
    refine (ConcreteCategory.congr_hom ((inhomogeneousCochains _).toCycles_i n (n + 1)) _).trans ?_
    rw [inhomogeneousCochains.d_def, map_sub]
    funext g
    refine (hT.d_eval v g).trans ?_
    show _ = iCocycles (Rep.trivial k G k) (n + 1) w g - iCocycles (Rep.trivial k G k) (n + 1) w' g
    rw [hw, hw', hv, chainEval_add]
    abel

end StableMappingClass
