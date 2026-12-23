import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzlTrace

/-!
# The closure of a Jones–Wenzl idempotent in an annulus

A family of linear functionals on the endomorphisms of the Temperley–Lieb category that allows a
cup to slide round, as closures in an annulus do, is cyclic. On a Jones–Wenzl idempotent it takes
the value of the Chebyshev polynomial `S n` in the powers of the core of the annulus.
-/

noncomputable section

namespace Canon.TL

open CategoryTheory Polynomial

variable {R : Type*} [CommRing R] {δ : R}

/-- If a cup can slide round, composites between `n` and `n` or `n + 2` points can be turned
round. -/
theorem cyclic_of_slide (F : ∀ N, (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R)
    (hF : ∀ n (p : Fin (n + 1)) (u : TLCat.of δ (n + 2) ⟶ TLCat.of δ n),
      F (n + 2) (u ≫ diagram δ (PlanarMatching.cupAt p)) =
        F n (diagram δ (PlanarMatching.cupAt p) ≫ u)) (n : ℕ) :
    (∀ x y : TLCat.of δ n ⟶ TLCat.of δ n, F n (x ≫ y) = F n (y ≫ x)) ∧
      ∀ (u : TLCat.of δ (n + 2) ⟶ TLCat.of δ n) (v : TLCat.of δ n ⟶ TLCat.of δ (n + 2)),
        F (n + 2) (u ≫ v) = F n (v ≫ u) := by
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  have hC : ∀ x y : TLCat.of δ n ⟶ TLCat.of δ n, F n (x ≫ y) = F n (y ≫ x) := by
    intro x y
    refine LinearMap.congr_fun (f := (F n).comp (Linear.leftComp R (TLCat.of δ n) x))
      (g := (F n).comp (Linear.rightComp R (TLCat.of δ n) x)) ((basis δ n n).ext fun D => ?_) y
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Linear.leftComp_apply, basis_apply]
    by_cases hD : D = PlanarMatching.id n
    · rw [hD, diagram_id, Category.comp_id, Category.id_comp]
    · obtain ⟨i, i', hii, hi⟩ := D.exists_adjacent_top_of_ne_id hD
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨p, D', hD'⟩ := exists_diagram_eq_comp_cupAt (δ := δ) D hi
      rw [hD', ← Category.assoc, hF, Category.assoc, (ih m (by omega)).2]
      simp only [Category.assoc]
  refine ⟨hC, fun u v => ?_⟩
  refine LinearMap.congr_fun (f := (F (n + 2)).comp (Linear.leftComp R (TLCat.of δ (n + 2)) u))
    (g := (F n).comp (Linear.rightComp R (TLCat.of δ n) u))
    ((basis δ n (n + 2)).ext fun D => ?_) v
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, Linear.leftComp_apply, basis_apply]
  obtain ⟨i, i', hii, hi⟩ := D.reflect.exists_adjacent_of_lt (by omega)
  obtain ⟨p, D', hD'⟩ := exists_diagram_eq_comp_cupAt (δ := δ) D (a := i) (b := i') (by
    simpa using congrArg Sum.swap hi)
  rw [hD', ← Category.assoc, hF, ← Category.assoc, hC, Category.assoc]

/-- A cup on the two rightmost points carries Wenzl's sequence to the one with two strands
more. -/
theorem cupAt_last_comp_wenzlSeq {n : ℕ} :
    ∀ k ≤ n, diagram δ (PlanarMatching.cupAt (Fin.last n)) ≫ (wenzlSeq δ (n + 2) k).asHom =
      (wenzlSeq δ n k).asHom ≫ diagram δ (PlanarMatching.cupAt (Fin.last n)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k, ih, hk with
    | 0, _, _ => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | 1, _, _ => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | k + 2, ih, hk =>
      set C := diagram δ (PlanarMatching.cupAt (Fin.last n))
      have h1 := ih (k + 1) (by omega) (by omega)
      have he : C ≫ (eNat δ (n + 2) k).asHom = (eNat δ n k).asHom ≫ C := by
        have hk' : k < n - 1 := by omega
        obtain ⟨hc, hl, hl'⟩ := PlanarMatching.comp_cupAt_last
          (PlanarMatching.capCup (n := n) ⟨k, hk'⟩)
        rw [eNat_of_lt hk', eNat_of_lt (show k < n + 2 - 1 by omega)]
        show C ≫ diagram δ _ = diagram δ _ ≫ C
        rw [PlanarMatching.capCup_tensor_id] at hc hl'
        rw [diagram_comp, diagram_comp, hl, hl', hc]
      have hm : ∀ x x' y y', C ≫ x = x' ≫ C → C ≫ y = y' ≫ C →
          C ≫ x ≫ y = (x' ≫ y') ≫ C := fun x x' y y' hx hy => by
        rw [← Category.assoc, hx, Category.assoc, hy, Category.assoc]
      have hrec : ∀ N, (wenzlSeq δ N (k + 2)).asHom = (wenzlSeq δ N (k + 1)).asHom -
          ((Chebyshev.S R k).eval δ * Ring.inverse ((Chebyshev.S R (k + 1 : ℕ)).eval δ)) •
            ((wenzlSeq δ N (k + 1)).asHom ≫ (eNat δ N k).asHom ≫ (wenzlSeq δ N (k + 1)).asHom :
              TLCat.of δ N ⟶ TLCat.of δ N) := fun N => rfl
      rw [hrec, hrec]
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, h1,
        hm _ _ _ _ h1 (hm _ _ _ _ he h1)]

/-- A polynomial evaluated on a family of functionals, a power `X ^ m` giving the value on `m`
vertical strands. -/
def coreEval (F : ∀ N, (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun m => LinearMap.toSpanSingleton R R (F m (𝟙 _))

/-- The evaluation of a polynomial is the sum of its coefficients times the values on identities. -/
theorem coreEval_apply (F : ∀ N, (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R) (p : R[X]) :
    coreEval F p = p.sum fun m a => a * F m (𝟙 _) := by
  simp [coreEval, Polynomial.lsum_apply]

/-- The functional that puts one vertical strand on the right first. -/
def addStrand (F : ∀ N, (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R) (N : ℕ) :
    (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R :=
  (F (N + 1)).comp ((tensorHomBilin (n := N) (m := N) (n' := 1) (m' := 1)).flip (𝟙 (TLCat.of δ 1)))

/-- The family with an added strand evaluates the original one on the juxtaposition. -/
theorem addStrand_apply (F : ∀ N, (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R) (N : ℕ)
    (x : TLCat.of δ N ⟶ TLCat.of δ N) :
    addStrand F N x = F (N + 1) (tensorHom δ x (𝟙 (TLCat.of δ 1))) := by
  simp [addStrand, tensorHom_eq]

/-- Adding a strand corresponds to multiplication by the variable. -/
theorem coreEval_addStrand (F : ∀ N, (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R) (p : R[X]) :
    coreEval (addStrand F) p = coreEval F (X * p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial m a =>
    rw [coreEval_apply, coreEval_apply, X_mul_monomial, sum_monomial_index _ _ (by simp),
      sum_monomial_index _ _ (by simp), addStrand_apply, tensorHom_id_id]

/-- A cyclic family takes on the Jones–Wenzl idempotent the value of `S n` in the core. -/
theorem coreEval_chebyshevS_of_cyclic {n : ℕ}
    (hu : ∀ k : ℕ, 1 ≤ k → k < n → IsUnit ((Chebyshev.S R k).eval δ))
    (F : ∀ N, (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R)
    (h₀ : ∀ m (x y : TLCat.of δ m ⟶ TLCat.of δ m), F m (x ≫ y) = F m (y ≫ x))
    (h₂ : ∀ m (u : TLCat.of δ (m + 2) ⟶ TLCat.of δ m) (v : TLCat.of δ m ⟶ TLCat.of δ (m + 2)),
      F (m + 2) (u ≫ v) = F m (v ≫ u)) :
    F n (jonesWenzl δ n).asHom = coreEval F (Chebyshev.S R n) := by
  induction n using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    match n, ih, hu with
    | 0, _, _ =>
      rw [coreEval_apply, Nat.cast_zero, Chebyshev.S_zero, ← Polynomial.C_1,
        sum_C_index (by simp), one_mul]
      rfl
    | 1, _, _ =>
      rw [coreEval_apply, Nat.cast_one, Chebyshev.S_one, sum_X_index (by simp), one_mul]
      rfl
    | n + 2, ih, hu =>
      set A := tensorHom δ (n := n + 1) (m := n + 1) (jonesWenzl δ (n + 1)).asHom
        (𝟙 (TLCat.of δ 1)) with hA
      set E := (eNat δ (n + 2) n).asHom with hE
      have hseq : (wenzlSeq δ (n + 2) (n + 1)).asHom = A :=
        (tensorHom_wenzlSeq_id_one (δ := δ) (n := n + 1) (n + 1) le_rfl).symm
      have hstep := TemperleyLieb.wenzlStep (δ := δ) (N := n + 2 - 1) (e := eNat δ (n + 2))
        (Δ := fun k => (Chebyshev.S R k).eval δ) (f := wenzlSeq δ (n + 2)) isTLFamily_eNat
        (by simp) (by simp)
        (fun k => by
          rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.S_add_two, eval_sub, eval_mul, eval_X]
          norm_cast)
        rfl rfl (fun k _ => rfl) n (by omega) fun k h1 h2 => hu k h1 (by omega)
      have hAA : A ≫ A = A := by
        have := congrArg End.asHom hstep.idem.eq
        rw [← hseq]
        exact this
      have hcc : E = diagram δ (PlanarMatching.capAt (Fin.last n)) ≫
          diagram δ (PlanarMatching.cupAt (Fin.last n)) := by
        rw [hE, capAt_cupAt, eNat_of_lt (show n < n + 2 - 1 by omega)]
        rfl
      have hEE : E ≫ E = δ • E := by
        rw [hE, eNat_of_lt (show n < n + 2 - 1 by omega)]
        exact congrArg End.asHom (e_mul_self (δ := δ) (⟨n, by omega⟩ : Fin (n + 2 - 1)))
      have hu1 : IsUnit δ := by simpa using hu 1 le_rfl (by omega)
      have hu0 : IsUnit ((Chebyshev.S R n).eval δ) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact hu n hn (by omega)
      have hun : IsUnit ((Chebyshev.S R (n + 1 : ℕ)).eval δ) := hu (n + 1) (by omega) (by omega)
      have hkey : (Chebyshev.S R n).eval δ * F (n + 2) (E ≫ A) =
          (Chebyshev.S R (n + 1 : ℕ)).eval δ * F n (jonesWenzl δ n).asHom := by
        have hs : (Chebyshev.S R n).eval δ • (E ≫ A ≫ E) =
            (Chebyshev.S R (n + 1 : ℕ)).eval δ • (E ≫ (wenzlSeq δ (n + 2) n).asHom) := by
          have := congrArg End.asHom (hstep.sandwich (by omega))
          rw [← hseq]
          exact this
        have hL : F (n + 2) (E ≫ A ≫ E) = δ * F (n + 2) (E ≫ A) := by
          rw [← Category.assoc, h₀, ← Category.assoc, hEE, Linear.smul_comp, map_smul,
            smul_eq_mul]
        have hR : F (n + 2) (E ≫ (wenzlSeq δ (n + 2) n).asHom) =
            δ * F n (jonesWenzl δ n).asHom := by
          rw [hcc, Category.assoc, cupAt_last_comp_wenzlSeq n le_rfl, h₂, Category.assoc,
            cupAt_capAt_self, Linear.comp_smul, Category.comp_id, map_smul, smul_eq_mul]
          rfl
        have := congrArg (F (n + 2)) hs
        rw [map_smul, map_smul, hL, hR, smul_eq_mul, smul_eq_mul, mul_left_comm,
          mul_left_comm _ δ] at this
        exact hu1.mul_left_cancel this
      have hrec : (jonesWenzl δ (n + 2)).asHom = A -
          ((Chebyshev.S R n).eval δ * Ring.inverse ((Chebyshev.S R (n + 1 : ℕ)).eval δ)) •
            (A ≫ E ≫ A) := by
        rw [← hseq]
        rfl
      have hFA : F (n + 2) A = coreEval F (X * Chebyshev.S R (n + 1 : ℕ)) := by
        have hcomp : ∀ {a b c : ℕ} (x : TLCat.of δ a ⟶ TLCat.of δ b)
            (y : TLCat.of δ b ⟶ TLCat.of δ c), tensorHom δ (x ≫ y) (𝟙 (TLCat.of δ 1)) =
              tensorHom δ x (𝟙 (TLCat.of δ 1)) ≫ tensorHom δ y (𝟙 (TLCat.of δ 1)) := by
          intro a b c x y
          have := tensorHom_comp x (𝟙 (TLCat.of δ 1)) y (𝟙 (TLCat.of δ 1))
          rw [Category.id_comp] at this
          exact this.symm
        rw [← coreEval_addStrand, ← ih (n + 1) (by omega) (fun k h1 h2 => hu k h1 (by omega))
          (addStrand F)
          (fun m x y => by rw [addStrand_apply, addStrand_apply, hcomp, hcomp, h₀])
          (fun m u v => by rw [addStrand_apply, addStrand_apply, hcomp, hcomp, h₂ (m + 1)]),
          addStrand_apply]
      rw [hrec, map_sub, map_smul, hFA, h₀, Category.assoc, hAA, smul_eq_mul,
        show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two, map_sub,
        ← ih n (by omega) (fun k h1 h2 => hu k h1 (by omega)) F h₀ h₂,
        mul_comm ((Chebyshev.S R n).eval δ), mul_assoc, hkey, ← mul_assoc,
        Ring.inverse_mul_cancel _ hun, one_mul]
      rfl

/-- Where a cup can slide round, the Jones–Wenzl idempotent closes up to `S n` of the core. -/
theorem slide_jonesWenzl {n : ℕ} (F : ∀ N, (TLCat.of δ N ⟶ TLCat.of δ N) →ₗ[R] R)
    (hF : ∀ n (p : Fin (n + 1)) (u : TLCat.of δ (n + 2) ⟶ TLCat.of δ n),
      F (n + 2) (u ≫ diagram δ (PlanarMatching.cupAt p)) =
        F n (diagram δ (PlanarMatching.cupAt p) ≫ u))
    (hu : ∀ k : ℕ, 1 ≤ k → k < n → IsUnit ((Chebyshev.S R k).eval δ)) :
    F n (jonesWenzl δ n).asHom = (Chebyshev.S R (n : ℤ)).sum fun m a => a * F m (𝟙 _) := by
  rw [coreEval_chebyshevS_of_cyclic hu F (fun m => (cyclic_of_slide F hF m).1)
    (fun m => (cyclic_of_slide F hF m).2), coreEval_apply]

end Canon.TL

end
