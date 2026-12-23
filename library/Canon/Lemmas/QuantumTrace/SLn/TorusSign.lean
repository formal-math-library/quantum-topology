/-
The sign automorphism of the Fock–Goncharov torus for n = 3 and its fixed values.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Torus
import Canon.Lemmas.QuantumTrace.SLn.SideParity
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces
import Canon.QuantumTrace.SLn.Trace

/-!
# The sign automorphism of the `SL₃` torus

Let `σ` be an endomorphism of the coefficients with `σ w = -w`.  There is a `σ`-semilinear ring
endomorphism of the cube-root Fock–Goncharov torus at `w` that multiplies each monomial by the
sign of its side parity; it commutes with cutting and fixes all corner values of an ideal
triangle.
-/

open scoped Manifold
open Surface

noncomputable section

namespace Skein.FockGoncharovTorus

variable {R : Type*} [CommRing R] {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]

/-- Powers of `-1` by classes modulo two multiply. -/
theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : R) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rw [← pow_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]

/-- An integral power of `-1` is the power by the class of the exponent modulo two. -/
theorem neg_one_zpow_eq_pow_val (m : ℤ) :
    (((-1 : Rˣ) ^ m : Rˣ) : R) = (-1) ^ (m : ZMod 2).val := by
  rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow, (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).2 (by exact_mod_cast h.two_dvd)]
    simp
  · obtain ⟨k, rfl⟩ := h
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [(odd_two_mul_add_one k).neg_one_zpow, Int.cast_add, Int.cast_mul]
    simp [h2, ZMod.val_one]

/-- A function modulo two on the exponents whose polar form is the form gives a semilinear ring
endomorphism of the torus that multiplies each monomial by the sign of the function. -/
theorem exists_semilinearTwist (σ : R →+* R) {w : Rˣ} (hw : σ (w : R) = -(w : R)) {L : Type*}
    [AddCommGroup L] {B : L →+ L →+ ℤ} (P : L → ZMod 2) (hP0 : P 0 = 0)
    (hP : ∀ a b, P (a + b) = P a + P b + ((B a b : ℤ) : ZMod 2)) :
    ∃ Ψ : QuantumTorus R w B →+* QuantumTorus R w B,
      (∀ r x, Ψ (r • x) = σ r • Ψ x) ∧
      ∀ a, Ψ (QuantumTorus.e w B a) = ((-1 : R) ^ (P a).val) • QuantumTorus.e w B a := by
  let g : QuantumTorus R (-w) B →ₐ[R] QuantumTorus R w B :=
    QuantumTorus.lift (fun a => ((-1 : R) ^ (P a).val) • QuantumTorus.e w B a)
      (fun a b => by
        rw [smul_mul_smul_comm, QuantumTorus.e_mul_e, smul_smul, smul_smul, neg_eq_neg_one_mul w,
          mul_zpow, Units.val_mul, neg_one_zpow_eq_pow_val, hP, neg_one_pow_val_add,
          neg_one_pow_val_add]
        congr 1
        have h2 : ((-1 : R) ^ ((B a b : ℤ) : ZMod 2).val) *
            (-1) ^ ((B a b : ℤ) : ZMod 2).val = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        linear_combination
          (-((-1 : R) ^ (P a).val * (-1) ^ (P b).val * ((w ^ B a b : Rˣ) : R))) * h2)
      (by simp [hP0, QuantumTorus.e_zero])
  refine ⟨g.toRingHom.comp (QuantumTorus.baseChange (q' := -w) σ
    (by rw [hw, Units.val_neg])), fun r x => ?_, fun a => ?_⟩
  · simp [QuantumTorus.baseChange_smul]
  · simp [QuantumTorus.baseChange_e, g, QuantumTorus.lift_e]

/-- The sign automorphism: semilinear, with each monomial multiplied by the sign of its side
parity. -/
theorem exists_signTwist (σ : R →+* R) (w : Rˣ) (hw : σ (w : R) = -(w : R))
    (lam : IdealTriangulation S F E) :
    ∃ Ψ : FockGoncharovTorus R w lam 3 →+* FockGoncharovTorus R w lam 3,
      (∀ r x, Ψ (r • x) = σ r • Ψ x) ∧
      ∀ a, Ψ (QuantumTorus.e w (lam.nForm 3) a) =
        ((-1 : R) ^ (lam.sideParity a).val) • QuantumTorus.e w (lam.nForm 3) a :=
  exists_semilinearTwist σ hw lam.sideParity lam.sideParity_zero lam.sideParity_add

/-- The sign automorphism commutes with cutting. -/
theorem signTwist_cutting (σ : R →+* R) {w : Rˣ} {S₀ : Type*} [TopologicalSpace S₀] {E₀ : Type*}
    {lam : IdealTriangulation S F E} {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}
    (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x)
    {Ψ : FockGoncharovTorus R w lam 3 →+* FockGoncharovTorus R w lam 3}
    {Ψ₀ : FockGoncharovTorus R w lam₀ 3 →+* FockGoncharovTorus R w lam₀ 3}
    (hΨ : ∀ r x, Ψ (r • x) = σ r • Ψ x)
    (hΨe : ∀ a, Ψ (QuantumTorus.e w (lam.nForm 3) a) =
      ((-1 : R) ^ (lam.sideParity a).val) • QuantumTorus.e w (lam.nForm 3) a)
    (hΨ₀ : ∀ r x, Ψ₀ (r • x) = σ r • Ψ₀ x)
    (hΨ₀e : ∀ a, Ψ₀ (QuantumTorus.e w (lam₀.nForm 3) a) =
      ((-1 : R) ^ (lam₀.sideParity a).val) • QuantumTorus.e w (lam₀.nForm 3) a)
    (x : FockGoncharovTorus R w lam 3) :
    Ψ₀ (cutting w h 3 x) = cutting w h 3 (Ψ x) := by
  have hx : x ∈ Submodule.span R (Set.range (QuantumTorus.e w (lam.nForm 3))) := by
    simpa [funext (QuantumTorus.basis_apply (q := w) (ω := lam.nForm 3))] using
      (QuantumTorus.basis w (lam.nForm 3)).mem_span x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [hΨe, map_smul, cutting, QuantumTorus.lift_e, hΨ₀e, sideParity_projectVertex]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => rw [map_smul, hΨ₀, hΨ, map_smul, hy]

end Skein.FockGoncharovTorus

namespace Surface.IdealTriangulation

variable {D : Type*} [TopologicalSpace D] {F E : Type*} [Fintype F]

/-- On a disjoint union of triangles the side parity of exponents given on one face is read there. -/
theorem sideParity_triangleExponent (τ : IdealTriangulation D F E) (f : F)
    (hside : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (c : SmallVertex 3 → ℤ) :
    τ.sideParity (Skein.triangleExponent τ f c) =
      ∑ k : Fin 3, pairParity (c (.onSide k false)) (c (.onSide k true)) := by
  classical
  have hinj : ∀ {g g' : F} {x y : idealTriangle}, τ.faceMap g x = τ.faceMap g' y → g = g' ∧ x = y :=
    fun h => (τ.faceMap_eq_faceMap_iff_of_injective hside).1 h
  have hv : ∀ b, Skein.triangleExponent τ f c (τ.smallVertex f b) = c b := by
    intro b
    rw [Skein.triangleExponent, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      refine if_neg fun h => hb' (Subtype.ext ?_)
      have h' := congrArg Subtype.val (hinj (congrArg Subtype.val h)).2
      funext k
      have hk := congrFun h' k
      simp only [SmallVertex.point] at hk
      exact Fin.ext (by exact_mod_cast (div_left_inj' (by norm_num : (3 : ℝ) ≠ 0)).1 hk)
    · simp
  rw [sideParity, Fintype.sum_prod_type, Finset.sum_eq_single f]
  · simp [sideTerm, hv]
  · intro f' _ h
    have h0 : ∀ b, Skein.triangleExponent τ f c (τ.smallVertex f' b) = 0 := fun b =>
      Finset.sum_eq_zero fun b' _ => if_neg fun e => h (hinj (congrArg Subtype.val e)).1.symm
    simp [sideTerm, h0, pairParity]
  · simp

end Surface.IdealTriangulation

namespace Skein

/-- The finite check behind the corner values, in decidable terms. -/
theorem sum_pairParity_leftExponent : ∀ (a : Fin 3) (s t : Fin 3) (p : Fin 3 → Fin 3), t ≤ s →
    (∀ d : Fin 3, if (t : ℕ) + 1 ≤ (d : ℕ) ∧ (d : ℕ) < (s : ℕ) + 1 then
        1 ≤ (p d : ℕ) ∧ (p d : ℕ) ≤ d ∧
          ∀ d' : Fin 3, d < d' → (d' : ℕ) < (s : ℕ) + 1 → p d' ≤ p d
      else (p d : ℕ) = 0) →
    ∑ k : Fin 3,
      (fun E : SmallVertex 3 → ℤ => pairParity (E (.onSide k false)) (E (.onSide k true)))
        (fun b => (if 3 ≤ (t : ℕ) + b.1 a ∨ ∃ d : Fin 3, (d : ℕ) + b.1 a = 3 ∧
              (t : ℕ) + 1 ≤ (d : ℕ) ∧ (d : ℕ) < (s : ℕ) + 1 ∧ (b.1 (a + 2) : ℕ) < p d
            then (3 : ℤ) else 0) - (b.1 a : ℤ)) = 0 := by
  decide +kernel

/-- The finite check behind the reversed corner values, in decidable terms. -/
theorem sum_pairParity_rightExponent : ∀ (a : Fin 3) (s t : Fin 3) (p : Fin 3 → Fin 3), t ≤ s →
    (∀ d : Fin 3, if 3 - (s : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) < 3 - (t : ℕ) then
        1 ≤ (p d : ℕ) ∧ (p d : ℕ) ≤ d ∧
          ∀ d' : Fin 3, d < d' → (d' : ℕ) < 3 - (t : ℕ) → p d < p d'
      else (p d : ℕ) = 0) →
    ∑ k : Fin 3,
      (fun E : SmallVertex 3 → ℤ => pairParity (E (.onSide k false)) (E (.onSide k true)))
        (fun b => (if (b.1 a : ℕ) ≤ t ∨ ∃ d : Fin 3, (d : ℕ) + b.1 a = 3 ∧
              3 - (s : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) < 3 - (t : ℕ) ∧ (b.1 (a + 2) : ℕ) < p d
            then (3 : ℤ) else 0) - ((3 : ℤ) - b.1 a)) = 0 := by
  decide +kernel

/-- The sign automorphism fixes the corner values of an ideal triangle, in both directions. -/
theorem signTwist_cornerValue {R : Type*} [CommRing R] {D : Type*} [TopologicalSpace D]
    {F E : Type*} [Fintype F] (τ : IdealTriangulation D F E) (f : F)
    (hside : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) {w : Rˣ}
    {Ψ : FockGoncharovTorus R w τ 3 →+* FockGoncharovTorus R w τ 3}
    (hΨe : ∀ a, Ψ (QuantumTorus.e w (τ.nForm 3) a) =
      ((-1 : R) ^ (τ.sideParity a).val) • QuantumTorus.e w (τ.nForm 3) a)
    (a s t : Fin 3) :
    Ψ (slnCornerValue w τ f a s t) = slnCornerValue w τ f a s t ∧
      Ψ (slnReverseCornerValue w τ f a s t) = slnReverseCornerValue w τ f a s t := by
  classical
  simp only [slnCornerValue, slnReverseCornerValue]
  by_cases h : t ≤ s
  · simp only [if_pos h, map_sum]
    refine ⟨Finset.sum_congr rfl fun p hp => ?_, Finset.sum_congr rfl fun p hp => ?_⟩
    · simp only [climbingPaths, Finset.mem_filter, Finset.mem_univ, true_and, cond_true] at hp
      rw [hΨe, τ.sideParity_triangleExponent f hside]
      convert one_smul R _ using 3
      convert (congrArg (fun z : ZMod 2 => (-1 : R) ^ z.val)
        (sum_pairParity_leftExponent a s t p h hp)).trans (pow_zero _) using 3
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [IsWestOfPath, Nat.cast_ofNat]
      congr! <;> congr 1
    · simp only [climbingPaths, Finset.mem_filter, Finset.mem_univ, true_and, cond_false] at hp
      rw [hΨe, τ.sideParity_triangleExponent f hside]
      convert one_smul R _ using 3
      convert (congrArg (fun z : ZMod 2 => (-1 : R) ^ z.val)
        (sum_pairParity_rightExponent a s t p h hp)).trans (pow_zero _) using 3
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [IsWestOfPath, Nat.cast_ofNat]
      congr! <;> congr 1
  · simp [if_neg h]

end Skein
