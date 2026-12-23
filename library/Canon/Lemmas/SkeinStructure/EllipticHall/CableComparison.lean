/-
Iterated cablings of two actions that agree up to the grading.
-/
import Canon.Lemmas.SkeinStructure.EllipticHall.DegreeTwist
import Canon.Lemmas.SkeinStructure.EllipticHall.Grading
import Canon.Lemmas.SkeinStructure.EllipticHall.Intertwining

/-!
# Iterated cablings

Let the symmetric functions act on themselves along every vector `x` and, carried by `ι` to an
algebra `C`, on `C`, so that on the power sum `p_k` the two agree up to the factor `(l^a m^b)^k`,
`x = (a, b)`.  Then the iterated cablings of a function of degree `d` agree up to a monomial in
`l`, `m` which depends only on the vectors and on `d`.  Likewise factors `c^k` on `p_k`, `c` a power
of `s`, multiply an iterated cabling by a power of `s`.

## Main definitions

* `SkeinStructure.cableExponent d xs`: the exponents of the monomial.

## Main results

* `SkeinStructure.raisesDegree_of_bracket`: the degree of a family with the bracket.
* `SkeinStructure.algHom_intertwines`: one cabling.
* `SkeinStructure.isWeightedHomogeneous_foldr`: the degree of an iterated cabling.
* `SkeinStructure.exists_foldr_eq_zpow_smul`: the factors `c^k` on `p_k`.
* `SkeinStructure.foldr_cable_eq`: an iterated cabling in an algebra.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction EllipticHall

variable {K : Type*} [Field K]

/-- In a family with the bracket on the half plane the member `(a, b)` raises the degree by `a` as
soon as those of `(1, 0)` and of the vertical line do. -/
theorem raisesDegree_of_bracket {s : Kˣ} (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    {W : ℤ × ℤ → Module.End K (MvPolynomial ℕ K)}
    (hW : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 → SatisfiesBracket s W x y)
    (h10 : RaisesDegree (W (1, 0)) 1) (h0 : ∀ k : ℤ, k ≠ 0 → RaisesDegree (W (0, k)) 0)
    (z : Index) (hz : 0 ≤ (z : ℤ × ℤ).1) : RaisesDegree (W z) (z : ℤ × ℤ).1.toNat := by
  refine halfPlane_induction
    (P := fun z : Index => RaisesDegree (W z) (z : ℤ × ℤ).1.toNat) ?_ ?_ ?_ z hz
  · intro z h
    have hk : (z : ℤ × ℤ).2 ≠ 0 := fun hk => z.2 (Prod.ext h hk)
    rw [show (z : ℤ × ℤ) = (0, (z : ℤ × ℤ).2) from Prod.ext h rfl]
    exact h0 _ hk
  · intro z h
    rw [h]
    exact h10
  · intro x y z hx he hxy hx0 hy0 hxP hyP _
    have hq : qDiff s (EllipticHall.det (x : ℤ × ℤ) y) ≠ 0 := qDiff_ne_zero s hs he.1
    have e := hW _ _ hx he hx0 hy0
    unfold SatisfiesBracket at e
    rw [hxy, Prod.fst_add, Int.toNat_add hx0 hy0, ← inv_smul_smul₀ hq (W _), ← e]
    refine RaisesDegree.smul _ (RaisesDegree.sub (hxP.mul hyP) ?_)
    rw [add_comm]
    exact hyP.mul hxP

/-- The degree along a ray of the right half plane. -/
theorem raisesDegree_of_bracket_mul {s : Kˣ} (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    {W : ℤ × ℤ → Module.End K (MvPolynomial ℕ K)}
    (hW : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 → SatisfiesBracket s W x y)
    (h10 : RaisesDegree (W (1, 0)) 1) (h0 : ∀ k : ℤ, k ≠ 0 → RaisesDegree (W (0, k)) 0)
    {x : ℤ × ℤ} (hx : 0 < x.1) {k : ℕ} (hk : 0 < k) :
    RaisesDegree (W ((k : ℤ) * x.1, (k : ℤ) * x.2)) (k * x.1.toNat) := by
  have hpos : 0 < (k : ℤ) * x.1 := mul_pos (Int.natCast_pos.2 hk) hx
  have h := raisesDegree_of_bracket hs hW h10 h0
    ⟨((k : ℤ) * x.1, (k : ℤ) * x.2), fun h => hpos.ne' (congrArg Prod.fst h)⟩ hpos.le
  simpa only [Int.toNat_mul (Int.natCast_nonneg k) hx.le, Int.toNat_natCast] using h

variable [CharZero K]

/-- Two maps on the symmetric functions that agree through `ι` up to `c^k` on the power sum `p_k`
agree up to `c^d` on the functions of degree `d`. -/
theorem algHom_intertwines {C : Type*} [Ring C] [Algebra K C] (ι : MvPolynomial ℕ K →ₐ[K] C)
    (χ : C →ₐ[K] Module.End K C)
    (ψ : MvPolynomial ℕ K →ₐ[K] Module.End K (MvPolynomial ℕ K)) {c : K}
    (h : ∀ k, 0 < k → ∀ a, χ (ι (powerSum K k)) (ι a) = c ^ k • ι (ψ (powerSum K k) a))
    {f : MvPolynomial ℕ K} {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d)
    (a : MvPolynomial ℕ K) : χ (ι f) (ι a) = c ^ d • ι (ψ f a) := by
  have key : ∀ g a, χ (ι g) (ι a) = ι (ψ (degreeTwist c g) a) := by
    intro g
    have hg : g ∈ Algebra.adjoin K (Set.range fun k : ℕ => powerSum K (k + 1)) := by
      rw [adjoin_powerSum_eq_top]
      exact Algebra.mem_top
    induction hg using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      intro a
      rw [degreeTwist_powerSum, map_smul, LinearMap.smul_apply, map_smul, h _ k.succ_pos a]
    | algebraMap r => intro a; simp [Module.algebraMap_end_apply, ← map_smul]
    | add g g' _ _ ih ih' => intro a; simp [ih, ih']
    | mul g g' _ _ ih ih' => intro a; simp [Module.End.mul_apply, ih, ih']
  rw [key, degreeTwist_of_isWeightedHomogeneous c hf, map_smul, LinearMap.smul_apply, map_smul]

/-- The exponents of the monomial by which two iterated cablings along `xs` of a function of
degree `d` differ. -/
def cableExponent (d : ℕ) : List (ℤ × ℤ) → ℤ × ℤ
  | [] => 0
  | x :: xs =>
    cableExponent d xs + (((xs.map fun x : ℤ × ℤ => x.1.toNat).prod * d : ℕ) : ℤ) • x

section Iterated

variable {φ : ℤ × ℤ → (MvPolynomial ℕ K →ₐ[K] Module.End K (MvPolynomial ℕ K))}
  (hφ : ∀ x : ℤ × ℤ, 0 < x.1 → ∀ k : ℕ, 0 < k →
    RaisesDegree (φ x (powerSum K k)) (k * x.1.toNat))

include hφ

/-- An iterated cabling multiplies the degree by the first entries of the vectors. -/
theorem isWeightedHomogeneous_foldr {xs : List (ℤ × ℤ)} (hxs : ∀ x ∈ xs, 0 < x.1)
    {f : MvPolynomial ℕ K} {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d) :
    IsWeightedHomogeneous partWeight (xs.foldr (fun x h => φ x h 1) f)
      ((xs.map fun x : ℤ × ℤ => x.1.toNat).prod * d) := by
  induction xs with
  | nil => simpa using hf
  | cons x xs ih =>
    have h := raisesDegree_algHom (φ x) (hφ _ (hxs x List.mem_cons_self))
      (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)) 1 0 (isWeightedHomogeneous_one K _)
    simp only [List.map_cons, List.foldr_cons, List.prod_cons]
    rwa [zero_add, mul_comm _ x.1.toNat, ← mul_assoc] at h

/-- Factors `(s^(e x))^k` on `p_k` multiply the iterated cablings of the functions of one degree by
a power of `s`. -/
theorem exists_foldr_eq_zpow_smul
    {ψ : ℤ × ℤ → (MvPolynomial ℕ K →ₐ[K] Module.End K (MvPolynomial ℕ K))} {s : Kˣ}
    {e : ℤ × ℤ → ℤ} {xs : List (ℤ × ℤ)}
    (hxs : ∀ x ∈ xs, 0 < x.1 ∧ ∀ k : ℕ, 0 < k →
      ψ x (powerSum K k) = ((s ^ e x : Kˣ) : K) ^ k • φ x (powerSum K k)) (d : ℕ) :
    ∃ N : ℤ, ∀ f, IsWeightedHomogeneous partWeight f d →
      xs.foldr (fun x h => ψ x h 1) f =
        ((s ^ N : Kˣ) : K) • xs.foldr (fun x h => φ x h 1) f := by
  induction xs with
  | nil => exact ⟨0, fun f _ => by simp⟩
  | cons x xs ih =>
    obtain ⟨N, hN⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    obtain ⟨-, hψ⟩ := hxs x List.mem_cons_self
    have hcomp : ψ x = (φ x).comp (degreeTwist ((s ^ e x : Kˣ) : K)) :=
      algHom_ext_powerSum fun k hk => by
        rw [hψ k hk, AlgHom.comp_apply, degreeTwist_powerSum, map_smul]
    refine ⟨N + e x * ((xs.map fun x : ℤ × ℤ => x.1.toNat).prod * d : ℕ), fun f hf => ?_⟩
    have hh := isWeightedHomogeneous_foldr hφ
      (fun y hy => (hxs y (List.mem_cons_of_mem _ hy)).1) hf
    rw [List.foldr_cons, List.foldr_cons, hN f hf, hcomp, map_smul, AlgHom.comp_apply,
      degreeTwist_of_isWeightedHomogeneous _ hh, map_smul, smul_smul, LinearMap.smul_apply,
      zpow_add, zpow_mul, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]

/-- An iterated cabling in `C` is a monomial in `l`, `m` times the image of the iterated cabling of
the symmetric functions. -/
theorem foldr_cable_eq {C : Type*} [Ring C] [Algebra K C] {G : Type*}
    (ι : MvPolynomial ℕ K →ₐ[K] C) (vec : G → ℤ × ℤ) (cab : G → C → C)
    (χ : G → (C →ₐ[K] Module.End K C)) (hcab : ∀ γ c, cab γ c = χ γ c 1) (l m : Kˣ)
    (hχ : ∀ γ, 0 < (vec γ).1 → ∀ k : ℕ, 0 < k → ∀ a, χ γ (ι (powerSum K k)) (ι a) =
      ((l ^ ((k : ℤ) * (vec γ).1) * m ^ ((k : ℤ) * (vec γ).2) : Kˣ) : K) •
        ι (φ (vec γ) (powerSum K k) a))
    (γs : List G) (hγs : ∀ γ ∈ γs, 0 < (vec γ).1) {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) :
    γs.foldr cab (ι f) =
      ((l ^ (cableExponent d (γs.map vec)).1 * m ^ (cableExponent d (γs.map vec)).2 : Kˣ) : K) •
        ι ((γs.map vec).foldr (fun x h => φ x h 1) f) := by
  induction γs with
  | nil => simp [cableExponent]
  | cons γ γs ih =>
    have hpos := hγs γ List.mem_cons_self
    have hγs' : ∀ γ' ∈ γs, 0 < (vec γ').1 := fun γ' h => hγs γ' (List.mem_cons_of_mem _ h)
    have hhom := isWeightedHomogeneous_foldr hφ (xs := γs.map vec) (by simpa using hγs') hf
    have hstep := algHom_intertwines ι (χ γ) (φ (vec γ))
      (c := ((l ^ (vec γ).1 * m ^ (vec γ).2 : Kˣ) : K)) (fun k hk a => by
        rw [hχ γ hpos k hk a, ← Units.val_pow_eq_pow_val, mul_pow, ← zpow_natCast,
          ← zpow_natCast (m ^ (vec γ).2), ← zpow_mul, ← zpow_mul, mul_comm (vec γ).1,
          mul_comm (vec γ).2]) hhom 1
    rw [map_one ι] at hstep
    simp only [List.foldr_cons, List.map_cons]
    rw [ih hγs', hcab, map_smul, LinearMap.smul_apply, hstep, smul_smul,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 2
    simp only [cableExponent, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, zpow_add, ← zpow_natCast]
    rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (vec γ).1, mul_comm (vec γ).2,
      mul_mul_mul_comm]

end Iterated

end SkeinStructure

end
