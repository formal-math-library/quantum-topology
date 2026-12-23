import Canon.NumberTheory.ModularForms.ModularSymbols.Manin
import Mathlib.RingTheory.Flat.TorsionFree

open Matrix MvPolynomial CongruenceSubgroup OnePoint ModularSymbols SubgroupModularSymbols
open scoped MatrixGroups TensorProduct

noncomputable section

namespace ModularSymbols.ManinSanity

/-- `Y ∈ ℚ[X,Y]_1`. -/
def polyY : homogeneousSubmodule (Fin 2) ℚ (3 - 2) :=
  ⟨X 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℚ 1)⟩

/-- `Y ∈ ℤ[X,Y]_1`. -/
def polyYInt : homogeneousSubmodule (Fin 2) ℤ (3 - 2) :=
  ⟨X 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 1)⟩

/-- The monomial `X^i Y^{k-2-i} ∈ ℤ[X,Y]_{k-2}`. -/
def maninMonomial (k : ℕ) (i : Fin (k - 1)) : homogeneousSubmodule (Fin 2) ℤ (k - 2) :=
  ⟨X 0 ^ (i : ℕ) * X 1 ^ (k - 2 - i), by
    have hi : (i : ℕ) + (k - 2 - i) = k - 2 := by have := i.isLt; omega
    exact (mem_homogeneousSubmodule _ _).2 (by
      simpa only [hi] using (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i).mul
        (isHomogeneous_X_pow (1 : Fin 2) (k - 2 - i)))⟩

/-- Example (Algorithm 8.29, `N = 6`): `(4, 1)` reduces to `(2, 5)`, `2 = gcd(4, 6)`, and
`(4, 1) = 5 · (2, 5)`.
Catalogue: nt-con-reduction-in-p1-z-nz-to-canonical-form. -/
theorem p1Reduce_six_four_one : ZMod.p1Reduce 6 4 1 = ((2, 5), 5) := by decide +kernel

/-- Edge cases: `(0, 5)` reduces to `(0, 1)` with scalar `5`; `(2, 4)` is not in `ℙ¹(ℤ/6ℤ)` and
gives `((0, 0), 0)`.
Catalogue: nt-con-reduction-in-p1-z-nz-to-canonical-form. -/
theorem p1Reduce_six_edge :
    ZMod.p1Reduce 6 0 5 = ((0, 1), 5) ∧ ZMod.p1Reduce 6 2 4 = ((0, 0), 0) := by decide +kernel

/-- The canonical form depends only on the class: `(5u, 5v)` and `(u, v)` reduce alike mod `6`.
Catalogue: nt-con-reduction-in-p1-z-nz-to-canonical-form. -/
theorem p1Reduce_six_unit_invariant :
    ∀ u v : ZMod 6, (ZMod.p1Reduce 6 (5 * u) (5 * v)).1 = (ZMod.p1Reduce 6 u v).1 := by
  decide +kernel

/-- The scalar law `(u, v) = s (u₀, v₀)` for every point of `ℙ¹(ℤ/6ℤ)`.
Catalogue: nt-con-reduction-in-p1-z-nz-to-canonical-form. -/
theorem p1Reduce_six_scalar : ∀ u v : ZMod 6, (u.val.gcd v.val).gcd 6 = 1 →
    (ZMod.p1Reduce 6 u v).2 * (ZMod.p1Reduce 6 u v).1.1 = u ∧
      (ZMod.p1Reduce 6 u v).2 * (ZMod.p1Reduce 6 u v).1.2 = v := by
  decide +kernel

/-- `#ℙ¹(ℤ/6ℤ) = ψ(6) = 6 · (3/2) · (4/3) = 12`.
Catalogue: nt-con-listing-all-elements-of-p1-z-nz. -/
theorem p1List_six_length : (ZMod.p1List 6).length = 12 := by decide +kernel

/-- Degenerate case: `ℙ¹(ℤ/1ℤ)` is one point.
Catalogue: nt-con-listing-all-elements-of-p1-z-nz. -/
theorem p1List_one : ZMod.p1List 1 = [(0, 0)] := by decide +kernel

/-- `(i, 0, 1) = X^i Y^{k-2-i} {0, ∞}` in `M_k(Γ₀(N))` (Stein: `[P, (0, 1)] = P {0, ∞}`).
Catalogue: nt-not-manin-symbols. -/
theorem gamma0ManinSymbol_zero_one (k N : ℕ) (i : Fin (k - 1))
    (h : ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod N) = 0 ∧ ((γ 1 1 : ℤ) : ZMod N) = 1) :
    gamma0ManinSymbol k N i 0 1 h =
      SubgroupModularSymbols.mk k (Gamma0 N)
        (maninMonomial k i ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) :=
  congrArg (Submodule.mkQ (Submodule.torsion ℤ
      (Representation.Coinvariants ((WeightModularSymbols.rep k).comp (Gamma0 N).subtype))))
    (Representation.Coinvariants.mk_self_apply
      ((WeightModularSymbols.rep k).comp (Gamma0 N).subtype)
      ⟨h.choose, Gamma0_mem.2 h.choose_spec.1⟩
      (maninMonomial k i ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞))

/-- `(i, t u, t v) = (i, u, v)`: the triple depends on `(u, v)` only up to scalars.
Catalogue: nt-not-manin-symbols. -/
theorem gamma0ManinSymbol_smul (k N : ℕ) (i : Fin (k - 1)) (t u v : ZMod N)
    (h : ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod N) = u ∧ ((γ 1 1 : ℤ) : ZMod N) = v)
    (h' : ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod N) = t * u ∧ ((γ 1 1 : ℤ) : ZMod N) = t * v) :
    gamma0ManinSymbol k N i (t * u) (t * v) h' = gamma0ManinSymbol k N i u v h := by
  have e := h.choose_spec
  have e' := h'.choose_spec
  have hmem : h.choose * h'.choose⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [adjugate_fin_two, mul_apply, Fin.sum_univ_two, e.1, e.2, e'.1, e'.2]
    ring
  have hq : (Quotient.mk'' h'.choose : Quotient (QuotientGroup.rightRel (Gamma0 N))) =
      Quotient.mk'' h.choose :=
    Quotient.sound' (QuotientGroup.rightRel_apply.2 hmem)
  have hev (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
      ManinSymbols.eval k (Gamma0 N) (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1) =
        maninSymbol k (Gamma0 N) g P := by
    show (Finsupp.linearCombination ℤ (Quotient.lift (maninSymbol k (Gamma0 N)) _)
      (Finsupp.single (Quotient.mk'' g) 1)) P = _
    rw [Finsupp.linearCombination_single, one_smul]
    all_goals rfl
  simp only [gamma0ManinSymbol]
  rw [← hev, ← hev, hq]

/-- `η` acts on `ℙ¹(ℚ)` by `α ↦ -α` and fixes `∞`.
Catalogue: nt-def-star-involution. -/
theorem eta_smul (a : ℚ) :
    eta ℚ • (a : OnePoint ℚ) = ((-a : ℚ) : OnePoint ℚ) ∧ eta ℚ • (∞ : OnePoint ℚ) = ∞ := by
  refine ⟨?_, ?_⟩
  · rw [OnePoint.smul_some_eq_ite]; simp [eta]
  · rw [OnePoint.smul_infty_eq_ite]; simp [eta]

/-- `η {a, b} = {-a, -b}` in `M₂`.
Catalogue: nt-def-star-involution. -/
theorem glRep_eta_symbol (a b : ℚ) :
    glRep (eta ℚ) (symbol (a : OnePoint ℚ) (b : OnePoint ℚ)) =
      symbol ((-a : ℚ) : OnePoint ℚ) ((-b : ℚ) : OnePoint ℚ) := by
  change (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.mapDomain (eta ℚ • ·)
    (Finsupp.single ((a : OnePoint ℚ), (b : OnePoint ℚ)) (1 : ℤ)))) : ModularSymbols) = _
  rw [Finsupp.mapDomain_single, Prod.smul_mk, (eta_smul a).1, (eta_smul b).1]
  rfl

/-- Through the adjugate `η` sends `Y` to `-Y` (`P(X, Y) ↦ P(X, -Y)`, not `P(-X, Y)`).
Catalogue: nt-def-star-involution. -/
theorem glPolyRep_eta_Y :
    ((glPolyRep ℚ (3 - 2) (eta ℚ) polyY : homogeneousSubmodule (Fin 2) ℚ (3 - 2)) :
      MvPolynomial (Fin 2) ℚ) = -X 1 := by
  simp [glPolyRep, polyY, eta, adjugate_fin_two, Fin.sum_univ_two]

/-- `Γ₀(N)` satisfies `η Γ₀(N) η ⊆ Γ₀(N)`, the standing hypothesis of `ι*`.
Catalogue: nt-def-star-involution. -/
theorem isEtaStable_gamma0 (N : ℕ) : ∀ g ∈ (Gamma0 N).map (SpecialLinearGroup.mapGL ℚ),
    eta ℚ * g * eta ℚ ∈ (Gamma0 N).map (SpecialLinearGroup.mapGL ℚ) := by
  intro g hg
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
  refine Subgroup.mem_map.2 ⟨⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    have h := γ.det_coe
    rw [det_fin_two] at h; rw [det_fin_two_of]; linear_combination h⟩, Gamma0_mem.2 ?_,
    Units.ext ?_⟩
  · simp [Gamma0_mem.1 hγ]
  · change Matrix.map !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] (algebraMap ℤ ℚ) = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eta, mul_apply, vecMul, dotProduct, Fin.sum_univ_two]

/-- Test (8.5.7) on `M_3`: `ι*(Y {a, b}) = -(-Y) {-a, -b} = Y {-a, -b}`.
Catalogue: nt-def-star-involution. -/
theorem star_Y (a b : ℚ) :
    WeightModularSymbols.star 3 (polyYInt ⊗ₜ symbol (a : OnePoint ℚ) (b : OnePoint ℚ)) =
      polyYInt ⊗ₜ symbol ((-a : ℚ) : OnePoint ℚ) ((-b : ℚ) : OnePoint ℚ) := by
  rw [WeightModularSymbols.star]
  erw [TensorProduct.map_tmul]
  rw [glRep_eta_symbol]
  congr 1
  apply Subtype.ext
  simp [glPolyRep, polyYInt, eta, adjugate_fin_two, Fin.sum_univ_two]

/-- `ι*` is an involution on `M_k`.
Catalogue: nt-def-star-involution. -/
theorem star_star (k : ℕ) (x : WeightModularSymbols k) :
    WeightModularSymbols.star k (WeightModularSymbols.star k x) = x := by
  have h1 : eta ℤ * eta ℤ = 1 := Units.ext (eta ℤ).val_inv
  have h2 : eta ℚ * eta ℚ = 1 := Units.ext (eta ℚ).val_inv
  have hA : (-glPolyRep ℤ (k - 2) (eta ℤ)) * (-glPolyRep ℤ (k - 2) (eta ℤ)) = 1 :=
    LinearMap.ext fun P => by
      change -(glPolyRep ℤ (k - 2) (eta ℤ) (-(glPolyRep ℤ (k - 2) (eta ℤ) P))) = P
      rw [map_neg, neg_neg, ← Module.End.mul_apply, ← map_mul, h1, map_one, Module.End.one_apply]
  have hB : glRep (eta ℚ) * glRep (eta ℚ) = 1 := by rw [← map_mul, h2, map_one]
  have e := TensorProduct.map_mul (-glPolyRep ℤ (k - 2) (eta ℤ)) (-glPolyRep ℤ (k - 2) (eta ℤ))
    (glRep (eta ℚ)) (glRep (eta ℚ))
  rw [hA, hB, Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id] at e
  exact (LinearMap.congr_fun e x).symm

/-- Test (8.5.7) in `M_3(Γ₀(N); ℚ)`: `ι*(Y {a, b}) = Y {-a, -b}`.
Catalogue: nt-def-star-involution. -/
theorem ratStar_Y (N : ℕ) (a b : ℚ) :
    ratStar 3 (Gamma0 N) (isEtaStable_gamma0 N)
        (Representation.Coinvariants.mk _ (polyY ⊗ₜ symbol (a : OnePoint ℚ) (b : OnePoint ℚ))) =
      Representation.Coinvariants.mk _
        (polyY ⊗ₜ symbol ((-a : ℚ) : OnePoint ℚ) ((-b : ℚ) : OnePoint ℚ)) := by
  have hY : glPolyRep ℚ (3 - 2) (eta ℚ) polyY = -polyY :=
    Subtype.ext (by simp [glPolyRep, polyY, eta, adjugate_fin_two, Fin.sum_univ_two])
  have h3 : WeightModularSymbols.ratRep 3 (eta ℚ)
      (polyY ⊗ₜ symbol (a : OnePoint ℚ) (b : OnePoint ℚ)) = glPolyRep ℚ (3 - 2) (eta ℚ) polyY ⊗ₜ
        glRep (eta ℚ) (symbol (a : OnePoint ℚ) (b : OnePoint ℚ)) :=
    rfl
  simp only [ratStar, Representation.Coinvariants.lift_mk, LinearMap.neg_apply,
    LinearMap.comp_apply]
  rw [h3, hY, glRep_eta_symbol, TensorProduct.neg_tmul, map_neg, neg_neg]

/-- `ι*` is an involution on `M_k(Γ₀(N); ℚ)`.
Catalogue: nt-def-star-involution. -/
theorem ratStar_ratStar (k N : ℕ) (y : RatCoinvariants k (Gamma0 N)) :
    ratStar k (Gamma0 N) (isEtaStable_gamma0 N) (ratStar k (Gamma0 N) (isEtaStable_gamma0 N) y) =
      y := by
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
  have h : eta ℚ * eta ℚ = 1 := Units.ext (eta ℚ).val_inv
  simp only [ratStar, Representation.Coinvariants.lift_mk, LinearMap.neg_apply,
    LinearMap.comp_apply, map_neg, neg_neg]
  rw [← Module.End.mul_apply, ← map_mul, h, map_one, Module.End.one_apply]

/-- `M₂` is torsion-free, hence flat over `ℤ`. -/
theorem flat_modularSymbols : Module.Flat ℤ ModularSymbols :=
  (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 (Submodule.QuotientTorsion.torsion_eq_bot)

/-- `M_k → M_k ⊗ ℚ` is injective (`M₂` is flat). -/
theorem toOverRat_injective (k : ℕ) : Function.Injective (WeightModularSymbols.toOverRat k) := by
  have := flat_modularSymbols
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := ModularSymbols) _ ?_
  intro P Q h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  exact MvPolynomial.map_injective _ (RingHom.injective_int _) h'

/-- Clearing denominators in `ℚ[X, Y]`. -/
theorem exists_map_eq_smul (p : MvPolynomial (Fin 2) ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧
      ∃ q : MvPolynomial (Fin 2) ℤ, MvPolynomial.map (Int.castRingHom ℚ) q = d • p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    refine ⟨c.den, by exact_mod_cast c.den_ne_zero, monomial m c.num, ?_⟩
    rw [map_monomial, smul_monomial, zsmul_eq_mul]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, p', hp'⟩ := hp
    obtain ⟨d₂, hd₂, q', hq'⟩ := hq
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • p' + d₁ • q', ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hp', hq', smul_add, smul_smul, smul_smul, mul_comm d₂]

/-- Every element of `M_k ⊗ ℚ` has a nonzero integer multiple in the image of `M_k`. -/
theorem exists_toOverRat_eq_smul (k : ℕ) (v : WeightModularSymbols.OverRat k) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ w, WeightModularSymbols.toOverRat k w = d • v := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by rw [map_zero, smul_zero]⟩
  | add x y hx hy =>
    obtain ⟨d₁, hd₁, x', hx'⟩ := hx
    obtain ⟨d₂, hd₂, y', hy'⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • x' + d₁ • y', ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hx', hy', smul_add, smul_smul, smul_smul, mul_comm d₂]
  | tmul P s =>
    obtain ⟨d, hd, q, hq⟩ := exists_map_eq_smul (P : MvPolynomial (Fin 2) ℚ)
    have hqh : q ∈ homogeneousSubmodule (Fin 2) ℤ (k - 2) := by
      rw [mem_homogeneousSubmodule]
      intro m hm
      have hP := (mem_homogeneousSubmodule _ _).1 P.2
      apply hP
      have h1 := congrArg (coeff m) hq
      rw [coeff_map, coeff_smul] at h1
      intro h0
      rw [h0, smul_zero] at h1
      exact hm (by simpa using h1)
    refine ⟨d, hd, ⟨q, hqh⟩ ⊗ₜ s, ?_⟩
    rw [TensorProduct.smul_tmul']
    change (⟨MvPolynomial.map (Int.castRingHom ℚ) q, _⟩ :
      homogeneousSubmodule (Fin 2) ℚ (k - 2)) ⊗ₜ s = _
    congr 1
    exact Subtype.ext hq

/-- `M_k → M_k ⊗ ℚ` intertwines `SL(2, ℤ) → GL(2, ℚ)`. -/
theorem toOverRat_rep (k : ℕ) (g : SL(2, ℤ)) (x : WeightModularSymbols k) :
    WeightModularSymbols.toOverRat k (WeightModularSymbols.rep k g x) =
      WeightModularSymbols.ratRep k (SpecialLinearGroup.mapGL ℚ g)
        (WeightModularSymbols.toOverRat k x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul P s =>
    have h1 (Q : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (t : ModularSymbols) :
        WeightModularSymbols.toOverRat k (Q ⊗ₜ t) = ⟨MvPolynomial.map (Int.castRingHom ℚ) Q,
          (mem_homogeneousSubmodule _ _).2 (((mem_homogeneousSubmodule _ _).1 Q.2).map _)⟩ ⊗ₜ t :=
      rfl
    have h2 : WeightModularSymbols.rep k g (P ⊗ₜ s) = ModularSymbols.polyRep ℤ (k - 2) g P ⊗ₜ
        ModularSymbols.glRep (SpecialLinearGroup.mapGL ℚ g) s :=
      rfl
    have h3 (h : GL (Fin 2) ℚ) (Q : homogeneousSubmodule (Fin 2) ℚ (k - 2)) (t : ModularSymbols) :
        WeightModularSymbols.ratRep k h (Q ⊗ₜ t) =
          ModularSymbols.glPolyRep ℚ (k - 2) h Q ⊗ₜ ModularSymbols.glRep h t :=
      rfl
    rw [h2, h1, h1, h3]
    congr 1
    apply Subtype.ext
    change MvPolynomial.map _ (aeval _ (P : MvPolynomial (Fin 2) ℤ)) =
      aeval _ (MvPolynomial.map _ _)
    rw [← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom (aeval _), ← RingHom.comp_apply,
      ← RingHom.comp_apply]
    congr 1
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · simp only [Int.cast_eq, eq_intCast, aeval_eq_bind₁, map_intCast]
    · fin_cases i <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Int.cast_eq, eq_intCast,
          Int.cast_neg, neg_mul, aeval_eq_bind₁, Fin.zero_eta, Fin.mk_one, RingHom.coe_comp,
          RingHom.coe_coe, Function.comp_apply, bind₁_X_right, cons_val_zero, cons_val_one,
          cons_val_fin_one, map_add, map_mul, map_intCast, map_X, map_neg,
          SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
          SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Int.coe_castRingHom,
          adjugate_fin_two, map_apply, of_apply, cons_val', Fin.sum_univ_two]

/-- `toRatCoinvariants` on the class of `w ∈ M_k`. -/
theorem toRatCoinvariants_mk (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (w : WeightModularSymbols k) :
    toRatCoinvariants k Γ (SubgroupModularSymbols.mk k Γ w) =
      Representation.Coinvariants.mk _ (WeightModularSymbols.toOverRat k w) :=
  rfl

/-- `M_k(Γ) → M_k(Γ; ℚ)` is injective: `M_k(Γ)` is torsion-free and coinvariants commute with
`- ⊗ ℚ` (any `Γ`). This is the embedding the eigenspaces `S_k(Γ)^±` are read through.
Catalogue: nt-def-plus-and-minus-eigenspaces-of-the-star-involution. -/
theorem toRatCoinvariants_injective (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    Function.Injective (toRatCoinvariants k Γ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective _ c
  change toRatCoinvariants k Γ (SubgroupModularSymbols.mk k Γ w) = 0 at hx
  rw [toRatCoinvariants_mk, Representation.Coinvariants.mk_eq_zero] at hx
  let ρ := (WeightModularSymbols.rep k).comp Γ.subtype
  let φ := WeightModularSymbols.toOverRat k
  have key : ∀ u ∈ Representation.Coinvariants.ker
      ((WeightModularSymbols.ratRep k).comp (Γ.map (SpecialLinearGroup.mapGL ℚ)).subtype),
      ∃ d : ℤ, d ≠ 0 ∧ ∃ r ∈ Representation.Coinvariants.ker ρ, φ r = d • u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨g, v⟩, rfl⟩ := hu
      obtain ⟨g₀, hg₀, hg⟩ := Subgroup.mem_map.1 g.2
      obtain ⟨d, hd, w', hw'⟩ := exists_toOverRat_eq_smul k v
      refine ⟨d, hd, ρ ⟨g₀, hg₀⟩ w' - w', Representation.Coinvariants.sub_mem_ker _ _, ?_⟩
      change φ (WeightModularSymbols.rep k g₀ w' - w') = _
      rw [map_sub, toOverRat_rep, hg, smul_sub]
      change _ = d • (WeightModularSymbols.ratRep k (g : GL (Fin 2) ℚ)) v - d • v
      rw [← map_zsmul, ← hw']
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by rw [map_zero, smul_zero]⟩
    | add u v _ _ hu hv =>
      obtain ⟨d₁, hd₁, r₁, hr₁, e₁⟩ := hu
      obtain ⟨d₂, hd₂, r₂, hr₂, e₂⟩ := hv
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • r₁ + d₁ • r₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hr₁) (Submodule.smul_mem _ _ hr₂), ?_⟩
      rw [map_add, map_zsmul, map_zsmul, e₁, e₂, smul_add, smul_smul, smul_smul, mul_comm d₂]
    | smul a u _ hu =>
      obtain ⟨d, hd, r, hr, e⟩ := hu
      refine ⟨a.den * d, mul_ne_zero (by exact_mod_cast a.den_ne_zero) hd, a.num • r,
        Submodule.smul_mem _ _ hr, ?_⟩
      rw [map_zsmul, e, smul_smul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
        smul_smul]
      congr 1
      push_cast
      rw [mul_comm (a.den : ℚ) (d : ℚ), mul_assoc, Rat.den_mul_eq_num, mul_comm]
  obtain ⟨d, hd, r, hr, e⟩ := key _ hx
  have hdw : d • w = r := toOverRat_injective k (by rw [map_zsmul, e])
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  refine ⟨⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩, ?_⟩
  change d • Representation.Coinvariants.mk ρ w = 0
  rw [← map_zsmul, hdw, Representation.Coinvariants.mk_eq_zero]
  exact hr

/-- `x ∈ S_k(Γ₀(N))^ε` iff `x` is cuspidal and `ι* x = ε x`.
Catalogue: nt-def-plus-and-minus-eigenspaces-of-the-star-involution. -/
theorem mem_cuspidalSign_iff (k N : ℕ) (ε : ℤˣ) (x : SubgroupModularSymbols k (Gamma0 N)) :
    x ∈ cuspidalSign k (Gamma0 N) (isEtaStable_gamma0 N) ε ↔ x ∈ cuspidal k (Gamma0 N) ∧
      ratStar k (Gamma0 N) (isEtaStable_gamma0 N) (toRatCoinvariants k (Gamma0 N) x) =
        ((ε : ℤ) : ℚ) • toRatCoinvariants k (Gamma0 N) x := by
  simp only [cuspidalSign, Submodule.mem_inf, Submodule.mem_comap, Submodule.restrictScalars_mem,
    Module.End.mem_eigenspace_iff]

/-- `S_k^+ ∩ S_k^-` is zero in `M_k(Γ₀(N); ℚ)`: the two signs are distinct eigenvalues.
Catalogue: nt-def-plus-and-minus-eigenspaces-of-the-star-involution. -/
theorem toRat_eq_zero_of_mem_plus_minus (k N : ℕ) (x : SubgroupModularSymbols k (Gamma0 N))
    (h₁ : x ∈ cuspidalSign k (Gamma0 N) (isEtaStable_gamma0 N) 1)
    (h₂ : x ∈ cuspidalSign k (Gamma0 N) (isEtaStable_gamma0 N) (-1)) :
    toRatCoinvariants k (Gamma0 N) x = 0 := by
  have a := ((mem_cuspidalSign_iff k N 1 x).1 h₁).2
  have b := ((mem_cuspidalSign_iff k N (-1) x).1 h₂).2
  rw [a] at b
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul] at b
  have h2 : (2 : ℚ) • toRatCoinvariants k (Gamma0 N) x = 0 := by
    rw [two_smul]; nth_rewrite 2 [b]; exact add_neg_cancel _
  calc toRatCoinvariants k (Gamma0 N) x
      = (2⁻¹ : ℚ) • ((2 : ℚ) • toRatCoinvariants k (Gamma0 N) x) := by
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = 0 := by rw [h2, smul_zero]

/-- `S_k(Γ)⁺ ∩ S_k(Γ)⁻ = 0` in `M_k(Γ)` itself (not only after `⊗ ℚ`), for every `η`-stable `Γ`:
`ι* x = x = -x` forces `x = 0` in `M_k(Γ; ℚ)`, and `M_k(Γ) → M_k(Γ; ℚ)` is injective.
Catalogue: nt-def-plus-and-minus-eigenspaces-of-the-star-involution. -/
theorem cuspidalSign_inf_eq_bot (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) :
    cuspidalSign k Γ hΓ 1 ⊓ cuspidalSign k Γ hΓ (-1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  simp only [cuspidalSign, Submodule.mem_inf, Submodule.mem_comap, Submodule.restrictScalars_mem,
    Module.End.mem_eigenspace_iff] at hx
  obtain ⟨⟨-, h₁⟩, ⟨-, h₂⟩⟩ := hx
  rw [h₁] at h₂
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul] at h₂
  apply toRatCoinvariants_injective k Γ
  rw [map_zero]
  have h2 : (2 : ℚ) • toRatCoinvariants k Γ x = 0 := by
    rw [two_smul]; nth_rewrite 2 [h₂]; exact add_neg_cancel _
  calc toRatCoinvariants k Γ x
      = (2⁻¹ : ℚ) • ((2 : ℚ) • toRatCoinvariants k Γ x) := by
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = 0 := by rw [h2, smul_zero]

/-- Degenerate case `ι = 1`: nothing is killed, `V⁺ = V` (here `V = ℚ`).
Catalogue: nt-def-plus-one-quotient-of-modular-symbols. -/
theorem plusOneQuotient_one_injective :
    Function.Injective (Submodule.Quotient.mk : ℚ → plusOneQuotient (1 : Module.End ℚ ℚ)) := by
  intro a b h
  rw [Submodule.Quotient.eq, sub_self, LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at h
  exact h

/-- Degenerate case `ι = -1`: `V⁺ = 0` (here `V = ℚ`).
Catalogue: nt-def-plus-one-quotient-of-modular-symbols. -/
theorem plusOneQuotient_neg_one_subsingleton :
    Subsingleton (plusOneQuotient (-1 : Module.End ℚ ℚ)) := by
  refine Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 fun y => ⟨-y / 2, ?_⟩)
  rw [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.one_apply]
  ring

/-- In `M_k(Γ₀(N); ℚ)⁺` the classes of `ι* y` and `y` agree.
Catalogue: nt-def-plus-part-1-eigenspace-of-the-star-involution-of-a-space-of. -/
theorem gamma0PlusPart_mk_ratStar (k N : ℕ) (y : RatCoinvariants k (Gamma0 N)) :
    (Submodule.Quotient.mk (ratStar k (Gamma0 N) (isEtaStable_gamma0 N) y) : gamma0PlusPart k N) =
      Submodule.Quotient.mk y := by
  rw [Submodule.Quotient.eq]
  exact ⟨y, by rw [LinearMap.sub_apply, Module.End.one_apply]⟩

/-- A `-1`-eigenvector of `ι*` is zero in the plus part.
Catalogue: nt-def-plus-part-1-eigenspace-of-the-star-involution-of-a-space-of. -/
theorem gamma0PlusPart_mk_eq_zero_of_neg (k N : ℕ) (y : RatCoinvariants k (Gamma0 N))
    (hy : ratStar k (Gamma0 N) (isEtaStable_gamma0 N) y = -y) :
    (Submodule.Quotient.mk y : gamma0PlusPart k N) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨-((2 : ℚ)⁻¹ • y), ?_⟩
  rw [LinearMap.sub_apply, Module.End.one_apply, map_neg, _root_.map_smul, hy, smul_neg, neg_neg,
    sub_neg_eq_add, ← add_smul]
  norm_num

/-- Sign `0`: the presentation kills exactly the kernel of `Manin symbols → M_k(Γ₀(N); ℚ)`.
Catalogue: nt-con-refined-algorithm-for-the-modular-symbols-presentation. -/
theorem maninPresentation_zero_eq_zero_iff (k N : ℕ) (x : ManinSymbols k (Gamma0 N)) :
    maninPresentation k (Gamma0 N) (isEtaStable_gamma0 N) 0 x = 0 ↔
      toRatCoinvariants k (Gamma0 N) (ManinSymbols.eval k (Gamma0 N) x) = 0 := by
  change Submodule.Quotient.mk (toRatCoinvariants k (Gamma0 N) (ManinSymbols.eval k (Gamma0 N) x)) =
    0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w, hw⟩
    rw [← hw]
    change (0 : ℚ) • (ratStar k (Gamma0 N) (isEtaStable_gamma0 N) w - (0 : ℚ) • w) = 0
    exact zero_smul ℚ _
  · intro h0
    exact ⟨0, by rw [map_zero, h0]⟩

/-- `{α, α} = 0` in `M₂`. -/
theorem symbol_self (α : OnePoint ℚ) : symbol α α = 0 := by
  have hrel : (3 : ℤ) • Finsupp.single (α, α) (1 : ℤ) ∈ threeTermRelations := by
    have h : Finsupp.single (α, α) (1 : ℤ) + Finsupp.single (α, α) 1 + Finsupp.single (α, α) 1 ∈
        threeTermRelations := Submodule.subset_span ⟨(α, α, α), rfl⟩
    convert h using 1
    rw [← Finsupp.single_add, ← Finsupp.single_add, Finsupp.smul_single]
    norm_num
  rw [symbol, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  exact ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩,
    (Submodule.Quotient.mk_smul _ (3 : ℤ) _).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hrel)⟩

/-- `{β, α} = -{α, β}` in `M₂`. -/
theorem symbol_swap (α β : OnePoint ℚ) : symbol β α = -symbol α β := by
  have hg : Finsupp.single (α, β) (1 : ℤ) + Finsupp.single (β, α) 1 + Finsupp.single (α, α) 1 ∈
      threeTermRelations := Submodule.subset_span ⟨(α, β, α), rfl⟩
  have h : symbol α β + symbol β α + symbol α α = 0 := by
    simp only [symbol, ← Submodule.Quotient.mk_add]
    rw [(Submodule.Quotient.mk_eq_zero _).2 hg, Submodule.Quotient.mk_zero]
  rw [symbol_self, add_zero] at h
  exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h)

/-- `S {0, ∞} = {∞, 0}`. -/
theorem glRep_S_symbol :
    glRep (SpecialLinearGroup.mapGL ℚ ModularGroup.S) (symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
      symbol ∞ ((0 : ℚ) : OnePoint ℚ) := by
  change (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.mapDomain
    (SpecialLinearGroup.mapGL ℚ ModularGroup.S • ·)
    (Finsupp.single (((0 : ℚ) : OnePoint ℚ), ∞) (1 : ℤ)))) : ModularSymbols) = _
  rw [Finsupp.mapDomain_single, Prod.smul_mk, OnePoint.smul_some_eq_ite,
    OnePoint.smul_infty_eq_ite]
  simp [ModularGroup.coe_S]
  rfl

/-- The value of a formal Manin symbol `[P, Γ g]`. -/
theorem eval_tmul_single (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (n : ℤ) :
    ManinSymbols.eval k Γ (P ⊗ₜ Finsupp.single (Quotient.mk'' g) n) =
      n • maninSymbol k Γ g P := by
  show (Finsupp.linearCombination ℤ (Quotient.lift (maninSymbol k Γ) _)
    (Finsupp.single (Quotient.mk'' g) n)) P = _
  rw [Finsupp.linearCombination_single]
  rfl

/-- `[P, Γ g]` evaluates to the Manin symbol `g (P {0, ∞})`. -/
theorem eval_tmul_single_one (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    ManinSymbols.eval k Γ (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1) = maninSymbol k Γ g P := by
  show (Finsupp.linearCombination ℤ (Quotient.lift (maninSymbol k Γ) _)
    (Finsupp.single (Quotient.mk'' g) 1)) P = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- `[P, Γ g] h = [h⁻¹ P, Γ g h]`. -/
theorem rightRep_tmul_single (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (g h : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (n : ℤ) :
    ManinSymbols.rightRep k Γ (MulOpposite.op h) (P ⊗ₜ Finsupp.single (Quotient.mk'' g) n) =
      polyRep ℤ (k - 2) h⁻¹ P ⊗ₜ Finsupp.single (Quotient.mk'' (g * h)) n := by
  change polyRep ℤ (k - 2) h⁻¹ P ⊗ₜ Finsupp.mapDomain (Quotient.map' (· * h) _)
    (Finsupp.single (Quotient.mk'' g) n) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- `[S⁻¹ P, g S] = g (P {S 0, S ∞}) = -[P, g]`. -/
theorem maninSymbol_mul_S (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    maninSymbol k Γ (g * ModularGroup.S) (polyRep ℤ (k - 2) ModularGroup.S⁻¹ P) =
      -maninSymbol k Γ g P := by
  have e : WeightModularSymbols.rep k ModularGroup.S
      (polyRep ℤ (k - 2) ModularGroup.S⁻¹ P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
        -(P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) := by
    change polyRep ℤ (k - 2) ModularGroup.S (polyRep ℤ (k - 2) ModularGroup.S⁻¹ P) ⊗ₜ
      glRep (SpecialLinearGroup.mapGL ℚ ModularGroup.S) (symbol ((0 : ℚ) : OnePoint ℚ) ∞) = _
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      glRep_S_symbol, symbol_swap, TensorProduct.tmul_neg]
  change SubgroupModularSymbols.mk k Γ (WeightModularSymbols.rep k (g * ModularGroup.S)
      (polyRep ℤ (k - 2) ModularGroup.S⁻¹ P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) =
    -SubgroupModularSymbols.mk k Γ (WeightModularSymbols.rep k g
      (P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞))
  rw [map_mul, Module.End.mul_apply, e, map_neg, map_neg]

/-- `maninPresentation` sends `x` to the class of its value in `M_k(Γ; ℚ)`. -/
theorem maninPresentation_apply (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (ε : SignType)
    (x : ManinSymbols k Γ) :
    maninPresentation k Γ hΓ ε x =
      Submodule.Quotient.mk (toRatCoinvariants k Γ (ManinSymbols.eval k Γ x)) :=
  rfl

/-- A formal symbol whose value in `M_k(Γ)` is `0` is killed by the presentation. -/
theorem maninPresentation_eq_zero_of_eval (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (ε : SignType)
    (x : ManinSymbols k Γ) (h : ManinSymbols.eval k Γ x = 0) :
    maninPresentation k Γ hΓ ε x = 0 := by
  have h2 : toRatCoinvariants k Γ (ManinSymbols.eval k Γ x) = 0 := by rw [h, map_zero]
  simp only [maninPresentation_apply, h2, Submodule.Quotient.mk_zero]

/-- `[P, Γ g] + [P, Γ g] S = 0` in `M_k(Γ)`. -/
theorem eval_add_eval_rightRep_S_single (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (n : ℤ) :
    ManinSymbols.eval k Γ (P ⊗ₜ Finsupp.single (Quotient.mk'' g) n) +
      ManinSymbols.eval k Γ (ManinSymbols.rightRep k Γ (MulOpposite.op ModularGroup.S)
        (P ⊗ₜ Finsupp.single (Quotient.mk'' g) n)) = 0 := by
  rw [rightRep_tmul_single, eval_tmul_single, eval_tmul_single, maninSymbol_mul_S, smul_neg,
    add_neg_cancel]

/-- `x + x S` evaluates to `0` in `M_k(Γ)` for `x = P ⊗ c`. -/
theorem eval_add_eval_rightRep_S_tmul (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (c : Quotient (QuotientGroup.rightRel Γ) →₀ ℤ) :
    ManinSymbols.eval k Γ (P ⊗ₜ c) +
      ManinSymbols.eval k Γ (ManinSymbols.rightRep k Γ (MulOpposite.op ModularGroup.S)
        (P ⊗ₜ c)) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, add_zero]
  | add c c' hc hc' =>
    rw [TensorProduct.tmul_add, map_add (ManinSymbols.rightRep k Γ _),
      map_add (ManinSymbols.eval k Γ), map_add (ManinSymbols.eval k Γ), add_add_add_comm,
      hc, hc', add_zero]
  | single q n =>
    induction q using Quotient.inductionOn' with
    | h g => exact eval_add_eval_rightRep_S_single k Γ g P n

/-- `x + x S` evaluates to `0` in `M_k(Γ)`. -/
theorem eval_add_eval_rightRep_S (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (y : ManinSymbols k Γ) :
    ManinSymbols.eval k Γ y +
      ManinSymbols.eval k Γ (ManinSymbols.rightRep k Γ (MulOpposite.op ModularGroup.S) y) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | add y y' hy hy' => rw [map_add, map_add, map_add, add_add_add_comm, hy, hy', add_zero]
  | tmul P c => exact eval_add_eval_rightRep_S_tmul k Γ P c

/-- Manin's two-term S-relation `x + x S = 0` holds in the presentation (sign `0`): the formal
symbol `[P, Γ g] + [S⁻¹ P, Γ g S]` goes to `g (P {0, ∞}) + g (P {∞, 0}) = 0`.
Catalogue: nt-con-refined-algorithm-for-the-modular-symbols-presentation. -/
theorem maninPresentation_S_relation (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (x : ManinSymbols k Γ) :
    maninPresentation k Γ hΓ 0
      (x + ManinSymbols.rightRep k Γ (MulOpposite.op ModularGroup.S) x) = 0 := by
  refine maninPresentation_eq_zero_of_eval k Γ hΓ 0 _ ?_
  rw [map_add]
  exact eval_add_eval_rightRep_S k Γ x

/-- `η g η = (a -b; -c d)` for `g = (a b; c d) ∈ SL(2, ℤ)`. -/
def etaConj (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have h := g.det_coe
    rw [det_fin_two] at h; rw [det_fin_two_of]; linear_combination h⟩

/-- `η g = (η g η) η` in `GL(2, ℚ)`. -/
theorem eta_mul_mapGL (g : SL(2, ℤ)) :
    eta ℚ * SpecialLinearGroup.mapGL ℚ g = SpecialLinearGroup.mapGL ℚ (etaConj g) * eta ℚ := by
  apply Units.ext
  change !![-1, 0; 0, 1] * Matrix.map (g : Matrix (Fin 2) (Fin 2) ℤ) (algebraMap ℤ ℚ) =
    Matrix.map !![g 0 0, -g 0 1; -g 1 0, g 1 1] (algebraMap ℤ ℚ) * !![-1, 0; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

/-- `ι* [y] = -[η y]` on `M_k(Γ; ℚ)`. -/
theorem ratStar_mk (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (v : WeightModularSymbols.OverRat k) :
    ratStar k Γ hΓ (Representation.Coinvariants.mk _ v) =
      -Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k (eta ℚ) v) := by
  simp only [ratStar, Representation.Coinvariants.lift_mk, LinearMap.neg_apply,
    LinearMap.comp_apply]

/-- `η P {0, ∞} = P(X, -Y) {0, ∞}`, compatibly with `M_k → M_k ⊗ ℚ`. -/
theorem ratRep_eta_toOverRat (k : ℕ) (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    WeightModularSymbols.ratRep k (eta ℚ)
        (WeightModularSymbols.toOverRat k (P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) =
      WeightModularSymbols.toOverRat k
        (glPolyRep ℤ (k - 2) (eta ℤ) P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) := by
  have hs : glRep (eta ℚ) (symbol ((0 : ℚ) : OnePoint ℚ) ∞) = symbol ((0 : ℚ) : OnePoint ℚ) ∞ := by
    change (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.mapDomain (eta ℚ • ·)
      (Finsupp.single (((0 : ℚ) : OnePoint ℚ), ∞) (1 : ℤ)))) : ModularSymbols) = _
    rw [Finsupp.mapDomain_single, Prod.smul_mk, (eta_smul 0).1, (eta_smul 0).2, neg_zero]
    rfl
  change glPolyRep ℚ (k - 2) (eta ℚ) ⟨MvPolynomial.map (Int.castRingHom ℚ) P, _⟩ ⊗ₜ
      glRep (eta ℚ) (symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
    ⟨MvPolynomial.map (Int.castRingHom ℚ) (glPolyRep ℤ (k - 2) (eta ℤ) P), _⟩ ⊗ₜ
      symbol ((0 : ℚ) : OnePoint ℚ) ∞
  rw [hs]
  congr 1
  apply Subtype.ext
  change aeval _ (MvPolynomial.map (Int.castRingHom ℚ) (P : MvPolynomial (Fin 2) ℤ)) =
    MvPolynomial.map _ (aeval _ _)
  rw [← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom (aeval _), ← RingHom.comp_apply,
    ← RingHom.comp_apply]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp [eta, adjugate_fin_two, Fin.sum_univ_two]

/-- `[P, g] = g (P {0, ∞})` read in `M_k(Γ; ℚ)`. -/
theorem toRatCoinvariants_maninSymbol (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    toRatCoinvariants k Γ (maninSymbol k Γ g P) =
      Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k
        (SpecialLinearGroup.mapGL ℚ g)
        (WeightModularSymbols.toOverRat k (P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞))) := by
  rw [← toOverRat_rep]
  rfl

/-- `ι* [P, g] = -[P(X, -Y), η g η]` in `M_k(Γ; ℚ)` (the (8.5.8) form forced by the
adjugate action). -/
theorem ratStar_maninSymbol (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    ratStar k Γ hΓ (toRatCoinvariants k Γ (maninSymbol k Γ g P)) =
      -toRatCoinvariants k Γ (maninSymbol k Γ (etaConj g) (glPolyRep ℤ (k - 2) (eta ℤ) P)) := by
  rw [toRatCoinvariants_maninSymbol, toRatCoinvariants_maninSymbol, ratStar_mk,
    ← Module.End.mul_apply, ← map_mul, eta_mul_mapGL, map_mul, Module.End.mul_apply,
    ratRep_eta_toOverRat]

/-- `[P, g] + [P(X, -Y), η g η] = y - ι* y` in `M_k(Γ; ℚ)`, `y = [P, g]`. -/
theorem toRatCoinvariants_eval_eta_pair (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    toRatCoinvariants k Γ (ManinSymbols.eval k Γ (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1 +
      glPolyRep ℤ (k - 2) (eta ℤ) P ⊗ₜ Finsupp.single (Quotient.mk'' (etaConj g)) 1)) =
      toRatCoinvariants k Γ (maninSymbol k Γ g P) -
        ratStar k Γ hΓ (toRatCoinvariants k Γ (maninSymbol k Γ g P)) := by
  have e := ratStar_maninSymbol k Γ hΓ g P
  simp only [map_add, eval_tmul_single_one, e, sub_neg_eq_add]

/-- Sign `+1` relation `x - ι* x = x + x I` (Example 8.37): the symbol `[P, Γ g]` and its `η`-twist
`[P(X, -Y), Γ η g η]` sum to `0` in the `+1` quotient of the presentation.
Catalogue: nt-con-refined-algorithm-for-the-modular-symbols-presentation. -/
theorem maninPresentation_one_eta_relation (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    maninPresentation k Γ hΓ 1 (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1 +
      glPolyRep ℤ (k - 2) (eta ℤ) P ⊗ₜ Finsupp.single (Quotient.mk'' (etaConj g)) 1) = 0 := by
  have h2 : (((1 : SignType) : ℚ) • (ratStar k Γ hΓ - ((1 : SignType) : ℚ) • 1))
      (-toRatCoinvariants k Γ (maninSymbol k Γ g P)) =
      toRatCoinvariants k Γ (maninSymbol k Γ g P) -
        ratStar k Γ hΓ (toRatCoinvariants k Γ (maninSymbol k Γ g P)) := by
    have hc : ((1 : SignType) : ℚ) = 1 := SignType.coe_one
    simp only [hc, one_smul, LinearMap.sub_apply, Module.End.one_apply, map_neg, neg_sub]
  rw [maninPresentation_apply]
  exact (Submodule.Quotient.mk_eq_zero _).2
    ⟨_, h2.trans (toRatCoinvariants_eval_eta_pair k Γ hΓ g P).symm⟩

/-- `ι` is a bijection of `S_k(Γ) ⊕ S̄_k(Γ)`.
Catalogue: nt-def-the-involution-on-modular-forms. -/
theorem starAdjoint_bijective {k : ℕ} {Γ : Subgroup SL(2, ℤ)} (ι : CuspForm.StarAdjoint k Γ) :
    Function.Bijective ι.toLinearMap :=
  Function.Involutive.bijective fun F => by
    rw [← Module.End.mul_apply, ι.involutive, Module.End.one_apply]

/-- The adjunction read backwards: `⟨ι F, ι* x⟩ = ⟨F, x⟩`.
Catalogue: nt-def-the-involution-on-modular-forms. -/
theorem starAdjoint_period_star {k : ℕ} {Γ : Subgroup SL(2, ℤ)} (ι : CuspForm.StarAdjoint k Γ)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k × CuspForm.antiholomorphicSpace Γ k)
    (x : WeightModularSymbols k) :
    WeightModularSymbols.period k (ι.toLinearMap F).1 (ι.toLinearMap F).2
        (WeightModularSymbols.star k x) = WeightModularSymbols.period k F.1 F.2 x := by
  rw [ι.adjoint, star_star]

section StarAdjoint

open UpperHalfPlane ModularForm
open scoped ComplexConjugate

/-- `(f ∣[k] J) τ = conj (f (J • τ))`. -/
theorem slash_J_apply (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) : (f ∣[k] J) τ = conj (f (J • τ)) := by
  simp [slash_def, J_smul]

/-- `J • J • τ = τ`. -/
theorem J_smul_J_smul (τ : ℍ) : J • J • τ = τ := by
  rw [← mul_smul, ← sq, J_sq, one_smul]

/-- `Γ₀(N)` (in `GL(2, ℝ)`) is stable under conjugation by `J`. -/
theorem J_mul_mem_gamma0 (N : ℕ) (g : GL (Fin 2) ℝ) (hg : g ∈ ((Gamma0 N : Subgroup SL(2, ℤ)) :
    Subgroup (GL (Fin 2) ℝ))) : J * g * J ∈ ((Gamma0 N : Subgroup SL(2, ℤ)) :
    Subgroup (GL (Fin 2) ℝ)) := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
  refine Subgroup.mem_map.2 ⟨⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    have h := γ.det_coe
    rw [det_fin_two] at h; rw [det_fin_two_of]; linear_combination h⟩, Gamma0_mem.2 ?_,
    Units.ext ?_⟩
  · simp [Gamma0_mem.1 hγ]
  · change Matrix.map !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] (algebraMap ℤ ℝ) = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, mul_apply, Fin.sum_univ_two, vecMul, dotProduct]

/-- `Γ ⊆ SL(2, ℤ)` is `J`-stable: `J g J ∈ Γ` for `g ∈ Γ` (in `GL(2, ℝ)`), i.e. `η Γ η = Γ`. -/
def JStable (Γ : Subgroup SL(2, ℤ)) : Prop :=
  ∀ g ∈ (Γ : Subgroup (GL (Fin 2) ℝ)), J * g * J ∈ (Γ : Subgroup (GL (Fin 2) ℝ))

/-- `Γ₀(N)` is `J`-stable. -/
theorem jStable_gamma0 (N : ℕ) : JStable (Gamma0 N) := J_mul_mem_gamma0 N

open ConjAct Pointwise in
/-- A `J`-stable subgroup is its own conjugate by `J`. -/
theorem eq_conjAct_J_smul {Γ : Subgroup SL(2, ℤ)} (hΓ : JStable Γ) :
    (Γ : Subgroup (GL (Fin 2) ℝ)) = toConjAct J⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ)) := by
  have hJ : J⁻¹ = J := inv_eq_of_mul_eq_one_right (by rw [← sq, J_sq])
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, toConjAct_smul, inv_inv, hJ]
  refine ⟨hΓ g, fun h => ?_⟩
  have e : J * (J * g * J) * J = g := by
    rw [show J * (J * g * J) * J = (J * J) * g * (J * J) by group, ← sq, J_sq, one_mul, mul_one]
  exact e ▸ hΓ _ h

variable {k : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-- `f ↦ f ∣[k] J`, `τ ↦ conj (f (-τ̄))`, on `S_k(Γ)` for `J`-stable `Γ` (Mathlib's translate). -/
def conjStar (hΓ : JStable Γ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k :=
  (CuspForm.translate f J).copy (⇑f ∣[(k : ℤ)] J) rfl (eq_conjAct_J_smul hΓ)

/-- `conjStar f τ = conj (f (J • τ))`. -/
theorem conjStar_apply (hΓ : JStable Γ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (τ : ℍ) :
    conjStar hΓ f τ = conj (f (J • τ)) :=
  slash_J_apply _ _ _

/-- `S_k(Γ) → S̄_k(Γ)`, `F₁ ↦ F₁ ∘ J` (`= conj ∘ (F₁ ∣[k] J)`). -/
def toAnti (hΓ : JStable Γ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    CuspForm.antiholomorphicSpace Γ k :=
  ⟨fun τ => f (J • τ), conjStar hΓ f, funext fun τ => by simp [conjStar_apply]⟩

/-- `toAnti f τ = f (J • τ)`. -/
@[simp] theorem toAnti_apply (hΓ : JStable Γ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (τ : ℍ) : (toAnti hΓ f : ℍ → ℂ) τ = f (J • τ) :=
  rfl

/-- `S̄_k(Γ) → S_k(Γ)`, `F₂ ↦ F₂ ∘ J` (for `F₂ = f̄`, it is `f ∣[k] J`). -/
def fromAnti (hΓ : JStable Γ) (F : CuspForm.antiholomorphicSpace Γ k) :
    CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k :=
  conjStar hΓ F.2.choose

/-- `fromAnti F τ = F (J • τ)`. -/
@[simp] theorem fromAnti_apply (hΓ : JStable Γ) (F : CuspForm.antiholomorphicSpace Γ k)
    (τ : ℍ) : fromAnti hΓ F τ = (F : ℍ → ℂ) (J • τ) := by
  have h := congrFun F.2.choose_spec (J • τ)
  rw [fromAnti, conjStar_apply, h]
  rfl

/-- The sign `(-1)^(k-2)` of `ι`. -/
def iotaSign (k : ℕ) : ℂ := (-1) ^ (k - 2)

/-- `((-1)^(k-2))² = 1`. -/
theorem iotaSign_mul_self (k : ℕ) : iotaSign k * iotaSign k = 1 := by
  rw [iotaSign, ← mul_pow]; norm_num

/-- `ι (F₁, F₂) = (-1)^(k-2) (F₂ ∘ J, F₁ ∘ J)` on `S_k(Γ) ⊕ S̄_k(Γ)`. -/
def starAdjointMap (hΓ : JStable Γ) :
    Module.End ℂ (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k × CuspForm.antiholomorphicSpace Γ k)
    where
  toFun F := (iotaSign k • fromAnti hΓ F.2, iotaSign k • toAnti hΓ F.1)
  map_add' F G := Prod.ext (CuspForm.ext fun τ => by simp [mul_add])
    (Subtype.ext (funext fun τ => by simp [mul_add]))
  map_smul' c F := Prod.ext (CuspForm.ext fun τ => by simp; ring)
    (Subtype.ext (funext fun τ => by simp; ring))

/-- First component of `ι`. -/
theorem starAdjointMap_fst (hΓ : JStable Γ)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k × CuspForm.antiholomorphicSpace Γ k) (τ : ℍ) :
    (starAdjointMap hΓ F).1 τ = iotaSign k * (F.2 : ℍ → ℂ) (J • τ) := by
  simp [starAdjointMap]

/-- Second component of `ι`. -/
theorem starAdjointMap_snd (hΓ : JStable Γ)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k × CuspForm.antiholomorphicSpace Γ k) (τ : ℍ) :
    ((starAdjointMap hΓ F).2 : ℍ → ℂ) τ = iotaSign k * F.1 (J • τ) := by
  simp [starAdjointMap]

/-- `ι ∘ ι = 1`. -/
theorem starAdjointMap_involutive (hΓ : JStable Γ) :
    starAdjointMap (k := k) hΓ * starAdjointMap hΓ = 1 :=
  LinearMap.ext fun F => Prod.ext
    (CuspForm.ext fun τ => by
      rw [Module.End.mul_apply, starAdjointMap_fst, starAdjointMap_snd, J_smul_J_smul,
        ← mul_assoc, iotaSign_mul_self, one_mul]; rfl)
    (Subtype.ext (funext fun τ => by
      rw [Module.End.mul_apply, starAdjointMap_snd, starAdjointMap_fst, J_smul_J_smul,
        ← mul_assoc, iotaSign_mul_self, one_mul]; rfl))

/-- `J • (a + i t) = -a + i t` on the vertical rays. -/
theorem J_smul_ofComplex (a : ℚ) (t : ℝ) (ht : 0 < t) :
    J • ofComplex ((a : ℂ) + Complex.I * t) = ofComplex (((-a : ℚ) : ℂ) + Complex.I * t) := by
  have h1 : 0 < ((a : ℂ) + Complex.I * t).im := by simp [ht]
  have h2 : 0 < (((-a : ℚ) : ℂ) + Complex.I * t).im := by simp [ht]
  apply UpperHalfPlane.ext
  rw [coe_J_smul, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h2]
  apply Complex.ext <;> simp

/-- The period integral from `-a` is the conjugate one of `F ∘ J` from `a`. -/
theorem periodIntegral_neg (F : ℍ → ℂ) (j : ℕ) (a : ℚ) :
    ModularSymbols.periodIntegral F j ((-a : ℚ) : OnePoint ℚ) =
      (-1) ^ (j + 1) * conjPeriodIntegral (fun τ => F (J • τ)) j (a : OnePoint ℚ) := by
  simp only [ModularSymbols.periodIntegral, conjPeriodIntegral, OnePoint.elim_some]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [J_smul_ofComplex a t ht, show ((-a : ℚ) : ℂ) + Complex.I * t = -((a : ℂ) - Complex.I * t)
    by push_cast; ring, neg_pow, pow_succ]
  ring

/-- The conjugate period integral from `-a` is the one of `F ∘ J` from `a`. -/
theorem conjPeriodIntegral_neg (F : ℍ → ℂ) (j : ℕ) (a : ℚ) :
    conjPeriodIntegral F j ((-a : ℚ) : OnePoint ℚ) =
      (-1) ^ (j + 1) *
        ModularSymbols.periodIntegral (fun τ => F (J • τ)) j (a : OnePoint ℚ) := by
  simp only [ModularSymbols.periodIntegral, conjPeriodIntegral, OnePoint.elim_some]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [J_smul_ofComplex a t ht, show ((-a : ℚ) : ℂ) - Complex.I * t = -((a : ℂ) + Complex.I * t)
    by push_cast; ring, neg_pow, pow_succ]
  ring

/-- The period integral is `ℂ`-linear in `F`. -/
theorem periodIntegral_const_mul (c : ℂ) (F : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) :
    ModularSymbols.periodIntegral (fun τ => c * F τ) j α =
      c * ModularSymbols.periodIntegral F j α := by
  induction α using OnePoint.rec with
  | infty => simp [ModularSymbols.periodIntegral]
  | coe a =>
    simp only [ModularSymbols.periodIntegral, OnePoint.elim_some]
    rw [← MeasureTheory.integral_const_mul]
    simp only [mul_assoc]

/-- The conjugate period integral is `ℂ`-linear in `F`. -/
theorem conjPeriodIntegral_const_mul (c : ℂ) (F : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) :
    conjPeriodIntegral (fun τ => c * F τ) j α = c * conjPeriodIntegral F j α := by
  induction α using OnePoint.rec with
  | infty => simp [conjPeriodIntegral]
  | coe a =>
    simp only [conjPeriodIntegral, OnePoint.elim_some]
    rw [← MeasureTheory.integral_const_mul]
    simp only [mul_assoc]

/-- `P ↦ ∫_α^{i∞} F₁(z) P(z, 1) dz + ∫_α^{i∞} F₂(z) P(z̄, 1) dz̄` on `ℤ[X, Y]`. -/
def bdryEval (F₁ F₂ : ℍ → ℂ) (α : OnePoint ℚ) : MvPolynomial (Fin 2) ℤ →ₗ[ℤ] ℂ :=
  (basisMonomials (Fin 2) ℤ).constr ℤ fun m =>
    ModularSymbols.periodIntegral F₁ (m 0) α + conjPeriodIntegral F₂ (m 0) α

/-- `bdryEval` on a monomial. -/
theorem bdryEval_monomial (F₁ F₂ : ℍ → ℂ) (α : OnePoint ℚ) (m : Fin 2 →₀ ℕ) :
    bdryEval F₁ F₂ α (monomial m 1) =
      ModularSymbols.periodIntegral F₁ (m 0) α + conjPeriodIntegral F₂ (m 0) α := by
  rw [bdryEval, show (monomial m 1 : MvPolynomial (Fin 2) ℤ) = basisMonomials (Fin 2) ℤ m by
    rw [coe_basisMonomials], Module.Basis.constr_basis]

/-- `bdryEval` vanishes at `∞`. -/
theorem bdryEval_infty (F₁ F₂ : ℍ → ℂ) : bdryEval F₁ F₂ OnePoint.infty = 0 :=
  (basisMonomials (Fin 2) ℤ).ext fun m => by
    rw [coe_basisMonomials, bdryEval_monomial]
    simp [ModularSymbols.periodIntegral, conjPeriodIntegral]

/-- The boundary period of `P {α}`. -/
theorem boundaryPeriod_tmul_single (k : ℕ) (F₁ F₂ : ℍ → ℂ)
    (p : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (α : OnePoint ℚ) (n : ℤ) :
    WeightBoundarySymbols.period k F₁ F₂ (p ⊗ₜ Finsupp.single α n) =
      n • bdryEval F₁ F₂ α p := by
  rw [WeightBoundarySymbols.period]
  erw [TensorProduct.lift.tmul]
  rw [LinearMap.flip_apply, Finsupp.linearCombination_single]
  rfl

/-- `(X, Y) ↦ (X, -Y)`. -/
def flipY : Fin 2 → MvPolynomial (Fin 2) ℤ := ![X 0, -X 1]

/-- `P(X, Y) ↦ P(X, -Y)` on `ℤ[X, Y]`. -/
def flipYHom : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ := aeval flipY

/-- Over `ℤ`, `η P = P(X, -Y)`. -/
theorem glPolyRep_eta_coe (n : ℕ) (p : homogeneousSubmodule (Fin 2) ℤ n) :
    ((glPolyRep ℤ n (ModularSymbols.eta ℤ) p : homogeneousSubmodule (Fin 2) ℤ n) :
      MvPolynomial (Fin 2) ℤ) = flipYHom (p : MvPolynomial (Fin 2) ℤ) := by
  have he : ((ModularSymbols.eta ℤ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-1, 0; 0, 1] := rfl
  simp only [glPolyRep, Representation.subrepresentation]
  simp [he, adjugate_fin_two, Fin.sum_univ_two, flipYHom]
  refine congrArg (fun f : Fin 2 → MvPolynomial (Fin 2) ℤ => bind₁ f (p : MvPolynomial (Fin 2) ℤ))
    (funext fun i => ?_)
  fin_cases i <;> simp [flipY]

/-- `P(X, -Y)` on a monomial. -/
theorem aeval_flip_monomial (m : Fin 2 →₀ ℕ) :
    flipYHom (monomial m (1 : ℤ)) = ((-1 : ℤ) ^ (m 1)) • monomial m (1 : ℤ) := by
  rw [flipYHom, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, flipY, Matrix.cons_val_zero, Matrix.cons_val_one, map_one,
    one_mul]
  rw [neg_pow, zsmul_eq_mul]
  simp
  ring

/-- `bdryEval` against `ι*` on a monomial. -/
theorem bdryEval_star_monomial (k : ℕ) (F₁ F₂ : ℍ → ℂ) (α : OnePoint ℚ) (m : Fin 2 →₀ ℕ)
    (hm : m 0 + m 1 = k - 2) :
    bdryEval (fun τ => iotaSign k * F₂ (J • τ)) (fun τ => iotaSign k * F₁ (J • τ)) α
        (monomial m 1) =
      -bdryEval F₁ F₂ (ModularSymbols.eta ℚ • α) (flipYHom (monomial m (1 : ℤ))) := by
  induction α using OnePoint.rec with
  | infty =>
    rw [(ModularSymbols.ManinSanity.eta_smul 0).2, bdryEval_infty, bdryEval_infty]
    simp
  | coe a =>
    rw [(ModularSymbols.ManinSanity.eta_smul a).1]
    rw [aeval_flip_monomial, map_zsmul,
      bdryEval_monomial, bdryEval_monomial, periodIntegral_const_mul,
      conjPeriodIntegral_const_mul, periodIntegral_neg, conjPeriodIntegral_neg, iotaSign, ← hm]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [pow_add, pow_succ]
    ring

/-- `bdryEval` against `ι*`. -/
theorem bdryEval_star (k : ℕ) (F₁ F₂ : ℍ → ℂ) (α : OnePoint ℚ)
    (p : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    bdryEval (fun τ => iotaSign k * F₂ (J • τ)) (fun τ => iotaSign k * F₁ (J • τ)) α p =
      -bdryEval F₁ F₂ (ModularSymbols.eta ℚ • α) (flipYHom (p : MvPolynomial (Fin 2) ℤ)) := by
  obtain ⟨P, hP⟩ := p
  change bdryEval _ _ α P = -bdryEval F₁ F₂ (ModularSymbols.eta ℚ • α) (flipYHom P)
  rw [P.as_sum]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := ((mem_homogeneousSubmodule _ _).1 hP) (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
  rw [show monomial m (coeff m P) = coeff m P • monomial m (1 : ℤ) by
      rw [smul_monomial, smul_eq_mul, mul_one],
    map_zsmul, map_zsmul, map_zsmul, bdryEval_star_monomial k F₁ F₂ α m h, smul_neg]

/-- The boundary map is `GL(2, ℚ)`-equivariant. -/
theorem toBoundary_glRep (g : GL (Fin 2) ℚ) :
    ModularSymbols.toBoundary ∘ₗ ModularSymbols.glRep g =
      ModularSymbols.boundaryRep g ∘ₗ ModularSymbols.toBoundary :=
  Submodule.linearMap_qext _ (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun p n => by
    simp only [ModularSymbols.toBoundary, ModularSymbols.glRep, Representation.quotient,
      ModularSymbols.boundaryRep, ModularSymbols.freeRep_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    change Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
        Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single (g • p) n) =
      Finsupp.mapDomain (g • ·) (Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
        Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single p n))
    simp only [Finsupp.linearCombination_single, Prod.smul_snd, Prod.smul_fst,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]))

/-- `ι*` on boundary symbols, `P {α} ↦ -P(X, -Y) {-α}`. -/
def boundaryStar (k : ℕ) : Module.End ℤ (WeightBoundarySymbols k) :=
  TensorProduct.map (-glPolyRep ℤ (k - 2) (ModularSymbols.eta ℤ))
    (ModularSymbols.boundaryRep (ModularSymbols.eta ℚ))

/-- The boundary map intertwines `ι*` and `boundaryStar`. -/
theorem boundary_star (k : ℕ) :
    WeightModularSymbols.boundary k ∘ₗ WeightModularSymbols.star k =
      boundaryStar k ∘ₗ WeightModularSymbols.boundary k := by
  apply TensorProduct.ext'
  intro p s
  have h := LinearMap.congr_fun (toBoundary_glRep (ModularSymbols.eta ℚ)) s
  simp only [LinearMap.comp_apply] at h
  simp only [WeightModularSymbols.boundary, WeightModularSymbols.star, boundaryStar]
  erw [TensorProduct.map_tmul]
  simp only [h]
  rfl

/-- `boundaryStar` on `P {α}`. -/
theorem boundaryStar_tmul_single (k : ℕ) (p : homogeneousSubmodule (Fin 2) ℤ (k - 2))
    (α : OnePoint ℚ) (n : ℤ) :
    boundaryStar k (p ⊗ₜ Finsupp.single α n) =
      (-(glPolyRep ℤ (k - 2) (ModularSymbols.eta ℤ) p)) ⊗ₜ
        Finsupp.single (ModularSymbols.eta ℚ • α) n := by
  rw [boundaryStar]
  erw [TensorProduct.map_tmul]
  congr 1
  exact Finsupp.mapDomain_single

/-- The boundary adjunction on `P {α}`. -/
theorem boundaryPeriod_star_tmul_single (k : ℕ) (F₁ F₂ : ℍ → ℂ)
    (p : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (α : OnePoint ℚ) (n : ℤ) :
    WeightBoundarySymbols.period k (fun τ => iotaSign k * F₂ (J • τ))
        (fun τ => iotaSign k * F₁ (J • τ)) (p ⊗ₜ Finsupp.single α n) =
      WeightBoundarySymbols.period k F₁ F₂ (boundaryStar k (p ⊗ₜ Finsupp.single α n)) := by
  rw [boundaryStar_tmul_single, boundaryPeriod_tmul_single, boundaryPeriod_tmul_single,
    Submodule.coe_neg, map_neg, glPolyRep_eta_coe, bdryEval_star, smul_neg]

/-- The boundary adjunction. -/
theorem boundaryPeriod_star (k : ℕ) (F₁ F₂ : ℍ → ℂ) (x : WeightBoundarySymbols k) :
    WeightBoundarySymbols.period k (fun τ => iotaSign k * F₂ (J • τ))
        (fun τ => iotaSign k * F₁ (J • τ)) x =
      WeightBoundarySymbols.period k F₁ F₂ (boundaryStar k x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul p b =>
    induction b using Finsupp.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
    | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hb, hb']
    | single α n => exact boundaryPeriod_star_tmul_single k F₁ F₂ p α n

/-- `⟨(-1)^(k-2) (F₂ ∘ J, F₁ ∘ J), x⟩ = ⟨(F₁, F₂), ι* x⟩` on `M_k`, for any `F₁ F₂ : ℍ → ℂ`: the
map `ι (F₁, F₂) = (-1)^(k-2) (F₂(-τ̄), F₁(-τ̄))` is adjoint to `WeightModularSymbols.star` for the
integration pairing (the sign `c` of `ι` is `(-1)^k`).
Catalogue: nt-def-the-involution-on-modular-forms. -/
theorem period_star (k : ℕ) (F₁ F₂ : ℍ → ℂ) (x : WeightModularSymbols k) :
    WeightModularSymbols.period k (fun τ => iotaSign k * F₂ (J • τ))
        (fun τ => iotaSign k * F₁ (J • τ)) x =
      WeightModularSymbols.period k F₁ F₂ (WeightModularSymbols.star k x) := by
  simp only [WeightModularSymbols.period, LinearMap.neg_apply, LinearMap.comp_apply]
  rw [boundaryPeriod_star]
  rw [show WeightModularSymbols.boundary k (WeightModularSymbols.star k x) =
    boundaryStar k (WeightModularSymbols.boundary k x) from
      LinearMap.congr_fun (boundary_star k) x]

/-- `ι (F₁, F₂) = (-1)^(k-2) (F₂ ∘ J, F₁ ∘ J)` on `S_k(Γ) ⊕ S̄_k(Γ)`, `J • τ = -τ̄`, for any
`Γ` with `η Γ η = Γ`: an involution adjoint to `ι*` for the integration pairing. -/
def starAdjoint (hΓ : JStable Γ) : CuspForm.StarAdjoint k Γ where
  toLinearMap := starAdjointMap hΓ
  involutive := starAdjointMap_involutive hΓ
  adjoint F x := by
    rw [show ⇑(starAdjointMap hΓ F).1 = fun τ => iotaSign k * (F.2 : ℍ → ℂ) (J • τ) from
        funext (starAdjointMap_fst hΓ F),
      show ((starAdjointMap hΓ F).2 : ℍ → ℂ) = fun τ => iotaSign k * F.1 (J • τ) from
        funext (starAdjointMap_snd hΓ F)]
    exact period_star k _ _ x

/-- Inhabitation at Stein's running level: `ι (F₁, F₂) = (F₂(-τ̄), F₁(-τ̄))` is an involution of
`S₂(Γ₀(11)) ⊕ S̄₂(Γ₀(11))` adjoint to `ι*`, its adjointness proved by `period_star`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 141. Catalogue: nt-def-the-involution-on-modular-forms -/
theorem starAdjoint_gamma0_eleven_nonempty : Nonempty (CuspForm.StarAdjoint 2 (Gamma0 11)) :=
  ⟨starAdjoint (jStable_gamma0 11)⟩

end StarAdjoint

/-- `S_k(Γ₀(N))⁻` dies in the plus part: for `x ∈ S_k(Γ₀(N))⁻` the class of `x` in
`M_k(Γ₀(N); ℚ)⁺ = M_k(Γ₀(N); ℚ) / (ι* - 1)` is `0` (the sign `-1` is the eigenvalue `-1` of `ι*`).
Catalogue: nt-def-plus-and-minus-eigenspaces-of-the-star-involution. -/
theorem gamma0PlusPart_mk_eq_zero_of_mem_cuspidalSign_neg_one (k N : ℕ)
    (x : SubgroupModularSymbols k (Gamma0 N))
    (hx : x ∈ cuspidalSign k (Gamma0 N) (isEtaStable_gamma0 N) (-1)) :
    (Submodule.Quotient.mk (toRatCoinvariants k (Gamma0 N) x) : gamma0PlusPart k N) = 0 := by
  refine gamma0PlusPart_mk_eq_zero_of_neg k N _ ?_
  have h := (Submodule.mem_inf.1 hx).2
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Module.End.mem_eigenspace_iff] at h
  rw [h]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]

/-- `1 ∈ ℤ[X,Y]_0`. -/
def polyOne : homogeneousSubmodule (Fin 2) ℤ (2 - 2) := ⟨1, isHomogeneous_one (Fin 2) ℤ⟩

/-- `SL(2, ℤ)` acts trivially on `ℤ[X,Y]_0`. -/
theorem polyRep_two (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ (2 - 2)) :
    polyRep ℤ (2 - 2) g P = P := by
  obtain ⟨P, hP⟩ := P
  apply Subtype.ext
  change aeval _ P = P
  rw [(mem_homogeneousSubmodule _ _).1 hP |>.totalDegree_le |> fun h =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h), aeval_C]
  rfl

open Classical in
/-- `1` on the `Γ₀(N)`-orbit of the cusp `∞`, `0` off it. -/
def inftyOrbitIndicator (N : ℕ) (α : OnePoint ℚ) : ℤ :=
  if ∃ g ∈ Gamma0 N, SpecialLinearGroup.mapGL ℚ g • (∞ : OnePoint ℚ) = α then 1 else 0

/-- The indicator of the orbit of `∞` is `Γ₀(N)`-invariant. -/
theorem inftyOrbitIndicator_smul (N : ℕ) (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N) (α : OnePoint ℚ) :
    inftyOrbitIndicator N (SpecialLinearGroup.mapGL ℚ g • α) = inftyOrbitIndicator N α := by
  have e : (∃ h ∈ Gamma0 N, SpecialLinearGroup.mapGL ℚ h • (∞ : OnePoint ℚ) =
      SpecialLinearGroup.mapGL ℚ g • α) ↔
      ∃ h ∈ Gamma0 N, SpecialLinearGroup.mapGL ℚ h • (∞ : OnePoint ℚ) = α := by
    constructor
    · rintro ⟨h, hh, e⟩
      refine ⟨g⁻¹ * h, mul_mem (inv_mem hg) hh, ?_⟩
      rw [map_mul, mul_smul, e, map_inv, inv_smul_smul]
    · rintro ⟨h, hh, e⟩
      exact ⟨g * h, mul_mem hg hh, by rw [map_mul, mul_smul, e]⟩
  unfold inftyOrbitIndicator
  by_cases h : ∃ h ∈ Gamma0 N, SpecialLinearGroup.mapGL ℚ h • (∞ : OnePoint ℚ) = α
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (mt e.1 h), if_neg h]

/-- For `p` prime and `g ∈ Γ₀(p)`, `g ∞ ≠ 0`: the cusps `0` and `∞` are inequivalent. -/
theorem gamma0_smul_infty_ne_zero (p : ℕ) [hp : Fact p.Prime] (g : SL(2, ℤ))
    (hg : g ∈ Gamma0 p) :
    SpecialLinearGroup.mapGL ℚ g • (∞ : OnePoint ℚ) ≠ ((0 : ℚ) : OnePoint ℚ) := by
  have hc : (p : ℤ) ∣ g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hg)
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  have hs : SpecialLinearGroup.mapGL ℚ g • (∞ : OnePoint ℚ) =
      if g 1 0 = 0 then ∞ else (((g 0 0 : ℚ) / g 1 0 : ℚ) : OnePoint ℚ) := by
    rw [OnePoint.smul_infty_eq_ite]
    simp
  rw [hs]
  split_ifs with h0
  · exact OnePoint.infty_ne_coe _
  · intro h
    rw [OnePoint.coe_eq_coe, div_eq_zero_iff] at h
    have ha : g 0 0 = 0 := by
      rcases h with h | h
      · exact_mod_cast h
      · exact absurd (by exact_mod_cast h) h0
    rw [ha, zero_mul, zero_sub] at hdet
    have h1 : g 1 0 ∣ 1 := ⟨-g 0 1, by linarith⟩
    have h2 : (p : ℤ) ∣ 1 := dvd_trans hc h1
    exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)

/-- `P {α} ↦ P(0, 0) · [α ∈ Γ₀(N) ∞]` on `B_2`. -/
def inftyOrbitCount (N : ℕ) : WeightBoundarySymbols 2 →ₗ[ℤ] ℤ :=
  TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂
    (lcoeff ℤ 0 ∘ₗ (homogeneousSubmodule (Fin 2) ℤ (2 - 2)).subtype)
    (Finsupp.linearCombination ℤ (inftyOrbitIndicator N)))

/-- `inftyOrbitCount` is `Γ₀(N)`-invariant. -/
theorem inftyOrbitCount_comp_rep (N : ℕ) (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N) :
    inftyOrbitCount N ∘ₗ WeightBoundarySymbols.rep 2 g = inftyOrbitCount N := by
  refine TensorProduct.ext' fun P f => ?_
  change inftyOrbitCount N (polyRep ℤ (2 - 2) g P ⊗ₜ
    Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ g • ·) f) = inftyOrbitCount N (P ⊗ₜ f)
  rw [polyRep_two]
  change (P : MvPolynomial (Fin 2) ℤ).coeff 0 * Finsupp.linearCombination ℤ
      (inftyOrbitIndicator N) (Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ g • ·) f) =
    (P : MvPolynomial (Fin 2) ℤ).coeff 0 * Finsupp.linearCombination ℤ (inftyOrbitIndicator N) f
  rw [Finsupp.linearCombination_mapDomain, show (inftyOrbitIndicator N ∘
    (SpecialLinearGroup.mapGL ℚ g • ·)) = inftyOrbitIndicator N from
      funext fun α => inftyOrbitIndicator_smul N g hg α]

/-- `{α, β} ↦ {β} - {α}` on `M₂`. -/
theorem toBoundary_symbol (α β : OnePoint ℚ) :
    ModularSymbols.toBoundary (symbol α β) = Finsupp.single β 1 - Finsupp.single α 1 := by
  change Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
    Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single (α, β) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- For `p` prime, `{0, ∞} ∉ S_2(Γ₀(p))` (the cusps `0` and `∞` are inequivalent). -/
theorem mk_polyOne_zero_infty_notMem_cuspidal (p : ℕ) [Fact p.Prime] :
    SubgroupModularSymbols.mk 2 (Gamma0 p) (polyOne ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) ∉
      cuspidal 2 (Gamma0 p) := by
  intro hmem
  have e : SubgroupModularSymbols.boundary 2 (Gamma0 p) (SubgroupModularSymbols.mk 2 (Gamma0 p)
      (polyOne ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) =
      Submodule.Quotient.mk (Representation.Coinvariants.mk _
        (polyOne ⊗ₜ ModularSymbols.toBoundary (symbol ((0 : ℚ) : OnePoint ℚ) ∞))) :=
    rfl
  rw [cuspidal, LinearMap.mem_ker, e, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_torsion_iff] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hψ (g : Gamma0 p) : inftyOrbitCount p ∘ₗ
      (WeightBoundarySymbols.rep 2).comp (Gamma0 p).subtype g = inftyOrbitCount p :=
    inftyOrbitCount_comp_rep p g.1 g.2
  have h := congrArg (Representation.Coinvariants.lift _ (inftyOrbitCount p) hψ) ha
  rw [Submonoid.smul_def, _root_.map_smul, map_zero, Representation.Coinvariants.lift_mk] at h
  have h0 : inftyOrbitIndicator p ((0 : ℚ) : OnePoint ℚ) = 0 :=
    if_neg fun ⟨g, hg, e⟩ => gamma0_smul_infty_ne_zero p g hg e
  have hi : inftyOrbitIndicator p ∞ = 1 :=
    if_pos ⟨1, one_mem _, by rw [map_one, one_smul]⟩
  have h1 : inftyOrbitCount p (polyOne ⊗ₜ ModularSymbols.toBoundary
      (symbol ((0 : ℚ) : OnePoint ℚ) ∞)) = 1 := by
    rw [toBoundary_symbol]
    change (1 : MvPolynomial (Fin 2) ℤ).coeff 0 * Finsupp.linearCombination ℤ
      (inftyOrbitIndicator p) (Finsupp.single ∞ 1 - Finsupp.single ((0 : ℚ) : OnePoint ℚ) 1) = 1
    rw [coeff_zero_one, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, hi, h0, one_mul, smul_eq_mul, smul_eq_mul]
    norm_num
  rw [h1, smul_eq_mul, mul_one] at h
  exact nonZeroDivisors.coe_ne_zero a h

/-- `ι* {0, ∞} = -{0, ∞}` in `M_2(Γ₀(N); ℚ)` (`η` fixes `0` and `∞`). -/
theorem ratStar_polyOne_zero_infty (N : ℕ) :
    ratStar 2 (Gamma0 N) (isEtaStable_gamma0 N) (toRatCoinvariants 2 (Gamma0 N)
      (SubgroupModularSymbols.mk 2 (Gamma0 N) (polyOne ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞))) =
      -toRatCoinvariants 2 (Gamma0 N)
        (SubgroupModularSymbols.mk 2 (Gamma0 N) (polyOne ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) := by
  have hP : glPolyRep ℤ (2 - 2) (eta ℤ) polyOne = polyOne :=
    Subtype.ext (by rw [glPolyRep_eta_coe]; exact map_one flipYHom)
  rw [toRatCoinvariants_mk, ratStar_mk, ratRep_eta_toOverRat, hP, ← toRatCoinvariants_mk]

/-- For `p` prime, `{0, ∞} ∈ M_2(Γ₀(p))` is a `-1`-eigenvector of `ι*` (`η` fixes `0` and `∞`), yet
it is not in `S_2(Γ₀(p))⁻`: it is not cuspidal, the cusps `0` and `∞` of `Γ₀(p)` being
inequivalent.
Catalogue: nt-def-plus-and-minus-eigenspaces-of-the-star-involution. -/
theorem mk_zero_infty_neg_eigen_notMem_cuspidalSign (p : ℕ) [Fact p.Prime] :
    ratStar 2 (Gamma0 p) (isEtaStable_gamma0 p) (toRatCoinvariants 2 (Gamma0 p)
      (SubgroupModularSymbols.mk 2 (Gamma0 p) (polyOne ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞))) =
      -toRatCoinvariants 2 (Gamma0 p)
        (SubgroupModularSymbols.mk 2 (Gamma0 p) (polyOne ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) ∧
    SubgroupModularSymbols.mk 2 (Gamma0 p) (polyOne ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) ∉
      cuspidalSign 2 (Gamma0 p) (isEtaStable_gamma0 p) (-1) :=
  ⟨ratStar_polyOne_zero_infty p, fun h =>
    mk_polyOne_zero_infty_notMem_cuspidal p (Submodule.mem_inf.1 h).1⟩

end ModularSymbols.ManinSanity
