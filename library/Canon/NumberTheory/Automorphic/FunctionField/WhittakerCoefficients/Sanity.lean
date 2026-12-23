import Canon.NumberTheory.Automorphic.FunctionField.WhittakerCoefficients

open Matrix Matrix.GeneralLinearGroup FunctionField

noncomputable section

universe u

namespace WhittakerCoefficientsSanity

/-- The stabiliser of `1` under `ℤˣ` acting on `ℤ` is trivial, so the inclusion `ℤˣ → ℤ` is a
character trivial on it. -/
theorem coeHom_stabilizer_one :
    ∀ n ∈ MulAction.stabilizer ℤˣ (1 : ℤ), Units.coeHom ℤ n = 1 := fun n hn => by
  simpa [MulAction.mem_stabilizer_iff, Units.smul_def] using hn

/-- `S_3` as the subgroup `⊤` of itself (the `Γ` of the non-abelian example). -/
abbrev permThree : Subgroup (Equiv.Perm (Fin 3)) := ⊤

/-- The non-normal subgroup `N = Stab(2) = {1, (0 1)}` of `Γ = S_3`, of index `3`. -/
abbrev stabTwo : Subgroup permThree := MulAction.stabilizer permThree (2 : Fin 3)

/-- `W(h) = h⁻¹(2)`, left `Stab(2)`-invariant, taking the values `0, 1, 2` on the three right
cosets `N h`. -/
def wThree (h : Equiv.Perm (Fin 3)) : ℕ := ((h⁻¹ 2 : Fin 3) : ℕ)

theorem wThree_inv (n : permThree) (hn : n ∈ stabTwo) (g : Equiv.Perm (Fin 3)) :
    wThree ((n : Equiv.Perm (Fin 3)) * g) = wThree g := by
  have h2 : (n : Equiv.Perm (Fin 3)) 2 = 2 := hn
  have h2' : (n : Equiv.Perm (Fin 3))⁻¹ 2 = 2 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact h2.symm
  simp only [wThree]
  rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply, h2']

/-- For `N = Γ` there is one coset: `φ(W)(g) = W(g)`. Catalogue: rt-con-function-f. -/
theorem cosetSum_top {G E : Type*} [Group G] [AddCommMonoid E] (W : G → E)
    (hW : ∀ n ∈ (⊤ : Subgroup (⊤ : Subgroup G)), ∀ g, W ((n : G) * g) = W g) (g : G) :
    Subgroup.cosetSum (⊤ : Subgroup (⊤ : Subgroup G)) W hW g = W g := by
  rw [Subgroup.cosetSum, finsum_eq_single _ (Quotient.mk _ 1) fun c hc => (hc (Quotient.inductionOn
    (motive := fun c => c = Quotient.mk _ 1) c fun γ =>
      Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _)))).elim]
  simp

/-- `φ(W)` is left `Γ`-invariant: `φ(W)(γ g) = φ(W)(g)` for `γ ∈ Γ` (`γ ↦ γ γ'` permutes `N\Γ`).
Catalogue: rt-con-function-f. -/
theorem cosetSum_mul_left {G E : Type*} [Group G] [AddCommMonoid E] {Γ : Subgroup G}
    (N : Subgroup Γ) (W : G → E) (hW : ∀ n ∈ N, ∀ g, W ((n : G) * g) = W g) (γ : Γ) (g : G) :
    Subgroup.cosetSum N W hW ((γ : G) * g) = Subgroup.cosetSum N W hW g := by
  let e : Quotient (QuotientGroup.rightRel N) ≃ Quotient (QuotientGroup.rightRel N) :=
    Quotient.congr (Equiv.mulRight γ) fun a b => by
      simp only [QuotientGroup.rightRel_apply, Equiv.coe_mulRight, _root_.mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
  rw [Subgroup.cosetSum, Subgroup.cosetSum]
  conv_rhs => rw [← finsum_comp_equiv e]
  refine finsum_congr fun c => Quotient.inductionOn c fun δ => ?_
  simp only [e, Quotient.congr_mk, Quotient.lift_mk, Equiv.coe_mulRight, Subgroup.coe_mul,
    mul_assoc]

/-- The non-abelian example: `Γ = S_3`, `N = Stab(2) = {1, (0 1)}` (not normal; three right
cosets, which are not the left cosets), `W(h) = h⁻¹(2)`, `g = (0 2)`. Then
`φ(W)(g) = ∑_{Nγ} W(γ g) = 0 + 1 + 2 = 3`; the sum over all of `Γ` gives `6`, and
`∑_γ W(g γ)` over the representatives `1, (0 2), (1 2)` gives `0 + 2 + 0 = 2`.
Catalogue: rt-con-function-f. -/
theorem cosetSum_perm_three :
    Subgroup.cosetSum stabTwo wThree wThree_inv (Equiv.swap 0 2) = 3 := by
  let q : Quotient (QuotientGroup.rightRel stabTwo) → Fin 3 :=
    fun c => c.lift (fun γ : permThree => (γ : Equiv.Perm (Fin 3))⁻¹ 2) fun a b h => by
      have hb : (b : Equiv.Perm (Fin 3)) ((a : Equiv.Perm (Fin 3))⁻¹ 2) = 2 :=
        QuotientGroup.rightRel_apply.1 h
      exact Equiv.Perm.eq_inv_iff_eq.2 hb
  have hinj : Function.Injective q := by
    refine fun c d => Quotient.inductionOn₂ c d fun a b h => Quotient.sound ?_
    change (a : Equiv.Perm (Fin 3))⁻¹ 2 = (b : Equiv.Perm (Fin 3))⁻¹ 2 at h
    refine QuotientGroup.rightRel_apply.2
      (show ((b : Equiv.Perm (Fin 3)) * (a : _)⁻¹) 2 = 2 from ?_)
    rw [Equiv.Perm.mul_apply,
      show ((a⁻¹ : permThree) : Equiv.Perm (Fin 3)) = (a : Equiv.Perm (Fin 3))⁻¹ from rfl, h]
    exact Equiv.Perm.eq_inv_iff_eq.1 rfl
  have hsurj : Function.Surjective q := fun i =>
    ⟨Quotient.mk _ ⟨Equiv.swap i 2, Subgroup.mem_top _⟩, by
      change (Equiv.swap i 2)⁻¹ 2 = i
      rw [Equiv.swap_inv, Equiv.swap_apply_right]⟩
  have hbij : Function.Bijective q := ⟨hinj, hsurj⟩
  have e := finsum_comp_equiv (Equiv.ofBijective q hbij)
    (f := fun i : Fin 3 => (((Equiv.swap (0 : Fin 3) 2)⁻¹ i : Fin 3) : ℕ))
  rw [finsum_eq_sum_of_fintype (fun i : Fin 3 => (((Equiv.swap (0 : Fin 3) 2)⁻¹ i : Fin 3) : ℕ)),
    Fin.sum_univ_three] at e
  rw [Subgroup.cosetSum]
  refine (finsum_congr fun c => ?_).trans (e.trans (by decide))
  refine Quotient.inductionOn c fun γ => ?_
  show wThree ((γ : Equiv.Perm (Fin 3)) * Equiv.swap 0 2) =
    (((Equiv.swap (0 : Fin 3) 2)⁻¹ ((γ : Equiv.Perm (Fin 3))⁻¹ 2) : Fin 3) : ℕ)
  rw [wThree, _root_.mul_inv_rev, Equiv.Perm.mul_apply]

/-- `f'_σ` is left `GL_{n-1}(F)`-invariant (it lies in the `P_1(F)`-invariant space of Theorem
2.2). Catalogue: rt-con-function-f. -/
theorem cuspidalOfWhittaker_mul_left {k F E : Type u} [Field k] [Field F] [Algebra k F] [Field E]
    {n : ℕ} (Γ : Subgroup (GL (Fin n) (AdeleRing k F)))
    (hΓ : ∀ g, g ∈ Γ ↔ g ∈ rationalAdelicGL k F n ∧ ∀ i j : Fin n,
      ((i : ℕ) + 1 = n ∨ (j : ℕ) + 1 = n) →
        (g : Matrix (Fin n) (Fin n) (AdeleRing k F)) i j = (1 : Matrix (Fin n) (Fin n) _) i j)
    (N : Subgroup Γ) (hN : ∀ u : Γ, u ∈ N ↔ IsUnitriangular (u : GL (Fin n) (AdeleRing k F)))
    (W : ∀ x : Place k F, GL (Fin n) x.Completion → E)
    (hW : ∀ u ∈ N, ∀ g, globalWhittaker E n W ((u : GL (Fin n) (AdeleRing k F)) * g) =
      globalWhittaker E n W g) (γ : Γ) (g : GL (Fin n) (AdeleRing k F)) :
    cuspidalOfWhittaker E n Γ hΓ N hN W hW ((γ : GL (Fin n) (AdeleRing k F)) * g) =
      cuspidalOfWhittaker E n Γ hΓ N hN W hW g :=
  cosetSum_mul_left N _ hW γ g

open scoped Classical in
/-- For `n = 1` (`GL_0(F)` trivial, one coset) and local Whittaker functions `W_x = 1` except
`W_{x₀} = 2`: `f'_σ(g) = W_σ(g) = 2` (neither the coset sum's junk `0` nor `globalWhittaker`'s
junk `1`). Catalogue: rt-con-function-f. -/
theorem cuspidalOfWhittaker_one {k F : Type} [Field k] [Field F] [Algebra k F] (x₀ : Place k F)
    (Γ : Subgroup (GL (Fin 1) (AdeleRing k F)))
    (hΓ : ∀ g, g ∈ Γ ↔ g ∈ rationalAdelicGL k F 1 ∧ ∀ i j : Fin 1,
      ((i : ℕ) + 1 = 1 ∨ (j : ℕ) + 1 = 1) →
        (g : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) i j = (1 : Matrix (Fin 1) (Fin 1) _) i j)
    (N : Subgroup Γ) (hN : ∀ u : Γ, u ∈ N ↔ IsUnitriangular (u : GL (Fin 1) (AdeleRing k F)))
    (hW : ∀ u ∈ N, ∀ g, globalWhittaker ℚ 1 (fun x _ => if x = x₀ then 2 else 1)
      ((u : GL (Fin 1) (AdeleRing k F)) * g) =
        globalWhittaker ℚ 1 (fun x _ => if x = x₀ then 2 else 1) g)
    (g : GL (Fin 1) (AdeleRing k F)) :
    cuspidalOfWhittaker ℚ 1 Γ hΓ N hN (fun x _ => if x = x₀ then 2 else 1) hW g = 2 := by
  have hone : ∀ γ : Γ, γ = 1 := fun γ => Subtype.ext <| Units.ext <| Matrix.ext fun i j =>
    ((hΓ γ).1 γ.2).2 i j (Or.inl (by omega))
  rw [cuspidalOfWhittaker, Subgroup.cosetSum, finsum_eq_single _ (Quotient.mk _ 1) fun c hc =>
    (hc (Quotient.inductionOn (motive := fun c => c = Quotient.mk _ 1) c fun γ => by
      rw [hone γ])).elim]
  simp only [Quotient.lift_mk, globalWhittaker]
  rw [finprod_eq_single _ x₀ fun x hx => if_neg hx, if_pos rfl]

/-- `φ(n • x) = Ψ(n) c`: `φ` is `Ψ`-equivariant on the orbit. Catalogue: rt-con-basis-q-n. -/
theorem orbitFunction_smul {N X E : Type*} [Group N] [MulAction N X] [MonoidWithZero E]
    (Ψ : N →* E) (x : X) (hΨ : ∀ n ∈ MulAction.stabilizer N x, Ψ n = 1) (c : E) (n : N) :
    MulAction.orbitFunction Ψ x hΨ c (n • x) = Ψ n * c := by
  rw [MulAction.orbitFunction, dif_pos (MulAction.mem_orbit x n)]
  have : (⟨n • x, MulAction.mem_orbit x n⟩ : MulAction.orbit N x) =
      (MulAction.orbitEquivQuotientStabilizer N x).symm (n : N ⧸ MulAction.stabilizer N x) :=
    Subtype.ext rfl
  rw [this, Equiv.apply_symm_apply]
  rfl

/-- `φ` vanishes off the orbit. Catalogue: rt-con-basis-q-n. -/
theorem orbitFunction_of_not_mem {N X E : Type*} [Group N] [MulAction N X] [MonoidWithZero E]
    (Ψ : N →* E) (x : X) (hΨ : ∀ n ∈ MulAction.stabilizer N x, Ψ n = 1) (c : E) {y : X}
    (hy : y ∉ MulAction.orbit N x) : MulAction.orbitFunction Ψ x hΨ c y = 0 := by
  rw [MulAction.orbitFunction, dif_neg hy]

/-- `φ(x) = c` (for `λ = 0`, `c = 1`: `φ_0 = 1` at the base coset). Catalogue: rt-con-basis-q-n. -/
theorem orbitFunction_self {N X E : Type*} [Group N] [MulAction N X] [MonoidWithZero E]
    (Ψ : N →* E) (x : X) (hΨ : ∀ n ∈ MulAction.stabilizer N x, Ψ n = 1) (c : E) :
    MulAction.orbitFunction Ψ x hΨ c x = c := by
  simpa using orbitFunction_smul Ψ x hΨ c 1

/-- For `ℤˣ` acting on `ℤ`, `Ψ = ℤˣ ↪ ℤ`, `x = 1`, `c = 1`: `φ(-1) = Ψ(-1) = -1`.
Catalogue: rt-con-basis-q-n. -/
theorem orbitFunction_neg_one :
    MulAction.orbitFunction (Units.coeHom ℤ) (1 : ℤ) coeHom_stabilizer_one 1 (-1) = -1 := by
  have h := orbitFunction_smul (Units.coeHom ℤ) (1 : ℤ) coeHom_stabilizer_one 1 (-1)
  simpa [Units.smul_def] using h

/-- `φ_0` equals `1` at the base coset `K = GL_n(O_x)`.
Catalogue: rt-con-basis-q-n. -/
theorem whittakerBasisFunction_zero {k F : Type u} {E : Type*} [Field k] [Field F] [Algebra k F]
    [Field E] {n : ℕ} (x : Place k F) (N : Subgroup (GL (Fin n) x.Completion))
    (hN : ∀ u, u ∈ N ↔ IsUnitriangular u) (Ψ : N →* E) (ϖ : x.Completionˣ)
    (hϖ : ∃ π : x.integers, x.IsUniformizer π ∧ (π : x.Completion) = ϖ)
    (hΨ : ∀ u ∈ MulAction.stabilizer N
      (QuotientGroup.mk (s := x.integers.generalLinearGroup (Fin n))
        (Units.map (diagonalRingHom (Fin n) x.Completion).toMonoidHom
          (MulEquiv.piUnits.symm fun i => ϖ ^ (0 : Fin n → ℤ) i))), Ψ u = 1)
    (q : Eˣ) (hq : (q : E) ^ 2 = x.residueCard) :
    whittakerBasisFunction x N hN Ψ ϖ hϖ ⟨0, antitone_const⟩ hΨ q hq (QuotientGroup.mk 1) = 1 := by
  have hx : (QuotientGroup.mk (s := x.integers.generalLinearGroup (Fin n))
      (Units.map (diagonalRingHom (Fin n) x.Completion).toMonoidHom
        (MulEquiv.piUnits.symm fun i => ϖ ^ (0 : Fin n → ℤ) i))) = QuotientGroup.mk 1 := by
    congr 1
  rw [whittakerBasisFunction, ← hx, orbitFunction_self]
  simp

/-- For `n = 2`, `λ = (1, 0)`: `(λ, ρ) = 1/2`, so `φ_λ(λ(ϖ)K) = q^{-1/2} = q'⁻¹` (a sign flip
gives `q'`, `ρ` reversed gives `q'`, `q` for `q^{1/2}` gives `q'⁻²`).
Catalogue: rt-con-basis-q-n. -/
theorem whittakerBasisFunction_fin_two {k F : Type u} {E : Type*} [Field k] [Field F] [Algebra k F]
    [Field E] (x : Place k F) (N : Subgroup (GL (Fin 2) x.Completion))
    (hN : ∀ u, u ∈ N ↔ IsUnitriangular u) (Ψ : N →* E) (ϖ : x.Completionˣ)
    (hϖ : ∃ π : x.integers, x.IsUniformizer π ∧ (π : x.Completion) = ϖ)
    (hΨ : ∀ u ∈ MulAction.stabilizer N
      (QuotientGroup.mk (s := x.integers.generalLinearGroup (Fin 2))
        (Units.map (diagonalRingHom (Fin 2) x.Completion).toMonoidHom
          (MulEquiv.piUnits.symm fun i => ϖ ^ (![1, 0] : Fin 2 → ℤ) i))), Ψ u = 1)
    (q : Eˣ) (hq : (q : E) ^ 2 = x.residueCard) :
    whittakerBasisFunction x N hN Ψ ϖ hϖ ⟨![1, 0], fun i j _ => by fin_cases i <;> fin_cases j <;>
      simp_all⟩ hΨ q hq
      (QuotientGroup.mk (Units.map (diagonalRingHom (Fin 2) x.Completion).toMonoidHom
        (MulEquiv.piUnits.symm fun i => ϖ ^ (![1, 0] : Fin 2 → ℤ) i))) = (q⁻¹ : Eˣ) := by
  rw [whittakerBasisFunction, orbitFunction_self]
  simp [Fin.sum_univ_two]

/-- Off the base coset: `φ_μ(u • μ(ϖ)K) = Ψ(u) q^{-(μ,ρ)}` for every `u ∈ N(K_x)` (at `μ = 0`,
`φ_0(uK) = Ψ(u)` on all of `N(K_x)·K`; `δ_{μ(ϖ)K}` gives `0` at
`u • μ(ϖ)K ≠ μ(ϖ)K`, and the untwisted indicator gives `q^{-(μ,ρ)}`).
Catalogue: rt-con-basis-q-n. -/
theorem whittakerBasisFunction_smul {k F : Type u} {E : Type*} [Field k] [Field F] [Algebra k F]
    [Field E] {n : ℕ} (x : Place k F) (N : Subgroup (GL (Fin n) x.Completion))
    (hN : ∀ u, u ∈ N ↔ IsUnitriangular u) (Ψ : N →* E) (ϖ : x.Completionˣ)
    (hϖ : ∃ π : x.integers, x.IsUniformizer π ∧ (π : x.Completion) = ϖ)
    (μ : {μ : Fin n → ℤ // Antitone μ})
    (hΨ : ∀ u ∈ MulAction.stabilizer N
      (QuotientGroup.mk (s := x.integers.generalLinearGroup (Fin n))
        (Units.map (diagonalRingHom (Fin n) x.Completion).toMonoidHom
          (MulEquiv.piUnits.symm fun i => ϖ ^ μ.1 i))), Ψ u = 1)
    (q : Eˣ) (hq : (q : E) ^ 2 = x.residueCard) (u : N) :
    whittakerBasisFunction x N hN Ψ ϖ hϖ μ hΨ q hq
      (u • QuotientGroup.mk (s := x.integers.generalLinearGroup (Fin n))
        (Units.map (diagonalRingHom (Fin n) x.Completion).toMonoidHom
          (MulEquiv.piUnits.symm fun i => ϖ ^ μ.1 i))) =
      Ψ u * ((q ^ (-∑ i : Fin n, μ.1 i * ((n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ))) : Eˣ) : E) :=
  orbitFunction_smul Ψ _ hΨ _ u

end WhittakerCoefficientsSanity

