import Canon.NumberTheory.Automorphic.FunctionField.Excursion

noncomputable section

universe u

open CategoryTheory
open scoped MatrixGroups

namespace LanglandsDual

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] {N : CommAlgCat.{u} E ⥤ GrpCat.{u}}
  {Γf : Type*} [Group Γf] (act : Γf →* Aut N) {Γ : Type*} [Group Γ]

section Arthur

variable [CharZero Ω] [TopologicalSpace Ω] [TopologicalSpace Γ]
  [(N ⋙ forget GrpCat).IsCorepresentable] (π : Γ →* Γf) {V : Type*} (inertia : V → Subgroup Γ)
  (frob : V → Γ)

/-- `ψ : Gal(F̄/F) × SL₂(Q̄_ℓ) → ᴸG(Q̄_ℓ)` is an Arthur parameter: algebraic on `SL₂`; on
`Gal(F̄/F)` continuous (every `Ĝ`-coordinate continuous, the `Gal(F̃/F)`-component locally
constant, `Gal(F̃/F)` being finite and discrete), with values in `ᴸG(E')` for a finite `E'/E`,
unramified outside finitely many closed points `v` (`I_v` in the kernel); compatible with
`ᴸG → Gal(F̃/F)` (the analogue of (12.6)); and (A1) pure of weight `0`: outside finitely many
`v`, for every representation `r` of `Ĝ` and `n > 0` with `ψ(Frob_v)ⁿ ∈ Ĝ`, every eigenvalue `x`
of `r(ψ(Frob_v)ⁿ)` is algebraic with all complex conjugates of absolute value `1`. `Ω` is
algebraically closed and algebraic over `E` (the source's `Q̄_ℓ`), so every eigenvalue of
`r(ψ(Frob_v)ⁿ)` is an element of `Ω`; it is a topological ring (in the source `ℓ`-adic). With
these binders and the local constancy of the `Gal(F̃/F)`-component, the notion is stable under
`Ĝ(Ω)`-conjugation when `Ĝ` is of finite type.
See more: lafforgue-v-chtoucas, §12.2.2, unnumbered, p. 153, prose.
Catalogue: nt-def-arthur-parameter-4. -/
structure IsArthurParameter [Finite Γf] [IsAlgClosed Ω] [Algebra.IsAlgebraic E Ω]
    [IsTopologicalRing Ω]
    (ψ : Γ × SL(2, Ω) →* SemidirectLGroup act (.of E Ω)) : Prop where
  algebraic : ∀ f, ∃ P : MvPolynomial (Fin 2 × Fin 2) Ω, ∀ h : SL(2, Ω),
    pointCoord (ψ (1, h)).left f = MvPolynomial.eval (fun ij => h ij.1 ij.2) P
  finite_extension : ∃ E' : IntermediateField E Ω, FiniteDimensional E E' ∧
    ∀ γ f, pointCoord (ψ (γ, 1)).left f ∈ E'
  continuous_coord : ∀ f, Continuous fun γ => pointCoord (ψ (γ, 1)).left f
  isLocallyConstant_right : IsLocallyConstant fun γ => (ψ (γ, 1)).right
  unramified : ∃ S : Set V, S.Finite ∧ ∀ v ∉ S,
    inertia v ≤ (ψ.comp (MonoidHom.inl Γ SL(2, Ω))).ker
  rightHom_comp : SemidirectProduct.rightHom.comp ψ = π.comp (MonoidHom.fst Γ SL(2, Ω))
  pure : ∃ S : Set V, S.Finite ∧ ∀ v ∉ S, ∀ (W : Type u) [AddCommGroup W] [Module E W]
    [Module.Finite E W] (r : AlgebraicGeometry.AffineGroupScheme.Representation N W) (n : ℕ)
    (x : Ω), 0 < n → (ψ (frob v, 1) ^ n).right = 1 →
    Module.End.HasEigenvalue ((r.app (.of E Ω)).hom (ψ (frob v, 1) ^ n).left).val x →
    IsAlgebraic ℚ x ∧ ∀ z ∈ (minpoly ℚ x).aroots ℂ, ‖z‖ = 1

variable (Ω) in
/-- Arthur parameters: the `Ĝ(Q̄_ℓ)`-conjugacy classes of `ψ` satisfying `IsArthurParameter`
(the coefficient field `Ω`, algebraically closed, algebraic over `E` and a topological ring as
for `IsArthurParameter`, is an explicit argument).
See more: lafforgue-v-chtoucas, §12.2.2, unnumbered, p. 153, prose.
Catalogue: nt-def-arthur-parameter-4. -/
def ArthurParameter [Finite Γf] [IsAlgClosed Ω] [Algebra.IsAlgebraic E Ω]
    [IsTopologicalRing Ω] : Type _ :=
  Quot fun ψ ψ' : {ψ : Γ × SL(2, Ω) →* SemidirectLGroup act (.of E Ω) //
      IsArthurParameter act π inertia frob ψ} =>
    ∃ n : N.obj (.of E Ω), ∀ x, ψ'.1 x = .inl n * ψ.1 x * (.inl n)⁻¹

/-- `ψ` is an elliptic Arthur parameter: an Arthur parameter with (A2), the centraliser of `ψ` in
`Ĝ(Q̄_ℓ)` finite modulo `Z(Ĝ)(Q̄_ℓ)^{Gal(F̃/F)} = Z(ᴸG(Q̄_ℓ)) ∩ Ĝ(Q̄_ℓ)` (`Ω` as for
`IsArthurParameter`: algebraically closed, algebraic over `E`, a topological ring).
See more: lafforgue-v-chtoucas, §12.2.2, unnumbered, p. 153, prose.
Catalogue: nt-def-arthur-parameter-4. -/
def IsEllipticArthurParameter [Finite Γf] [IsAlgClosed Ω] [Algebra.IsAlgebraic E Ω]
    [IsTopologicalRing Ω]
    (ψ : Γ × SL(2, Ω) →* SemidirectLGroup act (.of E Ω)) : Prop :=
  IsArthurParameter act π inertia frob ψ ∧
    Finite ((Subgroup.centralizer (Set.range ψ)).comap SemidirectProduct.inl ⧸
      ((Subgroup.center (SemidirectLGroup act (.of E Ω))).comap SemidirectProduct.inl).subgroupOf
        ((Subgroup.centralizer (Set.range ψ)).comap SemidirectProduct.inl))

end Arthur

section Langlands

variable {k kbar : Type*} [Field k] [Fintype k] [Field kbar] [Algebra k kbar]
  [Algebra.IsAlgebraic k kbar] [IsAlgClosed kbar] (ρ : Γ →* Gal(kbar/k))

/-- The Langlands parameter `σψ(γ) = ψ(γ, diag(|γ|^{1/2}, |γ|^{-1/2}))` of `ψ`, on the Weil group
`ρ⁻¹⟨F⟩` of `Gal(F̄/F)` (`ρ` the action on `F̄_q`), with `|γ|^{1/2} = s^{-deg γ}` for the chosen
square root `s` of `q = |F_q|` and Deligne's degree (`deg F = 1`, `F` the geometric Frobenius).
See more: lafforgue-v-chtoucas, §12.2.2, unnumbered, p. 153, prose.
Catalogue: nt-con-langlands-parameter-associated-to-an-arthur-parameter. -/
def arthurLanglandsParameter (ψ : Γ × SL(2, Ω) →* SemidirectLGroup act (.of E Ω)) (s : Ωˣ)
    (_hs : (s : Ω) ^ 2 = Fintype.card k) : ρ.weilGroup →* SemidirectLGroup act (.of E Ω) :=
  ψ.comp (ρ.weilGroup.subtype.prod
    (({ toFun := fun t => ⟨!![(t : Ω), 0; 0, ((t⁻¹ : Ωˣ) : Ω)], by
          simp only [Units.val_inv_eq_inv_val, Matrix.det_fin_two_of, ne_eq, Units.ne_zero,
            not_false_eq_true, mul_inv_cancel₀, mul_zero, sub_zero]⟩
        map_one' := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Units.val_one, inv_one, Fin.zero_eta, Fin.isValue, Fin.mk_one,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
              Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
              Nat.reduceAdd]
        map_mul' := fun a b => Subtype.ext <| by
          change !![((a * b : Ωˣ) : Ω), 0; 0, (((a * b)⁻¹ : Ωˣ) : Ω)] =
            !![(a : Ω), 0; 0, ((a⁻¹ : Ωˣ) : Ω)] * !![(b : Ω), 0; 0, ((b⁻¹ : Ωˣ) : Ω)]
          simp only [Units.val_mul, mul_inv_rev, mul_comm, Units.val_inv_eq_inv_val,
            Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
            Matrix.head_cons, Matrix.smul_cons, smul_eq_mul, mul_zero, Matrix.smul_empty,
            Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero, zero_add,
            Matrix.empty_mul, Equiv.symm_apply_apply] } :
        Ωˣ →* SL(2, Ω)).comp ((zpowersHom Ωˣ s⁻¹).comp ρ.weilDegree)))

end Langlands

end LanglandsDual
