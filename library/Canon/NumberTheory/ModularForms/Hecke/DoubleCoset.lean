import Canon.NumberTheory.ModularForms.Hecke.Lattice
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.NumberTheory.ModularForms.SlashActions

open scoped MatrixGroups ModularForm HeckeCosetModule UpperHalfPlane

noncomputable section

universe u v w

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}

/-- The double coset `ΓαΓ ∩ Δ` of `D = [α]` as a subset of `G` (all of `ΓαΓ` when `Γ ⊆ Δ`).
Original citation: Milne, Modular Functions and Modular Forms, p. 80.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Lemma 7.5, Corollary
7.6; Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15.
Catalogue: nt-con-hecke-correspondence-double-coset-operator. -/
def carrier (D : HeckeCoset Δ H H) : Set G :=
  Subtype.val '' {δ | mk H H δ = D}

/-- The right cosets `Γβ ⊆ ΓαΓ`: writing `ΓαΓ = ⊔ᵢ Γαᵢ`, the cosets `Γαᵢ`.
Original citation: Milne, Modular Functions and Modular Forms, p. 80.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Lemma 7.5, Corollary
7.6; Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15.
Catalogue: nt-con-hecke-correspondence-double-coset-operator. -/
def rightCosets (D : HeckeCoset Δ H H) : Set (Quotient (QuotientGroup.rightRel H)) :=
  Quotient.mk _ '' D.carrier

/-- The structure constant `c(D₁, D₂; D₃)`: for `D₁ = ⊔ Γαᵢ`, `D₂ = ⊔ Γβⱼ` and the fixed
representative `δ` of `D₃`, the number of pairs `(i, j)` with `Γαᵢβⱼ = Γδ`, i.e. of right cosets
`Γβ ⊆ D₂` with `δβ⁻¹ ∈ D₁` (`0` if infinite).
Original citation: Milne, Modular Functions and Modular Forms, pp. 81–82.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 10, §10.3, equation (1),
Definition 10.2; Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Definition
7.10.
Catalogue: nt-con-hecke-algebra-multiplication. -/
def structureConst (D₁ D₂ D₃ : HeckeCoset Δ H H) : ℕ :=
  Nat.card (Quotient.mk (QuotientGroup.rightRel H) ''
    {b ∈ D₂.carrier | ((Quotient.out D₃ : Δ) : G) * b⁻¹ ∈ D₁.carrier})

/-- The product `[D₁]·[D₂] = Σ_{D₃} c(D₁, D₂; D₃) [D₃]` of two double cosets.
Original citation: Milne, Modular Functions and Modular Forms, pp. 81–82.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 10, §10.3, equation (1),
Definition 10.2; Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Definition
7.10.
Catalogue: nt-con-hecke-algebra-multiplication. -/
def mul (D₁ D₂ : HeckeCoset Δ H H) : 𝕋 Δ H ℤ :=
  HeckeCosetModule.of (∑ᶠ D₃, Finsupp.single D₃ (structureConst D₁ D₂ D₃ : ℤ))

/-- `[α]`: the double coset `ΓαΓ` of `α ∈ Δ` as a basis element of `H(Γ, Δ) = 𝕋 Δ Γ ℤ`.
Original citation: Milne, Modular Functions and Modular Forms, p. 81.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 10, §10.3, Definition 10.2;
Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Definition 7.10.
Catalogue: nt-def-hecke-algebra-13. -/
def _root_.HeckeRing.doubleCoset (H : Subgroup G) (α : Δ) : 𝕋 Δ H ℤ :=
  HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk H H α) 1)

/-- The multiplication `(x, y) ↦ x·y` of `H(Γ, Δ)`, extending `HeckeCoset.mul` bilinearly.
Original citation: Milne, Modular Functions and Modular Forms, pp. 81–82.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 10, §10.3, equation (1),
Definition 10.2; Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Definition
7.10.
Catalogue: nt-con-hecke-algebra-multiplication. -/
def _root_.HeckeRing.doubleCosetMul : 𝕋 Δ H ℤ →+ 𝕋 Δ H ℤ →+ 𝕋 Δ H ℤ :=
  Finsupp.liftAddHom fun D₁ => zmultiplesHom _ <|
    Finsupp.liftAddHom fun D₂ => zmultiplesHom _ (HeckeCoset.mul D₁ D₂)

end HeckeCoset

/-- A correspondence on `X × Z`: a set `Y` together with maps `Y → X` and `Y → Z`, both of which
are finite-to-one.
Original citation: Milne, Modular Functions and Modular Forms, Remark 5.31.
See more: Wiese, Mod p Modular Forms, Hecke correspondences, diagram (1.8); Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645, §7.1, Definition 7.4.
Catalogue: nt-def-correspondence. -/
structure Function.Correspondence (X : Type u) (Z : Type v) : Type max u v (w + 1) where
  /-- The middle set `Y`. -/ Y : Type w
  /-- The map `Y → X`. -/ left : Y → X
  /-- The map `Y → Z`. -/ right : Y → Z
  /-- `Y → X` is finite-to-one. -/ finite_left (x : X) : (left ⁻¹' {x}).Finite
  /-- `Y → Z` is finite-to-one. -/ finite_right (z : Z) : (right ⁻¹' {z}).Finite

/-- The many-valued map of a correspondence: `x ↦ Σ_{y ↦ x} [right y]`, with multiplicity.
Original citation: Milne, Modular Functions and Modular Forms, Remark 5.31.
See more: Wiese, Mod p Modular Forms, Hecke correspondences, diagram (1.8); Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645, §7.1, Definition 7.4.
Catalogue: nt-def-correspondence. -/
def Function.Correspondence.image {X : Type u} {Z : Type v}
    (T : Function.Correspondence.{u, v, w} X Z) (x : X) : Z →₀ ℕ :=
  ∑ᶠ y ∈ T.left ⁻¹' {x}, Finsupp.single (T.right y) 1

/-- The lattice `αΛ` for `α = (a b; c d) ∈ GL(2, ℝ)` and a basis `(ω₁, ω₂)` of `Λ`: the basis
`α·(ω₁; ω₂) = (aω₁ + bω₂, cω₁ + dω₂)`, independent over `ℝ` as `det α ≠ 0`.
Original citation: Milne, Modular Functions and Modular Forms, p. 82.
See more: Teleman, Riemann Surfaces (Lent 2003), 11.13.
Catalogue: nt-con-action-of-h-on-d-the-free-abelian-group-on-lattices. -/
def PeriodPair.glSMul (L : PeriodPair) (α : GL (Fin 2) ℝ) : PeriodPair where
  ω₁ := (α.1 0 0 : ℂ) * L.ω₁ + α.1 0 1 * L.ω₂
  ω₂ := (α.1 1 0 : ℂ) * L.ω₁ + α.1 1 1 * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h := LinearIndependent.pair_iff.1 L.indep (s * α.1 0 0 + t * α.1 1 0)
      (s * α.1 0 1 + t * α.1 1 1)
      (by simp only [Complex.real_smul] at hst ⊢; push_cast; linear_combination hst)
    have hdet : α.1 0 0 * α.1 1 1 - α.1 0 1 * α.1 1 0 ≠ 0 := by
      rw [← Matrix.det_fin_two]; exact Matrix.GeneralLinearGroup.det_ne_zero α
    exact ⟨(mul_eq_zero.1 (by linear_combination α.1 1 1 * h.1 - α.1 1 0 * h.2 :
        s * (α.1 0 0 * α.1 1 1 - α.1 0 1 * α.1 1 0) = 0)).resolve_right hdet,
      (mul_eq_zero.1 (by linear_combination α.1 0 0 * h.2 - α.1 0 1 * h.1 :
        t * (α.1 0 0 * α.1 1 1 - α.1 0 1 * α.1 1 0) = 0)).resolve_right hdet⟩

namespace HeckeCoset

variable {Δ : Submonoid (GL (Fin 2) ℝ)} {Γ : Subgroup (GL (Fin 2) ℝ)}

/-- Original citation: Milne, Modular Functions and Modular Forms, p. 80. See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Lemma 7.5, Corollary
7.6; Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15.
Catalogue: nt-con-hecke-correspondence-double-coset-operator. -/
def correspondence (D : HeckeCoset Δ Γ Γ) (z : ℍ) : MulAction.orbitRel.Quotient Γ ℍ →₀ ℤ :=
  ∑ᶠ c ∈ D.rightCosets, Finsupp.single (Quotient.mk'' ((Quotient.out c : GL (Fin 2) ℝ) • z)) 1

/-- Pullback along `α̃ : ΓαΓ\ℍ → Γ\ℍ`, then trace along `ΓαΓ\ℍ → Γ\ℍ`: `z ↦ Σᵢ f(Γαᵢz)`.
Original citation: Milne, Modular Functions and Modular Forms, p. 81.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 10, §10.3, Definition 10.2;
Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Definition 7.10.
Catalogue: nt-con-hecke-correspondence-7. -/
def trace (D : HeckeCoset Δ Γ Γ) (f : MulAction.orbitRel.Quotient Γ ℍ → ℂ) (z : ℍ) : ℂ :=
  (D.correspondence z).sum fun y n => (n : ℂ) * f y

/-- Original citation: Milne, Modular Functions and Modular Forms, p. 82. See more: Teleman, Riemann Surfaces (Lent 2003), 11.13.
Catalogue: nt-con-action-of-h-on-d-the-free-abelian-group-on-lattices. -/
def latticeImage (D : HeckeCoset Δ 𝒮ℒ 𝒮ℒ) (Λ : Complex.FullLattice) :
    FreeAbelianGroup Complex.FullLattice :=
  ∑ᶠ c ∈ D.rightCosets, FreeAbelianGroup.of
    ⟨(Λ.exists_periodPair.choose.glSMul (Quotient.out c)).lattice, _, rfl⟩

/-- The action of `H(Γ(1), Δ)` on `D = ℤ[L]`: `[α]·Λ = Σᵢ αᵢΛ`, extended `ℤ`-linearly.
Original citation: Milne, Modular Functions and Modular Forms, p. 82.
See more: Teleman, Riemann Surfaces (Lent 2003), 11.13.
Catalogue: nt-con-action-of-h-on-d-the-free-abelian-group-on-lattices. -/
def _root_.HeckeRing.latticeAction :
    𝕋 Δ 𝒮ℒ ℤ →+ FreeAbelianGroup Complex.FullLattice →+ FreeAbelianGroup Complex.FullLattice :=
  Finsupp.liftAddHom fun D => zmultiplesHom _ (FreeAbelianGroup.lift D.latticeImage)

/-- The action of `H(Γ(1), Δ)` on functions `F : L → ℂ`: `([α]·F)(Λ) = Σᵢ F(αᵢΛ)`.
Original citation: Milne, Modular Functions and Modular Forms, p. 83.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24.
Catalogue: nt-con-action-of-h-on-functions-on-the-set-of-lattices. -/
def _root_.HeckeRing.latticeFunctionAction (x : 𝕋 Δ 𝒮ℒ ℤ) (F : Complex.FullLattice → ℂ) :
    Complex.FullLattice → ℂ :=
  Complex.FullLattice.transposeAction (HeckeRing.latticeAction x) F

/-- The action of `H(Γ, Δ)` on `ℍ → ℂ` (on `M_k(Γ)`): `[α]·f = Σᵢ f ∣[k] αᵢ`. Mathlib's
`f ∣[k] γ = det(γ)^{k-1}(cz+d)^{-k} f(γz)`, so this is Milne's (9), `det(α)^{k'-1} Σᵢ f|_{k'} αᵢ`
with `f|_{k'} α = det(α)^{k'}(cz+d)^{-2k'} f(αz)`, in his weight `k = 2k'`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Definition 7.15 (slash
as in §1.1); Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759.
Catalogue: nt-con-action-of-h-on-mk-1-via-the-slash-operator. -/
def _root_.HeckeRing.slashAction (k : ℤ) (x : 𝕋 Δ Γ ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  (HeckeCosetModule.of.symm x).sum fun D n =>
    n • ∑ᶠ c ∈ D.rightCosets, f ∣[k] (Quotient.out c : GL (Fin 2) ℝ)

end HeckeCoset

open scoped Pointwise in
/-- The Hecke correspondence `Γ\ℍ ← (Γ ∩ α⁻¹Γα)\ℍ → Γ\ℍ` of `α ∈ Δ`, with legs `Γ'z ↦ Γz` and
`Γ'z ↦ Γαz`; its fibres are finite because `α` commensurates `Γ` (`IsHeckeTriple Δ Γ Γ`).
Original citation: Milne, Modular Functions and Modular Forms, p. 81.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Lemma 7.2, Definition
7.4; Morel, Shimura varieties, arXiv:2310.16184; Ribet and Stein, Modular Forms, Hecke Operators,
and Modular Abelian Varieties (2003), Definition 8.1.1.
Catalogue: nt-con-hecke-correspondence-7. -/
def Function.Correspondence.hecke {Δ : Submonoid (GL (Fin 2) ℝ)} (Γ : Subgroup (GL (Fin 2) ℝ))
    [IsHeckeTriple Δ Γ Γ] (α : Δ) :
    Function.Correspondence.{0, 0, 0} (MulAction.orbitRel.Quotient Γ ℍ)
      (MulAction.orbitRel.Quotient Γ ℍ) where
  Y := MulAction.orbitRel.Quotient (Γ ⊓ ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ :) ℍ
  left := Quotient.map' id fun _ _ ⟨g, e⟩ => ⟨⟨g, (Subgroup.mem_inf.1 g.2).1⟩, e⟩
  right := Quotient.map' ((α : GL (Fin 2) ℝ) • ·) fun _ _ ⟨g, e⟩ => by
    have hg := (Subgroup.mem_inf.1 g.2).2
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct] at hg
    refine ⟨⟨_, hg⟩, ?_⟩
    dsimp only at e ⊢
    rw [← e, Subgroup.smul_def, Subgroup.smul_def, Subgroup.coe_mk, mul_smul, mul_smul,
      inv_smul_smul]
  finite_left x := by
    induction x using Quotient.inductionOn with | h z => ?_
    have hc : Subgroup.Commensurable (ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ) Γ :=
      (Subgroup.Commensurable.commensurator Γ).inv_mem
        (IsHeckeTriple.mem_commensurator_right Γ α)
    have : Finite (Γ ⧸ (ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ).subgroupOf Γ) :=
      Nat.finite_of_card_ne_zero hc.1
    refine (Set.finite_range (Quotient.lift (s := QuotientGroup.leftRel _)
      (fun γ : Γ => (Quotient.mk'' ((γ⁻¹ : Γ) • z) :
        MulAction.orbitRel.Quotient (Γ ⊓ ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ :) ℍ))
      fun a b hab => ?_ : Γ ⧸ (ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ).subgroupOf Γ →
        MulAction.orbitRel.Quotient (Γ ⊓ ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ :) ℍ)).subset
      ?_
    · rw [← Quotient.eq_iff_equiv, Quotient.eq, QuotientGroup.leftRel_apply,
        Subgroup.mem_subgroupOf] at hab
      refine Quotient.sound' ⟨⟨(a⁻¹ * b : Γ), Subgroup.mem_inf.2 ⟨(a⁻¹ * b).2, hab⟩⟩, ?_⟩
      dsimp only
      rw [Subgroup.smul_def, Subgroup.smul_def, Subgroup.smul_def, Subgroup.coe_mk, ← mul_smul]
      congr 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    · intro y hy
      induction y using Quotient.inductionOn with | h w => ?_
      obtain ⟨γ, hγ⟩ := Quotient.exact hy
      refine ⟨Quotient.mk'' γ⁻¹, ?_⟩
      show Quotient.mk'' ((γ⁻¹⁻¹ : Γ) • z) = _
      rw [inv_inv]
      refine Quotient.sound' ⟨1, ?_⟩
      dsimp only [id] at hγ ⊢
      rw [one_smul, hγ]
  finite_right x := by
    induction x using Quotient.inductionOn with | h z => ?_
    have hc : Subgroup.Commensurable (ConjAct.toConjAct (α : GL (Fin 2) ℝ) • Γ) Γ :=
      IsHeckeTriple.mem_commensurator_right Γ α
    have : Finite (Γ ⧸ (ConjAct.toConjAct (α : GL (Fin 2) ℝ) • Γ).subgroupOf Γ) :=
      Nat.finite_of_card_ne_zero hc.1
    refine (Set.finite_range (Quotient.lift (s := QuotientGroup.leftRel _)
      (fun γ : Γ => (Quotient.mk'' ((α : GL (Fin 2) ℝ)⁻¹ • (γ⁻¹ : Γ) • z) :
        MulAction.orbitRel.Quotient (Γ ⊓ ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ :) ℍ))
      fun a b hab => ?_ : Γ ⧸ (ConjAct.toConjAct (α : GL (Fin 2) ℝ) • Γ).subgroupOf Γ →
        MulAction.orbitRel.Quotient (Γ ⊓ ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ :) ℍ)).subset
      ?_
    · rw [← Quotient.eq_iff_equiv, Quotient.eq, QuotientGroup.leftRel_apply,
        Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
        ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] at hab
      have hg : (α : GL (Fin 2) ℝ)⁻¹ * ((a⁻¹ * b : Γ) : GL (Fin 2) ℝ) * α ∈
          ConjAct.toConjAct (α : GL (Fin 2) ℝ)⁻¹ • Γ := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
          ConjAct.ofConjAct_toConjAct]
        convert (a⁻¹ * b).2 using 1
        group
      refine Quotient.sound' ⟨⟨_, Subgroup.mem_inf.2 ⟨hab, hg⟩⟩, ?_⟩
      dsimp only
      rw [Subgroup.smul_def, Subgroup.smul_def, Subgroup.smul_def, Subgroup.coe_mk, ← mul_smul,
        ← mul_smul, ← mul_smul]
      congr 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    · intro y hy
      induction y using Quotient.inductionOn with | h w => ?_
      obtain ⟨γ, hγ⟩ := Quotient.exact hy
      refine ⟨Quotient.mk'' γ⁻¹, ?_⟩
      show Quotient.mk'' ((α : GL (Fin 2) ℝ)⁻¹ • (γ⁻¹⁻¹ : Γ) • z) = _
      rw [inv_inv]
      refine Quotient.sound' ⟨1, ?_⟩
      dsimp only at hγ ⊢
      rw [one_smul, hγ, inv_smul_smul]

namespace ModularForm

/-- Milne's `Δ` of Example 5.32: the integral matrices of positive determinant, in `GL(2, ℝ)`.
Original citation: Milne, Modular Functions and Modular Forms, p. 82.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Definitions 7.1 and
7.13, with N = 1.
Catalogue: nt-not-notation-t-a-d-for-the-generators-of-h-1. -/
def heckeMonoid : Submonoid (GL (Fin 2) ℝ) where
  carrier := {g | (∃ M : Matrix (Fin 2) (Fin 2) ℤ, (Int.castRingHom ℝ).mapMatrix M = g) ∧
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det}
  mul_mem' := by
    rintro g h ⟨⟨M, hM⟩, hg⟩ ⟨⟨N, hN⟩, hh⟩
    exact ⟨⟨M * N, by rw [map_mul, hM, hN, Units.val_mul]⟩,
      by rw [Units.val_mul, Matrix.det_mul]; exact mul_pos hg hh⟩
  one_mem' := ⟨⟨1, by rw [map_one, Units.val_one]⟩,
    by rw [Units.val_one, Matrix.det_one]; simp only [zero_lt_one]⟩

/-- `T(a, d) = [Γ(1) (a 0; 0 d) Γ(1)] ∈ H(Γ(1), Δ)`, for all `a, d` (Milne: `a ∣ d`, `a ≥ 1`);
`T(a, d) = 0` when `ad = 0`, there being no such double coset in `Δ`.
Original citation: Milne, Modular Functions and Modular Forms, p. 82.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Definitions 7.1 and
7.13, with N = 1.
Catalogue: nt-not-notation-t-a-d-for-the-generators-of-h-1. -/
def heckeDiag (a d : ℕ) : 𝕋 heckeMonoid 𝒮ℒ ℤ :=
  if h : a * d = 0 then 0 else HeckeRing.doubleCoset 𝒮ℒ
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), 0; 0, d]
        (by simpa only [Matrix.det_fin_two_of, mul_zero, sub_zero, ne_eq, mul_eq_zero,
          Nat.cast_eq_zero, not_or] using h),
      ⟨!![(a : ℤ), 0; 0, d], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
      by simpa only [Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_fin_two_of,
        mul_zero, sub_zero] using (by exact_mod_cast Nat.pos_of_ne_zero h : (0 : ℝ) < a * d)⟩

/-- `T(p) = T(1, p) ∈ H(Γ(1), Δ)` (Milne: `p` prime; defined for all `p`).
Original citation: Milne, Modular Functions and Modular Forms, p. 82.
See more: Teleman, Riemann Surfaces (Lent 2003), 11.13.
Catalogue: nt-not-hecke-operator-t-p-2. -/
def heckePrime (p : ℕ) : 𝕋 heckeMonoid 𝒮ℒ ℤ :=
  heckeDiag 1 p

/-- `T(n) = Σ_{a ∣ d, ad = n} T(a, d) ∈ H(Γ(1), Δ)`, the element attached to `M(n)`; `T(0) = 0`.
Original citation: Milne, Modular Functions and Modular Forms, p. 82.
See more: Teleman, Riemann Surfaces (Lent 2003), 11.13.
Catalogue: nt-def-hecke-operator-t-n-2. -/
def heckeT (n : ℕ) : 𝕋 heckeMonoid 𝒮ℒ ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal with x.1 ∣ x.2, heckeDiag x.1 x.2

end ModularForm
