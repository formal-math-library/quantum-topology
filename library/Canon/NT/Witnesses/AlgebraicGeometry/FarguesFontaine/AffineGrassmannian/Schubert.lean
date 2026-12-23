import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sheaves.LocalPredicate

universe u

open CategoryTheory Opposite PeriodSheaf TopologicalSpace AlgebraicGroup

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert

section Torsor

variable (X : TopCat.{0}) (T : Type) [TopologicalSpace T] [Group T] [IsTopologicalGroup T]

/-- The sheaf of groups `U ↦ C(U, T)` of continuous `T`-valued functions on `X`. -/
def continuousGroupPresheaf : (Opens X)ᵒᵖ ⥤ GrpCat.{0} where
  obj U := GrpCat.of C(U.unop, T)
  map i := GrpCat.ofHom (ContinuousMap.compMonoidHom' ((Opens.toTopCat X).map i.unop).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying presheaf of sets of `continuousGroupPresheaf` is `presheafToTop`. -/
def continuousGroupPresheafIso :
    continuousGroupPresheaf X T ⋙ forget GrpCat ≅ TopCat.presheafToTop X (TopCat.of T) :=
  NatIso.ofComponents
    (fun _ => Equiv.toIso
      { toFun := fun f => TopCat.ofHom f
        invFun := fun f => f.hom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ => rfl)

theorem continuousGroupPresheaf_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (continuousGroupPresheaf X T ⋙ forget GrpCat) :=
  (Presheaf.isSheaf_of_iso_iff (continuousGroupPresheafIso X T)).2
    (TopCat.sheafToTop (X := X) (TopCat.of T)).2

/-- The trivial torsor: the presheaf of groups `continuousGroupPresheaf X T` acting on itself by
left multiplication. -/
def trivialTorsor :
    PresheafOfGroups.SheafTorsor (Opens.grothendieckTopology X) (continuousGroupPresheaf X T) :=
  letI inst : ∀ U, MulAction ((continuousGroupPresheaf X T).obj U)
      ((continuousGroupPresheaf X T ⋙ forget GrpCat).obj U) := fun U =>
    Monoid.toMulAction ((continuousGroupPresheaf X T).obj U)
  { obj := continuousGroupPresheaf X T ⋙ forget GrpCat
    isSheaf := continuousGroupPresheaf_isSheaf X T
    mulAction := inst
    map_smul := fun f g q => map_mul ((continuousGroupPresheaf X T).map f).hom g q
    isPretransitive := fun _ => ⟨fun q q' => ⟨q' * q⁻¹, inv_mul_cancel_right q' q⟩⟩
    eq_one_of_smul_eq := fun g q hq => mul_eq_right.1 hq
    locallyNonempty := fun V => by
      have h1 : (Sieve.generate fun Y (_ : Y ⟶ V) =>
          Nonempty ((continuousGroupPresheaf X T ⋙ forget GrpCat).obj (op Y))) (𝟙 V) :=
        ⟨V, 𝟙 V, 𝟙 V, ⟨(1 : C(V, T))⟩, Category.id_comp _⟩
      rw [(Sieve.id_mem_iff_eq_top).1 h1]
      exact (Opens.grothendieckTopology X).top_mem V }

/-- The trivial `𝔾_m(𝒪)`-torsor on the real line: the site of open subsets of `ℝ`, the sheaf of
groups `U ↦ C(U, ℝˣ)` of invertible continuous functions, acting on itself by multiplication.
Catalogue: nt-def-g-torsor. -/
def realGmTorsor :
    PresheafOfGroups.SheafTorsor (Opens.grothendieckTopology (TopCat.of ℝ))
      (continuousGroupPresheaf (TopCat.of ℝ) ℝˣ) :=
  trivialTorsor (TopCat.of ℝ) ℝˣ

end Torsor

section Demazure

variable {A C : Type u} [CommRing A] [CommRing C] (θ : A →+* C) (ξ : A)

/-- The lattice `M₁ = ξ B_dR⁺ ⊕ B_dR⁺ ⊆ (B_dR⁺)²`. -/
def minusculeLattice : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ) :=
  Submodule.comap (LinearMap.proj (R := BdRPlus θ) (φ := fun _ : Fin 2 => BdRPlus θ) 0)
    (Ideal.span {algebraMap A (BdRPlus θ) ξ})

/-- The graded piece `M₀ / M₁` of the minuscule chain. -/
abbrev minusculeQuot : Type u :=
  ↥(⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)) ⧸
    (minusculeLattice θ ξ).comap (⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)).subtype

/-- `M₀ ⧸ M₁ ≅ B_dR⁺ ⧸ ξ` by the first coordinate, `B_dR⁺`-linearly. -/
def minusculeQuotEquiv :
    minusculeQuot θ ξ ≃ₗ[BdRPlus θ] BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ} := by
  let I := Ideal.span {algebraMap A (BdRPlus θ) ξ}
  let φ : ↥(⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)) →ₗ[BdRPlus θ] BdRPlus θ ⧸ I :=
    I.mkQ ∘ₗ LinearMap.proj 0 ∘ₗ (⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)).subtype
  have hker : (minusculeLattice θ ξ).comap
      (⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)).subtype = LinearMap.ker φ := by
    ext v
    simp [φ, minusculeLattice, I, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨b, rfl⟩ := I.mkQ_surjective y
    exact ⟨⟨Pi.single 0 b, trivial⟩, by simp [φ]⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

/-- The same isomorphism, linear over `B_dR⁺ ⧸ ξ` for any torsion-module structure. -/
def minusculeQuotEquivQuot
    (hM : Module.IsTorsionBySet (BdRPlus θ) (minusculeQuot θ ξ)
      ↑(Ideal.span {algebraMap A (BdRPlus θ) ξ})) :
    letI := hM.module
    minusculeQuot θ ξ ≃ₗ[BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}]
      BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ} :=
  letI := hM.module
  { minusculeQuotEquiv θ ξ with
    map_smul' := fun r q => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [hM.mk_smul]
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
        map_smul, RingHom.id_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Algebra.algebraMap_self] }

theorem minusculeQuot_isTorsionBySet :
    Module.IsTorsionBySet (BdRPlus θ) (minusculeQuot θ ξ)
      ↑(Ideal.span {algebraMap A (BdRPlus θ) ξ}) := by
  intro q a
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simp only [minusculeLattice, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_smul, LinearMap.coe_proj, Function.eval, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ a.2

theorem sup_minuscule : (Finset.univ.sup ![1, 0] : ℕ) = 1 := rfl

/-- The minuscule point of the Demazure resolution for `GL₂`, `µ = (1, 0)`, at any `(θ, ξ)`:
`M₁ = ξ B_dR⁺ ⊕ B_dR⁺ ⊆ M₀ = (B_dR⁺)²`, whose graded piece is `B_dR⁺/ξ`, free of rank one. -/
def minusculeDemazure : DemazureResolution θ ξ 2 ![1, 0] where
  lattice i := if (i : ℕ) = 0 then ⊤ else minusculeLattice θ ξ
  lattice_zero := rfl
  lattice_succ_le i := by
    obtain ⟨_ | j, hj⟩ := i
    · exact le_top
    · exact absurd hj (by rw [sup_minuscule]; omega)
  isTorsionBy i := by
    obtain ⟨_ | j, hj⟩ := i
    · exact minusculeQuot_isTorsionBySet θ ξ
    · exact absurd hj (by rw [sup_minuscule]; omega)
  finite_projective_rank i := by
    obtain ⟨_ | j, hj⟩ := i
    · show letI := (minusculeQuot_isTorsionBySet θ ξ).module
        Module.Finite (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
            (minusculeQuot θ ξ) ∧
          Module.Projective (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
            (minusculeQuot θ ξ) ∧
          ∀ p : PrimeSpectrum (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}),
            Module.rankAtStalk (minusculeQuot θ ξ) p =
              (Finset.univ.filter fun j : Fin 2 => 0 < (![1, 0] : Fin 2 → ℕ) j).card
      let _ := (minusculeQuot_isTorsionBySet θ ξ).module
      let e := minusculeQuotEquivQuot θ ξ (minusculeQuot_isTorsionBySet θ ξ)
      refine ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm, fun p => ?_⟩
      have : Nontrivial (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}) :=
        PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨p⟩
      rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_self]
      rfl
    · exact absurd hj (by rw [sup_minuscule]; omega)

/-- `θ = ev₀ : ℚ[X] → ℚ`, the equal-characteristic analogue of Fontaine's `θ`. -/
abbrev evalZero : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0

/-- `B_dR⁺/ξ` is nonzero at `θ = ev₀`, `ξ = X` (it maps onto `ℚ[X]/(X) = ℚ`), so the rank
condition of `rationalMinusculeDemazure` is not vacuous. -/
instance nontrivial_bdRPlus_quot_X :
    Nontrivial (BdRPlus evalZero ⧸
      Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X}) := by
  let I := RingHom.ker evalZero
  have hX : Polynomial.X ∈ I := by simp [I]
  have hI : I ≠ ⊤ := fun h => by
    have : (1 : Polynomial ℚ) ∈ I := h ▸ trivial
    simp [I] at this
  have : Nontrivial (Polynomial ℚ ⧸ I ^ 1) := by
    rw [pow_one]; exact Ideal.Quotient.nontrivial_iff.2 hI
  let ev := (AdicCompletion.evalₐ I 1).toRingHom
  have hker : Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X} ≤
      RingHom.ker ev := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq, pow_one, Ideal.Quotient.eq_zero_iff_mem]
    exact hX
  exact RingHom.domain_nontrivial (Ideal.Quotient.lift _ ev hker)

/-- The Demazure resolution for `GL₂`, `µ = (1, 0)` (minuscule), at `θ = ev₀ : ℚ[X] → ℚ`,
`ξ = X` (so `B_dR⁺ = ℚ⟦X⟧`): the chain `M₁ = X ℚ⟦X⟧ ⊕ ℚ⟦X⟧ ⊆ M₀ = ℚ⟦X⟧²`, a minuscule
modification with graded piece `ℚ⟦X⟧/X = ℚ` of rank one.
Catalogue: nt-con-demazure-resolution. -/
def rationalMinusculeDemazure : DemazureResolution evalZero Polynomial.X 2 ![1, 0] :=
  minusculeDemazure evalZero Polynomial.X

/-- The chain of `rationalMinusculeDemazure` ends at a proper sublattice: `M₁ ≠ M₀`. -/
theorem rationalMinusculeDemazure_lattice_one_ne_top :
    rationalMinusculeDemazure.lattice 1 ≠ ⊤ := by
  intro h
  have hmem : (Pi.single 0 1 : Fin 2 → BdRPlus evalZero) ∈ minusculeLattice evalZero
      Polynomial.X := by
    have := h ▸ (Submodule.mem_top : (Pi.single 0 1 : Fin 2 → BdRPlus evalZero) ∈ ⊤)
    exact this
  have h1 : (1 : BdRPlus evalZero) ∈
      Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X} := by
    simpa [minusculeLattice] using hmem
  exact one_ne_zero ((Ideal.Quotient.eq_zero_iff_mem).2 h1)

end Demazure

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert
