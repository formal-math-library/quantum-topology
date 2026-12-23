import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorLineClass
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorProduct
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct

/-!
# The lines of a torsor along characters

A character of a group sends a torsor to one of the multiplicative group, which has a line. The
class of this line is multiplicative in the character. So the line of the twist of `P` by a torsor
`E` along a homomorphism `G × G' → G` is the line of `P` times that of `E` along the restriction of
the character to `G'`.

## Main definitions

* `SatakeTheory.Tori.lineClassAlong`: the class of the line along a character.
* `SatakeTheory.Tori.power`: the powers on the multiplicative group.

## Main results

* `SatakeTheory.Tori.lineClassAlong_mul`: multiplicativity.
* `SatakeTheory.Tori.lineClassAlong_power`: powers.
* `SatakeTheory.Tori.lineClassAlong_twist`: twists.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
open LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] {Y Y' G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']

/-- Maps of torsors of the multiplicative group pull back classes of lines. -/
theorem mk_characterLine_of_mapOver {P : SchemeTorsor (multiplicativeGroup k) Y}
    {Q : SchemeTorsor (multiplicativeGroup k) Y'} {f : Y' ⟶ Y} (m : MapOver f Q P) :
    Scheme.LineClass.mk _ Q.isInvertible_characterLine =
      Scheme.LineClass.along f (Scheme.LineClass.mk _ P.isInvertible_characterLine) :=
  Scheme.LineClass.mk_eq_mk_iff.2
    ⟨(lineComparisonIso m rfl rfl (HEq.refl f.left) HEq.rfl HEq.rfl).symm⟩

/-- Maps to torsors of the multiplicative group equivariant along characters give one to a torsor
whose line is the product of the lines, equivariant along the product of the characters. -/
theorem exists_equivariant_mul {E : SchemeTorsor G Y}
    {E₁ E₂ E₃ : SchemeTorsor (multiplicativeGroup k) Y}
    (i : Scheme.Modules.tensorObj E₁.characterLine E₂.characterLine ≅ E₃.characterLine)
    {χ ψ : G ⟶ multiplicativeGroup k} {t₁ : E.tot ⟶ E₁.tot} {t₂ : E.tot ⟶ E₂.tot}
    (p₁ : t₁ ≫ E₁.proj = E.proj) (p₂ : t₂ ≫ E₂.proj = E.proj)
    (a₁ : E.act ≫ t₁ = lift (fst E.tot G ≫ t₁) (snd E.tot G ≫ χ) ≫ E₁.act)
    (a₂ : E.act ≫ t₂ = lift (fst E.tot G ≫ t₂) (snd E.tot G ≫ ψ) ≫ E₂.act) :
    ∃ t : E.tot ⟶ E₃.tot, t ≫ E₃.proj = E.proj ∧
      E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ (χ * ψ)) ≫ E₃.act := by
  obtain ⟨m, hm, h₁, h₂⟩ := exists_productMap i
  let L := Limits.pullback.lift t₁ t₂ (p₁.trans p₂.symm)
  have l₁ : L ≫ Limits.pullback.fst _ _ = t₁ := Limits.pullback.lift_fst _ _ _
  have l₂ : L ≫ Limits.pullback.snd _ _ = t₂ := Limits.pullback.lift_snd _ _ _
  let c := Limits.pullback.lift (f := E₁.proj) (g := E₂.proj) (E.act ≫ t₁) (fst E.tot G ≫ t₂)
    (by rw [Category.assoc, p₁, Category.assoc, p₂, E.act_proj])
  have c₁ : c ≫ Limits.pullback.fst _ _ = E.act ≫ t₁ := Limits.pullback.lift_fst _ _ _
  have c₂ : c ≫ Limits.pullback.snd _ _ = fst E.tot G ≫ t₂ := Limits.pullback.lift_snd _ _ _
  have e₁ := h₁ _ (fst _ _ ≫ L) c (snd _ _ ≫ χ) (by rw [Category.assoc, l₁, c₁, a₁])
    (by rw [Category.assoc, l₂, c₂])
  have e₂ := h₂ _ c (E.act ≫ L) (snd _ _ ≫ ψ) (by rw [Category.assoc, l₁, c₁])
    (by rw [Category.assoc, l₂, c₂, a₂])
  refine ⟨L ≫ m, by rw [Category.assoc, hm, reassoc_of% l₁, p₁], ?_⟩
  rw [MonObj.comp_mul, ← Category.assoc, ← e₂, ← e₁, ← Category.assoc]
  exact (E₃.action.act_mul _ _ _).symm

/-- The class of the line of the torsor induced along a character. -/
def lineClassAlong (χ : G ⟶ multiplicativeGroup k) [IsMonHom χ] (E : SchemeTorsor G Y) :
    Y.left.LineClass :=
  Scheme.LineClass.mk _ (inducedAlong χ E).isInvertible_characterLine

/-- An equivariant map to a torsor of the multiplicative group gives the class of the line. -/
theorem lineClassAlong_eq_of_equivariant (χ : G ⟶ multiplicativeGroup k) [IsMonHom χ]
    {E : SchemeTorsor G Y} {T : SchemeTorsor (multiplicativeGroup k) Y} (t : E.tot ⟶ T.tot)
    (hp : t ≫ T.proj = E.proj)
    (ht : E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ χ) ≫ T.act) :
    lineClassAlong χ E = Scheme.LineClass.mk _ T.isInvertible_characterLine := by
  obtain ⟨θ, -⟩ := exists_mapOver_of_equivariant χ rfl t hp ht
  exact (mk_characterLine_of_mapOver θ).trans (Scheme.LineClass.pullback_id _)

/-- **Lines along characters are multiplicative.** -/
theorem lineClassAlong_mul {χ ψ ω : G ⟶ multiplicativeGroup k} [IsMonHom χ] [IsMonHom ψ]
    [IsMonHom ω] (h : χ * ψ = ω) (E : SchemeTorsor G Y) :
    lineClassAlong ω E = lineClassAlong χ E * lineClassAlong ψ E := by
  subst h
  obtain ⟨E₃, ⟨i⟩⟩ := exists_characterLine_iso (k := k)
    ((inducedAlong χ E).isInvertible_characterLine.tensorObj
      (inducedAlong ψ E).isInvertible_characterLine)
  obtain ⟨t, ht, ha⟩ := exists_equivariant_mul i.symm (toInducedAlong_proj χ E)
    (toInducedAlong_proj ψ E) (act_toInducedAlong χ E) (act_toInducedAlong ψ E)
  exact (lineClassAlong_eq_of_equivariant _ t ht ha).trans (Scheme.LineClass.mk_eq_mk_iff.2 ⟨i⟩)

/-- **Torsors with an equivariant map have one line** along a character and its restriction. -/
theorem lineClassAlong_of_equivariant {π : G ⟶ G'} {χ : G' ⟶ multiplicativeGroup k}
    {ω : G ⟶ multiplicativeGroup k} [IsMonHom χ] [IsMonHom ω] (h : π ≫ χ = ω)
    {E : SchemeTorsor G Y} {P : SchemeTorsor G' Y} {t : E.tot ⟶ P.tot} (hp : t ≫ P.proj = E.proj)
    (ht : E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ π) ≫ P.act) :
    lineClassAlong ω E = lineClassAlong χ P := by
  subst h
  refine lineClassAlong_eq_of_equivariant _ (t ≫ toInducedAlong χ P) (by simp [hp]) ?_
  rw [reassoc_of% ht, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    Category.assoc, Category.assoc]

section Product

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] [BraidedCategory C] {M N O : C}
  [MonObj M] [MonObj N] [MonObj O]

/-- A homomorphism from a product is the product of its restrictions to the factors. -/
theorem mul_restrict_eq (f : M ⊗ N ⟶ O) [IsMonHom f] :
    (fst M N ≫ lift (𝟙 M) 1 ≫ f) * (snd M N ≫ lift 1 (𝟙 N) ≫ f) = f := by
  have h : (fst M N ≫ lift (𝟙 M) 1) * (snd M N ≫ lift 1 (𝟙 N)) = 𝟙 (M ⊗ N) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_comp]
  rw [← Category.assoc, ← Category.assoc, ← MonObj.mul_comp, h, Category.id_comp]

end Product

section Power

variable (k) in
/-- The `n`-th power on the multiplicative group. -/
def power (n : ℤ) : multiplicativeGroup k ⟶ multiplicativeGroup k :=
  algHomEquivSpec (AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom ℤ n) :
    AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra k ℤ)

instance (n : ℤ) : IsMonHom (power k n) := BorelTorus.isMonHom_algHomEquivSpec _

theorem power_one : power k 1 = 𝟙 _ := by
  rw [power, show zmultiplesHom ℤ 1 = AddMonoidHom.id ℤ from AddMonoidHom.ext_int (by simp),
    AddMonoidAlgebra.mapDomainBialgHom_id]
  exact algHomEquivSpec_id

/-- The product of two points of the multiplicative group, on the coordinate. -/
theorem convMul_single {A : Type u} [CommRing A] [Algebra k A]
    (f g : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] A)) (x : ℤ) :
    (f * g) (AddMonoidAlgebra.single x 1) =
      f (AddMonoidAlgebra.single x 1) * g (AddMonoidAlgebra.single x 1) := by
  simp [AlgHom.convMul_apply, -LaurentPolynomial.single_eq_C_mul_T]

theorem power_add (m n : ℤ) : power k (m + n) = power k m * power k n := by
  refine Eq.trans (congrArg algHomEquivSpec (AddMonoidAlgebra.algHom_ext (fun x => ?_) ?_))
    (algHomEquivSpec_mul (WithConv.toConv _) (WithConv.toConv _))
  · have h (l : ℤ) := AddMonoidAlgebra.mapDomainBialgHom_single (R := k) (zmultiplesHom ℤ l) x 1
    refine (h (m + n)).trans (Eq.trans ?_ (convMul_single _ _ x).symm)
    refine Eq.trans ?_ (congrArg₂ _ (h m) (h n)).symm
    simp [AddMonoidAlgebra.single_mul_single, mul_add, -LaurentPolynomial.single_eq_C_mul_T]
  · ext

/-- **The line of a torsor along a power is the power of the line.** -/
theorem lineClassAlong_power (E : SchemeTorsor (multiplicativeGroup k) Y) (n : ℤ) :
    lineClassAlong (power k n) E = Scheme.LineClass.mk _ E.isInvertible_characterLine ^ n := by
  let f : Multiplicative ℤ →* Y.left.LineClass :=
    MonoidHom.mk' (fun n => lineClassAlong (power k n.toAdd) E) fun m n =>
      lineClassAlong_mul (power_add _ _).symm E
  have h : f (.ofAdd 1) = Scheme.LineClass.mk _ E.isInvertible_characterLine :=
    lineClassAlong_eq_of_equivariant (power k 1) (𝟙 _) (Category.id_comp _) (by
      rw [power_one, Category.comp_id, Category.comp_id, Category.comp_id, lift_fst_snd,
        Category.id_comp])
  exact (MonoidHom.apply_mint _ f (.ofAdd n)).trans (congrArg (· ^ n) h)

end Power

section Twist

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {ρ : G ⊗ G' ⟶ G} [IsMonHom ρ] (hρ : lift (𝟙 G) 1 ≫ ρ = 𝟙 G)

include hρ

/-- **The line of a twist along a character.** -/
theorem lineClassAlong_twist (χ : G ⟶ multiplicativeGroup k) {ψ : G' ⟶ multiplicativeGroup k}
    [IsMonHom χ] [IsMonHom ψ] (h : lift 1 (𝟙 G') ≫ ρ ≫ χ = ψ) (P : SchemeTorsor G Y)
    (E : SchemeTorsor G' Y) :
    lineClassAlong χ (twist ρ P E) = lineClassAlong χ P * lineClassAlong ψ E := by
  have e : (fst G G' ≫ χ) * (snd G G' ≫ ψ) = ρ ≫ χ := by
    rw [← mul_restrict_eq (ρ ≫ χ), h, reassoc_of% hρ]
  refine (lineClassAlong_of_equivariant rfl (toInducedAlong_proj ρ (P.prod E))
    (act_toInducedAlong ρ (P.prod E))).symm.trans ((lineClassAlong_mul e _).trans ?_)
  exact congrArg₂ _ (lineClassAlong_of_equivariant rfl rfl (P.act_prodFst E))
    (lineClassAlong_of_equivariant rfl (P.isPullback_prodFst E).w.symm (P.act_prodSnd E))

end Twist

end SatakeTheory.Tori
end
