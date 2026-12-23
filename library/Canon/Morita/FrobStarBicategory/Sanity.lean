/-
Tests for the bicategory `Frob*`: the identity and the composite of 1-morphisms, the isomorphism
of a composite on elements, the unit and associativity isomorphisms and the whiskerings on
elements, the composition of 2-morphisms, the invertibility of all 2-morphisms, the
multiplication of the signs of two composed 1-morphisms, a unit isomorphism and the rational
numbers with their two stellar structures (not related by any 1-morphism), a 1-morphism of the
rational numbers with the identity Morita context that is not isomorphic to the identity
1-morphism, the 2-automorphisms `(c, c⁻¹)` of a 1-morphism, the compatibility of a 1-morphism
with the Frobenius forms, the rational numbers with two Frobenius forms (related by a
1-morphism of stellar algebras and by no 1-morphism of `Frob*`),
and the `2 × 2` rational matrices with the transpose and the trace (the isomorphisms of the
identity 1-morphism and of its composite with itself, and a unit isomorphism, on elements; the
1-morphism of the column and row vectors from the rational numbers, and its composite with the
identity 1-morphism of the matrices, on elements).
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Canon.Frobenius.Witnesses.Examples
import Canon.Lemmas.Frobenius.GroundRing
import Canon.Lemmas.Morita.Compatible
import Canon.Lemmas.Morita.FrobStarExamples
import Canon.Lemmas.Morita.MatrixStellar
import Canon.Lemmas.Morita.TwistComp
import Canon.Lemmas.Morita.TwistObstruction
import Canon.Lemmas.Morita.TwistedComposite
import Canon.Morita.FrobStarBicategory

namespace Morita.FrobStarBicategorySanity

open CategoryTheory Bicategory MulOpposite Bimodule FrobStar.Examples

open scoped TensorProduct

/-- The identity 1-morphism of an object `(A, s, σ, e, λ)` of `Frob*` is the identity Morita
context of `A` with the canonical isomorphism `(1_A)_*s ≅ s`, and the composite of `(f, φ)` and
`(g, ψ)` is the composite of the Morita contexts with the isomorphism
`(f ∘ g)_*s_A ≅ g_*(f_*s_A) ≅ g_*s_B ≅ s_C`. -/
theorem id_comp_f_φ (k : Type) [CommRing k] (X Y Z : FrobStar k) (F : X ⟶ Y) (G : Y ⟶ Z) :
    (𝟙 X : X ⟶ X).f = Context.refl X.A ∧
      (𝟙 X : X ⟶ X).φ = Context.transferRefl X.stellar.s ∧
      (F ≫ G).f = F.f.comp G.f ∧
      (F ≫ G).φ =
        Context.transferComp F.f G.f X.stellar.s ≪≫ Context.transferIso G.f F.φ ≪≫ G.φ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The isomorphism of the identity 1-morphism of an object `(A, s, σ, e, λ)` with
`s = (M, N, ε, η)` on pure tensors: it sends `a ⊗ (m ⊗ b)` in `A ⊗ (M ⊗ A)` to `a · m · b` and
`(a ⊗ n) ⊗ b` in `(A ⊗ N) ⊗ A` to `a · n · b`. -/
theorem id_φ_apply (k : Type) [CommRing k] (X : FrobStar k) (a b : X.A.carrier)
    (m : X.stellar.s.M.carrier) (n : X.stellar.s.N.carrier) :
    (𝟙 X : X ⟶ X).φ.hom.f (tmul (Alg2.flip (𝟙 X.A)).str (X.stellar.s.M ≫ 𝟙 X.A).str a
        (tmul X.stellar.s.M.str (𝟙 X.A : X.A ⟶ X.A).str m b)) =
      X.stellar.s.M.str.rsmul (op b) (X.stellar.s.M.str.lsmul (Alg2.opEquiv X.A a) m) ∧
    (𝟙 X : X ⟶ X).φ.hom.g (tmul (𝟙 X.A ≫ X.stellar.s.N).str (Alg2.flip (𝟙 X.A)).str
        (tmul (𝟙 X.A : X.A ⟶ X.A).str X.stellar.s.N.str a n) b) =
      X.stellar.s.N.str.lsmul a (X.stellar.s.N.str.rsmul (op (Alg2.opEquiv X.A b)) n) :=
  ⟨rfl, rfl⟩

/-- The isomorphism of the composite of `(f, φ)` and `(g, ψ)` on pure tensors: with `N` and `N'`
the second bimodules of `f` and `g` and `M₀` the first bimodule of the Morita context of the
source, it sends `(n₁ ⊗ n₁') ⊗ (m ⊗ (n₂ ⊗ n₂'))` to `ψ(n₁' ⊗ (φ(n₁ ⊗ (m ⊗ n₂)) ⊗ n₂'))`. -/
theorem comp_φ_apply (k : Type) [CommRing k] (X Y Z : FrobStar k) (F : X ⟶ Y) (G : Y ⟶ Z)
    (n₁ : F.f.N.carrier) (n₁' : G.f.N.carrier) (m : X.stellar.s.M.carrier) (n₂ : F.f.N.carrier)
    (n₂' : G.f.N.carrier) :
    (F ≫ G).φ.hom.f (tmul (Alg2.flip (F.f.N ≫ G.f.N)).str (X.stellar.s.M ≫ F.f.N ≫ G.f.N).str
        (tmul F.f.N.str G.f.N.str n₁ n₁')
        (tmul X.stellar.s.M.str (F.f.N ≫ G.f.N).str m (tmul F.f.N.str G.f.N.str n₂ n₂'))) =
      G.φ.hom.f (tmul (Alg2.flip G.f.N).str (Y.stellar.s.M ≫ G.f.N).str n₁'
        (tmul Y.stellar.s.M.str G.f.N.str
          (F.φ.hom.f (tmul (Alg2.flip F.f.N).str (X.stellar.s.M ≫ F.f.N).str n₁
            (tmul X.stellar.s.M.str F.f.N.str m n₂))) n₂')) :=
  rfl

/-- The associativity isomorphism of three 1-morphisms with Morita contexts `(M, N, ε, η)`,
`(M', N', ε', η')` and `(M'', N'', ε'', η'')` is `m'' ⊗ (m' ⊗ m) ↦ (m'' ⊗ m') ⊗ m` and
`(n ⊗ n') ⊗ n'' ↦ n ⊗ (n' ⊗ n'')`. -/
theorem associator_apply (k : Type) [CommRing k] (W X Y Z : FrobStar k) (F : W ⟶ X)
    (G : X ⟶ Y) (H : Y ⟶ Z) (m : F.f.M.carrier) (m' : G.f.M.carrier) (m'' : H.f.M.carrier)
    (n : F.f.N.carrier) (n' : G.f.N.carrier) (n'' : H.f.N.carrier) :
    (α_ F G H).hom.α.hom.f (tmul H.f.M.str (G.f.M ≫ F.f.M).str m''
          (tmul G.f.M.str F.f.M.str m' m)) =
        tmul (H.f.M ≫ G.f.M).str F.f.M.str (tmul H.f.M.str G.f.M.str m'' m') m ∧
      (α_ F G H).hom.α.hom.g (tmul (F.f.N ≫ G.f.N).str H.f.N.str
          (tmul F.f.N.str G.f.N.str n n') n'') =
        tmul F.f.N.str (G.f.N ≫ H.f.N).str n (tmul G.f.N.str H.f.N.str n' n'') :=
  ⟨rfl, rfl⟩

/-- The left unit isomorphism of a 1-morphism `(f, φ)` with `f = (M, N, ε, η)` is `m ⊗ a ↦ m · a`
on `M ⊗ A` and `a ⊗ n ↦ a · n` on `A ⊗ N`. -/
theorem leftUnitor_apply (k : Type) [CommRing k] (X Y : FrobStar k) (F : X ⟶ Y)
    (m : F.f.M.carrier) (a : X.A.carrier) (n : F.f.N.carrier) :
    (λ_ F).hom.α.hom.f (tmul F.f.M.str (𝟙 X.A : X.A ⟶ X.A).str m a) = F.f.M.str.rsmul (op a) m ∧
      (λ_ F).hom.α.hom.g (tmul (𝟙 X.A : X.A ⟶ X.A).str F.f.N.str a n) = F.f.N.str.lsmul a n :=
  ⟨rfl, rfl⟩

/-- The right unit isomorphism of a 1-morphism `(f, φ)` with `f = (M, N, ε, η)` is
`b ⊗ m ↦ b · m` on `B ⊗ M` and `n ⊗ b ↦ n · b` on `N ⊗ B`. -/
theorem rightUnitor_apply (k : Type) [CommRing k] (X Y : FrobStar k) (F : X ⟶ Y)
    (m : F.f.M.carrier) (b : Y.A.carrier) (n : F.f.N.carrier) :
    (ρ_ F).hom.α.hom.f (tmul (𝟙 Y.A : Y.A ⟶ Y.A).str F.f.M.str b m) = F.f.M.str.lsmul b m ∧
      (ρ_ F).hom.α.hom.g (tmul F.f.N.str (𝟙 Y.A : Y.A ⟶ Y.A).str n b) =
        F.f.N.str.rsmul (op b) n :=
  ⟨rfl, rfl⟩

/-- Whiskering a 2-morphism `c` on the left by a 1-morphism with first bimodule `M` is
`m' ⊗ m ↦ c(m') ⊗ m`, and whiskering a 2-morphism `a` on the right by a 1-morphism with first
bimodule `M'` is `m' ⊗ m ↦ m' ⊗ a(m)`. -/
theorem whisker_apply (k : Type) [CommRing k] (X Y Z : FrobStar k) (F G : X ⟶ Y) (K L : Y ⟶ Z)
    (a : F ⟶ G) (c : K ⟶ L) (m : F.f.M.carrier) (m' : K.f.M.carrier) :
    (F ◁ c).α.hom.f (tmul K.f.M.str F.f.M.str m' m) =
        tmul L.f.M.str F.f.M.str (c.α.hom.f m') m ∧
      (a ▷ K).α.hom.f (tmul K.f.M.str F.f.M.str m' m) =
        tmul K.f.M.str G.f.M.str m' (a.α.hom.f m) :=
  ⟨rfl, rfl⟩

/-- The identity 2-morphism and the composite of two 2-morphisms of `Frob*` are the identity and
the composite of isomorphisms of Morita contexts. -/
theorem hom₂_α (k : Type) [CommRing k] (X Y : FrobStar k) (F G H : X ⟶ Y) (a : F ⟶ G)
    (b : G ⟶ H) : (𝟙 F : F ⟶ F).α = Iso.refl F.f ∧ (a ≫ b).α = a.α ≪≫ b.α :=
  ⟨rfl, rfl⟩

/-- Every 2-morphism of `Frob*` is an isomorphism. -/
theorem isIso_hom₂ (k : Type) [CommRing k] (X Y : FrobStar k) (F G : X ⟶ Y) (a : F ⟶ G) :
    IsIso a :=
  (FrobStar.Hom.isoMk a).isIso_hom

/-- For every 1-morphism `(f, φ)` of `Frob*`, the automorphism `(-1, -1)` of the Morita context
`f` is a 2-morphism from `(f, φ)` to itself. -/
theorem exists_hom₂_neg_one (k : Type) [CommRing k] (X Y : FrobStar k) (F : X ⟶ Y) :
    ∃ a : F ⟶ F, a.α = Context.smulIso (-1) F.f :=
  ⟨⟨Context.smulIso (-1) F.f,
    (congrArg (fun p : Context.transfer F.f X.stellar.s ⟶ Context.transfer F.f X.stellar.s =>
      p ≫ F.φ.hom) (Context.transferMapLeft_smulIso_hom_of_mul_self (-1)
        ((neg_mul_neg 1 1).trans (one_mul 1)) F.f X.stellar.s)).trans
      (Category.id_comp F.φ.hom)⟩, rfl⟩

/-- The rational numbers with the stellar structure whose structure isomorphism is `x ↦ -x`,
the Frobenius form `x ↦ x` and the Frobenius element `1 ⊗ 1`. -/
def ratNeg : FrobStar ℚ where
  A := Alg2.of ℚ ℚ
  stellar := Stellar.unitNeg ℚ
  e := (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  form := ((1 : ℚˣ) : ℚ) • LinearMap.id
  separable := Frobenius.isSeparableAlgebra_groundRing ℚ
  frobenius := Frobenius.isSymmetricFrobeniusTriple_groundRing 1
  compatible := fun (n : ℚ) (m : ℚ) => by
    show ((1 : ℚˣ) : ℚ) • ((((-1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) • n * m) =
      ((1 : ℚˣ) : ℚ) • (n * (((-1 : ℚˣ) : ℚ) • m))
    simp

/-- The isomorphism of the identity 1-morphism of the rational numbers multiplies the three
factors of a pure tensor of `ℚ ⊗ (ℚ ⊗ ℚ)`. -/
theorem id_rat_φ_apply (a b c : ℚ) :
    (𝟙 rat : rat ⟶ rat).φ.hom.f (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str
        ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str a
        (tmul (Stellar.unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str b c)) =
      a * (b * c) :=
  mul_assoc a b c

/-- The isomorphism of the composite of the identity 1-morphism of the rational numbers with
itself multiplies the five factors of a pure tensor of `(ℚ ⊗ ℚ) ⊗ (ℚ ⊗ (ℚ ⊗ ℚ))`. -/
theorem id_comp_id_rat_φ_apply (a₁ a₂ b c₁ c₂ : ℚ) :
    (𝟙 rat ≫ 𝟙 rat : rat ⟶ rat).φ.hom.f
        (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ) ≫ 𝟙 (Alg2.of ℚ ℚ))).str
          ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ) ≫ 𝟙 (Alg2.of ℚ ℚ)).str
          (tmul (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str
            (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str a₁ a₂)
          (tmul (Stellar.unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) ≫ 𝟙 (Alg2.of ℚ ℚ)).str b
            (tmul (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str
              (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str c₁ c₂))) =
      a₂ * (a₁ * b * c₁) * c₂ :=
  rfl

/-- No 1-morphism of `Frob*` relates the rational numbers with their two stellar structures,
with structure isomorphisms the identity and `x ↦ -x`: the two are not equivalent in `Frob*`. -/
theorem isEmpty_hom_rat_ratNeg : IsEmpty (rat ⟶ ratNeg) :=
  ⟨fun F => Stellar.transfer_unit_ne_unitNeg two_ne_zero F.f F.φ F.φ_comp_σ⟩

/-- The Morita context of `negId` is the identity context, and its isomorphism sends a pure
tensor `a ⊗ (b ⊗ c)` of `ℚ ⊗ (ℚ ⊗ ℚ)` to `-(a * (b * c))`. -/
theorem negId_f_φ_apply (a b c : ℚ) :
    negId.f = Context.refl (Alg2.of ℚ ℚ) ∧
      negId.φ.hom.f (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str
        ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str a
        (tmul (Stellar.unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str b c)) =
      -(a * (b * c)) := by
  refine ⟨rfl, ?_⟩
  refine (map_smul (Context.transferRefl (Stellar.unit ℚ).s).hom.f ((-1 : ℚˣ) : ℚ)
    (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str a
      (tmul (Stellar.unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str
        b c))).trans ?_
  show ((-1 : ℚˣ) : ℚ) • (a * b * c) = -(a * (b * c))
  rw [mul_assoc, Units.val_neg, Units.val_one, neg_one_smul]

/-- The 1-morphism `negId` is not isomorphic to the identity 1-morphism of the rational
numbers, although both have the identity Morita context. -/
theorem isEmpty_iso_negId_id : IsEmpty (Iso (C := rat ⟶ rat) negId (𝟙 rat)) := by
  have fin : ∀ b : ℚ, b * (1 * b) = ((-1 : ℚˣ) : ℚ) • ((1 : ℚ) * (1 * 1)) → False := by
    intro b hb
    rw [one_mul, one_mul, one_mul, Units.val_neg, Units.val_one, neg_one_smul] at hb
    have h₀ := mul_self_nonneg b
    rw [hb] at h₀
    norm_num at h₀
  refine ⟨fun e => ?_⟩
  have h := congrArg (fun q : Context.transfer (Context.refl (Alg2.of ℚ ℚ))
      (Stellar.unit ℚ).s ⟶ (Stellar.unit ℚ).s =>
    q.f (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str
      (1 : ℚ) (tmul (Stellar.unit ℚ).s.M.str
        (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str (1 : ℚ) (1 : ℚ)))) e.hom.map_comp_φ
  exact fin _ ((id_rat_φ_apply (e.hom.α.hom.g (1 : ℚ)) 1 (e.hom.α.hom.g (1 : ℚ))).symm.trans
    (h.trans ((map_smul (Context.transferRefl (Stellar.unit ℚ).s).hom.f ((-1 : ℚˣ) : ℚ)
      (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str
        (1 : ℚ) (tmul (Stellar.unit ℚ).s.M.str
          (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str (1 : ℚ) (1 : ℚ)))).trans
      (congrArg (fun z : ℚ => ((-1 : ℚˣ) : ℚ) • z) (id_rat_φ_apply 1 1 1)))))

/-- The left unit isomorphism of the identity 1-morphism of the rational numbers is the
product of rational numbers: it sends `3 ⊗ 5` to `15`. -/
theorem leftUnitor_id_rat_apply :
    (λ_ (𝟙 rat : rat ⟶ rat)).hom.α.hom.f
        (tmul (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str
          (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str (3 : ℚ) (5 : ℚ)) = (15 : ℚ) := by
  show (3 : ℚ) * 5 = 15
  norm_num

/-- The signs of the isomorphisms multiply under composition: changing the sign of both
factors does not change a composite. -/
theorem twist_comp_twist (k : Type) [CommRing k] (X Y Z : FrobStar k) (F : FrobStar.Hom X Y)
    (G : FrobStar.Hom Y Z) :
    CategoryStruct.comp (obj := FrobStar k) (X := X) (Y := Y) (Z := Z) F G =
      CategoryStruct.comp (obj := FrobStar k) (X := X) (Y := Y) (Z := Z)
        (F.twist (-1)) (G.twist (-1)) := by
  have ext : ∀ (A B : FrobStar.Hom X Z), A.toHom = B.toHom → A = B := fun A B h => by
    cases A
    cases B
    cases h
    rfl
  have h₁ : ∀ {P Q : FrobStar k} (H : FrobStar.Hom P Q),
      (H.twist (-1)).toHom = H.toHom.twist (-1) := fun _ => rfl
  have h₂ : ∀ (A : FrobStar.Hom X Y) (B : FrobStar.Hom Y Z),
      (A.comp B).toHom = A.toHom.comp B.toHom := fun _ _ => rfl
  refine ext (F.comp G) ((F.twist (-1)).comp (G.twist (-1))) ?_
  rw [h₂, h₂, h₁, h₁]
  exact (Stellar.Hom.twist_comp_twist (-1) ((neg_mul_neg 1 1).trans (one_mul 1)) F.toHom
    G.toHom).symm

/-- The automorphism `(2, 1/2)` of the Morita context of a 1-morphism of `Frob*` from the
rational numbers to themselves is not a 2-morphism from this 1-morphism to itself. -/
theorem not_exists_hom₂_two (F : rat ⟶ rat) :
    ¬ ∃ a : F ⟶ F, a.α = Context.smulIso (Units.mk0 (2 : ℚ) two_ne_zero) F.f := by
  rintro ⟨a, ha⟩
  have h := a.map_comp_φ
  rw [ha, Context.transferMapLeft_smulIso_hom] at h
  have h₁ := congrArg (fun p : ((Stellar.unit ℚ).transfer F.f).s ⟶ (Stellar.unit ℚ).s =>
    p.f (F.φ.inv.f (1 : ℚ))) h
  have h₂ : F.φ.hom.f (F.φ.inv.f (1 : ℚ)) = (1 : ℚ) :=
    congrArg (fun p : (Stellar.unit ℚ).s ⟶ (Stellar.unit ℚ).s => p.f (1 : ℚ)) F.φ.inv_hom_id
  have h₃ : F.φ.hom.f ((((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ * (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ :
      ℚˣ) : ℚ) • F.φ.inv.f (1 : ℚ)) = F.φ.hom.f (F.φ.inv.f (1 : ℚ)) := h₁
  rw [map_smul, h₂] at h₃
  have h₄ : ((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) * 1 = 1 := h₃
  norm_num at h₄

/-- The Morita context `(M, N, ε, η)` of a 1-morphism of `Frob*` from `(A, s, σ, e, λ_A)` to
`(B, s', σ', e', λ_B)` is compatible with the Frobenius forms:
`λ_B (η⁻¹ (m ⊗ n)) = λ_A (ε (n ⊗ m))`. -/
theorem hom_form_pairing (k : Type) [CommRing k] (X Y : FrobStar k) (F : X ⟶ Y)
    (m : F.f.M.carrier) (n : F.f.N.carrier) :
    Y.form (F.f.unit.inv (tmul F.f.M.str F.f.N.str m n)) =
      X.form (F.f.counit.hom (tmul F.f.N.str F.f.M.str n m)) :=
  F.compatible.pairing m n

/-- The algebras of two objects of `Frob*` joined by a 1-morphism are related by a Morita
context which is compatible with the two Frobenius forms. -/
theorem exists_isCompatible_of_hom (k : Type) [CommRing k] (X Y : FrobStar k) (F : X ⟶ Y) :
    ∃ c : Context X.A Y.A, c.IsCompatible X.form Y.form :=
  ⟨F.f, F.compatible⟩

/-- A 2-morphism of `Frob*` from `(f, φ)` to `(f', φ')` gives an isomorphism `α : f ≅ f'` of
Morita contexts with `φ' ∘ α_* = φ`. -/
theorem exists_iso_of_hom₂ (k : Type) [CommRing k] (X Y : FrobStar k) (F G : X ⟶ Y)
    (a : F ⟶ G) :
    ∃ α : F.f ≅ G.f, Context.transferMapLeft α.hom X.stellar.s ≫ G.φ.hom = F.φ.hom :=
  ⟨a.α, a.map_comp_φ⟩

/-- The rational numbers with the Frobenius forms `x ↦ x` and `x ↦ 2 * x` have the same stellar
algebra, whose identity is a 1-morphism of stellar algebras between them; but no 1-morphism of
`Frob*` relates them: the Morita context of a 1-morphism of `Frob*` is compatible with the
Frobenius forms. -/
theorem isEmpty_hom_rat_ratTwo :
    Nonempty (Stellar.Hom rat.stellar ratTwo.stellar) ∧ IsEmpty (rat ⟶ ratTwo) := by
  refine ⟨⟨Stellar.Hom.id (Stellar.unit ℚ)⟩, ⟨fun F => ?_⟩⟩
  have : Nontrivial rat.A.carrier := inferInstanceAs (Nontrivial ℚ)
  obtain ⟨n, m, hnm⟩ := F.f.exists_pairA_ne_zero
  have hx : ∀ x y : ℚ, y = x → (2 : ℚ) * y = 1 * x → x = 0 := fun x y h₀ h => by
    subst h₀
    linarith
  exact hnm (hx (F.f.pairA n m) (F.f.pairB m n) (Context.pairB_eq_pairA (k := ℚ) F.f m n)
    (F.compatible.pairing m n))

/-- The stellar structure on the algebra of `2 × 2` rational matrices given by the transpose. -/
def transpose : Stellar (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  Stellar.ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl

/-- The `2 × 2` rational matrices with the stellar structure of the transpose, the trace as
Frobenius form and the Frobenius element `∑ Eᵢⱼ ⊗ Eⱼᵢ`. -/
noncomputable def mat : FrobStar ℚ where
  A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  stellar := transpose
  e := Frobenius.MatrixWitness.copairing ℚ (Fin 2)
  form := Matrix.traceLinearMap (Fin 2) ℚ ℚ
  separable := Frobenius.MatrixWitness.isSeparableAlgebra_matrix
  frobenius := Frobenius.MatrixWitness.isSymmetricFrobeniusTriple_trace_copairing
  compatible := fun (n : Matrix (Fin 2) (Fin 2) ℚ) (m : Matrix (Fin 2) (Fin 2) ℚ) => by
    show Matrix.trace (n.transpose * m) = Matrix.trace (n * m.transpose)
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]

/-- The isomorphism of the identity 1-morphism of the `2 × 2` rational matrices with the
transpose sends a pure tensor `a ⊗ (b ⊗ c)` to `aᵀ * b * c`. -/
theorem id_mat_φ_apply (a b c : Matrix (Fin 2) (Fin 2) ℚ) :
    (𝟙 mat : mat ⟶ mat).φ.hom.f
        (tmul (Alg2.flip (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)))).str
          (transpose.s.M ≫ 𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).str a
          (tmul transpose.s.M.str (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
            Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
            b c)) = a.transpose * b * c :=
  rfl

/-- The isomorphism of the composite of the identity 1-morphism of the `2 × 2` rational
matrices with itself sends a pure tensor `(a₁ ⊗ a₂) ⊗ (b ⊗ (c₁ ⊗ c₂))` to
`a₂ᵀ * (a₁ᵀ * b * c₁) * c₂`: the isomorphism of the first factor is applied inside that of the
second. -/
theorem id_comp_id_mat_φ_apply (a₁ a₂ b c₁ c₂ : Matrix (Fin 2) (Fin 2) ℚ) :
    (𝟙 mat ≫ 𝟙 mat : mat ⟶ mat).φ.hom.f
        (tmul (Alg2.flip (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ≫
            𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)))).str
          (transpose.s.M ≫ 𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ≫
            𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).str
          (tmul (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
              Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
            (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
              Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
            a₁ a₂)
          (tmul transpose.s.M.str (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ≫
              𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).str b
            (tmul (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
                Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
              (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
                Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
              c₁ c₂))) =
      a₂.transpose * (a₁.transpose * b * c₁) * c₂ :=
  rfl

/-- The left unit isomorphism of the identity 1-morphism of the `2 × 2` rational matrices is
the product `m ⊗ a ↦ m * a` on the first bimodules. -/
theorem leftUnitor_id_mat_apply (m a : Matrix (Fin 2) (Fin 2) ℚ) :
    (λ_ (𝟙 mat : mat ⟶ mat)).hom.α.hom.f
        (tmul (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
            Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
          (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
            Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
          m a) = m * a :=
  rfl

/-- The column vectors and the row vectors as a 1-morphism of `Frob*` from the rational
numbers to the `2 × 2` rational matrices with the transpose and the trace: the Morita context is
that of the columns and the rows, which is compatible with the Frobenius forms since
`tr (vecMulVec w v) = v ⬝ᵥ w`, and the isomorphism from the transferred context to the context
of the transpose is made of products of a column and a row. -/
noncomputable def columns : rat ⟶ mat :=
  FrobStar.Hom.mk
    { f := Context.matrix ℚ (Fin 2)
      φ := Context.matrixTransferIso ℚ (Fin 2)
      φ_comp_σ := Context.matrixTransferIso_comp_σ ℚ (Fin 2) }
    (Context.isCompatible_of_pairing (fun x y => Matrix.trace_mul_comm x y)
      fun (w v : Fin 2 → ℚ) => by
        show Matrix.trace (Matrix.vecMulVec w v) = (1 : ℚ) • (v ⬝ᵥ w)
        rw [Matrix.trace_vecMulVec, one_smul, dotProduct_comm])

/-- The 1-morphism of the columns and rows from the rational numbers to the `2 × 2` rational
matrices: the pairings of its Morita context are `ε (v ⊗ w) = v ⬝ᵥ w` and
`η⁻¹ (w ⊗ v) = vecMulVec w v`, and its isomorphism is `φ (v ⊗ (a ⊗ v')) = a • vecMulVec v v'`
and `φ ((w ⊗ b) ⊗ w') = b • vecMulVec w w'` on the pure tensors of the two bimodules of the
transferred context. -/
theorem columns_apply (v v' w w' : Fin 2 → ℚ) (a b : ℚ) :
    columns.f.counit.hom (tmul columns.f.N.str columns.f.M.str v w) = v ⬝ᵥ w ∧
      columns.f.unit.inv (tmul columns.f.M.str columns.f.N.str w v) = Matrix.vecMulVec w v ∧
      columns.φ.hom.f (tmul (Alg2.flip columns.f.N).str (rat.stellar.s.M ≫ columns.f.N).str
          v (tmul rat.stellar.s.M.str columns.f.N.str a v')) = a • Matrix.vecMulVec v v' ∧
      columns.φ.hom.g (tmul (columns.f.M ≫ rat.stellar.s.N).str (Alg2.flip columns.f.M).str
          (tmul columns.f.M.str rat.stellar.s.N.str w b) w') = b • Matrix.vecMulVec w w' :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The composite in `Frob*` of the 1-morphism of the columns and rows with the identity
1-morphism of the `2 × 2` rational matrices: its isomorphism sends
`(v ⊗ a₁) ⊗ (b ⊗ (v' ⊗ a₂))`, for rows `v`, `v'`, a number `b` and matrices `a₁`, `a₂`, to
`a₁ᵀ * (b • vecMulVec v v') * a₂`. -/
theorem columns_comp_id_mat_φ_apply (v v' : Fin 2 → ℚ) (b : ℚ)
    (a₁ a₂ : Matrix (Fin 2) (Fin 2) ℚ) :
    (columns ≫ 𝟙 mat : rat ⟶ mat).φ.hom.f
        (tmul (Alg2.flip (columns.f.N ≫ (𝟙 mat : mat ⟶ mat).f.N)).str
          (rat.stellar.s.M ≫ columns.f.N ≫ (𝟙 mat : mat ⟶ mat).f.N).str
          (tmul columns.f.N.str (𝟙 mat : mat ⟶ mat).f.N.str v a₁)
          (tmul rat.stellar.s.M.str (columns.f.N ≫ (𝟙 mat : mat ⟶ mat).f.N).str b
            (tmul columns.f.N.str (𝟙 mat : mat ⟶ mat).f.N.str v' a₂))) =
      a₁.transpose * (b • Matrix.vecMulVec v v') * a₂ :=
  rfl

end Morita.FrobStarBicategorySanity
