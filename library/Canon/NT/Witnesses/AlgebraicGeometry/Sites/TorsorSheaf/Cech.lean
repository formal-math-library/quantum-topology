import Canon.AlgebraicGeometry.Sites.TorsorSheaf.Cech
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
open scoped MonObj

namespace NT.Witnesses.AlgebraicGeometry.Sites.TorsorSheaf.Cech

open Scheme

attribute [local instance] RightActObj.regular

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- The action of the trivial torsor on points is multiplication. -/
theorem regular_act {T : Over S} (x g : T ⟶ G) :
    lift x g ≫ RightActObj.act (M := G) (X := G) = x * g :=
  rfl

/-- Left multiplication `(t, u) ↦ h(u) t` by `h ∈ G(U)`, an equivariant endomorphism of the
trivial torsor. -/
def leftMulEnd {U : Over S} (h : U ⟶ G) : EquivariantEnd G G U :=
  ⟨(snd G U ≫ h) * fst G U, fun t u g => by
    simp only [regular_act, MonObj.comp_mul, lift_fst, lift_snd_assoc, _root_.mul_assoc]⟩

/-- `h₁ h₂ ↦ ψ_{h₁} ∘ ψ_{h₂}`. -/
theorem leftMulEnd_mul {U : Over S} (h₁ h₂ : U ⟶ G) :
    leftMulEnd G (h₁ * h₂) = leftMulEnd G h₁ * leftMulEnd G h₂ := Subtype.ext (by
  change (snd G U ≫ (h₁ * h₂)) * fst G U =
    lift ((snd G U ≫ h₂) * fst G U) (snd G U) ≫ ((snd G U ≫ h₁) * fst G U)
  simp only [MonObj.comp_mul, lift_fst, lift_snd_assoc, _root_.mul_assoc])

/-- Every equivariant endomorphism of the trivial torsor is `ψ(t, u) = ψ(1, u) t`. -/
theorem eq_leftMulEnd {U : Over S} (ψ : EquivariantEnd G G U) :
    ψ = leftMulEnd G (lift 1 (𝟙 U) ≫ ψ.1) := Subtype.ext (by
  have h := ψ.2 (V := G ⊗ U) 1 (snd G U) (fst G U)
  rw [regular_act, regular_act, _root_.one_mul, lift_fst_snd, Category.id_comp] at h
  change ψ.1 = (snd G U ≫ lift 1 (𝟙 U) ≫ ψ.1) * fst G U
  rw [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id]
  exact h)

/-- `G(U) ≃ Aut_G(G_U)`, `h ↦ (left multiplication by h)`. -/
def leftMulEquiv (U : Over S) : (U ⟶ G) ≃* (EquivariantEnd G G U)ˣ := by
  let φ : (U ⟶ G) →* EquivariantEnd G G U :=
    { toFun := leftMulEnd G
      map_one' := Subtype.ext (by
        change (snd G U ≫ 1) * fst G U = fst G U
        rw [MonObj.comp_one, _root_.one_mul])
      map_mul' := leftMulEnd_mul G }
  have hφ (h : U ⟶ G) : lift 1 (𝟙 U) ≫ (φ h).1 = h := by
    change lift 1 (𝟙 U) ≫ ((snd G U ≫ h) * fst G U) = h
    rw [MonObj.comp_mul, lift_snd_assoc, lift_fst, Category.id_comp, _root_.mul_one]
  refine MulEquiv.ofBijective ((Units.map φ).comp (toUnits (G := U ⟶ G)).toMonoidHom)
    ⟨fun a b e => ?_, fun ψ => ⟨lift 1 (𝟙 U) ≫ ψ.1.1, Units.ext ?_⟩⟩
  · rw [← hφ a, ← hφ b]
    exact congrArg (fun u : (EquivariantEnd G G U)ˣ => lift 1 (𝟙 U) ≫ u.1.1) e
  · exact (eq_leftMulEnd G ψ.1).symm

/-- The functor of points of `G` is `innerTwist G G`, as presheaves of groups. -/
def innerTwistRegularIso : yonedaGrpObj G ≅ innerTwist G G :=
  NatIso.ofComponents (fun U => (leftMulEquiv G U.unop).toGrpIso) fun {U V} f =>
    GrpCat.hom_ext <| MonoidHom.ext fun (h : U.unop ⟶ G) => Units.ext <| Subtype.ext (by
      change (snd G V.unop ≫ (f.unop ≫ h)) * fst G V.unop =
        G ◁ f.unop ≫ ((snd G U.unop ≫ h) * fst G U.unop)
      rw [MonObj.comp_mul, whiskerLeft_snd_assoc, whiskerLeft_fst])

/-- The inner twist `G^τ = G` of `G` by the trivial torsor `T = G`. -/
abbrev innerTwistRegular : InnerTwist G G :=
  ⟨G, innerTwistRegularIso G⟩

/-- The tautological left action of `G^τ = G` on `T = G` is left multiplication. -/
theorem innerTwistRegular_smul {U : Over S} (h t : U ⟶ G) :
    lift h t ≫ (InnerTwist.modObj (innerTwistRegular G)).smul = h * t := by
  change lift h t ≫ (β_ G G).hom ≫ ((snd G G ≫ 𝟙 G) * fst G G) = h * t
  rw [Category.comp_id, MonObj.comp_mul, braiding_hom_snd, braiding_hom_fst, MonObj.comp_mul,
    lift_fst, lift_snd]

section Subtraction

attribute [local instance] RightActObj.toModObjInv

/-- The left action `g · t = t g⁻¹` of the inverse `G⁻¹` of the trivial torsor. -/
theorem smul_regular_eq {U : Over S} (g t : U ⟶ G) : lift g t ≫ γ[G, G] = t * g⁻¹ := by
  change lift g t ≫ lift (snd G G) (fst G G)⁻¹ ≫ RightActObj.act (M := G) (X := G) = _
  rw [comp_lift_assoc, lift_snd, GrpObj.comp_inv, lift_fst, regular_act]

variable (Z : Over S) [RightActObj G Z]

/-- The quotient map `[z, t] ↦ z t⁻¹` of `Z ×^G G⁻¹` to `Z`. -/
def subtractionπ : contractedProductPresheaf G Z G ⟶ yoneda.obj Z where
  app U := TypeCat.ofHom <| Quot.lift
    (fun p => lift p.1 p.2⁻¹ ≫ RightActObj.act (M := G) (X := Z)) fun p q ⟨g, h₁, h₂⟩ => by
      change lift p.1 p.2⁻¹ ≫ RightActObj.act (M := G) (X := Z) =
        lift q.1 q.2⁻¹ ≫ RightActObj.act (M := G) (X := Z)
      rw [h₁, ← RightActObj.act_mul, h₂, Hom.smul_def, smul_regular_eq, mul_inv_rev, inv_inv]
  naturality U V f := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨x⟩ := y
    change lift (f.unop ≫ x.1) (f.unop ≫ x.2)⁻¹ ≫ RightActObj.act (M := G) (X := Z) =
      f.unop ≫ lift x.1 x.2⁻¹ ≫ RightActObj.act (M := G) (X := Z)
    rw [comp_lift_assoc, GrpObj.comp_inv]

/-- The quotient map `[z, t] ↦ z t⁻¹` is bijective on every `U`. -/
theorem subtractionπ_bijective (U : (Over S)ᵒᵖ) :
    Function.Bijective ((subtractionπ G Z).app U) := by
  have hmk (a : U.unop ⟶ Z) (b : U.unop ⟶ G) :
      (Quot.mk _ (a, b) : (contractedProductPresheaf G Z G).obj U) =
        Quot.mk _ (lift a b⁻¹ ≫ RightActObj.act (M := G) (X := Z), 1) :=
    Quot.sound ⟨b⁻¹, rfl, by rw [Hom.smul_def, smul_regular_eq, _root_.one_mul, inv_inv]⟩
  refine ⟨?_, fun x => ⟨Quot.mk _ (x, 1), by
    change lift x 1⁻¹ ≫ RightActObj.act (M := G) (X := Z) = x
    rw [inv_one, RightActObj.act_one]⟩⟩
  rintro ⟨⟨a, b⟩⟩ ⟨⟨c, d⟩⟩ h
  change lift a b⁻¹ ≫ RightActObj.act (M := G) (X := Z) =
    lift c d⁻¹ ≫ RightActObj.act (M := G) (X := Z) at h
  rw [hmk a b, hmk c d, h]

/-- The contracted product `Z ×^G G⁻¹ = Z`, `[z, t] ↦ z t⁻¹`. -/
def contractedProductInvRegular : ContractedProduct G Z G :=
  ⟨Z, subtractionπ G Z,
    Presheaf.isLocallyInjective_of_injective _ _ fun U => (subtractionπ_bijective G Z U).1,
    Presheaf.isLocallySurjective_of_surjective _ _ fun U => (subtractionπ_bijective G Z U).2⟩

/-- The subtraction `Z - G = Z ×^G G⁻¹ ≅ Z` of the trivial torsor `G` from a right `G`-scheme
`Z`: `G^τ = G` acts on `Z` through its given action, `[z, t] h = z t⁻¹ h = [z, h⁻¹ t]`. -/
def subtractionRegular : TorsorSubtraction G Z G (innerTwistRegular G) where
  contractedProduct := contractedProductInvRegular G Z
  rightActObj := inferInstanceAs (RightActObj G Z)
  π_act z t h := by
    change lift z (lift h⁻¹ t ≫ (InnerTwist.modObj (innerTwistRegular G)).smul)⁻¹ ≫
        RightActObj.act (M := G) (X := Z) =
      lift (lift z t⁻¹ ≫ RightActObj.act (M := G) (X := Z)) h ≫
        RightActObj.act (M := G) (X := Z)
    rw [innerTwistRegular_smul, mul_inv_rev, inv_inv, ← RightActObj.act_mul]

end Subtraction

/-- `Spec ℤ`. -/
abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹]` over `Spec ℤ`. -/
abbrev Gm : Over specZ := (Spec (CommRingCat.of (LaurentPolynomial ℤ))).asOver specZ

/-- The subtraction `𝔾ₘ - 𝔾ₘ = 𝔾ₘ ×^{𝔾ₘ} 𝔾ₘ⁻¹ ≅ 𝔾ₘ` of the trivial `𝔾ₘ`-torsor from itself over
`Spec ℤ`, `[z, t] ↦ z t⁻¹`, a right torsor under the inner twist `𝔾ₘ^τ = 𝔾ₘ` (`T - T` is trivial).
Original citation: Poonen, Rational Points on Varieties, §6.5.6.4.
See more: Gille, Introduction to reductive group schemes over rings, §15.2; Conrad, Finiteness
theorems for algebraic groups over function fields; Česnavičius, Problems about torsors over regular
rings, arXiv:2201.06424.
Catalogue: nt-con-subtraction-of-torsors. -/
def torsorSubtraction_Gm : TorsorSubtraction Gm Gm Gm (innerTwistRegular Gm) :=
  subtractionRegular Gm Gm

end NT.Witnesses.AlgebraicGeometry.Sites.TorsorSheaf.Cech
