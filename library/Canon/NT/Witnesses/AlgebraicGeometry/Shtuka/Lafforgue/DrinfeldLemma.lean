import Canon.AlgebraicGeometry.Shtuka.Lafforgue.DrinfeldLemma
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.NormNum.Prime

open CategoryTheory MonoidalCategory

namespace NT.Witnesses.AlgebraicGeometry.Shtuka.Lafforgue.DrinfeldLemma

noncomputable section

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The function field `F = F_2(t)`. -/
abbrev Fn : Type := RatFunc (ZMod 2)

/-- `L = F̄`. -/
abbrev Ln : Type := AlgebraicClosure Fn

instance : Algebra.Transcendental (ZMod 2) Fn :=
  ⟨RatFunc.X, by
    rw [← RatFunc.algebraMap_X, transcendental_algebraMap_iff
      (IsFractionRing.injective (Polynomial (ZMod 2)) Fn)]
    exact Polynomial.transcendental_X (ZMod 2)⟩

instance : ExpChar Ln 2 := ExpChar.prime Nat.prime_two

instance : PerfectRing Ln 2 := PerfectField.toPerfectRing 2

/-- The one leg `ι : F → F̄`. -/
noncomputable def legEmb : Unit → Fn →ₐ[ZMod 2] Ln := fun _ => IsScalarTower.toAlgHom _ _ _

/-- The coefficient field `E = ℚ_7` (it contains `√2`). -/
abbrev En : Type := ℚ_[7]

/-- The unramified character `σ : ℤ → E^×`, `n ↦ 2^n`, on `E` itself. -/
noncomputable def tateChar : Representation En (Multiplicative ℤ) En :=
  (Algebra.lsmul En En En).toMonoidHom.comp
    ((Units.coeHom En).comp (zpowersHom Enˣ (Units.mk0 2 two_ne_zero)))

instance (i : Unit) : IsAlgClosed (algebraicClosure (legEmb i).fieldRange Ln) :=
  IsAlgClosure.isAlgClosed (R := (legEmb i).fieldRange)
    (K := algebraicClosure (legEmb i).fieldRange Ln)

instance (i : Unit) : IsAlgClosed
    (algebraicClosure (ZMod 2) (algebraicClosure (legEmb i).fieldRange Ln)) :=
  IsAlgClosure.isAlgClosed (R := ZMod 2)
    (K := algebraicClosure (ZMod 2) (algebraicClosure (legEmb i).fieldRange Ln))

/-- `q : Weil(η, η̄)^{Unit} → ℤ`, the degree `ν` of the one leg. -/
noncomputable def legDegree : ((i : Unit) → Field.weilGroup (ZMod 2) (legEmb i).fieldRange
    (algebraicClosure (legEmb i).fieldRange Ln)) →* Multiplicative ℤ :=
  (Field.weilArithDegree (ZMod 2) (legEmb ()).fieldRange
    (algebraicClosure (legEmb ()).fieldRange Ln)).comp (Pi.evalMonoidHom _ ())

/-- The action `ρ = σ ∘ q ∘ (8.3)` of `FWeil(η, η̄)` on the stalk `V = E`. -/
noncomputable def tateStalk :
    Representation En (FunctionField.partialFrobeniusWeilGroup (ZMod 2) 2 legEmb) En :=
  tateChar.comp (legDegree.comp
    (FunctionField.partialFrobeniusWeilGroup.restrictToWeilGroup (ZMod 2) 2 legEmb))

/-- The geometric description of `M̃ = V` for the Tate-twisted constant sheaf `E(σ)` at one
leg: `ι_1 = id`, and `FWeil` acts through `σ ∘ ν ∘ (8.3)`, `σ n = 2^n`.
See more: lafforgue-v-chtoucas, Remarque 8.28, p. 120.
Catalogue: nt-con-geometric-description-of-the-i-action-on-m-via-a-lisse-sheaf. -/
noncomputable def lisseDescription_tate :
    FunctionField.LisseDescription tateStalk ⊤ tateChar legDegree where
  toLinearMap := LinearMap.id
  injective := Function.injective_id
  range_eq := LinearMap.range_id
  map_apply _ _ := rfl

/-- The coefficient field `E = ℚ_11` (it contains `√3`). -/
abbrev Et : Type := ℚ_[11]

/-- The fibre functor `W ↦ W` to `E`-modules. -/
noncomputable abbrev fibreW : FDRep Et Unit ⥤ ModuleCat.{0} Et :=
  forget₂ (FDRep Et Unit) (FGModuleCat Et) ⋙ forget₂ (FGModuleCat Et) (ModuleCat Et)

/-- `C_c(Bun_{G_m}(F_3)/Ξ, E) = E[pt]`. -/
noncomputable abbrev cc : ModuleCat.{0} Et := ModuleCat.of Et (Unit →₀ Et)

/-- `H_{∅,W} = C_c ⊗ W`. -/
noncomputable abbrev cohH : FDRep Et Unit ⥤ ModuleCat.{0} Et := fibreW ⋙ tensorLeft cc

/-- `f = 2`. -/
abbrev fPt : Unit → Et := fun _ => 2

/-- `vol = 1 / |F_3^×| = 1/2`. -/
abbrev volPt : Unit → Et := fun _ => 1 / 2

/-- `∫ f · : C_c → E`. -/
noncomputable abbrev integral : cc ⟶ 𝟙_ (ModuleCat.{0} Et) :=
  ModuleCat.ofHom (Finsupp.linearCombination Et (fPt * volPt))

/-- `eW : 1_E ≅ E`. -/
noncomputable abbrev eW : fibreW.obj (𝟙_ (FDRep Et Unit)) ≅ ModuleCat.of Et Et := Iso.refl _

/-- `eH : C_c ⊗ 1_E ≅ C_c`. -/
noncomputable abbrev eH : (𝟭 _).obj (cohH.obj (𝟙_ (FDRep Et Unit))) ≅ cc := ρ_ cc

/-- The Braverman–Varshavsky trace at `I = ∅` for `G_m` on `P^1/F_3`:
`π_{∅,W} = (∫ f ·) ⊗ id_W : C_c ⊗ W → W`, natural in `W`.
See more: lafforgue-v-chtoucas, equation (15.1), p. 174.
Catalogue: nt-con-trace-morphism-i-w-f-e-from-the-limit-cohomology-sheaf-to-w. -/
noncomputable def traceMorphism_gm :
    AlgebraicGeometry.Chtouca.TraceMorphism cohH fibreW (𝟭 _) fPt volPt eH eW where
  trace :=
    { app := fun X => integral ▷ fibreW.obj X ≫ (λ_ (fibreW.obj X)).hom
      naturality := fun X Y g => by
        change cc ◁ fibreW.map g ≫ _ = _
        rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc] }
  unit_eq := by
    change (ρ_ cc).inv ≫ (integral ▷ 𝟙_ _ ≫ (λ_ (𝟙_ (ModuleCat.{0} Et))).hom) ≫ 𝟙 _ = integral
    rw [Category.comp_id, ← rightUnitor_inv_naturality_assoc, ← unitors_inv_equal,
      Iso.inv_hom_id, Category.comp_id]

end

end NT.Witnesses.AlgebraicGeometry.Shtuka.Lafforgue.DrinfeldLemma
