import Canon.Lemmas.MainEquivalence.Centre.IsotypicDecomposition
import Canon.Lemmas.MainEquivalence.CentralCharacters.KilledMaps
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralParts
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.LocalSystems.Proofs.Dictionary

/-!
# The characters of the centre that live at a local system

The centre of a pinned group acts on the vacuum object.  If it is finite, the projectors of its
characters decompose the vacuum object.  A character *lives* at a local system if its projector does
not kill the values there.

## Main definitions and results

* `SatakeTheory.MainEquivalence.LanglandsDatum.projector`: the projector of a character.
* `SatakeTheory.MainEquivalence.LanglandsDatum.IsKilledAt`: an endomorphism of the vacuum object kills
  the values at a local system.
* `SatakeTheory.MainEquivalence.LanglandsDatum.centreAction_app_comp`: if only one character lives at a
  local system, the centre acts by it on the values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement DerivedGeometry.Prestack MonoidalCategory AlgebraicGeometry.SchemeTorsor
  CategoryTheory.Triangulated
open scoped MonObj IsMulCommutative

namespace SatakeTheory.MainEquivalence

section Isotypic

variable {C : Type*} [Category* C] {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Preadditive C]
  [Linear k C] {F : Type*} [CommGroup F] [Finite F] (ρ : F →* CatCenter C)

/-- A finite commutative group acts by a character on the maps that the projectors of all other
characters kill. -/
theorem app_comp_eq_smul {χ : F →* kˣ} {M N : C} {a : M ⟶ N}
    (h : ∀ ψ, ψ ≠ χ → (centreAverage k (twistAction ρ ψ)).app M ≫ a = 0) (z : F) :
    (ρ z).app M ≫ a = (χ z : k) • a := by
  have := Fintype.ofFinite (F →* kˣ)
  have h₁ : (centreAverage k (twistAction ρ χ)).app M ≫ a = a := by
    have h₁ := congrArg (fun β : CatCenter C => β.app M ≫ a)
      (sum_centreAverage_twistAction (k := k) ρ)
    simp only [finsum_eq_sum_of_fintype] at h₁
    rw [show (∑ ψ, centreAverage k (twistAction ρ ψ)).app M =
      ∑ ψ, (centreAverage k (twistAction ρ ψ)).app M from NatTrans.app_sum _ _ _,
      Preadditive.sum_comp, Finset.sum_eq_single χ (fun ψ _ => h ψ) (by simp)] at h₁
    exact h₁.trans (Category.id_comp _)
  have h₂ := congrArg (fun β : CatCenter C => β.app M ≫ a)
    ((mul_comm _ _).trans (centreAverage_mul k (twistAction ρ χ) z))
  simp only [CatCenter.mul_app, Category.assoc, twistAction_app, Linear.smul_comp, h₁] at h₂
  exact (inv_smul_eq_iff₀ (χ z).ne_zero).1 h₂

end Isotypic

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]

/-- The points of the centre. -/
abbrev CentrePoints (P : HopfAlgebra.Pinning k H Λ) : Type u :=
  𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P

/-- The restriction of a character of the torus to the centre. -/
abbrev centreCharacter (P : HopfAlgebra.Pinning k H Λ) (x : Λ) : CentrePoints P →* kˣ :=
  pointCharacter (x : Λ ⧸ AddSubgroup.closure P.simpleRoots)

variable [Algebra.FiniteType k H] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

namespace LanglandsDatum

variable (D : LanglandsDatum X P Pd)

/-- An endomorphism of the vacuum object kills all values at a local system. -/
def IsKilledAt [Algebra.FiniteType k Hd]
    (f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj) (p : D.vacuum ⟶ D.vacuum)
    (A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))) : Prop :=
  pointImages D.LS (localSystemPoint f A).pt ≤ (killedBy p).inverseImage D.e

variable (hZ : IsCentralPoint (centreMap P))

/-- The projector of a character of the centre to the part of the vacuum object on which the centre
acts by it. -/
def projector (χ : CentrePoints P →* kˣ) : D.vacuum ⟶ D.vacuum :=
  (centreAverage k (twistAction (D.centreAction hZ) χ)).app D.vacuum

variable [Finite (CentrePoints P)]

theorem projector_comp_self (χ : CentrePoints P →* kˣ) :
    D.projector hZ χ ≫ D.projector hZ χ = D.projector hZ χ :=
  congrArg (fun β : CatCenter _ => β.app D.vacuum)
    (centreAverage_mul_self k (twistAction (D.centreAction hZ) χ))

/-- **If only one character lives at a local system**, the centre acts by it on the values there. -/
theorem centreAction_app_comp [Algebra.FiniteType k Hd]
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    {χ : CentrePoints P →* kˣ} (h : ∀ ψ, ψ ≠ χ → D.IsKilledAt f (D.projector hZ ψ) A)
    {N : D.Sheaves} (hN : pointImages D.LS (localSystemPoint f A).pt N) (i : ℤ) (a : D.Value N i)
    (z : CentrePoints P) : (D.centreAction hZ z).app D.vacuum ≫ a = (χ z : k) • a :=
  app_comp_eq_smul _ (fun ψ hψ => h ψ hψ N hN i a) z

end LanglandsDatum

end SatakeTheory.MainEquivalence

end
