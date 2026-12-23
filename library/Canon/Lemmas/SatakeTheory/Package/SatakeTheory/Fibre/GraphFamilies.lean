import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowPsi

/-!
# The families of convolution on the windows of graphs

The even part of a convolution pairing is a family of classes in the system of smooth spaces: it is
even, and natural for the chosen families of maps.

## Main results

* `SatakeTheory.windowHom_heq`: the maps of the windows are those of the members.
* `SatakeTheory.exists_psiFamily_of_pairing`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The map of a functor on a full subcategory, from that of the whole category. The categories are
variables, so that the objects are not compared by unfolding. -/
private theorem map_heq_of_hom_heq {B C : Type*} [Category* B] [Category* C] {W : ObjectProperty B}
    {L : W.FullSubcategory ⥤ C} {Y Z : W.FullSubcategory} {g : Y ⟶ Z} {G : B ⥤ C} {U V : B}
    {r : U ⟶ V} (h : g.hom ≍ r) (hL : L = W.ι ⋙ G) (hU : Y.obj = U) (hV : Z.obj = V) :
    L.map g ≍ G.map r := by
  subst hU hV hL
  cases h
  rfl

/-- From some level on the maps of the windows are the lifts of the maps of the members. -/
theorem windowHom_heq {A B : ρ.SatakeCategory P} (f : A ⟶ B) :
    ∃ n, ∀ a b (h : a ≤ b) (hA : satakeLevel ρ P A ≤ b - a) (hB : satakeLevel ρ P B ≤ b - a),
      n ≤ b →
        HEq ((moduleWindowLift ρ P a b).map ((memberFunctor ρ P h).map (X := ⟨A, hA⟩)
          (Y := ⟨B, hB⟩) (ObjectProperty.homMk f))) (windowHom ρ P f a b) := by
  obtain ⟨n, hn⟩ := exists_satakeMember_map_eq ρ P f (representative ρ P f)
    (mk_representative ρ P f)
  exact ⟨n, fun a b h hA hB hb => map_heq_of_hom_heq (G := graphLift ρ a b)
    (r := (representative ρ P f).1 b) (heq_of_eq (hn a b h hb hA hB)) rfl rfl rfl⟩

/-- The even part of a convolution pairing as a family of classes on the windows: even, natural,
and the pairing from some gap between the levels on. -/
theorem exists_psiFamily_of_pairing [MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (hψ : IsConvolutionPairing ρ P ψ) :
    ∃ psi : PairingWindows.PsiFamily (systemMult ρ) (windowObj ρ P),
      PairingWindows.IsEvenFamily psi ∧ PairingWindows.IsNaturalFamily (windowHom ρ P) psi ∧
        ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
          HEq (psi A B a b c) (ψ A B a b c) := by
  refine (exists_psiFamily_heq ψ).elim fun psi hpsi => ⟨psi, isEvenFamily_of_heq hpsi,
    isNaturalFamily_of_heq hpsi hψ, fun A B => (exists_evenPairing_eq hψ.2.1 A B).elim fun n hn =>
      ⟨n, fun a b c hb hc => (hpsi A B a b c).trans (heq_of_eq (hn a b c hb hc))⟩⟩

end SatakePackage.SatakeTheory

end
