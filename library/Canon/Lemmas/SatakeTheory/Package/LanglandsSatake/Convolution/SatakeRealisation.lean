import Canon.Lemmas.LanglandsSatake.Window.RealisationOfUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeWindows

/-!
# The realisation of the Satake category along its windows

The modules of the window `(a, b)` lie fully in those of `(0, b)` and the members go to the
members. So for a product of the windows the Satake category is realised along them as soon as
the product with the delta at `(0, a)` is that inclusion and one step of the transition is given.

## Main definitions

* `LanglandsSatake.windowModulesInclusion`, `LanglandsSatake.satakeRealisation`
* `LanglandsSatake.satakeMemberIso`: its lifts at the windows in order are the members.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- A module of the window `(a, b)` is one of the window `(0, b)`. -/
theorem windowModules_le_zero (a b : ℕ) : windowModules ρ P a b ≤ windowModules ρ P 0 b :=
  fun _ h => ⟨h.1, let ⟨S, hS, hY⟩ := h.2.1
    ⟨S, fun l hl => (hS l hl).mono (Nat.sub_le_sub_left (Nat.zero_le a) b), hY⟩,
    Or.inl (Nat.zero_le b)⟩

/-- The inclusion of the window `(a, b)` in the window `(0, b)`. -/
abbrev windowModulesInclusion (a b : ℕ) :
    (windowModules ρ P a b).FullSubcategory ⥤ (windowModules ρ P 0 b).FullSubcategory :=
  ObjectProperty.ιOfLE (windowModules_le_zero ρ P a b)

theorem bijective_windowInclusion_map (a b : ℕ) (Y Y' : (windowModules ρ P a b).FullSubcategory) :
    Function.Bijective fun f : Y ⟶ Y' => (windowModulesInclusion ρ P a b).map f :=
  (ObjectProperty.fullyFaithfulιOfLE (windowModules_le_zero ρ P a b)).homEquiv.bijective

/-- The lifts at the windows in order are the members. -/
def satakeMemberIso {a b : ℕ} (hab : a ≤ b) : satakeMember ρ P a b ≅ memberFunctor ρ P hab :=
  eqToIso (satakeMember_eq ρ P hab)

variable {ρ P} in
/-- The members at `(a, b)` in the window `(0, b)` are the members there. -/
def memberFunctorInclusionIso {a b : ℕ} (hab : a ≤ b) :
    memberFunctor ρ P hab ⋙ windowModulesInclusion ρ P a b ≅
      ObjectProperty.ιOfLE (show (fun A => satakeLevel ρ P A ≤ b - a :
          ObjectProperty (ρ.SatakeCategory P)) ≤ (fun A => satakeLevel ρ P A ≤ b - 0 :
            ObjectProperty (ρ.SatakeCategory P)) from
        fun _ hA => Nat.le_trans hA (Nat.sub_le_sub_left (Nat.zero_le a) b)) ⋙
        memberFunctor ρ P (Nat.zero_le b) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {A B} f => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

variable (W : Window.Product fun a b => (windowModules ρ P a b).FullSubcategory)
  (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0)
  (β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (W.tensor 0 a b).flip.obj ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b)
  (step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
    W.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
        ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
      (satakeMember ρ P 0 (b + 1)).obj
        ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
  (step_naturality : ∀ (b : ℕ) (hb : 0 < b)
    (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
    W.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
      (step b hb A.1 A.2).hom ≫
        (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom))

/-- **The realisation of the Satake category along its windows.** -/
def satakeRealisation : Window.Realisation W (ρ.SatakeCategory P) :=
  Window.Realisation.ofUnit W (satakeLevel ρ P) one hone (satakeMember ρ P)
    (fun c _ A B => bijective_satakeMember_map ρ P (Nat.zero_le c) A B)
    (fun {a b} _ => windowModulesInclusion ρ P a b)
    (fun {a b} _ Y Y' => bijective_windowInclusion_map ρ P a b Y Y')
    (fun {a b} h => Functor.isoWhiskerRight (satakeMemberIso ρ P h.le) _ ≪≫
      memberFunctorInclusionIso h.le ≪≫
        Functor.isoWhiskerLeft _ (satakeMemberIso ρ P (Nat.zero_le b)).symm)
    β step step_naturality

end SatakePackage.LanglandsSatake

end
