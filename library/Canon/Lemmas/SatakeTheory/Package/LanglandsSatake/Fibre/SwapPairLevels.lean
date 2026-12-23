import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ConvolutionMembers
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows

/-!
# The levels of the two orders of a pair

The exchange of two objects compares the pair at levels `0 ≤ a ≤ c` with the opposite pair at
levels `0 ≤ c - a ≤ c`. Once `a` and `c - a` are large, both objects and the unit have both levels
and all these pairs are universal with products in the windows of level `c`.

## Main definitions

* `LanglandsSatake.HasPairLevels`: what the levels of one pair have to satisfy.

## Main results

* `LanglandsSatake.exists_pairLevels`: they hold from some gap on.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient smooth_graphAmbient_prod

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

/-- A level can be enlarged. -/
theorem HasSatakeLevel.mono {A : ρ.SatakeCategory P} {N M : ℕ} (h : HasSatakeLevel ρ P A N)
    (hNM : N ≤ M) : HasSatakeLevel ρ P A M :=
  ⟨h.1.trans hNM, fun b hb => ⟨(h.2 b (hNM.trans hb)).1, (h.2 b (hNM.trans hb)).2.mono hNM⟩⟩

variable [MonoidalCategory (ρ.SatakeCategory P)]
  (ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)

/-- The pair `(A, B)` at the levels `0 ≤ a ≤ c`: levels of the two factors, universality, and the
product in the window of level `c`. -/
structure HasPairLevels (A B : ρ.SatakeCategory P) (a c : ℕ) : Prop where
  add_eq : c - a + a = c
  level_left : HasSatakeLevel ρ P A (c - a)
  level_right : HasSatakeLevel ρ P B a
  universal : IsUniversalFromZero ψ A B a c
  start_le : StableSystem.start (A ⊗ B).obj ≤ c
  isSatakeModule : ρ.IsSatakeModule P c (StableSystem.obj (A ⊗ B).obj c)
  supported : supportedModules ρ c (StableSystem.obj (A ⊗ B).obj c)
  holonomic : IsHolonomicDModule (windowObj ρ P (A ⊗ B) 0 c)

variable {ψ}

/-- **The levels of a pair**, from some gap on. -/
theorem exists_pairLevels (huniv : IsUniversalPairing ρ P ψ) (A B : ρ.SatakeCategory P) :
    ∃ n, ∀ a c, n ≤ a → a + n ≤ c → HasPairLevels ψ A B a c := by
  obtain ⟨n₁, h₁⟩ := huniv.exists_bijOn A B
  refine ⟨n₁ + satakeLevel ρ P A + satakeLevel ρ P B + satakeLevel ρ P (A ⊗ B),
    fun a c ha hc => ?_⟩
  have hT : satakeLevel ρ P (A ⊗ B) ≤ c - 0 := by omega
  have hM := (windowModules_member (ρ := ρ) (P := P) (Nat.zero_le c) hT).1
  exact
    { add_eq := Nat.sub_add_cancel (by omega)
      level_left := (hasSatakeLevel_satakeLevel ρ P A).mono (by omega)
      level_right := (hasSatakeLevel_satakeLevel ρ P B).mono (by omega)
      universal := ⟨by omega, by omega, by omega, hT, fun Y hY =>
        h₁ 0 a c (by omega) (by omega) Y hY (vanishesOffLevel_self ρ P hY)⟩
      start_le := start_le_of_satakeLevel_le hT
      isSatakeModule := hM
      supported := supportedModules_of_isSatakeModule ρ hM
      holonomic := isHolonomicDModule_graphLift ρ hM.1 }

end SatakePackage.LanglandsSatake

end
