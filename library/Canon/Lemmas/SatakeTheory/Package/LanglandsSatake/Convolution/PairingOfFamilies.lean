import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingClauses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeWindows

/-!
# A convolution pairing from families at the windows with large gaps

Families of classes of the products of objects at the windows whose gaps exceed the levels by
two, natural, universal and associative for the members of maps, extend by zero to a convolution
pairing with these families at those windows: from some gap on the representatives of maps are
their members.

## Main results

* `LanglandsSatake.exists_isConvolutionPairing_of_families`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Transfer

variable {C C₁ C₂ C₃ D D₁ D₂ : Type*} [Category* C] [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* D] [Category* D₁] [Category* D₂] [Abelian D] [HasExt.{u} D]

/-- The naturality of families of classes, for equal maps. -/
private theorem gradedPre_map_eq_of_eq {T : C₁ ⥤ D} {G : C ⥤ C₁} {E : D₁ ⥤ D₂ ⥤ D} {L : C₂ ⥤ D₁}
    {L' : C₃ ⥤ D₂} {Z Z' : C} {A A' : C₂} {B B' : C₃} {m m' : Z ⟶ Z'} {f f' : A ⟶ A'}
    {g g' : B ⟶ B'} {x y : ∀ n, Abelian.Ext (T.obj (G.obj Z)) ((E.obj (L.obj A)).obj (L'.obj B)) n}
    {x' y' : ∀ n, Abelian.Ext (T.obj (G.obj Z')) ((E.obj (L.obj A')).obj (L'.obj B')) n}
    (h : gradedPre (T.map (G.map m)) x' =
      gradedPost x ((E.map (L.map f)).app _ ≫ (E.obj _).map (L'.map g)))
    (hm : m' = m) (hf : f' = f) (hg : g' = g) (hx : y = x) (hx' : y' = x') :
    gradedPre (T.map (G.map m')) y' =
      gradedPost y ((E.map (L.map f')).app _ ≫ (E.obj _).map (L'.map g')) := by
  subst hm hf hg hx hx'
  exact h

end Transfer

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [MonoidalCategory (ρ.SatakeCategory P)]

/-- **Families at the windows with large gaps give a convolution pairing.** -/
theorem exists_isConvolutionPairing_of_families
    (hlev : ∀ A B : ρ.SatakeCategory P, ∀ a b c, a + (satakeLevel ρ P B + 2) ≤ b →
      b + (satakeLevel ρ P A + 2) ≤ c → satakeLevel ρ P (A ⊗ B) ≤ c - a)
    (φ : ∀ (A B : ρ.SatakeCategory P) (a b c : ℕ), a + (satakeLevel ρ P B + 2) ≤ b →
      b + (satakeLevel ρ P A + 2) ≤ c → ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)
    (hnat : ∀ (A A' B B' : ρ.SatakeCategory P) (f : A ⟶ A') (g : B ⟶ B') (a b c : ℕ)
      (hB : a + (satakeLevel ρ P B + 2) ≤ b) (hA : b + (satakeLevel ρ P A + 2) ≤ c)
      (hB' : a + (satakeLevel ρ P B' + 2) ≤ b) (hA' : b + (satakeLevel ρ P A' + 2) ≤ c),
      gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map
          (memberMap ρ P (hlev A B a b c hB hA) (hlev A' B' a b c hB' hA') (f ⊗ₘ g))))
          (φ A' B' a b c hB' hA') =
        gradedPost (φ A B a b c hB hA)
          (((LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map
              ((graphLift ρ b c).map
              (memberMap ρ P (a := b) (b := c) (A := A) (B := A') (by omega) (by omega) f))).app _ ≫
            ((LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map
              ((graphLift ρ a b).map
              (memberMap ρ P (a := a) (b := b) (A := B) (B := B') (by omega) (by omega) g))))
    (huniv : ∀ (A B : ρ.SatakeCategory P) (a b c : ℕ) (hB : a + (satakeLevel ρ P B + 2) ≤ b)
      (hA : b + (satakeLevel ρ P A + 2) ≤ c), ∀ Y, ρ.IsSatakeModule P c Y →
        VanishesOffLevel ρ P (c - a) c Y →
          Set.BijOn
            (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj c =>
              gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
                (φ A B a b c hB hA))
            Set.univ
            (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
              ((graphLift ρ a c).obj Y) (liftPair ρ P A B a b c) : Set _))
    (hassoc : ∀ (A B C : ρ.SatakeCategory P) (a b c e : ℕ)
      (hC : a + (satakeLevel ρ P C + 2) ≤ b) (hB : b + (satakeLevel ρ P B + 2) ≤ c)
      (hA : c + (satakeLevel ρ P A + 2) ≤ e) (hAB : b + (satakeLevel ρ P (A ⊗ B) + 2) ≤ e)
      (hBC : a + (satakeLevel ρ P (B ⊗ C) + 2) ≤ c),
      IsAssociatedPairings LanglandsSatake.externalProduct (fun U V => externalPairing U
          V) (graphComp ρ b c e)
        (graphComp ρ a b e)
        (graphComp ρ a b c) (graphComp ρ a c e) (graphComp_assoc ρ a b c e).symm
        (φ A B b c e hB hA) (φ (A ⊗ B) C a b e hC hAB) (φ B C a b c hC hB)
        (φ A (B ⊗ C) a c e hBC hA)
        ((graphLift ρ a e).map (memberMap ρ P (hlev (A ⊗ B) C a b e hC hAB)
          (hlev A (B ⊗ C) a c e hBC hA) (α_ A B C).hom))) :
    ∃ ψ, IsConvolutionPairing ρ P ψ ∧
      ∀ A B a b c hB hA, ψ A B a b c = φ A B a b c hB hA := by
  classical
  let ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n :=
    fun A B a b c n =>
      if h : a + (satakeLevel ρ P B + 2) ≤ b ∧ b + (satakeLevel ρ P A + 2) ≤ c then
        φ A B a b c h.1 h.2 n else 0
  have hψ : ∀ A B a b c hB hA, ψ A B a b c = φ A B a b c hB hA := fun A B a b c hB hA =>
    funext fun n => dif_pos (And.intro hB hA)
  refine ⟨ψ, ⟨isNaturalPairing_iff.mpr ?_, isUniversalPairing_iff.mpr ?_, ?_⟩, hψ⟩
  · intro A A' B B' f g fs gs hs hfs hgs hhs
    obtain ⟨nf, hnf⟩ := exists_satakeMember_map_eq ρ P f fs hfs
    obtain ⟨ng, hng⟩ := exists_satakeMember_map_eq ρ P g gs hgs
    obtain ⟨nh, hnh⟩ := exists_satakeMember_map_eq ρ P (f ⊗ₘ g) hs hhs
    refine ⟨max (max nf ng) nh + satakeLevel ρ P A + satakeLevel ρ P A' + satakeLevel ρ P B +
      satakeLevel ρ P B' + 2, fun a b c hab hbc => ?_⟩
    have hB : a + (satakeLevel ρ P B + 2) ≤ b := by omega
    have hA : b + (satakeLevel ρ P A + 2) ≤ c := by omega
    have hB' : a + (satakeLevel ρ P B' + 2) ≤ b := by omega
    have hA' : b + (satakeLevel ρ P A' + 2) ≤ c := by omega
    have ef : fs.1 c = memberMap ρ P (a := b) (b := c) (A := A) (B := A') (by omega) (by omega) f :=
      (hnf b c (by omega) (by omega) (by omega) (by omega)).symm
    have eg : gs.1 b = memberMap ρ P (a := a) (b := b) (A := B) (B := B') (by omega) (by omega) g :=
      (hng a b (by omega) (by omega) (by omega) (by omega)).symm
    have eh : hs.1 c = memberMap ρ P (hlev A B a b c hB hA) (hlev A' B' a b c hB' hA') (f ⊗ₘ g) :=
      (hnh a c (by omega) (by omega) (hlev A B a b c hB hA) (hlev A' B' a b c hB' hA')).symm
    exact gradedPre_map_eq_of_eq (hnat A A' B B' f g a b c hB hA hB' hA') eh ef eg
      (hψ A B a b c hB hA) (hψ A' B' a b c hB' hA')
  · intro A B
    refine ⟨satakeLevel ρ P A + satakeLevel ρ P B + 2, fun a b c hab hbc Y hY hY' => ?_⟩
    have hB : a + (satakeLevel ρ P B + 2) ≤ b := by omega
    have hA : b + (satakeLevel ρ P A + 2) ≤ c := by omega
    rw [hψ A B a b c hB hA]
    exact huniv A B a b c hB hA Y hY hY'
  · intro A B C αs hαs
    obtain ⟨nα, hnα⟩ := exists_satakeMember_map_eq ρ P (α_ A B C).hom αs hαs
    refine ⟨nα + satakeLevel ρ P A + satakeLevel ρ P B + satakeLevel ρ P C +
      satakeLevel ρ P (A ⊗ B) + satakeLevel ρ P (B ⊗ C) + 2, fun a b c e hab hbc hce => ?_⟩
    have hC : a + (satakeLevel ρ P C + 2) ≤ b := by omega
    have hB : b + (satakeLevel ρ P B + 2) ≤ c := by omega
    have hA : c + (satakeLevel ρ P A + 2) ≤ e := by omega
    have hAB : b + (satakeLevel ρ P (A ⊗ B) + 2) ≤ e := by omega
    have hBC : a + (satakeLevel ρ P (B ⊗ C) + 2) ≤ c := by omega
    have eα : αs.1 e = memberMap ρ P (hlev (A ⊗ B) C a b e hC hAB)
        (hlev A (B ⊗ C) a c e hBC hA) (α_ A B C).hom :=
      (hnα a e (by omega) (by omega) (hlev (A ⊗ B) C a b e hC hAB)
        (hlev A (B ⊗ C) a c e hBC hA)).symm
    rw [eα, hψ A B b c e hB hA, hψ (A ⊗ B) C a b e hC hAB, hψ B C a b c hC hB,
      hψ A (B ⊗ C) a c e hBC hA]
    exact hassoc A B C a b c e hC hB hA hAB hBC

end SatakePackage.LanglandsSatake

end
