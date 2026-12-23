import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.Lemmas.LanglandsSatake.Convolution.ConvolutionSystem
import Canon.Lemmas.LanglandsSatake.Window.Additive
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.AssociatorUnique
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ConvolutionMembers
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.MemberLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingOfClosure
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeMonoidal

/-!
# The convolution product on the Satake category

A monoidal structure on the Satake category with the delta object as unit and a convolution
pairing is the convolution product. The structure closing the windows under universal classes on
the graphs is bilinear.

## Main results

* `LanglandsSatake.isConvolutionProduct_of_pairing`
* `LanglandsSatake.monoidalLinear_satakeClosure`
* `LanglandsSatake.exists_isConvolutionProduct_satakeClosure`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

private theorem and_exists_and {α : Type*} {p q : α → Prop} {r : Prop} (f : ∀ x, p x → r)
    (h : ∃ x, p x ∧ q x) : r ∧ ∃ x, p x ∧ q x :=
  ⟨h.elim fun x hx => f x hx.1, h⟩

section Pairing

variable [M : MonoidalCategory (ρ.SatakeCategory P)]

include hG in
/-- **A convolution pairing with the delta object as unit is the convolution product.** -/
theorem isConvolutionProduct_of_pairing
    (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (h : IsConvolutionPairing ρ P ψ) : ρ.IsConvolutionProduct P (fun A B => A ⊗ B) := by
  obtain ⟨e, he, hn, hc⟩ := exists_convolutionIsos hG ψ h.1 h.2.1
  obtain ⟨p, hp, hn, hr⟩ :=
    exists_convolutionSystem_isos (S := ρ.convolutionSystem) (fun _ _ => rfl) he hn
  exact ⟨⟨@MatrixRealisation.ConvolutionStructure.mk k _ _ _ H _ _ X _ _ _ ρ P M hdelta
    p hp hn ψ (fun f fs hf => (hr f fs hf).elim fun n hn => (hc _ _ _ _).elim fun m hm =>
      ⟨n + m, fun a b ha hb u v huv => hm a b (by omega) (by omega) u v (fs.1 b)
        (hn a b (by omega) (by omega) u v huv)⟩) h fun A B C αs hα =>
      (_root_.SatakeTheory.isAssociatedPairings_iff_eq_associator hG h A B C αs hα).imp
        fun _ hn a b c e hb hc he f => (hn a b c e hb hc he f).symm, rfl⟩, fun _ _ => rfl⟩

end Pairing

section Linear

variable {N : AssociatorSystem (smoothExternalSystem k)}
  {hpent : N.IsPentagon}
  (U : (graphClassCategory ρ P N hpent).pairing.Universal)
  (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0)
  (β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b)
  (step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
    U.product.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
        ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
      (satakeMember ρ P 0 (b + 1)).obj
        ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
  (step_naturality : ∀ (b : ℕ) (hb : 0 < b)
    (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
    U.product.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
      (step b hb A.1 A.2).hom ≫
        (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom))

/-- **The monoidal structure of universal classes on the graphs is bilinear.** -/
theorem monoidalLinear_satakeClosure :
    letI := (satakeClosure hG ρ P U.product one hone β step step_naturality).monoidalCategory
    ∃ _ : MonoidalPreadditive (ρ.SatakeCategory P), MonoidalLinear k (ρ.SatakeCategory P) := by
  let R := satakeRealisation ρ P U.product one hone β step step_naturality
  let T := satakeClosure hG ρ P U.product one hone β step step_naturality
  have : ∀ a b, (R.L a b).Additive := fun a b => satakeMember_additive ρ P a b
  have : ∀ a b, (R.L a b).Linear k := fun a b => satakeMember_linear ρ P a b
  have := fun a b c => tensor_additive_graphClassCategory U a b c
  have := fun a b c Y => tensor_obj_additive_graphClassCategory U a b c Y
  have := fun a b c => tensor_linear_graphClassCategory U a b c
  have := fun a b c Y => tensor_obj_linear_graphClassCategory U a b c Y
  exact ⟨T.monoidalPreadditive, T.monoidalLinear⟩

end Linear

variable {hpent : (smoothAssociatorSystem k).IsPentagon}
  {U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal}
  (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0)
  (β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b)
  (step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
    U.product.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
        ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
      (satakeMember ρ P 0 (b + 1)).obj
        ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
  (step_naturality : ∀ (b : ℕ) (hb : 0 < b)
    (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
    U.product.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
      (step b hb A.1 A.2).hom ≫
        (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom))

set_option maxHeartbeats 1600000 in
-- the closure is compared with a closure of the realisation
/-- **Convolution on the Satake category.** The monoidal structure closing the windows under
universal classes on the graphs, with the delta object as unit, is the convolution product; its
pairing is given at the windows with large gaps by the families of the products. -/
theorem exists_isConvolutionProduct_satakeClosure (hdelta : IsDeltaAtBasePoint ρ P one) :
    letI := zeta% clean%
      (satakeClosure hG ρ P U.product one hone β step step_naturality).monoidalCategory
    ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      ∃ ψ, IsConvolutionPairing ρ P ψ ∧
        ∀ A B a b c (hB : a + (satakeLevel ρ P B + 2) ≤ b) (hA : b + (satakeLevel ρ P A + 2) ≤ c),
          HEq (ψ A B a b c)
            ((smoothAssociatorSystem k).memberFamily (graphSpace ρ) (moduleWindowLift ρ P)
              (graphMult ρ)
              (@codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
                (graphMult ρ) fun b => jetsDimension k H (2 * b))
              hpent
              (@gradedPre_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
                (graphMult ρ) fun b => jetsDimension k H (2 * b))
              (@gradedPost_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
                (graphMult ρ) fun b => jetsDimension k H (2 * b))
              (satakeClosure hG ρ P U.product one hone β step step_naturality)
              (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
              (A := A) (B := B) (a := a) (b := b) (c := c) hB hA) := by
  let := (satakeClosure hG ρ P U.product one hone β step step_naturality).monoidalCategory
  exact and_exists_and (fun _ hψ => isConvolutionProduct_of_pairing hG hdelta hψ)
    (exists_isConvolutionPairing_closure
      (satakeClosure hG ρ P U.product one hone β step step_naturality))

end SatakePackage.LanglandsSatake

end
