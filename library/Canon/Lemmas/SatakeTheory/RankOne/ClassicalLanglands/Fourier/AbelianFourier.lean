import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.LocalizationInverse
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Connection.ConnectionModuliExists
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InducedSquare
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.ModuliGeneration
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.ModuliPresentation
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.MukaiAbelianDerived
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.TransformComparison
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.TransformDescends
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.TransformMate
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.TransformSquareInduced
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Equivalence
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.TransferTorTensor
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.RelativeTensor.Invariance

/-!
# The Fourier transform of D-modules on an abelian variety

The de Rham transform with the universal line bundle with connection, over the moduli scheme
`S` affine over the dual `B`, is an equivalence of derived infinity-categories, and at induced
modules it is the inverse image along `S ⟶ B` of the transform with the Poincaré bundle.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry Simplicial Opposite SSet
open AlgebraicGeometry.Scheme.Modules (qcProp)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option synthInstance.maxHeartbeats 100000

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

attribute [local instance] sectionsAlgebra

-- the same order on `ℤ` as in the lemmas applied below
attribute [local instance 2000] SemilatticeInf.toPartialOrder

variable {k : Type u} [Field k] [CharZero k] {A B : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A frame of operators near every point gives a finite affine cover by framed opens. -/
theorem exists_framedCover [CompactSpace A.left] {n : ℕ} (F : Fin n → vectorFields A ⊤)
    (hloc : ∀ x : A.left, ∃ U : A.left.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∃ Φ : DifferentialFrame Γ(A.left, U) (differentialOperatorsOn A U) n,
        (∀ r, Φ.coeff r = mulOn A U r) ∧ ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1) :
    ∃ (N : ℕ) (U : Fin N → A.left.Opens), ⨆ i, U i = ⊤ ∧ ∀ i, IsAffineOpen (U i) ∧
      ∃ Φ : DifferentialFrame Γ(A.left, U i) (differentialOperatorsOn A (U i)) n,
        (∀ r, Φ.coeff r = mulOn A (U i) r) ∧
          ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1 := by
  choose U hx hU using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set A.left))
    (fun x => (U x).2) fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩
  refine ⟨t.card, fun i => U (t.equivFin.symm i).1, top_le_iff.1 fun x _ => ?_, fun i => hU _⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨t.equivFin ⟨y, hy⟩, by
    dsimp only; rwa [Equiv.symm_apply_apply]⟩

section Square

variable {S : Over (Spec (CommRingCat.of k))} {Y : Over (Spec (CommRingCat.of k))}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 800000 in
-- morphisms into a product are slow to unify
/-- The square of transforms for a connection along a projection that factors through `ρ`. -/
theorem exists_transformSquare [Smooth A.hom] {p : S ⟶ A} {py : Y ⟶ A} {ρ : S ⟶ Y}
    (hp : p = ρ ≫ py) {T : Over (Spec (CommRingCat.of k))} {q : S ⟶ T} {P₀ : Y.left.Modules}
    {P : S.left.Modules} [P₀.IsQuasicoherent] [P.IsQuasicoherent]
    (ι₀ : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
    (hι₀ : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction ρ.left).homEquiv _ _).symm ι₀))
    {f : Y ⟶ B} {π : T ⟶ B} (H : IsPullback q.left ρ.left π.left f.left)
    (C : ConnectionAlong p q P) {n : ℕ} (F : Fin n → vectorFields A ⊤)
    (hF : ∀ W : A.left.Opens, Function.Bijective fun a : Fin n → Γ(A.left, W) =>
      ∑ j, a j • restrictVectorField (le_top : W ≤ ⊤) (F j))
    [QuasiCompact f.left] [QuasiSeparated f.left] [QuasiCompact q.left] [QuasiSeparated q.left]
    [IsAffineHom π.left] {κ : Type} [LinearOrder κ] [Fintype κ] (V : κ → Y.left.Opens)
    (V' : κ → S.left.Opens) [∀ s : Finset κ, QuasiCompact (s.inf V).ι]
    [∀ s : Finset κ, QuasiCompact (s.inf V').ι] (hV' : ∀ i, V' i = ρ.left ⁻¹ᵁ V i)
    (hVX : ∀ i, ∃ U : A.left.Opens, IsAffineOpen U ∧ V' i ≤ p.left ⁻¹ᵁ U ∧
      ∃ Φ : DifferentialFrame Γ(A.left, U) (differentialOperatorsOn A U) n,
        (∀ r, Φ.coeff r = mulOn A U r) ∧ ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)
    (hVq : HasAffineMeets q.left V') (hVf : HasAffineMeets f.left V)
    (hpres : ∀ C' : ConnectionAlong (ρ ≫ py) q P,
      (∀ (i : Fin n) (D : S.left.Opens) (h : D ≤ (ρ ≫ py).left ⁻¹ᵁ ⊤) (h' : D ≤ p.left ⁻¹ᵁ ⊤)
        (s : Γ(P, D)), C'.act h (F i) s = C.act h' (F i) s) →
      ∃ O : B.left → B.left.Opens, ⨆ b, O b = ⊤ ∧
        ∀ W : B.left.Opens, IsAffineOpen W → (∃ b, W ≤ O b) → ∀ s : Finset κ, s.Nonempty →
          ∃ (U : A.left.Opens) (h : s.inf V ⊓ f.left ⁻¹ᵁ W ≤ py.left ⁻¹ᵁ U)
            (Φ : DifferentialFrame Γ(A.left, U) (differentialOperatorsOn A U) n)
            (hΦ : ∀ r, Φ.coeff r = mulOn A U r)
            (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1),
            IsAffineOpen U ∧ IsAffineOpen (s.inf V ⊓ f.left ⁻¹ᵁ W) ∧
              IsAffineOpen (ρ.left ⁻¹ᵁ (s.inf V ⊓ f.left ⁻¹ᵁ W)) ∧
              ConnectionAlong.IsMonomialPresentation py ρ ι₀ h Φ hΦ F hv C') :
    ∃ e : (forgetQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        mukaiTransform py P₀ f.left V ⟶
      C.cechTransformQc V' F hF ⋙
        (Scheme.Modules.qcPushforward π.left).mapHomologicalComplex (ComplexShape.up ℤ),
    IsQuasiIsoSquare (induceQuasicoherentAdjunction A)
      (Scheme.Modules.qcPullbackPushforwardAdjunction π.left) e := by
  subst hp
  obtain ⟨O, hO, hO'⟩ := hpres C fun _ _ _ _ _ => rfl
  exact ⟨C.transformSquare py ρ ι₀ H.w.symm F hF V V' fun i => (hV' i).le,
    isQuasiIsoSquare_of_terms _ _ _
      (C.quasiIso_mate_transformSquare py ρ ι₀ H F hF V V' hV' hVX hVq hι₀ hVf)
      (C.quasiIso_transformSquare_induced py ρ ι₀ H.w.symm F hF V V' _ hV' O hO hO')
      HEq.rfl HEq.rfl HEq.rfl⟩

end Square

end SatakeTheory.RankOne.ClassicalLanglands

end
