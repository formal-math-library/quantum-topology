import Canon.ClassicalLanglands.DeRhamFourier
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TotalQuasiIso
import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Canon.Lemmas.ClassicalLanglands.Fourier.TensorExact
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InductionExact
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The de Rham transform preserves quasi-isomorphisms

For a flat `p : Z ⟶ X`, an invertible `P` with connection along `p` and a global frame of `n`
vector fields on `X`, each degree of `M ↦ DR(p^* M ⊗ P)` is an exact functor of the quasi-coherent
`D_X`-module `M`, and only the degrees from `-n` to `0` occur. So the transform of a
quasi-isomorphism is a quasi-isomorphism.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ S} {P : Z.left.Modules}

variable {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

attribute [local instance] sectionsAlgebra

include hF in
/-- With a frame of `n` vector fields there are no forms of degree above `n`. -/
theorem isZero_relativeForms_of_lt {i : ℕ} (hi : n < i) (N : Z.left.Modules) :
    IsZero ((relativeForms p i).obj N) := by
  have : IsEmpty (Set.powersetCard (Fin n) i) := ⟨fun s => by
    have := s.1.card_le_univ
    rw [Fintype.card_fin, Set.powersetCard.mem_iff.1 s.2] at this
    omega⟩
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun η => ?_)))
  obtain ⟨V⟩ := V
  exact (RelativeForm.frameEquiv (p := p) (N := N) (V := V) (i := i) F hF).injective
    (Subsingleton.elim _ _)

private def Commutes {V : Type*} [Category* V] {K L M N : V} (f : K ⟶ M) (e : K ≅ L) (e' : M ≅ N)
    (g : L ⟶ N) : Prop :=
  f ≫ e'.hom = e.hom ≫ g

private def isoOfCommutes {V W : Type*} [Category* V] [Category* W] {A B : V ⥤ W}
    (e : ∀ M, A.obj M ≅ B.obj M)
    (h : ∀ {M N : V} (f : M ⟶ N), Commutes (A.map f) (e M) (e N) (B.map f)) : A ≅ B :=
  NatIso.ofComponents e fun f => h f

private theorem commutes_extendXIso {ι ι' V : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} {e : c.Embedding c'} [Category* V] [HasZeroMorphisms V] [HasZeroObject V]
    {K L : HomologicalComplex V c} (φ : K ⟶ L) {i : ι} {j : ι'} (h : e.f i = j)
    {g : K.X i ⟶ L.X i} (hg : φ.f i = g) :
    Commutes ((HomologicalComplex.extendMap φ e).f j) (K.extendXIso e h) (L.extendXIso e h) g := by
  simp [Commutes, HomologicalComplex.extendMap_f φ e h, hg]

namespace ConnectionAlong

variable (p P) in
private theorem tensorSheafMap_eq [P.IsQuasicoherent] {M N : DModule X} (f : M ⟶ N) :
    _root_.ClassicalLanglands.ConnectionAlong.tensorSheafMap p P f.hom =
      (Scheme.Modules.qcProp Z.left).ι.map
        ((relativeTensorQuasicoherent p P).map ((forgetQuasicoherent X).map f)) :=
  rfl

variable (C : ConnectionAlong p q P)

/-- The degree of the `i`-forms of `DR(p^* M ⊗ P)`. -/
def deRhamFunctorEvalIso (n i : ℕ) (j : ℤ) (hj : (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j)
    [P.IsQuasicoherent] :
    (isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙ HomologicalComplex.eval _ _ j ≅
      forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P ⋙
        (Scheme.Modules.qcProp Z.left).ι ⋙ relativeForms p i ⋙
          SheafOfModules.restrictScalars (pulledBackInclusion q.left) :=
  isoOfCommutes (fun M => (C.tensor M.obj).deRhamComplexNat.extendXIso _ hj) fun f =>
    commutes_extendXIso ((C.tensor _).deRhamMapNat (C.tensor _)
      (_root_.ClassicalLanglands.ConnectionAlong.tensorSheafMap p P f.hom)
      (C.tensorSheafMap_act f.hom)) hj
      (congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
        (congrArg (relativeForms p i).map (tensorSheafMap_eq p P f)))

/-- Each degree of `M ↦ DR(p^* M ⊗ P)` is additive in the quasi-coherent `D_X`-module `M`. -/
theorem additive_deRhamFunctor_eval [P.IsQuasicoherent] (n : ℕ) (j : ℤ) :
    ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙
      HomologicalComplex.eval _ _ j).Additive := by
  by_cases hj : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j
  · obtain ⟨i, hi⟩ := hj
    have : (relativeForms p i ⋙
        SheafOfModules.restrictScalars.{u} (pulledBackInclusion q.left)).Additive :=
      ⟨(congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
        (Functor.map_add (relativeForms p i))).trans (Functor.map_add _)⟩
    exact Functor.additive_of_iso (C.deRhamFunctorEvalIso n i j hi).symm
  · exact ⟨fun {M N _ _} => ((C.tensor N.obj).deRhamComplexNat.isZero_extend_X _ j
      fun i hi => hj ⟨i, hi⟩).eq_of_tgt _ _⟩

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
