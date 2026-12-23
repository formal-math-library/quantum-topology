import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ComplexExtension
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionModelsDiagrams

/-!
# Extensions of simplicial modules are extensions by complexes

The algebra `K ⊕ N M`, with `N M` the normalised chains of a simplicial `K`-module `M`, is an
exact model of the extension `K ⊕ M`, naturally in `M`.  So a small diagram of extensions, among
animated algebras, is the resolved diagram of the extensions by the normalised chains.

## Main results

* `LanglandsSpectral.chainsExtensionModel`, `LanglandsSpectral.isExact_chainsExtensionModel`.
* `LanglandsSpectral.areNaturallyEquivalent_extensionsDiagram_chainsExtensions`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology TrivSqZeroExt DerivedGeometry
  InfinityCat
open LanglandsSpectral.ComplexTotal (component)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  (M : SimplicialObject (ModuleCat.{u} K))

/-- The model `K ⊕ N M` of the extension by `M`. -/
def chainsExtensionModel : ExtensionModel M (complexExtension k (mooreChains M)) where
  unit := AlgHom.codRestrict (TrivSqZeroExt.inlAlgHom k K (ComplexTotal (mooreChains M)))
    (CommDGAlgCat.zeroCycles (complexExtension k (mooreChains M))) fun a =>
      ⟨inl_mem_complexDeg a, TrivSqZeroExt.ext (fst_inr _ _) (by
        show ComplexTotal.d _ (inl a : TrivSqZeroExt K (ComplexTotal (mooreChains M))).snd = _
        rw [snd_inl, map_zero]
        rfl)⟩
  part p := AddMonoidHom.mk'
    (fun c => (inr (ComplexTotal.of p c) : TrivSqZeroExt K (ComplexTotal (mooreChains M))))
    fun c c' => (congrArg inr (map_add (ComplexTotal.of p) c c')).trans (inr_add _ _ _)
  part_mem p c := inr_of_mem_complexDeg p c
  part_smul p a c := by
    show inr (ComplexTotal.of p (a • c)) =
      (inl a : TrivSqZeroExt K (ComplexTotal (mooreChains M))) * inr (ComplexTotal.of p c)
    exact ((congrArg inr (map_smul (ComplexTotal.of p) a c)).trans (inl_mul_inr a _).symm)
  d_part_zero c := by
    show inr (ComplexTotal.d _
      (inr (ComplexTotal.of 0 c) : TrivSqZeroExt K (ComplexTotal (mooreChains M))).snd) = 0
    rw [snd_inr, ComplexTotal.d_of]
    exact inr_zero K
  d_part p c := by
    show inr (ComplexTotal.d _
      (inr (ComplexTotal.of (p + 1) c) : TrivSqZeroExt K (ComplexTotal (mooreChains M))).snd) = _
    rw [snd_inr, ComplexTotal.d_of]
    rfl
  part_mul_part p q c c' := inr_mul_inr K _ _

/-- The parts of a sum of a scalar and a chain. -/
theorem component_inl_add_inr (a : K) (p i : ℕ) (c : (mooreChains M).X p) :
    (inl a + inr (ComplexTotal.of p c) : TrivSqZeroExt K (ComplexTotal (mooreChains M))).fst = a ∧
      component i
          (inl a + inr (ComplexTotal.of p c) : TrivSqZeroExt K (ComplexTotal (mooreChains M))).snd =
        component i (ComplexTotal.of p c) :=
  ⟨by simp, by simp⟩

/-- The model is exact. -/
theorem isExact_chainsExtensionModel : (chainsExtensionModel M).IsExact where
  injective_zero a c h := by
    refine ⟨(component_inl_add_inr M a 0 0 c).1.symm.trans
        ((congrArg TrivSqZeroExt.fst h).trans rfl), ?_⟩
    exact ((ComplexTotal.component_of 0 c).symm.trans
      (component_inl_add_inr M a 0 0 c).2.symm).trans
      ((congrArg (fun x : TrivSqZeroExt K (ComplexTotal (mooreChains M)) => component 0 x.snd)
        h).trans (map_zero (component 0)))
  surjective_zero x hx := by
    let y : TrivSqZeroExt K (ComplexTotal (mooreChains M)) := x
    refine ⟨y.fst, component 0 y.snd,
      TrivSqZeroExt.ext (component_inl_add_inr M _ 0 0 _).1 (ComplexTotal.ext fun i => ?_)⟩
    refine (component_inl_add_inr M _ 0 i _).2.trans ?_
    rcases eq_or_ne i 0 with rfl | hi
    · exact ComplexTotal.component_of _ _
    · exact (ComplexTotal.component_of_ne hi.symm _).trans (hx.2 i (by omega)).symm
  injective_succ p c c' h := by
    change (inr (ComplexTotal.of (p + 1) c) : TrivSqZeroExt K (ComplexTotal (mooreChains M))) =
      inr (ComplexTotal.of (p + 1) c') at h
    simpa using congrArg (component (p + 1)) (congrArg TrivSqZeroExt.snd h)
  surjective_succ p x hx := by
    let y : TrivSqZeroExt K (ComplexTotal (mooreChains M)) := x
    refine ⟨component (p + 1) y.snd, ?_⟩
    show inr (ComplexTotal.of (p + 1) (component (p + 1) y.snd)) = y
    refine TrivSqZeroExt.ext ((fst_inr _ _).trans (hx.1 (by omega)).symm)
      (ComplexTotal.ext fun i => ?_)
    rw [snd_inr]
    rcases eq_or_ne i (p + 1) with rfl | hi
    · exact ComplexTotal.component_of _ _
    · exact (ComplexTotal.component_of_ne hi.symm _).trans (hx.2 i (by omega)).symm

variable (k K) in
/-- The extensions by normalised chains. -/
abbrev chainsExtensions : SimplicialObject (ModuleCat.{u} K) ⥤ CommDGAlgCat.{u} k :=
  normalizedMooreComplex (ModuleCat.{u} K) ⋙ complexExtensionFunctor k

/-- A diagram of extensions is the resolved diagram of the extensions by normalised chains. -/
theorem areNaturallyEquivalent_extensionsDiagram_chainsExtensions [Algebra ℚ k] {J : Type}
    [SmallCategory J] (S : J ⥤ SimplicialObject (ModuleCat.{u} K)) :
    AreNaturallyEquivalent (moduleDiagram S ≫ extensionsDiagram K)
      (resolvedDiagram (S ⋙ chainsExtensions k K)) := by
  refine areNaturallyEquivalent_extensionsDiagram_resolvedDiagram
    (D := S ⋙ chainsExtensions k K) (fun j => chainsExtensionModel (S.obj j))
    (fun {i j} f a => ?_) (fun {i j} f p c => ?_)
    (fun j => isExact_chainsExtensionModel (S.obj j))
    fun j => complexExtension_connective k (mooreChains (S.obj j))
  · show complexAlgHom (AlgHom.id k K)
      (fun n => (((normalizedMooreComplex _).map (S.map f)).f n).hom.toAddMonoidHom)
      (fun n t c => (((normalizedMooreComplex _).map (S.map f)).f n).hom.map_smul t c)
      (inl a : TrivSqZeroExt K (ComplexTotal (mooreChains (S.obj i)))) = inl a
    refine TrivSqZeroExt.ext (by simp) (by simp)
  · show complexAlgHom (AlgHom.id k K)
      (fun n => (((normalizedMooreComplex _).map (S.map f)).f n).hom.toAddMonoidHom)
      (fun n t c => (((normalizedMooreComplex _).map (S.map f)).f n).hom.map_smul t c)
      (inr (ComplexTotal.of p c) : TrivSqZeroExt K (ComplexTotal (mooreChains (S.obj i)))) =
        inr (ComplexTotal.of p _)
    refine TrivSqZeroExt.ext (by simp) ?_
    refine (snd_complexAlgHom _ _ _ _).trans ?_
    exact (congrArg _ (snd_inr _ _)).trans ((totalMap_of _ p c).trans (snd_inr _ _).symm)

end SatakeTheory.RankOne.LanglandsSpectral

end
