import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.SegalLocal.GluedRoots
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Morphisms to a chain with roots from the roots of its single inputs

The root of a run is the product of those of its inputs.  So over a morphism of chains a morphism of
chains with roots is the same as one to each of the images in which a single input has a root.

## Main definitions and results

* `SatakeTheory.AreInputParts`: images of a chain, one for each input.
* `SatakeTheory.AreInputParts.existsUnique_hom`: morphisms from morphisms to these images.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsStatement.FactorisationOperation
open LanglandsTheory (exists_runPushMap isRunComposite_of_isRunPushed exists_rootedHom_of_inputs
  rootedHom_ext_inputs bijective_root root_congr comap_injective)
open LanglandsTheory.Hecke (runPush injective_runPush square_root runPush_comp)
open SatakeTheory.Factorisation (exists_semilinear_lift)
open scoped TensorProduct

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Parts

variable [IsProper X.hom] {B : RootedChainPoint.{u, w} k H X} {I : Type*}
  {B' : I → RootedChainPoint.{u, w} k H X}

/-- Images of a chain with roots, over the same algebra, one for each of its inputs, in which that
input alone has a root. -/
structure AreInputParts (p : ∀ i, B ⟶ B' i) (μ : I → ℕ) : Prop where
  isIso (i : I) : IsIso (RootedChainPoint.Hom.chain (p i)).map
  injective : Function.Injective μ
  /-- A run of an image is the run of its input. -/
  eq_of_mem (i : I) (E : RootSet (B' i).chain.operation) {x}
    (hx : x ∈ (RootSet.comap (RootedChainPoint.Hom.chain (p i)).operation E).carrier) : x.val = μ i
  /-- Every input has an image with a run. -/
  exists_run {x} (hx : x ∈ heckeInputs B.chain.operation) :
    ∃ i, μ i = x.val ∧ Nonempty (RootSet (B' i).chain.operation)

variable {p : ∀ i, B ⟶ B' i} {μ : I → ℕ} (hp : AreInputParts p μ)

namespace AreInputParts

include hp

/-- The run over one of an image has one input. -/
theorem subsingleton_comap (i : I) (E : RootSet (B' i).chain.operation) :
    (RootSet.comap (RootedChainPoint.Hom.chain (p i)).operation E).carrier.Subsingleton :=
  fun _ hx _ hy => Fin.ext ((hp.eq_of_mem i E hx).trans (hp.eq_of_mem i E hy).symm)

/-- The run of an input lies over one of its image. -/
theorem exists_isComap {D : RootSet B.chain.operation} (hD : D.carrier.Subsingleton) :
    ∃ i E, RootSet.IsComap (RootedChainPoint.Hom.chain (p i)).operation D E := by
  obtain ⟨x, hx⟩ := D.nonempty
  obtain ⟨i, hi, ⟨E⟩⟩ := hp.exists_run (D.subset_heckeInputs hx)
  obtain ⟨y, hy⟩ := (RootSet.comap (RootedChainPoint.Hom.chain (p i)).operation E).nonempty
  obtain rfl : y = x := Fin.ext ((hp.eq_of_mem i E hy).trans hi)
  exact ⟨i, E, (hD.eq_singleton_of_mem hx).trans
    ((hp.subsingleton_comap i E).eq_singleton_of_mem hy).symm⟩

/-- A run lies over runs of one image. -/
theorem eq_of_isComap {D : RootSet B.chain.operation} {i j : I} {E : RootSet (B' i).chain.operation}
    {F : RootSet (B' j).chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain (p i)).operation D E)
    (h' : RootSet.IsComap (RootedChainPoint.Hom.chain (p j)).operation D F) : i = j := by
  obtain ⟨x, hx⟩ := D.nonempty
  exact hp.injective ((hp.eq_of_mem i E (h.subset hx)).symm.trans
    (hp.eq_of_mem j F (h'.subset hx)))

end AreInputParts

end Parts

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom] {A B : RootedChainPoint.{u, w} k H X} {I : Type*}
  {B' : I → RootedChainPoint.{u, w} k H X} {p : ∀ i, B ⟶ B' i} {μ : I → ℕ}

include hH in
/-- **Morphisms to a chain with roots** are morphisms of chains with compatible morphisms to the
images for the single inputs. -/
theorem AreInputParts.existsUnique_hom (hp : AreInputParts p μ) (f : A.chain ⟶ B.chain)
    (g : ∀ i, A ⟶ B' i) (hg : ∀ i, ChainPoint.Hom.comp f (RootedChainPoint.Hom.chain (p i)) =
      RootedChainPoint.Hom.chain (g i)) :
    ∃! m : A ⟶ B, RootedChainPoint.Hom.chain m = f ∧ ∀ i, m ≫ p i = g i := by
  have := hp.isIso
  have hpush {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation} (h : RootSet.IsComap f.operation D E) :=
    exists_runPushMap hH f h
  have hco : ∀ {i D E}, RootSet.IsComap (RootedChainPoint.Hom.chain (p i)).operation D E →
      RootSet.IsComap (RootedChainPoint.Hom.chain (g i)).operation
        (RootSet.comap (ChainPoint.Hom.operation f) D) E := fun {i D E} h => by
    rw [← hg i]
    exact (RootSet.isComap_comap _ D).comp h
  have key : ∀ D : RootSet B.chain.operation, D.carrier.Subsingleton →
      ∃ r : A.root (RootSet.comap (ChainPoint.Hom.operation f) D) →ₛₗ[
          (ChainPoint.Hom.map f).hom.toRingHom] B.root D,
        ∀ {i E} (h : RootSet.IsComap (RootedChainPoint.Hom.chain (p i)).operation D E) x,
          (p i).root h (r x) = (g i).root (hco h) x := fun D hD => by
    obtain ⟨i, E, hE⟩ := hp.exists_isComap hD
    obtain ⟨r, hr⟩ := exists_semilinear_lift (σ := (ChainPoint.Hom.map f).hom.toRingHom)
      (fun s => by rw [← hg i]; rfl) (bijective_root (p i) hE) ((g i).root (hco hE))
    refine ⟨r, fun {j F} h x => ?_⟩
    obtain rfl := hp.eq_of_isComap hE h
    obtain rfl : F = E := comap_injective _ (h.eq_comap.symm.trans hE.eq_comap)
    exact hr x
  choose r hr using key
  obtain ⟨m, hm, hmr⟩ := exists_rootedHom_of_inputs (invertible_runDet_chainPoint hH) hpush
    (fun P _ _ _ e => LanglandsTheory.RunMul.exists_bijective_runCompositeMap hH P e)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e') f r fun D hD x y => by
    obtain ⟨i, E, hE⟩ := hp.exists_isComap hD
    refine injective_runPush (invertible_runDet_chainPoint hH) hpush inferInstance
      (f := RootedChainPoint.Hom.chain (p i)) (h := hE) ?_
    rw [← square_root hpush (p i) hE, hr D hD hE, hr D hD hE, square_root hpush (g i) (hco hE),
      runPush_comp hpush _ hE (hg i) (hco hE)]
  subst hm
  have hm : ∀ i, m ≫ p i = g i := fun i => rootedHom_ext_inputs (hg i) fun E _ {D} e e' x => by
    obtain rfl := e.of_comp.eq_comap
    refine (RootedChainPoint.Hom.comp_root m (p i) e e.of_comp (RootSet.isComap_comap _ E) x).trans
      ?_
    rw [hmr _ (hp.subsingleton_comap i E)]
    exact hr _ (hp.subsingleton_comap i E) (RootSet.isComap_comap _ E) x
  refine ⟨m, ⟨rfl, hm⟩, fun m' hm' => rootedHom_ext_inputs hm'.1 fun D hD {D'} e e' x => ?_⟩
  obtain ⟨i, E, hE⟩ := hp.exists_isComap hD
  exact (bijective_root (p i) hE).1 <|
    (RootedChainPoint.Hom.comp_root m' (p i) (e.comp hE) e hE x).symm.trans <|
      (root_congr ((hm'.2 i).trans (hm i).symm) (e.comp hE) (e'.comp hE) x).trans
        (RootedChainPoint.Hom.comp_root m (p i) (e'.comp hE) e' hE x)

end SatakeTheory

end
