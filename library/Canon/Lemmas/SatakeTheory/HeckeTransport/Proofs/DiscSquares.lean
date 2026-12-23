import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.ColourRuns

/-!
# The discs of a chain and maps of chains

A chain on the curve restricts to the disc of a colour that acts, and maps of chains on the curve
are maps of their discs.

## Main results

* `SatakeTheory.HeckeTransport.exists_disc`
* `SatakeTheory.HeckeTransport.exists_square`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label labelMap)
open InfinityCat (Operation)

namespace SatakeTheory.HeckeTransport

section Operations

variable {ρ ρ' : ModuleOperation.{u + 1}} {τ τ' : ColourOperation.{u + 1}}

/-- A map to a disc after an identification of operations. -/
theorem precomp_eqToHom_heq (h : ρ' = ρ) (o : CrossMap ρ τ) : HEq (o.precomp (eqToHom h)) o := by
  subst h
  exact heq_of_eq (Category.id_comp (obj := Operation HeckeActionOperad.toFinPtd) o)

/-- A map to a disc before an identification of operations. -/
theorem postcomp_eqToHom_heq (h : τ = τ') (o : CrossMap ρ τ) : HEq (o.postcomp (eqToHom h)) o := by
  subst h
  exact heq_of_eq (Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd) o)

/-- The labels along an identification of operations. -/
theorem labelMap_eqToHom_eq (h : τ = τ') {ι : Type}
    {j : ι → Label (ColourOperation.toFactorisation.obj τ)}
    {j' : ι → Label (ColourOperation.toFactorisation.obj τ')} (hj : HEq j j') (i : ι) :
    labelMap (ColourOperation.toFactorisation.map (eqToHom h)) (j' i) = j i := by
  subst h
  obtain rfl := eq_of_heq hj
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact FactorisationOperation.labelMap_id _

end Operations

section Discs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : ModuleOperation.{u + 1}} {n s : ℕ} (o : CrossMap ρ (labelsColour.{u} n s))

/-- A chain on the curve restricts to a disc, over the same algebra. -/
theorem exists_disc (a : (curveFibre X (hopfGroup k H) ρ).obj) :
    ∃ (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (f : CrossChain a.1 B)
      (_ : RootSet B.chain.operation)
      (j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)),
      B.operation = labelsColour.{u} n s ∧ IsIso f.map ∧ HEq f.operation o ∧
        HEq j (id : Fin (n + 1) → Fin (n + 1)) := by
  let o' : CrossMap a.1.operation (labelsColour.{u} n s) := o.precomp (eqToHom (operation_eq a))
  have ho : HEq o' o := precomp_eqToHom_heq _ o
  exact ⟨LanglandsSpectral.CrossChain.restrictChain a.1 o' (𝟙 _),
    LanglandsSpectral.CrossChain.toRestrict a.1 o' (𝟙 _), labelsRun n s, id, rfl,
      inferInstanceAs (IsIso (𝟙 a.1.algebra)), ho, HEq.rfl⟩

variable {o} {a a' : (curveFibre X (hopfGroup k H) ρ).obj}
  {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)}

/-- Maps of chains on the curve are maps of their discs. -/
theorem exists_square (hB : B.operation = labelsColour.{u} n s)
    (hB' : B'.operation = labelsColour.{u} n s) (f : CrossChain a.1 B) [IsIso f.map]
    (hf : HEq f.operation o) (f' : CrossChain a'.1 B') (hf' : HEq f'.operation o) (φ : a ⟶ a')
    {j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)}
    {j' : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B'.operation)}
    (hj : HEq j j') (D : RootSet B.chain.operation) (D' : RootSet B'.chain.operation) :
    ∃ h : B ⟶ B', f.postcomp h = f'.precomp φ.1 ∧
      RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D' ∧
        ∀ i, B.label (j i) =
          labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) (B'.label (j' i)) := by
  have hg : f.operation.postcomp (eqToHom (hB.trans hB'.symm)) = (f'.precomp φ.1).operation := by
    refine eq_of_heq ((postcomp_eqToHom_heq _ _).trans (hf.trans (hf'.symm.trans ?_)))
    refine (precomp_eqToHom_heq ((operation_eq a).trans (operation_eq a').symm) _).symm.trans
      (heq_of_eq ?_)
    exact congrArg f'.operation.precomp (hom_operation φ).symm
  obtain ⟨m, ⟨hm, -, hc⟩, -⟩ := LanglandsSpectral.CrossChain.existsUnique_factor
    (eqToHom (hB.trans hB'.symm)) f (f'.precomp φ.1)
    (inv f.map ≫ (f'.precomp φ.1).map) hg (IsIso.hom_inv_id_assoc _ _)
  refine ⟨m, hc, ?_, fun i => ?_⟩
  · rw [eq_of_operation_eq hB D (RootSet.comap _ D')]
    exact RootSet.isComap_comap _ _
  · rw [← ColourChain.label_map m, hm]
    exact congrArg _ (labelMap_eqToHom_eq _ hj i).symm

end Discs

end SatakeTheory.HeckeTransport

end
