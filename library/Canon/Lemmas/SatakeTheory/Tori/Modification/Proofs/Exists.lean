import Canon.Lemmas.LanglandsStatement.Hecke.Modification
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterTorsor
import Canon.Lemmas.SatakeTheory.Tori.Modification.DegreeShift
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Degrees
import Canon.Lemmas.SatakeTheory.Tori.Proofs.Coordinates

/-!
# Modifications for a torus at a moving point exist in all degrees

A torsor of a split torus on a family of curves with given degrees along the coordinates has a
modification at each moving point with any other degrees: its twist by the torsor of the point
along a cocharacter.

## Main results

* `SatakeTheory.Tori.exists_cocharacter`: cocharacters with any values on the coordinates.
* `SatakeTheory.Tori.exists_modification_of_hasDegrees`: modifications with any degrees.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.TrivialisedTorsor ClassicalLanglands
open DerivedGeometry HopfAlgebra LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {r : ℕ}
  (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))

include e in
/-- **A split torus is commutative.** -/
theorem isCommMonObj_hopfGroup : IsCommMonObj (hopfGroup k H) :=
  have : Coalgebra.IsCocomm k H :=
    { comm_comp_comul := by
        let ε : H ≃ₗ[k] AddMonoidAlgebra k (Fin r → ℤ) := e
        refine LinearMap.ext fun a => (TensorProduct.congr ε ε).injective ?_
        have h := CoalgHomClass.map_comp_comul_apply e a
        exact (TensorProduct.map_comm _ _ _).trans ((congrArg (TensorProduct.comm k _ _) h).trans
          ((Coalgebra.comm_comul k _).trans h.symm)) }
  inferInstanceAs (IsCommMonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- **Cocharacters of a split torus** with any values on the coordinates. -/
theorem exists_cocharacter (n : Fin r → ℤ) : ∃ l : multiplicativeGroup k ⟶ hopfGroup k H,
    IsMonHom l ∧ ∀ i, l ≫ algHomEquivSpec (coordinate e i : AddMonoidAlgebra k ℤ →ₐ[k] H) =
      power k (n i) := by
  let p : (Fin r → ℤ) →+ ℤ := AddMonoidHom.mk' (· ⬝ᵥ n) fun a b => add_dotProduct a b n
  let φ : H →ₐc[k] AddMonoidAlgebra k ℤ := (AddMonoidAlgebra.mapDomainBialgHom k p).comp
    (e : H →ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
  refine ⟨algHomEquivSpec (φ : H →ₐ[k] AddMonoidAlgebra k ℤ),
    BorelTorus.isMonHom_algHomEquivSpec φ,
    fun i => (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec ?_)⟩
  have hp : p.comp (AddMonoidHom.single (fun _ => ℤ) i) = zmultiplesHom ℤ (n i) :=
    AddMonoidHom.ext_int (by simp [p])
  rw [← hp, AddMonoidAlgebra.mapDomainBialgHom_comp]
  exact AlgHom.ext fun a => congrArg (AddMonoidAlgebra.mapDomainBialgHom k p)
    (e.apply_symm_apply _)

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Modifications at a point have any degrees.** -/
theorem exists_modification_of_hasDegrees {I : Type u} [Fintype I] {R : CommAlgCat.{u} k}
    (x : I → (testScheme R ⟶ X)) (i₀ : I) (P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R))
    {d : Fin r → ℤ} (h : HasDegrees (coordinate e) d ⟨R, P⟩) (d' : Fin r → ℤ) :
    ∃ M : Modification R x P, M.map = AlgHom.id k R ∧
      HasDegrees (coordinate e) d' ⟨R, M.source⟩ := by
  have := isCommMonObj_hopfGroup e
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : Algebra.FiniteType k H :=
    .equiv inferInstance (e.symm : AddMonoidAlgebra k (Fin r → ℤ) ≃ₐ[k] H)
  obtain ⟨D, hD⟩ := exists_diagonalTorsor X
  obtain ⟨l, hl, hn⟩ := exists_cocharacter e (d' - d)
  let f := AlgHom.id k R
  let y := paramTuple x f
  let P₀ := P.pullback (X ◁ algHomEquivSpec f)
  let e₀ : MapOver (graphsComplementι y) (P.pullback (offToBase x f)) P₀ :=
    (MapOver.ofPullback P _).lift (.ofPullback P _) _ rfl
  let s := graphsComplementRelabel (fun _ : PUnit.{u + 1} => i₀) y ≫
    D.atPointSection (y ∘ fun _ => i₀)
  have hs : s ≫ (D.atPoint (y i₀)).proj = graphsComplementι y :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (D.atPointSection_proj _)).trans
      (graphsComplementRelabel_ι _ _))
  refine ⟨⟨f, twist (translation l) P₀ (D.atPoint (y i₀)),
    toTwist (lift_id_one_translation l) e₀ s hs⟩, rfl, fun i => ?_⟩
  have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e i)
  let χ := algHomEquivSpec (coordinate e i : AddMonoidAlgebra k ℤ →ₐ[k] H)
  have h₁ : HasFibreDegree (inducedAlong χ P₀).characterLine (d i) :=
    hasFibreDegree_characterLine (inducedMapOver χ (.ofPullback P (X ◁ algHomEquivSpec f))) (h i)
  have h₂ := hasFibreDegree_twist hD (lift_id_one_translation l)
    ((lift_one_id_translation_assoc l χ).trans (hn i)) h₁ (y i₀)
  rwa [Pi.sub_apply, add_sub_cancel] at h₂

end SatakeTheory.Tori

end
