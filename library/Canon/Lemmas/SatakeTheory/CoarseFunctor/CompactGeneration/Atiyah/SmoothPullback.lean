import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Pullback

/-!
# The vertical derivations of a base change

Let `h : T → T'` be a map of families of torsors. The Atiyah algebra of `T'` maps to the derivations
along `h`, with kernel the derivations of the parameters of `T'` over those of `T`.

* `SatakeTheory.CoarseFunctor.FamilyDerivation.kerOfTarget`: the kernel.
-/

noncomputable section

open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- **The vertical derivations**: the derivations of a base change of a family that vanish on the
family are the derivations of the parameters over the parameters of the family. -/
def FamilyDerivation.kerOfTarget [Algebra R R'] [IsScalarTower k R R']
    (hf : ∀ r, algebraMap R R' r = f r) (h : TwoChartTorsor.Hom f T T') :
    LinearMap.ker (ofTarget h) ≃ₗ[R'] Derivation R R' R' :=
  have hb (x : LinearMap.ker (ofTarget h)) (r : R) : x.1.base (algebraMap R R' r) = 0 :=
    hf r ▸ LinearMap.congr_fun (congrArg base x.2) r
  LinearEquiv.ofBijective
    { toFun := fun x ↦ Derivation.mk'
        { toFun := x.1.base
          map_add' := map_add x.1.base
          map_smul' := fun r a ↦ by
            rw [Algebra.smul_def, x.1.leibniz, hb]
            simp [Algebra.smul_def] } x.1.leibniz
      map_add' := fun x y ↦ rfl
      map_smul' := fun r x ↦ rfl } <| by
    constructor
    · intro x y hxy
      exact Subtype.ext (eq_of_precomp_eq (LinearMap.ext fun a ↦ DFunLike.congr_fun hxy a)
        (x.2.trans y.2.symm))
    · intro D
      obtain ⟨y, ⟨hy, hyh⟩, -⟩ := existsUnique_precomp (h := h) (h' := .id T')
        ((D : R' →ₗ[R] R').restrictScalars k) (fun a b ↦ D.leibniz a b) 0 fun r ↦
          hf r ▸ D.map_algebraMap r
      exact ⟨⟨y, hyh⟩, Derivation.ext fun a ↦ LinearMap.congr_fun hy a⟩

end SatakeTheory.CoarseFunctor
