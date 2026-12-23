import Canon.Lemmas.Links5.Proofs.FriedlanderSuslin.ChangeRings
import Canon.Lemmas.Links5.Proofs.FriedlanderSuslin.UniversalComodule

/-!
# The coefficients of the universal class

Let a Hopf algebra `H` act on the comodules over `O` through the functionals of a quotient of `O` in
which the twisted matrix is the identity.  The restriction of the universal class of the twisted
representation to `H` has the classes of `GarsideBaxter.FiniteGeneration.universalClass` as its
coefficients.

## Main statement

* `Published5.FriedlanderSuslin.matrixCoefficient_eq`: the coefficients.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits TensorProduct GarsideBaxter.FiniteGeneration
open scoped ModuleCat

namespace Published5.FriedlanderSuslin

variable {k O : Type u} [Field k] [CommRing O] [Bialgebra k O] {ι : Type} [Fintype ι]
  [DecidableEq ι] (g : Matrix ι ι O)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (g i j) = ∑ l, g i l ⊗ₜ[k] g l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (g i j) = (1 : Matrix ι ι k) i j)
  (p r : ℕ) [Fact p.Prime] [CharP k p] {V : Comod.{u, u, u} k O}
  (b : Module.Basis ι k V.carrier) (hV : ∀ j, V.coact (b j) = ∑ i, b i ⊗ₜ[k] (g i j ^ p ^ r))
  (hr : 0 < r) {H O' : Type u} [Ring H] [HopfAlgebra k H] [CommRing O'] [Bialgebra k O']
  (c : MatrixCoaction k H O' ι) (hc : c.IsUnital)
  (hg : ∀ a b, c.matrix a b ^ p ^ r = (1 : Matrix ι ι O') a b) (φ : O →ₐ[k] O')
  (hφ : g.map φ = c.matrix) (χ : H →ₐ[k] Hopf.Dual k O)
  (hχ : ∀ h a, χ h a = c.functional h (φ a))

include hφ hχ in
/-- The actions on the polynomials agree. -/
theorem act_dualCoaction (U : Type*) [Fintype U] [DecidableEq U] (h : H) :
    (dualCoaction g hΔ hε).act U (χ h) = c.act U h :=
  (dualCoaction g hΔ hε).act_of_hom U c χ φ hφ hχ h

include hφ hχ in
/-- **The coefficients of the universal class** of the twisted representation. -/
theorem matrixCoefficient_eq {e : Ext.{u} V V (2 * (p ^ (r - 1) * 1))}
    (he : e.mapExactFunctor (toModule k O) =
      ((Ext.mk₀ (cocycleMap g hΔ hε p r b hV hr)).comp
        (Universal.iterated (dualCoaction g hΔ hε) p r 1 (2 * (p ^ (r - 1) * 1)))
          (zero_add _)).comp (Ext.mk₀ (coefficientMap g hΔ hε p r b hV)) (add_zero _))
    (hM : IsTrivialOn χ V) (v l : ι) :
    matrixCoefficient hM (b v) (b.coord l) e = (universalClass c p r hc hg hr v l).cls := by
  let i : Bialgebra.trivialModule k H ⟶
    (ModuleCat.restrictScalars.{u} χ.toRingHom).obj ((toModule k O).obj V) := vectorHom hM (b v)
  let q : (ModuleCat.restrictScalars.{u} χ.toRingHom).obj ((toModule k O).obj V) ⟶
    Bialgebra.trivialModule k H := formHom hM (b.coord l)
  have hi : ∀ t, i t = (Bialgebra.trivialModuleEquiv k H t • b v : V.carrier) := fun _ => rfl
  have hq : ∀ x : V.carrier, Bialgebra.trivialModuleEquiv k H (q x) = b.repr x l := fun _ => rfl
  have hres := mapExactFunctor_restrictRep (AlgHom.id k (Hopf.Dual k O)) χ e
  have hcoeff : matrixCoefficient hM (b v) (b.coord l) e =
      (Ext.mk₀ i).comp (((e.mapExactFunctor (toModule k O)).mapExactFunctor
        (ModuleCat.restrictScalars.{u} χ.toRingHom)).comp (Ext.mk₀ q) (add_zero _)) (zero_add _) :=
    congrArg (fun x => (Ext.mk₀ i).comp (Ext.comp x (Ext.mk₀ q) (add_zero _)) (zero_add _)) hres
  refine hcoeff.trans ?_
  let R := ModuleCat.restrictScalars.{u} χ.toRingHom
  have hact := act_dualCoaction g hΔ hε c φ hφ χ hχ (Fin r → Fin p)
  have hit := mapExactFunctor_iterated (dualCoaction g hΔ hε) c χ.toRingHom p r hact 1
    (2 * (p ^ (r - 1) * 1))
  have h₁ : i ≫ R.map (cocycleMap g hΔ hε p r b hV hr) ≫
      changeZ (dualCoaction g hΔ hε) c χ.toRingHom p r hact 1 (2 * (p ^ (r - 1) * 1)) =
        cocycleHom c p r 1 hc hg hr v := by
    refine ModuleCat.hom_ext (LinearMap.ext fun t => cycle_ext p r 1 c fun a => ?_)
    have h : cocycleMap g hΔ hε p r b hV hr (i t) =
        Bialgebra.trivialModuleEquiv k H t • twistCocycle p r (dualCoaction g hΔ hε) hr v := by
      rw [hi]
      refine (map_smul (b.constr k fun v => twistCocycle p r (dualCoaction g hΔ hε) hr v) _ _).trans
        ?_
      rw [Module.Basis.constr_basis]
    show cycleValue p r 1 (dualCoaction g hΔ hε) _ a (cocycleMap g hΔ hε p r b hV hr (i t)) =
      cycleValue p r 1 c _ a (Bialgebra.trivialModuleEquiv k H t • cocycle c p r 1 hr v)
    rw [h, map_smul, map_smul]
    rfl
  have h₂ : R.map (coefficientMap g hΔ hε p r b hV) ≫ q =
      changeZ (dualCoaction g hΔ hε) c χ.toRingHom p r hact 1 0 ≫
        coefficientHom c p r 1 hc hg l := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z =>
      (Bialgebra.trivialModuleEquiv k H).injective ?_)
    let z' : Universal.Z (dualCoaction g hΔ hε) p r 1 0 := z
    refine (hq (coefficientMap g hΔ hε p r b hV z')).trans (Eq.trans ?_
      (coefficientHom_apply c p r 1 hc hg l
        (changeZ (dualCoaction g hΔ hε) c χ.toRingHom p r hact 1 0 z)).symm)
    have hz : b.repr (coefficientMap g hΔ hε p r b hV z') l =
        zeroCoefficient p r (dualCoaction g hΔ hε) l z' := by
      have h := congrFun (b.repr_sum_self fun l =>
        zeroCoefficient p r (dualCoaction g hΔ hε) l z') l
      refine Eq.trans ?_ h
      exact congrArg (fun x => b.repr x l) (LinearMap.sum_apply _ _ _)
    rw [hz, mul_one]
    rfl
  show _ = ((Ext.mk₀ (cocycleHom c p r 1 hc hg hr v)).comp
      (Universal.iterated c p r 1 (2 * (p ^ (r - 1) * 1))) (zero_add _)).comp
        (Ext.mk₀ (coefficientHom c p r 1 hc hg l)) (add_zero _)
  rw [he, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, ← h₁, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  have h₃ := (Ext.mk₀_comp_mk₀ _ _).trans ((congrArg Ext.mk₀.{u} h₂).trans
    (Ext.mk₀_comp_mk₀ _ _).symm)
  refine congrArg (fun x => (Ext.mk₀ i).comp ((Ext.mk₀ _).comp x (zero_add _)) (zero_add _)) ?_
  refine (congrArg (fun x => Ext.comp _ x (add_zero _)) h₃).trans ?_
  rw [← Ext.comp_assoc_of_third_deg_zero, hit, Ext.comp_assoc_of_third_deg_zero]

end Published5.FriedlanderSuslin
