import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.MainEquivalence.Separated.TorusAction

/-!
# Actions of a torus on torsors

A torus may act on a torsor by automorphisms of the torsor. Then it acts on the maps of the torsor
to other torsors.

## Main definitions

* `MainEquivalence.TorsorAction`: actions on an affine torsor.
* `MainEquivalence.FamilyAction`: actions on a family of torsors on two charts.
* `MainEquivalence.FamilyAction.move`: the action on maps of families.
-/

noncomputable section

universe u

open ClassicalLanglands.BunG HopfAlgebra TensorProduct WithConv
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]

section Affine

variable {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']

/-- An action of the torus with characters `Λ` on an affine torsor by automorphisms. -/
structure TorsorAction (T : AffineTorsor k H S) (Λ : Type u) [AddCommGroup Λ] extends
    TorusAction k T.A Λ where
  act_algebraMap {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B)
    (x : T.A →ₐ[k] B) (a : S) : act t x (algebraMap S T.A a) = x (algebraMap S T.A a)
  act_act {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B)
    (x : T.A →ₐ[k] B) (g : WithConv (H →ₐ[k] B)) :
    act t (T.isAlgebraCoaction.act x g) = T.isAlgebraCoaction.act (act t x) g

/-- The torus moves the maps to other torsors. -/
def TorsorAction.move {T : AffineTorsor k H S} (W : TorsorAction T Λ) {ψ : S →ₐ[k] S'}
    {U : AffineTorsor k H S'} (t : Multiplicative Λ →* S') (φ : AffineTorsor.Hom ψ T U) :
    AffineTorsor.Hom ψ T U where
  toAlgHom := W.act ((algebraMap S' U.A : S' →* U.A).comp t) φ.toAlgHom
  isEquivariant := by
    let t' : Multiplicative Λ →* U.A := (algebraMap S' U.A : S' →* U.A).comp t
    let i : U.A →ₐ[k] U.A ⊗[k] H := Algebra.TensorProduct.includeLeft
    let g : WithConv (H →ₐ[k] U.A ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
    have h₁ : U.isAlgebraCoaction.algHom.comp φ.toAlgHom =
        T.isAlgebraCoaction.act (i.comp φ.toAlgHom) g := by
      rw [U.isAlgebraCoaction.algHom_eq_act]
      exact T.isAlgebraCoaction.act_comp_of_isEquivariant U.isAlgebraCoaction φ.isEquivariant _ _
    have h₂ : (U.isAlgebraCoaction.algHom : U.A →* U.A ⊗[k] H).comp t' = (i : _ →* _).comp t' :=
      MonoidHom.ext fun x => RightComodule.mem_invariants.1 (U.isTorsor.isInvariantOver (t x))
    have h₃ : U.isAlgebraCoaction.algHom.comp (W.act t' φ.toAlgHom) =
        T.isAlgebraCoaction.act (i.comp (W.act t' φ.toAlgHom)) g := by
      rw [W.comp_act, h₁, h₂, W.act_act, W.comp_act]
    refine LinearMap.ext fun a => ((DFunLike.congr_fun h₃ a).trans ?_).symm
    rw [T.isAlgebraCoaction.act_apply]
    change _ = (W.act t' φ.toAlgHom).toLinearMap.rTensor H (T.coaction.coact a)
    induction T.coaction.coact a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h => simp [i, g]
  map_algebraMap b := (W.act_algebraMap _ _ b).trans (φ.map_algebraMap b)

end Affine

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- An action of the torus with characters `Λ` on a family of torsors on two charts. -/
structure FamilyAction (T : TwoChartTorsor H C R) (Λ : Type u) [AddCommGroup Λ] where
  /-- The action over the first chart. -/
  act₀ : TorsorAction T.P₀ Λ
  /-- The action over the second chart. -/
  act₁ : TorsorAction T.P₁ Λ
  /-- The action over the overlap. -/
  act : TorsorAction T.P Λ
  act_comp₀ {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B)
    (x : T.P.A →ₐ[k] B) : (act.act t x).comp T.ι₀.toAlgHom = act₀.act t (x.comp T.ι₀.toAlgHom)
  act_comp₁ {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B)
    (x : T.P.A →ₐ[k] B) : (act.act t x).comp T.ι₁.toAlgHom = act₁.act t (x.comp T.ι₁.toAlgHom)

/-- The torus moves the maps to other families. -/
def FamilyAction.move {T : TwoChartTorsor H C R} (W : FamilyAction T Λ) {f : R →ₐ[k] R'}
    {U : TwoChartTorsor H C R'} (t : Multiplicative Λ →* R') (φ : TwoChartTorsor.Hom f T U) :
    TwoChartTorsor.Hom f T U :=
  let t' (A : Type u) [CommRing A] [Algebra k A] : Multiplicative Λ →* R' ⊗[k] A :=
    (algebraMap R' (R' ⊗[k] A) : R' →* R' ⊗[k] A).comp t
  let φ₀ := W.act₀.move (t' C.A₀) φ.hom₀
  let φ₁ := W.act₁.move (t' C.A₁) φ.hom₁
  let φ' := W.act.move (t' C.A) φ.homOverlap
  { map₀ := φ₀.toAlgHom
    map₁ := φ₁.toAlgHom
    map := φ'.toAlgHom
    map_algebraMap₀ := φ₀.map_algebraMap
    map_algebraMap₁ := φ₁.map_algebraMap
    map_algebraMap := φ'.map_algebraMap
    isEquivariant₀ := φ₀.isEquivariant
    isEquivariant₁ := φ₁.isEquivariant
    isEquivariant := φ'.isEquivariant
    comm₀ := by
      refine (W.act_comp₀ _ _).trans (Eq.trans ?_ (W.act₀.comp_act U.ι₀.toAlgHom _ _).symm)
      congr 1
      · exact MonoidHom.ext fun x => ((U.ι₀.map_algebraMap _).trans
          (congrArg _ ((C.res₀ R').commutes _))).symm
      · exact φ.comm₀
    comm₁ := by
      refine (W.act_comp₁ _ _).trans (Eq.trans ?_ (W.act₁.comp_act U.ι₁.toAlgHom _ _).symm)
      congr 1
      · exact MonoidHom.ext fun x => ((U.ι₁.map_algebraMap _).trans
          (congrArg _ ((C.res₁ R').commutes _))).symm
      · exact φ.comm₁ }

end MainEquivalence

end
