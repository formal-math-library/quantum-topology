import Canon.Lemmas.InfinityCat.Filtered.FibresOfPullback
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.FibrewiseEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues

/-!
# Maps of spaces over the operations that are equivalences on some fibres

## Main results

* `SatakeTheory.isEquivalenceOnFibres_operationPrestackMap`: the points over one operation have the
  fibres of the whole space.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.Prestack (Hom.points)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {T V V' : SSet.{u + 1}} {τ : T ⟶ nerve (Operation π)} {b : T ⟶ animatedAlgebras k}
  {ω : V ⟶ nerve (Operation π)} {a : V ⟶ animatedAlgebras k} {ω' : V' ⟶ nerve (Operation π)}
  {a' : V' ⟶ animatedAlgebras k} {p : V ⟶ T} {g : V' ⟶ V} (hτ : p ≫ τ = ω) (hb : p ≫ b = a)
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hT : SSet.leftFibrations (lift τ b))
  (hV : SSet.leftFibrations (lift ω a)) (hV' : SSet.leftFibrations (lift ω' a'))
  {ρ : Operation π} {Z : Prestack k} (e : Z ≅ operationPrestack τ b hT ρ)

/-- The points over one operation are a base change of the space. -/
theorem isPullback_operationPrestackMap :
    IsPullback (pullback.snd _ _ : operationPoints ω ρ ⟶ V)
      (Hom.points (operationPrestackMap hτ hb hT hV ρ ≫ e.inv)) p
      (Hom.points e.hom ≫ pullback.snd _ τ) := by
  have h := isPullback_operationPointsMap hτ ρ
  refine h.of_iso (Iso.refl _) (Iso.refl _) ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso e.symm)
    (Iso.refl _) (by simp) ?_ (by simp) ?_
  · simp
    rfl
  · have h' : Hom.points e.inv ≫ Hom.points e.hom = 𝟙 _ :=
      congrArg (fun m => Hom.points m) e.inv_hom_id
    exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      ((congrArg (· ≫ pullback.snd _ τ) h'.symm).trans (Category.assoc _ _ _)))

/-- **A map of spaces that is a weak equivalence on fibres** is one on the fibres of the points over
one operation. -/
theorem isEquivalenceOnFibres_operationPrestackMap {p' : V' ⟶ T} (hg : g ≫ p = p')
    (hp : SSet.leftFibrations p) (hp' : SSet.leftFibrations p') (D : Set (Z.points _⦋0⦌))
    (h : ∀ z ∈ D, HigherCat.IsWeakEquivalence (pullbackFibreMap g hg
      (SSet.const (X := Δ[0]) ((Hom.points e.hom ≫ pullback.snd _ τ).app _ z)))) :
    IsEquivalenceOnFibres D (operationPrestackMap hω ha hV hV' ρ)
      (operationPrestackMap hτ hb hT hV ρ ≫ e.inv) := by
  subst hg
  have sq := isPullback_operationPrestackMap hτ hb hT hV e
  have sq' := (isPullback_operationPointsMap hω ρ).paste_vert sq
  exact ⟨MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hp,
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq' hp', fun z hz =>
      isWeakEquivalence_pullbackFibreMap_of_isPullback rfl sq' sq rfl (operationPointsMap_snd hω ρ)
        z (h z hz)⟩

end SatakeTheory

end
