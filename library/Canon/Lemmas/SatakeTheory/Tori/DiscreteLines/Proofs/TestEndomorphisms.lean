import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Affine
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LocusBaseChange
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.PartEndomorphisms

/-!
# Endomorphisms of pushforwards of line bundles to the powers of a curve

Let `S` be a reduced affine scheme of finite type over an algebraically closed field of
characteristic zero and `T` a power of the de Rham prestack of a smooth proper connected curve.
Pushforwards to `T` of shifted line bundles on `S × T` have no endomorphisms of negative degree,
and an endomorphism is determined by its pullback to a point of `T`.

## Main results

* `SatakeTheory.Tori.endomorphisms_pushforward`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry InfinityCat InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

/-- Shifts of couniversal arrows are couniversal. -/
theorem bijective_shift_of_couniversal {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ] {E : C} {L : D} {a : G.obj E ⟶ L}
    (ha : ∀ N, Function.Bijective fun f : N ⟶ E => G.map f ≫ a) (n : ℤ) (N : C) :
    Function.Bijective fun f : N ⟶ E⟦n⟧ => G.map f ≫ (G.commShiftIso n).hom.app E ≫ a⟦n⟧' :=
  bijective_restrict_of_lifts (G.commShiftIso n).symm ha
    ((shiftFunctorCompIsoId C (-n) n (by simp)).app N)
    ⟨(shiftFunctor C n).map_injective, (shiftFunctor C n).map_surjective⟩
    ⟨(shiftFunctor D n).map_injective, (shiftFunctor D n).map_surjective⟩

variable {k : Type u} [Field k] [CharZero k] {P Z : Prestack k} {I : Type*} {y : I → (point k ⟶ P)}
  {j : P ⟶ Z} {c : (SheafClasses P)ˣ}
  [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, Limits.HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Pretriangulated.Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]

include hψ in
/-- **Endomorphisms of pushforwards of shifted line bundles** along an affine map. -/
theorem endomorphisms_of_couniversal (h : IsDeterminedAt P y) (hj : leftFibrations (dgPointsMap j))
    (haff : IsAffineMorphism (dgPointsMap j)) (hc : c.val ∈ connectiveClasses P)
    (hc' : (c⁻¹).val ∈ connectiveClasses P) {E : qcohHo.obj (op Z)} {n : ℤ}
    {L : qcohHo.obj (op P)} (e : L ≅ (unitSheaf P)⟦n⟧)
    {a : (sheafPullback j ⋙ tensorClass c.val).obj E ⟶ L}
    (ha : ∀ N, Function.Bijective fun f : N ⟶ E =>
      (sheafPullback j ⋙ tensorClass c.val).map f ≫ a) :
    (∀ m : ℤ, m < 0 → Subsingleton (E ⟶ E⟦m⟧)) ∧ ∀ f f' : E ⟶ E,
      (∀ i, (sheafPullback (y i ≫ j)).map f = (sheafPullback (y i ≫ j)).map f') → f = f' := by
  have := (nonempty_commShift_tensorClass hψ c).some
  have hb := bijective_shift_of_couniversal (sheafPullback j ⋙ tensorClass c.val) ha (-n)
  let e' : L⟦-n⟧ ≅ unitSheaf P := (shiftFunctor _ (-n)).mapIso e ≪≫
    (shiftFunctorCompIsoId _ n (-n) (by simp)).app (unitSheaf P)
  have hE : connectiveHo Z (E⟦-n⟧) := connectiveHo_part e' hb hj haff hc'
  refine ⟨fun m hm => ?_, fun f f' hf => ?_⟩
  · have := subsingleton_part_hom_shift hc e' hb hψ h hE hm
    have : Subsingleton (E⟦-n⟧ ⟶ E⟦m⟧⟦-n⟧) :=
      ((Iso.refl _).homCongr (shiftComm E m (-n))).subsingleton_congr.2 this
    exact (shiftFunctor _ (-n)).map_injective.subsingleton
  · refine (shiftFunctor _ (-n)).map_injective (part_hom_ext hc e' hb h hE fun i => ?_)
    exact (map_eq_iff_of_iso ((sheafPullback (y i ≫ j)).commShiftIso (-n)) f f').2
      (congrArg _ (hf i))

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {K : Type u} [Finite K] [Nonempty K]
  {S : Prestack k} {A : CommAlgCat.{u} k} [Algebra.FiniteType k A] [IsReduced A]

include hψ in
/-- **Endomorphisms of pushforwards of shifted line bundles** from `S × T` to a power `T` of the de
Rham prestack of a curve, for `S` affine and reduced of finite type: there are none of negative
degree, and they are determined by their pullback to a point of `T`. -/
theorem endomorphisms_pushforward {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hA : S.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
    {c : (SheafClasses (prod S (tuplesDeRham X K)))ˣ} (hc : c.val ∈ connectiveClasses _)
    (hc' : (c⁻¹).val ∈ connectiveClasses _) {E : qcohHo.obj (op (tuplesDeRham X K))} {n : ℤ}
    {L : qcohHo.obj (op (prod S (tuplesDeRham X K)))} (e : L ≅ (unitSheaf _)⟦n⟧)
    {a : (sheafPullback (prod.snd S (tuplesDeRham X K)) ⋙ tensorClass c.val).obj E ⟶ L}
    (ha : ∀ N, Function.Bijective fun f : N ⟶ E =>
      (sheafPullback (prod.snd S (tuplesDeRham X K)) ⋙ tensorClass c.val).map f ≫ a)
    (z : point k ⟶ tuplesDeRham X K) :
    (∀ m : ℤ, m < 0 → Subsingleton (E ⟶ E⟦m⟧)) ∧
      ∀ f f' : E ⟶ E, (sheafPullback z).map f = (sheafPullback z).map f' → f = f' := by
  obtain ⟨w, hw, -⟩ := exists_dgPoint_of_isStronglyInitial hx hA
  obtain ⟨h₁, h₂⟩ := endomorphisms_of_couniversal hψ ((isDeterminedAt_of_isStronglyInitial hx
    hA).prod_tuplesDeRham X K (isDeterminedAt_tuplesDeRham z))
    (LanglandsTheory.leftFibrations_dgPointsMap_prodSnd S _)
    (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hw _) hc hc' e ha
  refine ⟨h₁, fun f f' h => h₂ f f' fun s => ?_⟩
  rwa [prod.lift_snd]

end SatakeTheory.Tori

end
