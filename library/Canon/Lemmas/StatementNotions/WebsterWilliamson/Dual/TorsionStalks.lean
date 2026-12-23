import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StalkDuality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LocalIsogenies

/-!
# Degrees in which the dual of a sheaf is torsion

Let a number kill the maps from a sheaf of rank one on a closed subset to a complex `L`. Then the
sheaves of the maps to `L` from the sheaves that are constant over this closed subset near a point
have torsion stalks there.

## Main results

* `WebsterWilliamson.isZero_chartStalk_sheafMaps`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack QuotientStack.LisseEtale GrothendieckTopology.Point.ofIsCofiltered

/-- A representation that a number kills vanishes after the extension of the coefficients. -/
theorem isZero_extendRep {O K M : Type} [CommRing O] [Field K] [Algebra O K] [FaithfulSMul O K]
    [Monoid M] {X : Rep.{1} O M} {r : O} (hr : r ≠ 0) (h : ∀ x : X, r • x = 0) :
    IsZero ((extendRep O K M).obj X) := by
  have h₁ := extendRep_map_smul (K := K) (𝟭 (Rep.{1} O M)) r (𝟙 X)
  have h₂ : r • 𝟙 X = 0 := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext h))
  rw [h₂, Functor.map_zero] at h₁
  exact (IsZero.iff_id_eq_zero _).2 (((extendRep O K M).map_id X).symm.trans
    ((smul_eq_zero.1 h₁.symm).resolve_left (by simpa using hr)))

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

/-- A number that kills the sections near a point kills the stalk. -/
theorem smul_levelSystem_eq_zero {R : Type} [CommRing R] {K : WeilSheaf S F R}
    {P Q : GeometricPoint S F} (a : Q ⟶ P) {n : ℕ} {c : R}
    (h : ∀ {Y : Chart S F} (_ : Y ⟶ Q.scheme.toChart n) (s : K.obj.obj (op Y)), c • s = 0)
    (y : (levelSystem K ⋙ P.toPoint.sheafFiber).obj (op n)) : c • y = 0 := by
  obtain ⟨Y, x, s, rfl⟩ := P.toPoint.toPresheafFiber_jointly_surjective
    (P := (levelSheaf K n).obj) y
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨z, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs (P.toPoint.fiber.elementsMk Y x)
    (P.toPoint.fiber.elementsMk Q.scheme (fiberMk (U := Over.mk a) (𝟙 Q.scheme)))
  have h₁ : P.toPoint.toPresheafFiber Y x (levelSheaf K n).obj s =
      P.toPoint.toPresheafFiber z.1 z.2 (levelSheaf K n).obj ((levelSheaf K n).obj.map f.1.op s) :=
    (congrArg (fun x ↦ P.toPoint.toPresheafFiber Y x (levelSheaf K n).obj s) f.2).symm.trans
      congr($(P.toPoint.toPresheafFiber_w f.1 z.2 (levelSheaf K n).obj) s).symm
  rw [h₁]
  refine (map_smul (P.toPoint.toPresheafFiber z.1 z.2 (levelSheaf K n).obj).hom c _).symm.trans ?_
  exact (congrArg (P.toPoint.toPresheafFiber z.1 z.2 (levelSheaf K n).obj)
    (h (chartMap g.1 (le_refl n)) _)).trans
      (map_zero (P.toPoint.toPresheafFiber z.1 z.2 (levelSheaf K n).obj).hom)

/-- The stalks of a sheaf vanish after the extension of the coefficients, if some number kills the
stalks of its members. -/
theorem isZero_chartStalk {O K : Type} [CommRing O] [Field K] [Algebra O K] [FaithfulSMul O K]
    {H : WeilSheaf S F O} {P : GeometricPoint S F} {s : ℕ}
    (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) {r : O} (hr : r ≠ 0)
    (h : ∀ (n : ℕ) (y : (levelSystem H ⋙ P.toPoint.sheafFiber).obj (op n)), r • y = 0) :
    IsZero ((chartStalk K φ).obj H) :=
  isZero_extendRep hr fun (x : ∀ m : ULift.{1} ℕ, (levelSystem H ⋙ P.toPoint.sheafFiber).obj
    (op m.down)) ↦ funext fun m ↦ h m.down (x m)

variable {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] {ℓ : ℕ}
  (hℓ : (ℓ : O) ≠ 0) {G X : WeilSheaf S F O} {P : GeometricPoint S F}
  {D U : Set (PrimeSpectrum P.scheme.ring)} (hD : IsClosed D) (hU : IsOpen U)
  (hP : P.prime ∈ D ∩ U) (hG : ∀ i, IsConstantOver (D ∩ U) (levelSheaf G i))
  (hG' : VanishesOutside D G) (hX : ∀ i, IsConstantOver (D ∩ U) (levelSheaf X i))
  (hX' : VanishesOutside D X)

include hℓ hD hU hP hG hG' hX hX'

/-- Let a number `b` kill the maps from a sheaf `X` of rank one to a complex `L`, on an open part.
Then, up to torsion, the maps to `L` from the sheaves that are constant over the support of `X` near
a point have no stalks there. -/
theorem isZero_chartStalk_sheafMaps
    (ε : levelSystem X ⋙ P.toPoint.sheafFiber ≅ adicQuotients ℓ O)
    (h : IsNearlyAdic (ℓ : O) (levelSystem G ⋙ P.toPoint.sheafFiber)) {V : OpenPart S}
    (hV : P.point ∈ V.1 F) {L : Plus (WeilSheaf S F O)} {b : O} (hb₀ : b ≠ 0)
    (hb : b • 𝟙 ((restriction F O V).obj (((sheafMaps (etaleTopology S F) O).obj L).obj
      (op ((Plus.singleFunctor _ 0).obj X)))) = 0) {K : Type} [Field K] [Algebra O K]
    [FaithfulSMul O K] {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) :
    IsZero ((chartStalk K φ).obj (((sheafMaps (etaleTopology S F) O).obj L).obj
      (op ((Plus.singleFunctor _ 0).obj G)))) := by
  obtain ⟨ι, _, r, hr, H⟩ := exists_sliceIsogeny hℓ hD hU hP hG hG' hX hX' ε h hV
  refine isZero_chartStalk φ (mul_ne_zero hb₀ hr) fun n ↦ ?_
  obtain ⟨Q, a, hQ, α, β, h₁⟩ := H n
  exact smul_levelSystem_eq_zero a (smul_sheafMaps_eq_zero_of_slice Finset.univ α β h₁
    fun {Y} g s ↦ congr(($hb).hom.app (op ⟨Y, openSubstack_of_hom F V g hQ⟩) s))

end WebsterWilliamson
