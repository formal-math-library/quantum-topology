import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointConservativeFibre
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.PointDetectionStalk

/-!
# Closed points detect bounded holonomic complexes

The stalk at a point is an exact functor from sheaves of `D_X`-modules to modules over the local
ring, so it passes to derived categories. A bounded complex with holonomic cohomology which is
not zero has at some closed point a stalk with nonzero derived fibre along any surjection of the
local ring with kernel the maximal ideal.

## Main results

* `ClassicalLanglands.stalkFunctions`: the stalk as a module over the local ring.
* `ClassicalLanglands.exists_closedPoint_not_isZero_derivedFibre`.
-/

noncomputable section

universe w w' w'' u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (x : X.left)

/-- The stalk of a sheaf of `D_X`-modules at a point, as a module over the local ring. -/
def stalkFunctions :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} (X.left.presheaf.stalk x) :=
  SheafOfModules.forget _ ⋙ DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x ⋙
    ModuleCat.restrictScalars (stalkCoeff X x)

instance : (stalkFunctions X x).Additive := by
  unfold stalkFunctions
  infer_instance

instance : (stalkFunctions X x).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => by
    rw [← ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (ModuleCat.{u} (X.left.presheaf.stalk x)) AddCommGrpCat.{u})]
    exact hS.map (SheafOfModules.stalkAb (differentialOperatorSheaf X) x)

instance : PreservesFiniteLimits (stalkFunctions X x) :=
  (stalkFunctions X x).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits (stalkFunctions X x) :=
  (stalkFunctions X x).preservesFiniteColimits_of_preservesHomology

/-- Coregularity and `I K ≠ K` pass along linear equivalences. -/
theorem coregular_of_linearEquiv {B M M' : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup M'] [Module B M'] (e : M ≃ₗ[B] M') {d : ℕ} (y : Fin d → B) (I : Ideal B)
    (h₁ : ∀ (j : Fin d) (m : M'), (∀ i < j, y i • m = 0) →
      ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = m)
    (h₂ : Nontrivial M' → I • Submodule.torsionBySet B M' (Set.range y) ≠
      Submodule.torsionBySet B M' (Set.range y)) :
    (∀ (j : Fin d) (m : M), (∀ i < j, y i • m = 0) →
      ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = m) ∧
    (Nontrivial M → I • Submodule.torsionBySet B M (Set.range y) ≠
      Submodule.torsionBySet B M (Set.range y)) := by
  refine ⟨fun j m hm => ?_, fun hM heq => ?_⟩
  · obtain ⟨v, hv₀, hv⟩ := h₁ j (e m) fun i hi => by rw [← e.map_smul, hm i hi, map_zero]
    exact ⟨e.symm v, fun i hi => e.injective (by simp [hv₀ i hi]), e.injective (by simp [hv])⟩
  · have hmap : (Submodule.torsionBySet B M (Set.range y)).map e.toLinearMap =
        Submodule.torsionBySet B M' (Set.range y) := by
      ext m
      simp only [Submodule.mem_map, Submodule.mem_torsionBySet_iff, LinearEquiv.coe_coe]
      refine ⟨?_, fun h => ⟨e.symm m, fun r => e.injective (by simp [h r]), by simp⟩⟩
      rintro ⟨v, hv, rfl⟩ r
      rw [← e.map_smul, hv r, map_zero]
    have := congrArg (Submodule.map e.toLinearMap) heq
    rw [Submodule.map_smul'', hmap] at this
    exact h₂ (e.toEquiv.nontrivial_congr.1 hM) this

variable {X} [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [∀ x : X.left, HasDerivedCategory.{w'} (ModuleCat.{u} (X.left.presheaf.stalk x))]

/-- **Closed points detect holonomic complexes.** A bounded complex with holonomic cohomology
which is not zero has a closed point at which the derived fibre of its stalk is not zero. -/
theorem exists_closedPoint_not_isZero_derivedFibre
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hL : DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X)) L) (hL₀ : ¬ IsZero L) :
    ∃ x : X.left, IsClosed ({x} : Set X.left) ∧
      ∀ (B : CommRingCat.{u}) [HasDerivedCategory.{w''} (ModuleCat.{u} B)]
        (φ : X.left.presheaf.stalk x ⟶ B), Function.Surjective φ.hom →
        RingHom.ker φ.hom = IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) →
        ¬ IsZero ((ModuleCat.derivedExtendScalars φ).obj
          ((stalkFunctions X x).mapDerivedCategory.obj L)) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hL
  have hga : ∀ i < a, IsZero ((DerivedCategory.homologyFunctor _ i).obj L) :=
    (DerivedCategory.isGE_iff L a).1 ha
  have hlb : ∀ i, b < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj L) :=
    (DerivedCategory.isLE_iff L b).1 hb
  let N := (b - a).toNat
  let M : Fin (N + 1) → SheafOfModules.{u} (differentialOperatorSheaf X) := fun q =>
    (DerivedCategory.homologyFunctor _ (a + q)).obj L
  have hne : ∃ q, ¬ IsZero (M q) := by
    by_contra! h
    have hall : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ i).obj L) := fun i => by
      rcases lt_or_ge i a with hi | hi
      · exact hga i hi
      rcases lt_or_ge b i with hi' | hi'
      · exact hlb i hi'
      · have := h ⟨(i - a).toNat, by omega⟩
        simp only [M] at this
        rwa [show a + ((i - a).toNat : ℤ) = i by omega] at this
    have : L.IsLE (a - 1) := (DerivedCategory.isLE_iff L _).2 fun i _ => hall i
    exact hL₀ (DerivedCategory.TStructure.t.isZero L (a - 1) a)
  obtain ⟨x, hx, d, y, ⟨q₁, hq₁⟩, H⟩ :=
    exists_closedPoint_coregular_stalk M (fun q => hH _) hne
  let F := stalkFunctions X x
  let e := fun q : ℤ => ((F.mapDerivedHomologyIso q).app L).toLinearEquiv
  have hz : ∀ q : ℤ, (q < a ∨ b < q) →
      IsZero ((DerivedCategory.homologyFunctor _ q).obj (F.mapDerivedCategory.obj L)) :=
    fun q hq => (F.map_isZero (hq.elim (hga q) (hlb q))).of_iso ((F.mapDerivedHomologyIso q).app L)
  refine ⟨x, hx, fun B _ φ hφ hker => ?_⟩
  let G : ℤ → ModuleCat.{u} (X.left.presheaf.stalk x) := fun q =>
    (DerivedCategory.homologyFunctor _ q).obj (F.mapDerivedCategory.obj L)
  have htransfer : ∀ q : ℤ, ∀ p : Fin (N + 1), a + p = q →
      (∀ (j : Fin d) (m : G q),
        (∀ i < j, y i • m = 0) → ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = m) ∧
      (Nontrivial (G q) →
        RingHom.ker φ.hom • Submodule.torsionBySet _
          (G q) (Set.range y) ≠
        Submodule.torsionBySet _
          (G q)
          (Set.range y)) := fun q p hp => by
    subst hp
    rw [hker]
    exact coregular_of_linearEquiv (M' := F.obj (M p)) (e (a + p)) y _ (H p).1 (H p).2
  have hmem : ∀ q : ℤ,
      Nontrivial (G q) →
      ∃ p : Fin (N + 1), a + p = q := fun q hq => by
    by_cases hq' : q < a ∨ b < q
    · have := ModuleCat.subsingleton_of_isZero (hz q hq')
      exact (not_subsingleton _ this).elim
    exact ⟨⟨(q - a).toNat, by omega⟩, by simp; omega⟩
  refine ModuleCat.not_isZero_derivedExtendScalars_of_coregular _
    hφ y _ b
    ((DerivedCategory.isLE_iff _ b).2 fun q hq => hz q (Or.inr hq)) (fun q j m hm => ?_)
    (fun q hq => ?_) ⟨a + q₁, (e _).toEquiv.nontrivial_congr.2 hq₁⟩
  · rcases subsingleton_or_nontrivial
      (G q) with h | h
    · exact ⟨0, fun i _ => smul_zero _, Subsingleton.elim _ _⟩
    obtain ⟨p, hp⟩ := hmem q h
    exact (htransfer q p hp).1 j m hm
  · obtain ⟨p, hp⟩ := hmem q hq
    exact (htransfer q p hp).2 hq

end SatakePackage.ClassicalLanglands
