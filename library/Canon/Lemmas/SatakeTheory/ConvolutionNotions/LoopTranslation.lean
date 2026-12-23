/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.JetEmbedding
import Canon.Lemmas.LanglandsSatake.Exact.TwistedChartGeometry

/-!
# Windows translated by a loop

A loop `g` of level `N` acts through its graph as a map from the window of level `a` to that of
level `a + N`, which takes `h Λ₀` to `g h Λ₀`.  It is a closed immersion: the inverse loop brings
the window back, included in a larger one.

## Main definitions

* `SatakeTheory.graphTranslation`: the map of windows given by a rational point of the graphs.
* `SatakeTheory.loopTranslation`: the translation by a loop.

## Main results

* `SatakeTheory.loopPoint_loopTranslation`: the lattice of `h` goes to that of `g h`.
* `SatakeTheory.isClosedImmersion_loopTranslation`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open LanglandsStatement.MatrixRealisation (subspacePoint)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a : ℕ) {N : ℕ} {g : LoopGroup k H k}

/-- The map of windows given by a rational point of the graphs. -/
def graphTranslation {b : ℕ} (z : baseOver k k ⟶ graphAmbient ρ a b) :
    ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k :=
  prod.lift (toBaseOver _ ≫ z) (𝟙 _) ≫ graphAct ρ a b

/-- A point of the window goes to its image under the graph. -/
theorem comp_graphTranslation {b : ℕ} {T : Over (Spec (CommRingCat.of k))}
    (v : T ⟶ ρ.latticeAmbient a k) (z : baseOver k k ⟶ graphAmbient ρ a b) :
    v ≫ graphTranslation ρ a z = prod.lift (toBaseOver _ ≫ z) v ≫ graphAct ρ a b := by
  rw [graphTranslation, prod.comp_lift_assoc, Category.comp_id, ← Category.assoc, comp_toBaseOver]

/-- The composite of two graphs acts as one after the other. -/
theorem lift_graphComp_act {b c : ℕ} {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ graphAmbient ρ b c) (y : T ⟶ graphAmbient ρ a b) (v : T ⟶ ρ.latticeAmbient a k) :
    prod.lift (prod.lift x y ≫ graphComp ρ a b c) v ≫ graphAct ρ a c =
      prod.lift x (prod.lift y v ≫ graphAct ρ a b) ≫ graphAct ρ b c := by
  have e := congrArg (prod.lift (prod.lift x y) v ≫ ·) (graphComp_act ρ a b c)
  simp only [prod.lift_map_assoc, Category.comp_id] at e
  rwa [← Category.assoc _ (Limits.prod.associator _ _ _).hom, lift_associator_hom,
    prod.lift_map_assoc, Category.comp_id] at e

/-- The inverse of a loop of level `N` is one. -/
theorem isBounded_inv (hg : ρ.IsBounded N g) : ρ.IsBounded N g⁻¹ :=
  (ρ.isBounded_iff N).2 fun j => by
    rw [inv_inv]
    exact ((ρ.isBounded_iff N).1 hg j).symm

/-- Two maps to the spectrum of the ground field agree. -/
theorem hom_baseOver_ext {T : Over (Spec (CommRingCat.of k))} (f f' : T ⟶ baseOver k k) :
    f = f' := by
  have : Mono (baseOver k k).hom := by
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      infer_instance
    exact inferInstanceAs (Mono (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  exact Over.OverMorphism.ext
    ((cancel_mono (baseOver k k).hom).1 ((Over.w f).trans (Over.w f').symm))

/-- The graph of the unit loop between two levels acts as a monomorphism. -/
theorem mono_graphTranslation_one (h1 : ρ.IsBounded N (1 : LoopGroup k H k)) :
    Mono (graphTranslation ρ a (graphPoint ρ a N 1 h1)) := by
  let D := unitSlice ρ a N
  have hone : ∀ j, IsUnit (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k).det := fun j => by
    rw [Matrix.det_one]
    exact isUnit_one
  have hpt : graphPoint ρ a N 1 h1 = D.pointHom (S := k) (fun _ => 1) hone := by
    have h := arcJetPoint_jetEmbedding ρ a N (1 : ArcGroup k H k) (by rwa [map_one])
    simp only [map_one] at h
    rw [← h]
    refine Over.OverMorphism.ext ?_
    let : Algebra (JetAlgebra k H (2 * a)) k :=
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)).toRingHom.toAlgebra
    have : IsScalarTower k (JetAlgebra k H (2 * a)) k :=
      IsScalarTower.of_algebraMap_eq (R := k) (S := JetAlgebra k H (2 * a)) (A := k)
        fun r => ((ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)).commutes r).symm
    have e : ∀ j, (ρ.jetMatrix j a).map (algebraMap (JetAlgebra k H (2 * a)) k) = 1 := fun j =>
      jetValue_unitArc ρ a j
    refine (D.map_point (fun j => ρ.jetMatrix j a) (fun j => isUnit_det_jetMatrix ρ a j) (A := k)
      fun j => by rw [e j]; exact hone j).trans ?_
    congr 1
    exact funext e
  have key := pointHom_graphAct_familySlice D hone
  have h : graphTranslation ρ a (graphPoint ρ a N 1 h1) =
      ρ.familySlice a (IsScalarTower.toAlgHom k k k) ≫ D.graftHom ≫
        ρ.ambientProjection (a + N) k := by
    rw [← key, graphTranslation, hpt]
    congr 3
  have : Mono (ρ.ambientProjection (a + N) k) := ⟨fun f f' e => by
    have := isIso_familySource_lift ρ k (a + N)
    refine (cancel_mono (prod.lift (ρ.ambientProjection (a + N) k)
      (familyParameter ρ k (a + N)))).1 ?_
    rw [prod.comp_lift, prod.comp_lift, e]
    congr 1
    exact hom_baseOver_ext _ _⟩
  have : Mono (ρ.familySlice a (IsScalarTower.toAlgHom k k k)) := by
    have : Mono (ρ.familySlice a (IsScalarTower.toAlgHom k k k) ≫ ρ.ambientProjection a k) := by
      rw [MatrixRealisation.familySlice_projection]
      infer_instance
    exact mono_of_mono _ (ρ.ambientProjection a k)
  have : Mono D.graftHom := by
    have := D.isClosedImmersion_graftHom
    exact Over.mono_of_mono_left _
  rw [h]
  infer_instance

/-- A rational point of the graphs with the factors of the unit loop acts as a monomorphism. -/
theorem mono_graphTranslation_of_factor {b P : ℕ} (hb : b = a + P)
    (z : baseOver k k ⟶ graphAmbient ρ a b)
    (hz : ∀ j, z ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j b) =
      subspacePoint (graphWindow ρ a b (1 : LoopGroup k H k) j)
        (finrank_graphWindow_lt ρ a b 1 j)) :
    Mono (graphTranslation ρ a z) := by
  subst hb
  have h1 := isBounded_one (K := k) ρ P
  have h := eq_graphPoint_of_factor ρ rfl h1 z hz
  rw [eqToHom_refl, Category.comp_id] at h
  rw [h]
  exact mono_graphTranslation_one ρ a h1

/-- The window translated by a loop of level `N`. -/
abbrev loopTranslation (hg : ρ.IsBounded N g) :
    ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + N) k :=
  graphTranslation ρ a (graphPoint ρ a N g hg)

/-- Translations compose as their graphs. -/
theorem graphTranslation_comp {b c : ℕ} (z : baseOver k k ⟶ graphAmbient ρ a b)
    (z' : baseOver k k ⟶ graphAmbient ρ b c) :
    graphTranslation ρ a z ≫ graphTranslation ρ b z' =
      graphTranslation ρ a (prod.lift z' z ≫ graphComp ρ a b c) := by
  rw [comp_graphTranslation, graphTranslation, graphTranslation, ← lift_graphComp_act,
    ← prod.comp_lift, Category.assoc]

/-- A translation is a monomorphism. -/
theorem mono_loopTranslation (hg : ρ.IsBounded N g) : Mono (loopTranslation ρ a hg) := by
  have hi := isBounded_inv ρ hg
  have h := graphTranslation_comp ρ a (graphPoint ρ a N g hg) (graphPoint ρ (a + N) N g⁻¹ hi)
  have : Mono (loopTranslation ρ a hg ≫ loopTranslation ρ (a + N) hi) := by
    rw [h]
    refine mono_graphTranslation_of_factor ρ a (Nat.add_assoc a N N) _ fun j => ?_
    rw [Category.assoc]
    have := graphPoint_graphComp_factor ρ (M := a) hi hg j
    rw [inv_mul_cancel] at this
    exact this
  exact mono_of_mono _ (loopTranslation ρ (a + N) hi)

/-- **A translation is a closed immersion.** -/
theorem isClosedImmersion_loopTranslation (hg : ρ.IsBounded N g) :
    IsClosedImmersion (loopTranslation ρ a hg).left := by
  have := mono_loopTranslation ρ a hg
  have : Mono (loopTranslation ρ a hg).left := Over.mono_left_of_mono _
  have := ρ.isProper_latticeAmbient a k
  have := ρ.isProper_latticeAmbient (a + N) k
  have hprop : IsProper (loopTranslation ρ a hg).left := by
    have : IsProper ((loopTranslation ρ a hg).left ≫ (ρ.latticeAmbient (a + N) k).hom) := by
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp _ (ρ.latticeAmbient (a + N) k).hom
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, inferInstance⟩

/-- **The lattice of `h` goes to that of `g h`.** -/
theorem loopPoint_loopTranslation (hg : ρ.IsBounded N g) {h : LoopGroup k H k}
    (hh : ρ.IsBounded a h) :
    ρ.loopPoint a h ≫ loopTranslation ρ a hg = ρ.loopPoint (a + N) (g * h) := by
  rw [comp_graphTranslation, ← graphPoint_loopPoint_graphAct ρ hg hh]
  congr 2
  exact (congrArg (· ≫ _) (hom_baseOver_ext _ (𝟙 _))).trans (Category.id_comp _)

end SatakeTheory

end
