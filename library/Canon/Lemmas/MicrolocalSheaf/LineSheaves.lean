import Canon.Lemmas.MicrolocalSheaf.IntervalAcyclic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Sheaves of locally constant functions on subsets of the line

The sheaf `k_Z` of locally constant `k`-valued functions on a subset `Z ⊆ ℝ`, pushed forward to
`ℝ`, has surjective restrictions between intervals when `Z` is an interval.
-/

open CategoryTheory Limits TopologicalSpace Opposite Set

noncomputable section

namespace MicrolocalSheaf

variable (k : Type) [Ring k]

/-- The sheaf of locally constant `k`-valued functions on a space. -/
def locallyConstantSheaf (X : TopCat.{0}) : TopCat.Sheaf (ModuleCat.{0} k) X :=
  letI : TopologicalSpace k := ⊥
  haveI : DiscreteTopology k := ⟨rfl⟩
  let P : X.Presheaf (ModuleCat.{0} k) :=
    { obj := fun U => ModuleCat.of k C(U.unop, k)
      map := fun i => ModuleCat.ofHom
        { toFun := fun g => g.comp ((Opens.toTopCat X).map i.unop).hom
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } }
  ⟨P, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget (ModuleCat.{0} k)) P).mpr <|
    TopCat.Presheaf.isSheaf_of_iso
      (NatIso.ofComponents (fun U => Equiv.toIso
        { toFun := fun (g : (Opens.toTopCat X).obj U.unop ⟶ TopCat.of k) => (g.hom : C(U.unop, k))
          invFun := fun g => TopCat.ofHom g
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) (fun _ => rfl))
      (TopCat.sheafToTop (X := X) (TopCat.of k)).property⟩

/-- The direct image `k_Z` on `ℝ` of the sheaf of locally constant functions on `Z`. -/
def lineSheaf (Z : Set ℝ) : TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Z ⟶ TopCat.of ℝ)).obj
    (locallyConstantSheaf k (TopCat.of Z))

variable {k}

/-- A section of `k_Z` over `V` as a function on `Z ∩ V`. -/
def lineValue (Z : Set ℝ) {V : Opens (TopCat.of ℝ)} (g : (lineSheaf k Z).obj.obj (op V))
    (z : {z : Z // (z : ℝ) ∈ V}) : k :=
  let _ : TopologicalSpace k := ⊥
  let g' : C(↥((Opens.map (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Z ⟶ TopCat.of ℝ)).obj V), k) := g
  g' z

/-- The constant section of `k_Z` over an open set. -/
def lineSection (Z : Set ℝ) (V : Opens (TopCat.of ℝ)) (a : k) : (lineSheaf k Z).obj.obj (op V) :=
  letI : TopologicalSpace k := ⊥
  ContinuousMap.const _ a

/-- A constant section restricts to the constant section. -/
theorem map_lineSection (Z : Set ℝ) {W V : Opens (TopCat.of ℝ)} (i : W ⟶ V) (a : k) :
    (lineSheaf k Z).obj.map i.op (lineSection Z V a) = lineSection Z W a :=
  rfl

/-- A constant section over an open set that misses `Z` is zero. -/
theorem lineSection_eq_zero (Z : Set ℝ) (V : Opens (TopCat.of ℝ)) (a : k)
    (h : ∀ z ∈ Z, z ∉ V) : lineSection Z V a = 0 := by
  let : TopologicalSpace k := ⊥
  exact ContinuousMap.ext fun z => absurd z.2 (h z.1.1 z.1.2)

/-- A constant section with nonzero value over an open set that meets `Z` is nonzero. -/
theorem lineSection_ne_zero (Z : Set ℝ) (V : Opens (TopCat.of ℝ)) {a : k} (ha : a ≠ 0) {z : ℝ}
    (hz : z ∈ Z) (hzV : z ∈ V) : lineSection Z V a ≠ 0 := by
  exact fun h => ha (congrArg (fun g => lineValue Z g ⟨⟨z, hz⟩, hzV⟩) h)

/-- Sections of `k_Z` over an interval are constant when `Z` is an interval. -/
theorem exists_eq_lineSection {Z : Set ℝ} (hZ : Z.OrdConnected) {V : Opens (TopCat.of ℝ)}
    (hV : (V : Set ℝ).OrdConnected) (g : (lineSheaf k Z).obj.obj (op V)) :
    ∃ a, g = lineSection Z V a := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let g' : C(↥((Opens.map (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Z ⟶ TopCat.of ℝ)).obj V), k) := g
  rcases isEmpty_or_nonempty ↥((Opens.map (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Z ⟶ TopCat.of ℝ)).obj V) with he | ⟨⟨z⟩⟩
  · exact ⟨0, ContinuousMap.ext fun z => he.elim z⟩
  · refine ⟨g' z, ContinuousMap.ext fun w => ?_⟩
    have hpre : PreconnectedSpace ↥((Opens.map (TopCat.ofHom
        ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Z ⟶ TopCat.of ℝ)).obj V) := by
      refine Subtype.preconnectedSpace (Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_)
      have : Subtype.val '' {z : Z | (z : ℝ) ∈ V} = Z ∩ V := by
        ext r
        exact ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩, fun ⟨hr, hrV⟩ => ⟨⟨r, hr⟩, hrV, rfl⟩⟩
      exact (congrArg IsPreconnected this).mpr (hZ.inter hV).isPreconnected
    exact PreconnectedSpace.constant hpre g'.continuous

/-- `k_Z` has surjective restrictions between intervals for an interval `Z`. -/
theorem isIntervalFlasque_lineSheaf {Z : Set ℝ} (hZ : Z.OrdConnected) :
    IsIntervalFlasque (lineSheaf k Z) := fun W V i hW _ g => by
  obtain ⟨a, rfl⟩ := exists_eq_lineSection hZ hW g
  exact ⟨lineSection Z V a, map_lineSection Z i a⟩

/-- Restriction of `k_Z` from an interval to a smaller open set meeting `Z` is injective; so it is
when the interval misses `Z`. -/
theorem injective_map_lineSheaf {Z : Set ℝ} (hZ : Z.OrdConnected) {W V : Opens (TopCat.of ℝ)}
    (i : W ⟶ V) (hV : (V : Set ℝ).OrdConnected)
    (h : (∃ z ∈ Z, z ∈ W) ∨ ∀ z ∈ Z, z ∉ V) :
    Function.Injective ((lineSheaf k Z).obj.map i.op) := by
  intro g₁ g₂ e
  obtain ⟨a, rfl⟩ := exists_eq_lineSection hZ hV g₁
  obtain ⟨b, rfl⟩ := exists_eq_lineSection hZ hV g₂
  rcases h with ⟨z, hz, hzW⟩ | h
  · rw [map_lineSection, map_lineSection] at e
    rw [show a = b from congrArg (fun g => lineValue Z g ⟨⟨z, hz⟩, hzW⟩) e]
  · rw [lineSection_eq_zero Z V a h, lineSection_eq_zero Z V b h]

end MicrolocalSheaf
