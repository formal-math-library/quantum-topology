/-
The Euler characteristic of the orientable surfaces of finite type.
-/
import Canon.Lemmas.Bordism.EulerGenus
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.TypeGenus

/-!
# The Euler characteristic of a surface of finite type

The Euler characteristic of singular homology of an orientable surface of genus `g` without
boundary and with `p` punctures is `2 - 2 g - p`.

There is a connected smooth bordism of genus `g` from the empty manifold to `p` circles
(`Surface.exists_bordism_tensorPow_genus`), whose Euler characteristic is `2 - 2 g - p`
(`BordismB.eulerCharacteristic_eq_and_eq_zero_of_connectedSpace`).  The interior of this bordism
is a surface of type `(g, 0, p)` (`Surface.IsOfType.interior`), it is homotopy equivalent to the
bordism (`Manifold.exists_homotopyEquiv_interior`), and the type determines the surface up to
homeomorphism (`Surface.nonempty_homeomorph_of_isOfType`).

## Main results

* `Surface.exists_bordism_tensorPow_genus`: a connected bordism of genus `g` from the empty
  manifold to `n` circles.
* `Surface.IsOfType.eulerCharacteristic_eq_of_punctured`: `χ(S) = 2 - 2 g - p` for `S` of type
  `(g, 0, p)`.
* `Surface.IsOfType.genus_eq_of_punctured`: two surfaces without boundary with the same number
  of punctures and the same Euler characteristic have the same genus.
* `Manifold.connectedSpace_of_connectedSpace_interior`: a compact manifold with connected interior
  is connected.
* `BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior`: a bordism whose
  interior is a surface of type `(g, 0, p)` is connected of genus `g` and has `p` boundary
  circles.
-/

universe u v

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory AlgebraicTopology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F] [T2Space F]
  [CompactSpace F]

/-- A compact Hausdorff manifold whose interior is connected is connected: every point is joined
by a path to a point of the interior. -/
theorem connectedSpace_of_connectedSpace_interior [ConnectedSpace (J.interior F)] :
    ConnectedSpace F := by
  obtain ⟨e, -, hpath⟩ := exists_homotopyEquiv_interior (J := J) (F := F)
  obtain ⟨y₀⟩ : Nonempty (J.interior F) := inferInstance
  have hpre : IsPreconnected (Set.univ : Set F) := by
    refine isPreconnected_of_forall (e y₀) fun x _ => ?_
    obtain ⟨y, ⟨q⟩⟩ := hpath x
    refine ⟨Set.range e ∪ Set.range q, Set.subset_univ _, Or.inl ⟨y₀, rfl⟩,
      Or.inr ⟨1, q.target⟩, ?_⟩
    exact (isPreconnected_range e.continuous).union (e y) ⟨y, rfl⟩ ⟨0, q.source⟩
      (isPreconnected_range q.continuous)
  exact { toPreconnectedSpace := ⟨hpre⟩, toNonempty := ⟨e y₀⟩ }

end Manifold

namespace Surface

open BordismB ClosedOrientedManifold

/-- For all `g` and `n` there is a connected smooth oriented bordism from the empty one-manifold
to the disjoint union of `n` circles whose component has genus `g`. -/
theorem exists_bordism_tensorPow_genus (g n : ℕ) :
    ∃ W : BordismB (ClosedOrientedManifold.empty 1) (BraidRep.tensorPow circle n),
      ConnectedSpace W.carrier ∧ ∀ c, genus W c = g := by
  obtain ⟨f, hf₁, hf₂⟩ := exists_hom_compCount_eq_one_genusSum_eq g n
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  rw [Hom.compCount_mk] at hf₁
  rw [Hom.genusSum_mk] at hf₂
  have hconn : ConnectedSpace W.carrier := connectedSpace_of_card_connectedComponents_eq_one W hf₁
  refine ⟨W, hconn, fun c => ?_⟩
  rw [← hf₂]
  exact (Fintype.sum_eq_single c fun c' hc' => (hc' (Subsingleton.elim _ _)).elim).symm

variable {S : Type u} [TopologicalSpace S] {g p : ℕ}

/-- **The Euler characteristic of a punctured surface.**  An orientable surface of genus `g`
without boundary and with `p` punctures has Euler characteristic `2 - 2 g - p`. -/
theorem IsOfType.eulerCharacteristic_eq_of_punctured (hS : IsOfType S g 0 p) :
    eulerCharacteristic S = 2 - 2 * g - p := by
  obtain ⟨W, hconn, hgenus⟩ := exists_bordism_tensorPow_genus g p
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have h0 : Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
    card_circles_unit
  have hW := isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk x)
  rw [hgenus, h0, card_circles_tensorPow_circle, Nat.zero_add] at hW
  have hint : IsOfType ((𝓡∂ 2).interior W.carrier) g 0 p := by
    have h := hW.interior (𝓡∂ 2) (by simp)
    rwa [Nat.add_zero] at h
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hS hint
  obtain ⟨k, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := W.carrier)
  rw [eulerCharacteristic_congr e, eulerCharacteristic_eq_of_homotopyEquiv k,
    (eulerCharacteristic_eq_and_eq_zero_of_connectedSpace W hgenus).1,
    card_circles_tensorPow_circle]

/-- Two orientable surfaces without boundary with the same number of punctures and the same
Euler characteristic have the same genus. -/
theorem IsOfType.genus_eq_of_punctured {S' : Type v} [TopologicalSpace S'] {g' : ℕ}
    (hS : IsOfType S g 0 p) (hS' : IsOfType S' g' 0 p)
    (h : eulerCharacteristic S = eulerCharacteristic S') : g = g' := by
  rw [hS.eulerCharacteristic_eq_of_punctured, hS'.eulerCharacteristic_eq_of_punctured] at h
  omega

/-- A punctured surface of negative Euler characteristic: `2 - 2 g - p < 0` in the integers
reads `2 < 2 g + p` in the natural numbers. -/
theorem IsOfType.two_lt_of_eulerCharacteristic_neg (hS : IsOfType S g 0 p)
    (h : eulerCharacteristic S < 0) : 2 < 2 * g + p := by
  rw [hS.eulerCharacteristic_eq_of_punctured] at h
  omega

end Surface

namespace BordismB

open ClosedOrientedManifold Surface

variable {S : Type u} [TopologicalSpace S] {g p : ℕ} {M N : ClosedOrientedManifold 1}

/-- **The compact piece of a punctured surface.**  Let `W` be a two-dimensional bordism whose
interior is homeomorphic to an orientable surface of genus `g` without boundary and with `p`
punctures.  Then `W` is connected, its component has genus `g`, and its two ends have `p` circles
in all. -/
theorem connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior (W : BordismB M N)
    (hS : IsOfType S g 0 p) (e : S ≃ₜ (𝓡∂ 2).interior W.carrier) :
    ConnectedSpace W.carrier ∧ (∀ c, genus W c = g) ∧
      Fintype.card (ConnectedComponents M.carrier) +
        Fintype.card (ConnectedComponents N.carrier) = p := by
  have hint : IsOfType ((𝓡∂ 2).interior W.carrier) g 0 p := hS.of_homeomorph e
  have := hint.connectedSpace
  have hconn : ConnectedSpace W.carrier :=
    Manifold.connectedSpace_of_connectedSpace_interior (𝓡∂ 2) W.carrier
  have key : ∀ c, genus W c = g ∧ Fintype.card (ConnectedComponents M.carrier) +
      Fintype.card (ConnectedComponents N.carrier) = p := fun c => by
    have h' := (isOfType_carrier_of_connectedSpace W c).interior (𝓡∂ 2) (by simp)
    have hg : genus W c = g := h'.genus_unique hint
    have hχ := h'.eulerCharacteristic_eq_of_punctured
    rw [hint.eulerCharacteristic_eq_of_punctured, hg] at hχ
    exact ⟨hg, by omega⟩
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  exact ⟨hconn, fun c => (key c).1, (key (ConnectedComponents.mk x)).2⟩

end BordismB
