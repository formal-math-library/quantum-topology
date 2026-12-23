/-
Equivalence of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.Manifold.CollarUniqueCorners
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Equivalence of open-closed cobordisms

The equivalence is an equivalence relation. By the uniqueness of collars, a diffeomorphism which
commutes with the embeddings of the two ends can be corrected to one which carries collars to
collars near the ends.

## Main results

* `OpenClosedBordism.equivalence_equiv`: equivalence is an equivalence relation.
* `OpenClosedBordism.Equiv.exists_near`: equivalent cobordisms are diffeomorphic compatibly with
  the collars near the ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace OpenClosedBordism

variable {X Y : CompactOrientedCurve} {W W' W'' : OpenClosedBordism X Y}

/-- Every cobordism is equivalent to itself. -/
theorem Equiv.refl (W : OpenClosedBordism X Y) : W.Equiv W :=
  ⟨Diffeomorph.refl _ _ _, Orientation.preserves_diffeomorph_refl _, fun _ => rfl, fun _ => rfl⟩

/-- Equivalence is symmetric. -/
theorem Equiv.symm (h : W.Equiv W') : W'.Equiv W := by
  obtain ⟨ψ, ho, hi, hj⟩ := h
  exact ⟨ψ.symm, ho.diffeomorph_symm, fun x => (ψ.toEquiv.symm_apply_eq).2 (hi x).symm,
    fun y => (ψ.toEquiv.symm_apply_eq).2 (hj y).symm⟩

/-- Equivalence is transitive. -/
theorem Equiv.trans (h : W.Equiv W') (h' : W'.Equiv W'') : W.Equiv W'' := by
  obtain ⟨ψ, ho, hi, hj⟩ := h
  obtain ⟨ψ', ho', hi', hj'⟩ := h'
  exact ⟨ψ.trans ψ', ho.diffeomorph_trans ho',
    fun x => (congrArg ψ' (hi x)).trans (hi' x),
    fun y => (congrArg ψ' (hj y)).trans (hj' y)⟩

/-- Equivalence is an equivalence relation. -/
theorem equivalence_equiv (X Y : CompactOrientedCurve) :
    Equivalence (OpenClosedBordism.Equiv (X := X) (Y := Y)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- **Collars of an end are unique.** If two collars `c` and `c'` of a compact curve in a surface
with corners have the same end, then some orientation-preserving diffeomorphism carries the one to
the other near the end and fixes the points outside the image of the second. -/
theorem exists_diffeomorph_collar_eq {N : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    {c c' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    (hc : IsLocalDiffeomorph quarterPlane quarterPlane ∞ c) (hci : Injective c)
    (hc' : IsLocalDiffeomorph quarterPlane quarterPlane ∞ c') (hci' : Injective c')
    (h0 : ∀ x, c (halfLineMk 0, x) = c' (halfLineMk 0, x)) :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W.carrier) (ε : ℝ), 0 < ε ∧
      W.orientation.Preserves W.orientation Φ ∧ (∀ w, w ∉ range c' → Φ w = w) ∧
      ∀ p, halfLineCoord p.1 < ε → Φ (c p) = c' p := by
  obtain ⟨Γ, ε, R, hε, hnear, hfar, -⟩ := exists_collar_transition hc hci hc' hci' h0
    (B := (∅ : Set N.carrier)) one_pos fun p hp => absurd hp (notMem_empty _)
  have hfar' : ∀ q, R ≤ halfLineCoord q.1 → Γ.symm q = q := fun q hq => by
    conv_lhs => rw [← hfar q hq]
    exact Γ.symm_apply_apply q
  let Φ := collarConjDiffeomorph hc' hci' Γ.symm.contMDiff Γ.contMDiff hfar' hfar
    Γ.symm_apply_apply Γ.apply_symm_apply
  refine ⟨Φ, ε, hε, ?_, fun w hw => collarConj_of_notMem_range hw _, fun p hp => ?_⟩
  · exact Orientation.preserves_of_eq_id_off_collar W.orientation (n := ∞) (by simp)
      Φ.isLocalDiffeomorph hc'.contMDiff.continuous hci'
      fun w hw => collarConj_of_notMem_image hci' hfar' hw
  · show collarConj c' Γ.symm (c p) = c' p
    rw [← hnear p hp, collarConj_apply hci', Γ.symm_apply_apply]

/-- The two ends of a cobordism do not meet each other's collars. -/
theorem outEnd_notMem_range_inCollar (W : OpenClosedBordism X Y) (y : Y.carrier) :
    W.outEnd y ∉ range W.inCollar :=
  fun h => Set.disjoint_left.1 W.disjoint_range h ⟨_, W.outCollar_zero y⟩

/-- Equivalent cobordisms are related by an orientation-preserving diffeomorphism which carries
collars to collars near the ends. -/
theorem Equiv.exists_near (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧ ∃ ε : ℝ, 0 < ε ∧
        (∀ p, halfLineCoord p.1 < ε → ψ (W.inCollar p) = W'.inCollar p) ∧
        ∀ p, halfLineCoord p.1 < ε → ψ (W.outCollar p) = W'.outCollar p := by
  obtain ⟨ψ, ho, hi, hj⟩ := h
  obtain ⟨Φ, ε, hε, hΦo, hΦfix, hΦ⟩ := W'.exists_diffeomorph_collar_eq
    (c := ψ ∘ W.inCollar) (c' := W'.inCollar)
    (fun p => IsLocalDiffeomorphAt.comp quarterPlane W'.carrier
      (W.isLocalDiffeomorph_inCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_inCollar) W'.isLocalDiffeomorph_inCollar
    W'.injective_inCollar fun x => by
      simp only [Function.comp_apply, inCollar_zero, hi x]
  have hj' : ∀ y, (Φ ∘ ψ ∘ W.outCollar) (halfLineMk 0, y) = W'.outCollar (halfLineMk 0, y) :=
    fun y => by
      simp only [Function.comp_apply, outCollar_zero, hj y]
      exact hΦfix _ (W'.outEnd_notMem_range_inCollar y)
  obtain ⟨Φ', ε', hε', hΦo', hΦfix', hΦ'⟩ := W'.exists_diffeomorph_collar_eq
    (c := Φ ∘ ψ ∘ W.outCollar) (c' := W'.outCollar)
    (fun p => IsLocalDiffeomorphAt.comp quarterPlane W'.carrier
      (IsLocalDiffeomorphAt.comp quarterPlane W'.carrier
        (W.isLocalDiffeomorph_outCollar p) (ψ.isLocalDiffeomorph _)) (Φ.isLocalDiffeomorph _))
    (Φ.injective.comp (ψ.injective.comp W.injective_outCollar))
    W'.isLocalDiffeomorph_outCollar W'.injective_outCollar hj'
  refine ⟨ψ.trans (Φ.trans Φ'), ho.diffeomorph_trans (hΦo.diffeomorph_trans hΦo'),
    min ε ε', lt_min hε hε', fun p hp => ?_, fun p hp => hΦ' p (hp.trans_le (min_le_right _ _))⟩
  show Φ' (Φ (ψ (W.inCollar p))) = W'.inCollar p
  rw [show Φ (ψ (W.inCollar p)) = W'.inCollar p from hΦ p (hp.trans_le (min_le_left _ _))]
  exact hΦfix' _ fun h => Set.disjoint_left.1 W'.disjoint_range ⟨_, rfl⟩ h

/-- The two ends of a cobordism do not meet. -/
theorem inEnd_notMem_range_outCollar (W : OpenClosedBordism X Y) (x : X.carrier) :
    W.inEnd x ∉ range W.outCollar :=
  fun h => Set.disjoint_left.1 W.disjoint_range ⟨_, W.inCollar_zero x⟩ h

end OpenClosedBordism
