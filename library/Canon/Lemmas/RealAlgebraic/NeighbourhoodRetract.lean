/-
Neighbourhood retracts of Euclidean space.
-/
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Neighbourhood retracts

A subset `A` of a space `E` is a neighbourhood retract when some open set `U ⊇ A` retracts onto
it.  In a metric space that has the Tietze extension property, such as a finite-dimensional real
normed space, the union of two closed neighbourhood retracts whose intersection is a
neighbourhood retract is one (Borsuk's gluing theorem).

## Main definition

* `RealAlgebraic.IsNbhdRetract A`: some open neighbourhood of `A` retracts onto `A`.

## Main result

* `RealAlgebraic.IsNbhdRetract.union`: the gluing theorem.
-/

open Set Topology Metric

universe u

namespace RealAlgebraic

variable {E : Type u} [MetricSpace E]

/-- The set `A` is a **neighbourhood retract**: there are an open set `U ⊇ A` and a map
continuous on `U` that sends `U` into `A` and fixes `A`. -/
def IsNbhdRetract (A : Set E) : Prop :=
  ∃ U, IsOpen U ∧ A ⊆ U ∧ ∃ r : E → E, ContinuousOn r U ∧ MapsTo r U A ∧ EqOn r id A

/-- The empty set is a neighbourhood retract. -/
theorem isNbhdRetract_empty : IsNbhdRetract (∅ : Set E) :=
  ⟨∅, isOpen_empty, subset_rfl, id, continuousOn_id, mapsTo_empty _ _, eqOn_empty _ _⟩

/-- A set onto which the whole space retracts is a neighbourhood retract. -/
theorem isNbhdRetract_of_retraction {A : Set E} (r : E → E) (hr : Continuous r)
    (hm : ∀ x, r x ∈ A) (hid : EqOn r id A) : IsNbhdRetract A :=
  ⟨univ, isOpen_univ, subset_univ _, r, hr.continuousOn, fun x _ => hm x, hid⟩

/-- A map defined on a closed subset, with values in a neighbourhood retract, extends to a
neighbourhood of the closed subset with values in the retract. -/
theorem IsNbhdRetract.exists_extension [TietzeExtension.{u, u} E] {A F : Set E}
    (hA : IsNbhdRetract A) (hF : IsClosed F) {g : E → E} (hg : ContinuousOn g F)
    (hgA : MapsTo g F A) :
    ∃ U, IsOpen U ∧ F ⊆ U ∧ ∃ h : E → E, ContinuousOn h U ∧ MapsTo h U A ∧ EqOn h g F := by
  obtain ⟨V, hV, hAV, r, hr, hrm, hrid⟩ := hA
  obtain ⟨G, hG⟩ :=
    ContinuousMap.exists_restrict_eq hF ⟨F.domRestrict g, hg.domRestrict⟩
  have hGg : EqOn G g F := fun x hx => DFunLike.congr_fun hG (⟨x, hx⟩ : F)
  refine ⟨G ⁻¹' V, hV.preimage G.continuous, fun x hx => ?_, r ∘ G,
    hr.comp G.continuous.continuousOn fun x hx => hx, fun x hx => hrm hx, fun x hx => ?_⟩
  · show G x ∈ V
    rw [hGg hx]
    exact hAV (hgA hx)
  · show r (G x) = g x
    rw [hGg hx]
    exact hrid (hgA hx)

/-- **Gluing of neighbourhood retracts.**  The union of two closed neighbourhood retracts whose
intersection is a neighbourhood retract is a neighbourhood retract. -/
theorem IsNbhdRetract.union [TietzeExtension.{u, u} E] {A B : Set E} (hA : IsClosed A)
    (hB : IsClosed B) (hrA : IsNbhdRetract A) (hrB : IsNbhdRetract B)
    (hrC : IsNbhdRetract (A ∩ B)) : IsNbhdRetract (A ∪ B) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rwa [empty_union]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · rwa [union_empty]
  obtain ⟨W, hW, hCW, r₀, hr₀, hr₀m, hr₀id⟩ := hrC
  obtain ⟨V, hV, hCV, hVW⟩ := normal_exists_closure_subset (hA.inter hB) hW hCW
  set N := closure V with hN
  set EA := {x | infDist x A ≤ infDist x B} with hEA
  set EB := {x | infDist x B ≤ infDist x A} with hEB
  have hEAc : IsClosed EA := isClosed_le (continuous_infDist_pt A) (continuous_infDist_pt B)
  have hEBc : IsClosed EB := isClosed_le (continuous_infDist_pt B) (continuous_infDist_pt A)
  have hAEA : A ⊆ EA := fun x hx => by
    rw [hEA, mem_ofPred_eq, infDist_zero_of_mem hx]
    exact infDist_nonneg
  have hBEB : B ⊆ EB := fun x hx => by
    rw [hEB, mem_ofPred_eq, infDist_zero_of_mem hx]
    exact infDist_nonneg
  have hAB : A ∩ EB ⊆ B := fun x hx => by
    rw [hB.mem_iff_infDist_zero hBne]
    exact le_antisymm ((mem_ofPred.1 hx.2).trans (infDist_zero_of_mem hx.1).le) infDist_nonneg
  have hBA : B ∩ EA ⊆ A := fun x hx => by
    rw [hA.mem_iff_infDist_zero hAne]
    exact le_antisymm ((mem_ofPred.1 hx.2).trans (infDist_zero_of_mem hx.1).le) infDist_nonneg
  set F0 := (EA ∩ EB) ∩ N with hF0
  have hF0c : IsClosed F0 := (hEAc.inter hEBc).inter isClosed_closure
  have hgluing : ∀ S : Set E, IsClosed S → A ∩ B ⊆ S → S ∩ F0 ⊆ A ∩ B →
      ∃ g : E → E, ContinuousOn g (S ∪ F0) ∧ EqOn g id S ∧ EqOn g r₀ F0 := by
    intro S hS hCS hSF
    refine ⟨fun x => if x ∈ S then x else r₀ x, ?_, fun x hx => if_pos hx, fun x hx => ?_⟩
    · refine (continuousOn_id.congr (s := S) fun x hx => if_pos hx).union_of_isClosed
        ((hr₀.mono fun x hx => hVW hx.2).congr (s := F0) fun x hx => ?_) hS hF0c
      by_cases h : x ∈ S
      · rw [if_pos h]
        exact (hr₀id (hSF ⟨h, hx⟩)).symm
      · rw [if_neg h]
    · dsimp only
      by_cases h : x ∈ S
      · rw [if_pos h]
        exact (hr₀id (hSF ⟨h, hx⟩)).symm
      · rw [if_neg h]
  obtain ⟨gA, hgA, hgA1, hgA2⟩ := hgluing A hA inter_subset_left
    fun x hx => ⟨hx.1, hAB ⟨hx.1, hx.2.1.2⟩⟩
  obtain ⟨gB, hgB, hgB1, hgB2⟩ := hgluing B hB inter_subset_right
    fun x hx => ⟨hBA ⟨hx.1, hx.2.1.1⟩, hx.1⟩
  have hmA : MapsTo gA (A ∪ F0) A := fun x hx => by
    rcases hx with hx | hx
    · rw [hgA1 hx]; exact hx
    · rw [hgA2 hx]; exact (hr₀m (hVW hx.2)).1
  have hmB : MapsTo gB (B ∪ F0) B := fun x hx => by
    rcases hx with hx | hx
    · rw [hgB1 hx]; exact hx
    · rw [hgB2 hx]; exact (hr₀m (hVW hx.2)).2
  obtain ⟨UA, hUA, hFUA, fA, hfA, hfAm, hfAe⟩ := hrA.exists_extension (hA.union hF0c) hgA hmA
  obtain ⟨UB, hUB, hFUB, fB, hfB, hfBm, hfBe⟩ := hrB.exists_extension (hB.union hF0c) hgB hmB
  set U := ((EA \ UA) ∪ (EB \ UB) ∪ ((EA ∩ EB) \ V))ᶜ with hU
  have hUA' : U ∩ EA ⊆ UA := fun x hx => by
    by_contra h
    exact hx.1 (Or.inl (Or.inl ⟨hx.2, h⟩))
  have hUB' : U ∩ EB ⊆ UB := fun x hx => by
    by_contra h
    exact hx.1 (Or.inl (Or.inr ⟨hx.2, h⟩))
  have hU0 : U ∩ (EA ∩ EB) ⊆ F0 := fun x hx => by
    refine ⟨hx.2, subset_closure ?_⟩
    by_contra h
    exact hx.1 (Or.inr ⟨hx.2, h⟩)
  have hoverlap : ∀ x ∈ U ∩ (EA ∩ EB), fA x = fB x := fun x hx => by
    rw [hfAe (Or.inr (hU0 hx)), hfBe (Or.inr (hU0 hx)), hgA2 (hU0 hx), hgB2 (hU0 hx)]
  have hUo : IsOpen U :=
    (((hEAc.sdiff hUA).union (hEBc.sdiff hUB)).union ((hEAc.inter hEBc).sdiff hV)).isOpen_compl
  refine ⟨U, hUo, ?_, fun x => if x ∈ EA then fA x else fB x, ?_, ?_, ?_⟩
  · intro x hx hmem
    rcases hmem with (⟨hxE, hxn⟩ | ⟨hxE, hxn⟩) | ⟨hxE, hxn⟩
    · rcases hx with hx | hx
      · exact hxn (hFUA (Or.inl hx))
      · exact hxn (hFUA (Or.inl (hBA ⟨hx, hxE⟩)))
    · rcases hx with hx | hx
      · exact hxn (hFUB (Or.inl (hAB ⟨hx, hxE⟩)))
      · exact hxn (hFUB (Or.inl hx))
    · rcases hx with hx | hx
      · exact hxn (hCV ⟨hx, hAB ⟨hx, hxE.2⟩⟩)
      · exact hxn (hCV ⟨hBA ⟨hx, hxE.1⟩, hx⟩)
  · intro x hx
    have hcov : U ∩ EA ∪ U ∩ EB = U := by
      rw [← inter_union_distrib_left, inter_eq_left]
      exact fun y _ => le_total (infDist y A) (infDist y B)
    have h1 : ContinuousWithinAt (fun x => if x ∈ EA then fA x else fB x) (U ∩ EA) x := by
      by_cases h : x ∈ EA
      · exact ((hfA.mono hUA') x ⟨hx, h⟩).congr (fun y hy => if_pos hy.2) (if_pos h)
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (hEAc.closure_subset (closure_mono inter_subset_right hc))
    have h2 : ContinuousWithinAt (fun x => if x ∈ EA then fA x else fB x) (U ∩ EB) x := by
      by_cases h : x ∈ EB
      · refine ((hfB.mono hUB') x ⟨hx, h⟩).congr (fun y hy => ?_) ?_
        · by_cases hy' : y ∈ EA
          · rw [if_pos hy', hoverlap y ⟨hy.1, hy', hy.2⟩]
          · rw [if_neg hy']
        · by_cases hy' : x ∈ EA
          · rw [if_pos hy', hoverlap x ⟨hx, hy', h⟩]
          · rw [if_neg hy']
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (hEBc.closure_subset (closure_mono inter_subset_right hc))
    have h3 := h1.union h2
    rwa [hcov] at h3
  · intro x hx
    dsimp only
    by_cases h : x ∈ EA
    · rw [if_pos h]
      exact Or.inl (hfAm (hUA' ⟨hx, h⟩))
    · rw [if_neg h]
      exact Or.inr (hfBm (hUB' ⟨hx, (le_total (infDist x A) (infDist x B)).resolve_left h⟩))
  · intro x hx
    dsimp only
    rcases hx with hx | hx
    · rw [if_pos (hAEA hx), hfAe (Or.inl hx)]
      exact hgA1 hx
    · by_cases h : x ∈ EA
      · rw [if_pos h, hfAe (Or.inl (hBA ⟨hx, h⟩))]
        exact hgA1 (hBA ⟨hx, h⟩)
      · rw [if_neg h, hfBe (Or.inl hx)]
        exact hgB1 hx

end RealAlgebraic
