/-
Elementary properties of the geometric intersection number.
-/
import Canon.Surface.Intersection
import Canon.Lemmas.Knot.AmbientIsotopic

/-!
# The geometric intersection number: first properties

Lemmas on `Surface.IsotopicWithCompactSupport`: it is an equivalence relation, it is carried
along homeomorphisms of the ambient space, it implies ambient isotopy, and on a compact space
it is ambient isotopy.

Lemmas on `Surface.geometricIntersection`: it is bounded by the number of common points of any
pair of isotopic copies, it is symmetric, it depends only on the isotopy classes of the two
sets, it vanishes as soon as one set can be moved off the other, it is carried along
homeomorphisms of the ambient space, and it is attained: by a pair of isotopic copies, and
already by an isotopic copy of the second set alone.
-/

namespace Surface

open Knot

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace IsotopicWithCompactSupport

/-- A jointly continuous family of homeomorphisms starting at the identity, all equal to the
identity outside one compact set, moves each set to a set isotopic to it with compact support. -/
theorem of_family (h : unitInterval → X ≃ₜ X)
    (hc : Continuous fun p : unitInterval × X => h p.1 p.2) (h0 : h 0 = Homeomorph.refl X)
    {S : Set X} (hS : IsCompact S) (hsupp : ∀ t, ∀ x ∉ S, h t x = x) (K : Set X) :
    IsotopicWithCompactSupport K (h 1 '' K) :=
  ⟨h, hc, h0, ⟨S, hS, hsupp⟩, rfl⟩

/-- Every set is isotopic to itself, by the constant isotopy. -/
theorem refl (K : Set X) : IsotopicWithCompactSupport K K :=
  ⟨fun _ => Homeomorph.refl X, continuous_snd, rfl, ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩,
    by simp⟩

/-- Isotopy with compact support is symmetric: run the isotopy backwards after undoing its last
stage. -/
theorem symm {K K' : Set X} (h : IsotopicWithCompactSupport K K') :
    IsotopicWithCompactSupport K' K := by
  obtain ⟨h, hc, h0, ⟨S, hS, hsupp⟩, h1⟩ := h
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ⟨S, hS, ?_⟩, ?_⟩
  · have : Continuous fun p : unitInterval × X => (unitInterval.symm p.1, (h 1).symm p.2) :=
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((h 1).symm.continuous.comp continuous_snd)
    exact hc.comp this
  · ext x
    simp
  · intro t x hx
    have hx1 : (h 1).symm x = x := by
      rw [Homeomorph.symm_apply_eq]
      exact (hsupp 1 x hx).symm
    simp [hx1, hsupp _ x hx]
  · rw [← h1]
    ext x
    simp [h0]

/-- Isotopy with compact support is transitive: compose the two isotopies stage by stage. -/
theorem trans {K K' K'' : Set X} (h : IsotopicWithCompactSupport K K')
    (h' : IsotopicWithCompactSupport K' K'') : IsotopicWithCompactSupport K K'' := by
  obtain ⟨h, hc, h0, ⟨S, hS, hsupp⟩, h1⟩ := h
  obtain ⟨k, kc, k0, ⟨T, hT, ksupp⟩, k1⟩ := h'
  refine ⟨fun t => (h t).trans (k t), ?_, ?_, ⟨S ∪ T, hS.union hT, ?_⟩, ?_⟩
  · have : Continuous fun p : unitInterval × X => (p.1, h p.1 p.2) := continuous_fst.prodMk hc
    exact kc.comp this
  · ext x
    simp [h0, k0]
  · intro t x hx
    have hxS : x ∉ S := fun hxS => hx (Or.inl hxS)
    have hxT : x ∉ T := fun hxT => hx (Or.inr hxT)
    simp [hsupp t x hxS, ksupp t x hxT]
  · rw [← k1, ← h1]
    ext x
    simp

/-- Isotopy with compact support is an equivalence relation on the subsets of a space. -/
theorem equivalence : Equivalence (IsotopicWithCompactSupport (X := X)) :=
  ⟨refl, symm, trans⟩

/-- A homeomorphism of ambient spaces carries sets isotopic with compact support to sets
isotopic with compact support. -/
theorem image {K K' : Set X} (h : IsotopicWithCompactSupport K K') (e : X ≃ₜ Y) :
    IsotopicWithCompactSupport (e '' K) (e '' K') := by
  obtain ⟨h, hc, h0, ⟨S, hS, hsupp⟩, h1⟩ := h
  refine ⟨fun t => (e.symm.trans (h t)).trans e, ?_, ?_,
    ⟨e '' S, hS.image e.continuous, ?_⟩, ?_⟩
  · have : Continuous fun p : unitInterval × Y => (p.1, e.symm p.2) :=
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
    exact e.continuous.comp (hc.comp this)
  · ext x
    simp [h0]
  · intro t y hy
    have hy' : e.symm y ∉ S := fun hyS => hy ⟨e.symm y, hyS, by simp⟩
    simp [hsupp t _ hy']
  · rw [← h1]
    ext x
    simp

/-- Sets isotopic with compact support are ambient isotopic. -/
theorem ambientIsotopic {K K' : Set X} (h : IsotopicWithCompactSupport K K') :
    AmbientIsotopic K K' := by
  obtain ⟨h, hc, h0, -, h1⟩ := h
  exact ⟨h, hc, h0, h1⟩

/-- On a compact space every ambient isotopy has compact support. -/
theorem of_ambientIsotopic [CompactSpace X] {K K' : Set X} (h : AmbientIsotopic K K') :
    IsotopicWithCompactSupport K K' := by
  obtain ⟨h, hc, h0, h1⟩ := h
  exact ⟨h, hc, h0, ⟨Set.univ, isCompact_univ, fun _ x hx => absurd (Set.mem_univ x) hx⟩, h1⟩

/-- On a compact space, isotopy with compact support is ambient isotopy. -/
theorem iff_ambientIsotopic [CompactSpace X] {K K' : Set X} :
    IsotopicWithCompactSupport K K' ↔ AmbientIsotopic K K' :=
  ⟨ambientIsotopic, of_ambientIsotopic⟩

/-- The final homeomorphism of an isotopy carries the first set onto the second. -/
theorem exists_homeomorph {K K' : Set X} (h : IsotopicWithCompactSupport K K') :
    ∃ f : X ≃ₜ X, f '' K = K' :=
  h.ambientIsotopic.exists_homeomorph

/-- Only the empty set is isotopic to the empty set. -/
theorem empty_left_iff {K : Set X} : IsotopicWithCompactSupport ∅ K ↔ K = ∅ :=
  ⟨fun h => AmbientIsotopic.empty_left_iff.1 h.ambientIsotopic, fun h => by subst h; exact refl ∅⟩

/-- Only the empty set is isotopic to the empty set. -/
theorem empty_right_iff {K : Set X} : IsotopicWithCompactSupport K ∅ ↔ K = ∅ :=
  ⟨fun h => AmbientIsotopic.empty_right_iff.1 h.ambientIsotopic, fun h => by subst h; exact refl ∅⟩

/-- Isotopic sets have the same number of points. -/
theorem encard_eq {K K' : Set X} (h : IsotopicWithCompactSupport K K') : K.encard = K'.encard :=
  h.ambientIsotopic.encard_eq

/-- Isotopy preserves compactness. -/
theorem isCompact {K K' : Set X} (h : IsotopicWithCompactSupport K K') (hK : IsCompact K) :
    IsCompact K' :=
  h.ambientIsotopic.isCompact hK

/-- Isotopy preserves closedness. -/
theorem isClosed {K K' : Set X} (h : IsotopicWithCompactSupport K K') (hK : IsClosed K) :
    IsClosed K' :=
  h.ambientIsotopic.isClosed hK

/-- Isotopic sets are homeomorphic. -/
theorem nonempty_homeomorph {K K' : Set X} (h : IsotopicWithCompactSupport K K') :
    Nonempty (K ≃ₜ K') :=
  h.ambientIsotopic.nonempty_homeomorph

end IsotopicWithCompactSupport

/-- The intersection number is at most the number of common points of any two isotopic copies. -/
theorem geometricIntersection_le_encard_inter {α α' β β' : Set X}
    (hα : IsotopicWithCompactSupport α α') (hβ : IsotopicWithCompactSupport β β') :
    geometricIntersection α β ≤ (α' ∩ β').encard :=
  iInf_le_of_le α' (iInf_le_of_le β' (iInf_le_of_le hα (iInf_le _ hβ)))

/-- The intersection number is at most the number of common points. -/
theorem geometricIntersection_le_encard_inter_self (α β : Set X) :
    geometricIntersection α β ≤ (α ∩ β).encard :=
  geometricIntersection_le_encard_inter (IsotopicWithCompactSupport.refl α)
    (IsotopicWithCompactSupport.refl β)

/-- A lower bound for the intersection number: a number of common points that no pair of
isotopic copies can avoid. -/
theorem le_geometricIntersection {α β : Set X} {n : ℕ∞}
    (h : ∀ α' β', IsotopicWithCompactSupport α α' → IsotopicWithCompactSupport β β' →
      n ≤ (α' ∩ β').encard) :
    n ≤ geometricIntersection α β :=
  le_iInf fun α' => le_iInf fun β' => le_iInf fun hα => le_iInf fun hβ => h α' β' hα hβ

/-- A lower bound for the intersection number: a number of common points that no pair of
ambient isotopic copies can avoid. -/
theorem le_geometricIntersection_of_ambientIsotopic {α β : Set X} {n : ℕ∞}
    (h : ∀ α' β', AmbientIsotopic α α' → AmbientIsotopic β β' → n ≤ (α' ∩ β').encard) :
    n ≤ geometricIntersection α β :=
  le_geometricIntersection fun α' β' hα hβ => h α' β' hα.ambientIsotopic hβ.ambientIsotopic

/-- On a compact space the intersection number is the least number of common points of
ambient isotopic copies of the two sets. -/
theorem geometricIntersection_eq_iInf_ambientIsotopic [CompactSpace X] (α β : Set X) :
    geometricIntersection α β =
      ⨅ (α' : Set X) (β' : Set X) (_ : AmbientIsotopic α α') (_ : AmbientIsotopic β β'),
        (α' ∩ β').encard := by
  apply le_antisymm
  · exact le_iInf fun α' => le_iInf fun β' => le_iInf fun hα => le_iInf fun hβ =>
      geometricIntersection_le_encard_inter (IsotopicWithCompactSupport.of_ambientIsotopic hα)
        (IsotopicWithCompactSupport.of_ambientIsotopic hβ)
  · exact le_geometricIntersection_of_ambientIsotopic fun α' β' hα hβ =>
      iInf_le_of_le α' (iInf_le_of_le β' (iInf_le_of_le hα (iInf_le _ hβ)))

/-- The intersection number is symmetric. -/
theorem geometricIntersection_comm (α β : Set X) :
    geometricIntersection α β = geometricIntersection β α := by
  apply le_antisymm
  · exact le_geometricIntersection fun β' α' hβ hα => by
      rw [Set.inter_comm]
      exact geometricIntersection_le_encard_inter hα hβ
  · exact le_geometricIntersection fun α' β' hα hβ => by
      rw [Set.inter_comm]
      exact geometricIntersection_le_encard_inter hβ hα

/-- The intersection number depends only on the isotopy class of the first set. -/
theorem geometricIntersection_congr_left {α α' : Set X} (h : IsotopicWithCompactSupport α α')
    (β : Set X) : geometricIntersection α β = geometricIntersection α' β := by
  apply le_antisymm
  · exact le_geometricIntersection fun α'' β' hα hβ =>
      geometricIntersection_le_encard_inter (h.trans hα) hβ
  · exact le_geometricIntersection fun α'' β' hα hβ =>
      geometricIntersection_le_encard_inter (h.symm.trans hα) hβ

/-- The intersection number depends only on the isotopy class of the second set. -/
theorem geometricIntersection_congr_right (α : Set X) {β β' : Set X}
    (h : IsotopicWithCompactSupport β β') :
    geometricIntersection α β = geometricIntersection α β' := by
  rw [geometricIntersection_comm α β, geometricIntersection_comm α β',
    geometricIntersection_congr_left h]

/-- If the first set can be moved off the second by an isotopy with compact support, the
intersection number vanishes. -/
theorem geometricIntersection_eq_zero_of_disjoint {α α' β : Set X}
    (h : IsotopicWithCompactSupport α α') (hd : Disjoint α' β) :
    geometricIntersection α β = 0 := by
  have := geometricIntersection_le_encard_inter h (IsotopicWithCompactSupport.refl β)
  rwa [hd.inter_eq, Set.encard_empty, nonpos_iff_eq_zero] at this

/-- Disjoint sets have intersection number zero. -/
theorem geometricIntersection_eq_zero_of_disjoint_self {α β : Set X} (hd : Disjoint α β) :
    geometricIntersection α β = 0 :=
  geometricIntersection_eq_zero_of_disjoint (IsotopicWithCompactSupport.refl α) hd

/-- The empty set has intersection number zero with every set. -/
@[simp]
theorem geometricIntersection_empty_left (β : Set X) : geometricIntersection ∅ β = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self (Set.empty_disjoint β)

/-- Every set has intersection number zero with the empty set. -/
@[simp]
theorem geometricIntersection_empty_right (α : Set X) : geometricIntersection α ∅ = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self (Set.disjoint_empty α)

/-- A homeomorphism of ambient spaces preserves intersection numbers. -/
theorem geometricIntersection_image (e : X ≃ₜ Y) (α β : Set X) :
    geometricIntersection (e '' α) (e '' β) = geometricIntersection α β := by
  apply le_antisymm
  · refine le_geometricIntersection fun α' β' hα hβ => ?_
    have h := geometricIntersection_le_encard_inter (hα.image e) (hβ.image e)
    rwa [← Set.image_inter e.injective, e.injective.encard_image] at h
  · refine le_geometricIntersection fun α' β' hα hβ => ?_
    have hα' := hα.image e.symm
    have hβ' := hβ.image e.symm
    have key : ∀ s : Set X, e.symm '' (e '' s) = s := fun s => by
      rw [← Set.image_comp]
      simp
    rw [key] at hα' hβ'
    have h := geometricIntersection_le_encard_inter hα' hβ'
    rwa [← Set.image_inter e.symm.injective, e.symm.injective.encard_image] at h

/-- The geometric intersection number is attained by a pair of isotopic copies. -/
theorem exists_encard_inter_eq_geometricIntersection (α β : Set X) :
    ∃ α' β', IsotopicWithCompactSupport α α' ∧ IsotopicWithCompactSupport β β' ∧
      (α' ∩ β').encard = geometricIntersection α β := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ α' β', IsotopicWithCompactSupport α α' → IsotopicWithCompactSupport β β' →
      geometricIntersection α β + 1 ≤ (α' ∩ β').encard := fun α' β' hα hβ =>
    Order.add_one_le_of_lt (lt_of_le_of_ne (geometricIntersection_le_encard_inter hα hβ)
      (Ne.symm (hcon α' β' hα hβ)))
  have h1 := le_geometricIntersection hlt
  have htop : geometricIntersection α β = ⊤ := by
    by_contra hne
    exact absurd h1 (not_le.2 (ENat.lt_add_one_iff hne |>.2 le_rfl))
  refine hcon α β (IsotopicWithCompactSupport.refl α) (IsotopicWithCompactSupport.refl β) ?_
  have h2 := geometricIntersection_le_encard_inter_self α β
  rw [htop, top_le_iff] at h2
  rw [h2, htop]

/-- The geometric intersection number is attained by an isotopic copy of the second set alone,
the first one staying in place. -/
theorem exists_isotopic_encard_inter_eq (α β : Set X) :
    ∃ β', IsotopicWithCompactSupport β β' ∧ (α ∩ β').encard = geometricIntersection α β := by
  obtain ⟨α', β', hα, hβ, hcard⟩ := exists_encard_inter_eq_geometricIntersection α β
  obtain ⟨h, hc, h0, hS, h1⟩ := hα
  have hback : IsotopicWithCompactSupport ((h 1).symm '' β') β' :=
    ⟨h, hc, h0, hS, by rw [← Set.image_comp, (h 1).self_comp_symm, Set.image_id]⟩
  refine ⟨(h 1).symm '' β', hβ.trans hback.symm, ?_⟩
  have e : α ∩ (h 1).symm '' β' = (h 1).symm '' (α' ∩ β') := by
    rw [Set.image_inter (h 1).symm.injective, ← h1, ← Set.image_comp, (h 1).symm_comp_self,
      Set.image_id]
  rw [e, (h 1).symm.injective.encard_image, hcard]

end Surface
