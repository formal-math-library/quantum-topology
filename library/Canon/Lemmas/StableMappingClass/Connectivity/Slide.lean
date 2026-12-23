/-
A criterion for slides of arcs to loops.
-/
import Canon.Lemmas.StableMappingClass.Connectivity.Bipartite

/-!
# Slides

Let the gaps `c₀` and `c₁` follow each other on the boundary.  An arc from `c₀` to `c₁` slides to
a loop at `c₀`, and the two cut off a triangle.  Sliding the arcs of a system one at a time, each
exchange across a triangle keeps the system from cutting a region, so nonseparating systems of
arcs correspond to nonseparating systems of loops with no sequential pair.

## Main definitions

* `ArcModel.IsArcBetween`: a single arc outside a system between two gaps.
* `ArcModel.SlideData`: the geometric facts about sliding, from which `IsSlide` follows.
-/

namespace StableMappingClass.Connectivity

open Finset
open scoped Classical

universe u

namespace ArcModel

open ArcData

variable (M : ArcModel.{u})

/-- The arc lies outside `ρ`, crosses none of it and goes from `c₀` to `c₁`. -/
def IsArcBetween (ρ : Finset M.Arc) (c₀ c₁ : M.Gap) (v : M.Arc) : Prop :=
  v ∉ ρ ∧ M.IsSystem (insert v ρ) ∧ M.Joins ρ {c₀} {c₁} v

/-- What sliding an end from `c₁` to the neighbouring gap `c₀` satisfies. -/
structure SlideData (ρ : Finset M.Arc) (c₀ c₁ : M.Gap) (φ : M.Arc → M.Arc)
    (key : M.Arc → M.Dart) : Prop where
  /-- An arc slides to a loop. -/
  isArcBetween : ∀ v, M.IsArcBetween ρ c₀ c₁ v → M.IsArcBetween ρ c₀ c₀ (φ v)
  /-- Different arcs slide to different loops. -/
  injOn : Set.InjOn φ {v | M.IsArcBetween ρ c₀ c₁ v}
  /-- Every loop that does not separate is slid from an arc. -/
  exists_eq : ∀ w, M.IsArcBetween ρ c₀ c₀ w → M.Stays ρ (insert w ρ) →
    ∃ v, M.IsArcBetween ρ c₀ c₁ v ∧ φ v = w
  /-- Arcs are disjoint when their loops are and form no sequential pair. -/
  compat_iff : ∀ u v, M.IsArcBetween ρ c₀ c₁ u → M.IsArcBetween ρ c₀ c₁ v → u ≠ v →
    (M.Compat u v ↔ M.Compat (φ u) (φ v) ∧ ¬M.InSeq (φ u) (φ v))
  /-- The key tells arcs apart. -/
  key_injOn : Set.InjOn key {v | M.IsArcBetween ρ c₀ c₁ v}
  /-- The arc slid first misses the other arcs. -/
  compat_of_key_lt : ∀ u v, M.IsArcBetween ρ c₀ c₁ u → M.IsArcBetween ρ c₀ c₁ v →
    M.Compat u v → key u < key v → M.Compat (φ v) u
  /-- An arc and its loop cut off a triangle. -/
  triangle : ∀ v, M.IsArcBetween ρ c₀ c₁ v → M.Compat v (φ v) ∧
    ∀ σ, M.IsSystem σ → ρ ⊆ σ → v ∈ σ → φ v ∈ σ → M.Separates σ v ∧ M.Separates σ (φ v) ∧
      ∃ d e, M.arc d = v ∧ M.arc e = φ v ∧ M.region σ (M.gapOf σ d) = M.region σ (M.gapOf σ e)

variable {M} {ρ X τ : Finset M.Arc} {c₀ c₁ : M.Gap} {v w : M.Arc} {φ : M.Arc → M.Arc}
  {key : M.Arc → M.Dart}

/-- Across a triangle one side may be exchanged for the other without cutting a region. -/
theorem stays_insert_of_triangle {d e : M.Dart} (hd : M.arc d ∉ X) (he : M.arc e ∉ X)
    (hne : M.arc d ≠ M.arc e) (hs : M.IsSystem (insert (M.arc e) (insert (M.arc d) X)))
    (hρ : ρ ⊆ X)
    (hT : M.region (insert (M.arc e) (insert (M.arc d) X))
        (M.gapOf (insert (M.arc e) (insert (M.arc d) X)) d) =
      M.region (insert (M.arc e) (insert (M.arc d) X))
        (M.gapOf (insert (M.arc e) (insert (M.arc d) X)) e))
    (hsep : M.Separates (insert (M.arc e) (insert (M.arc d) X)) (M.arc d))
    (hst : M.Stays ρ (insert (M.arc d) X)) : M.Stays ρ (insert (M.arc e) X) := by
  set A := insert (M.arc d) X with hA
  set σ := insert (M.arc e) A with hσ
  set B := insert (M.arc e) X with hB
  have hAσ : A ⊆ σ := subset_insert _ _
  have hBσ : B ⊆ σ := insert_subset_insert _ (subset_insert _ _)
  have hρA : ρ ⊆ A := hρ.trans (subset_insert _ _)
  have hρB : ρ ⊆ B := hρ.trans (subset_insert _ _)
  have heA : M.arc e ∉ A := by simp [A, he, hne.symm]
  have hdσ : M.arc d ∈ σ := mem_insert_of_mem (mem_insert_self _ _)
  have hdB : M.arc d ∉ B := by simp [B, hd, hne]
  rw [separates_iff hs hdσ] at hsep
  -- the other side of the first arc
  have hY : M.region A (M.proj A (M.gapAbove σ d)) = M.region A (M.gapOf A e) := by
    refine (hst (isGap_proj (isGap_gapAbove hdσ) hAσ) (isGap_proj (isGap_gapOf σ d) hAσ) ?_).trans
      ?_
    · rw [proj_proj hρA, proj_proj hρA, proj_gapAbove_of_notMem (hρA.trans hAσ)
        (fun h => hd (hρ h)), proj_gapOf (hρA.trans hAσ)]
    · have := M.proj_region hs hAσ (isGap_gapOf σ d) (isGap_gapOf σ e) hT
      rwa [proj_gapOf hAσ (d := e)] at this
  have hW : M.region σ (M.gapAbove σ d) = M.region σ (M.gapAbove σ e) := by
    rcases M.region_eq_or_eq heA hs (isGap_gapAbove hdσ) hY with h | h
    · exact absurd (hT.trans h.symm) hsep
    · exact h
  intro G' H' hG' hH' hGH
  obtain ⟨G, hG, rfl⟩ := exists_proj_eq hG' hBσ
  obtain ⟨H, hH, rfl⟩ := exists_proj_eq hH' hBσ
  rw [proj_proj hρB, proj_proj hρB] at hGH
  have hGA : M.region A (M.proj A G) = M.region A (M.proj A H) :=
    hst (isGap_proj hG hAσ) (isGap_proj hH hAσ) (by rwa [proj_proj hρA, proj_proj hρA])
  by_cases hc : M.region A (M.proj A G) = M.region A (M.gapOf A e)
  · have key : ∀ {K}, M.IsGap σ K → M.region A (M.proj A K) = M.region A (M.gapOf A e) →
        M.region B (M.proj B K) = M.region B (M.gapOf B d) := by
      intro K hK hKe
      rcases M.region_eq_or_eq heA hs hK hKe with h | h
      · have h' := M.proj_region hs hBσ hK (isGap_gapOf σ d) (h.trans hT.symm)
        rwa [proj_gapOf hBσ] at h'
      · have h' := M.proj_region hs hBσ hK (isGap_gapAbove hdσ) (h.trans hW.symm)
        rwa [proj_gapAbove_of_notMem hBσ hdB] at h'
    exact (key hG hc).trans (key hH (hGA ▸ hc)).symm
  · exact M.proj_region hs hBσ hG hH (M.region_eq_of_ne heA hs hG hH hGA hc)

/-- The slide data give a slide. -/
theorem SlideData.isSlide (h : M.SlideData ρ c₀ c₁ φ key) (hρ : M.IsSystem ρ) (hne : c₀ ≠ c₁) :
    M.IsSlide ρ c₀ c₁ φ := by
  have hvert : ∀ {D₀ D₁ : M.Gap} {σ : Finset M.Arc},
      σ ∈ M.allSystems ρ {D₀} {D₁} → ∀ v ∈ σ, M.IsArcBetween ρ D₀ D₁ v := fun hσ v hv =>
    ⟨disjoint_left.1 hσ.1 hv,
      hσ.2.1.mono (insert_subset (mem_union_right _ hv) subset_union_left), hσ.2.2 v hv⟩
  -- an arc is no loop
  have hloop : ∀ {u v}, M.IsArcBetween ρ c₀ c₁ u → M.IsArcBetween ρ c₀ c₁ v → φ u ≠ v := by
    intro u v hu hv e
    obtain ⟨-, -, hj⟩ := h.isArcBetween u hu
    obtain ⟨d, rfl, d₀, d₁⟩ := hv.2.2
    rw [e] at hj
    have := gapOf_eq_of_joins hj
    rw [mem_singleton] at d₁
    exact hne (this.2.symm.trans d₁)
  have hnot : ∀ {v}, M.IsArcBetween ρ c₀ c₁ v → φ v ∉ ρ := fun hv => (h.isArcBetween _ hv).1
  -- exchanging the arcs one at a time
  have exchange : ∀ A B : Finset M.Arc, (∀ v ∈ A, M.IsArcBetween ρ c₀ c₁ v) →
      (∀ v ∈ B, M.IsArcBetween ρ c₀ c₁ v) → (∀ v ∈ B, ∀ u ∈ A, key u < key v) →
      M.IsSystem (ρ ∪ A ∪ B.image φ) → M.IsSystem (ρ ∪ (A ∪ B).image φ) →
      (M.Stays ρ (ρ ∪ A ∪ B.image φ) ↔ M.Stays ρ (ρ ∪ (A ∪ B).image φ)) := by
    intro A
    induction A using Finset.strongInduction with
    | _ A ih =>
      intro B hA hB hlt hs hs'
      rcases A.eq_empty_or_nonempty with rfl | hne'
      · simp
      obtain ⟨v, hv, hmax⟩ := A.exists_max_image key hne'
      have hvV := hA v hv
      set X := ρ ∪ A.erase v ∪ B.image φ with hX
      have e₁ : ρ ∪ A ∪ B.image φ = insert v X := by
        rw [hX, ← insert_union, ← union_insert, insert_erase hv]
      have e₂ : ρ ∪ A.erase v ∪ (insert v B).image φ = insert (φ v) X := by
        rw [hX, image_insert, union_insert]
      have e₃ : A.erase v ∪ insert v B = A ∪ B := by
        rw [union_insert, ← insert_union, insert_erase hv]
      have hvX : v ∉ X := by
        simp only [X, mem_union, mem_erase, mem_image, not_or, not_exists, not_and]
        exact ⟨⟨hvV.1, fun h => absurd rfl h⟩, fun u hu e => hloop (hB u hu) hvV e⟩
      have hφX : φ v ∉ X := by
        simp only [X, mem_union, mem_image, not_or, not_exists, not_and]
        refine ⟨⟨hnot hvV, fun hm => hloop hvV (hA _ (mem_of_mem_erase hm)) rfl⟩, fun u hu e => ?_⟩
        exact lt_irrefl _ (h.injOn (hB u hu) hvV e ▸ hlt u hu v hv)
      have hsys : M.IsSystem (insert (φ v) (insert v X)) := by
        have hφ : ∀ b ∈ insert v X, M.Compat (φ v) b := by
          intro b hb
          rcases mem_insert.1 hb with rfl | hb
          · exact M.compat_symm _ _ (h.triangle b hvV).1
          rcases mem_union.1 hb with hb | hb
          · rcases mem_union.1 hb with hb | hb
            · exact (h.isArcBetween v hvV).2.1 _ (mem_insert_self _ _) _ (mem_insert_of_mem hb)
                fun e => hnot hvV (e ▸ hb)
            · have hbA := mem_of_mem_erase hb
              refine h.compat_of_key_lt b v (hA b hbA) hvV ?_
                (lt_of_le_of_ne (hmax b hbA) fun e => ?_)
              · exact hs b (mem_union_left _ (mem_union_right _ hbA)) v
                  (mem_union_left _ (mem_union_right _ hv)) (ne_of_mem_erase hb)
              · exact ne_of_mem_erase hb (h.key_injOn (hA b hbA) hvV e)
          · obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
            exact hs' _ (mem_union_right _ (mem_image_of_mem φ (mem_union_left _ hv))) _
              (mem_union_right _ (mem_image_of_mem φ (mem_union_right _ hu)))
              fun e => lt_irrefl _ (h.injOn (hB u hu) hvV e.symm ▸ hlt u hu v hv)
        intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
        · exact absurd rfl hab
        · exact hφ b hb
        · exact M.compat_symm _ _ (hφ a ha)
        · rw [← e₁] at ha hb
          exact hs a ha b hb hab
      have hρX : ρ ⊆ X := subset_union_left.trans subset_union_left
      obtain ⟨hsepv, hsepw, d, e, hd, he, hT⟩ := (h.triangle v hvV).2 _ hsys
        (hρX.trans ((subset_insert _ _).trans (subset_insert _ _)))
        (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)
      have hneq : M.arc d ≠ M.arc e := by rw [hd, he]; exact (hloop hvV hvV).symm
      have step : M.Stays ρ (insert v X) ↔ M.Stays ρ (insert (φ v) X) := by
        constructor
        · intro hst
          have := stays_insert_of_triangle (d := d) (e := e) (by rwa [hd]) (by rwa [he]) hneq
            (by rwa [hd, he]) hρX (by rw [hd, he]; exact hT) (by rw [hd, he]; exact hsepv)
            (by rwa [hd])
          rwa [he] at this
        · intro hst
          have := stays_insert_of_triangle (d := e) (e := d) (by rwa [he]) (by rwa [hd]) hneq.symm
            (by rwa [hd, he, Finset.insert_comm]) hρX
            (by rw [hd, he, Finset.insert_comm]; exact hT.symm)
            (by rw [hd, he, Finset.insert_comm]; exact hsepw) (by rwa [he])
          rwa [hd] at this
      rw [e₁, step, ← e₂, ← e₃]
      refine ih _ (erase_ssubset hv) (insert v B) (fun u hu => hA u (mem_of_mem_erase hu))
        (fun u hu => (mem_insert.1 hu).elim (fun e => e ▸ hvV) (hB u)) (fun u hu b hb => ?_) ?_ ?_
      · rcases mem_insert.1 hu with rfl | hu
        · exact lt_of_le_of_ne (hmax b (mem_of_mem_erase hb)) fun e => ne_of_mem_erase hb
            (h.key_injOn (hA b (mem_of_mem_erase hb)) hvV e)
        · exact hlt u hu b (mem_of_mem_erase hb)
      · rw [e₂]
        exact hsys.mono (insert_subset_insert _ (subset_insert _ _))
      · rw [e₃]
        exact hs'
  -- systems correspond
  have main : ∀ τ : Finset M.Arc, (∀ v ∈ τ, M.IsArcBetween ρ c₀ c₁ v) →
      (τ ∈ M.nonseparatingSystems ρ {c₀} {c₁} ↔ τ.image φ ∈ M.noSeqSystems ρ c₀) := by
    intro τ hτ
    have hmem : ∀ {w}, w ∈ τ.image φ → M.IsArcBetween ρ c₀ c₀ w := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      exact h.isArcBetween v (hτ v hv)
    have hd : Disjoint τ ρ := disjoint_left.2 fun v hv => (hτ v hv).1
    have hd' : Disjoint (τ.image φ) ρ := disjoint_left.2 fun w hw => (hmem hw).1
    have hiff : ∀ {s : Finset M.Arc}, (∀ v ∈ s, v ∉ ρ ∧ M.IsSystem (insert v ρ)) →
        (M.IsSystem (ρ ∪ s) ↔ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → M.Compat a b) := by
      intro s hs
      refine ⟨fun k a ha b hb => k a (mem_union_right _ ha) b (mem_union_right _ hb),
        fun k a ha b hb hab => ?_⟩
      rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
      · exact hρ a ha b hb hab
      · exact (hs b hb).2 a (mem_insert_of_mem ha) b (mem_insert_self _ _) hab
      · exact (hs a ha).2 a (mem_insert_self _ _) b (mem_insert_of_mem hb) hab
      · exact k a ha b hb hab
    have hsys : M.IsSystem (ρ ∪ τ) ↔ M.IsSystem (ρ ∪ τ.image φ) ∧
        ∀ a ∈ τ.image φ, ∀ b ∈ τ.image φ, ¬M.InSeq a b := by
      rw [hiff fun v hv => ⟨(hτ v hv).1, (hτ v hv).2.1⟩,
        hiff fun w hw => ⟨(hmem hw).1, (hmem hw).2.1⟩]
      simp only [forall_mem_image]
      constructor
      · refine fun k => ⟨fun a ha b hb hab => ?_, fun a ha b hb => ?_⟩
        · have : a ≠ b := fun e => hab (e ▸ rfl)
          exact ((h.compat_iff a b (hτ a ha) (hτ b hb) this).1 (k a ha b hb this)).1
        · rcases eq_or_ne a b with rfl | hab
          · exact fun e => e.ne rfl
          · exact ((h.compat_iff a b (hτ a ha) (hτ b hb) hab).1 (k a ha b hb hab)).2
      · exact fun ⟨k, k'⟩ a ha b hb hab => (h.compat_iff a b (hτ a ha) (hτ b hb) hab).2
          ⟨k ha hb fun e => hab (h.injOn (hτ a ha) (hτ b hb) e), k' ha hb⟩
    constructor
    · rintro ⟨⟨-, hs, -⟩, hst⟩
      obtain ⟨hs', hno⟩ := hsys.1 hs
      refine ⟨⟨⟨hd', hs', fun w hw => (hmem hw).2.2⟩, ?_⟩, hno⟩
      simpa using (exchange τ ∅ hτ (by simp) (by simp) (by simpa using hs) (by simpa using hs')).1
        (by simpa using hst)
    · rintro ⟨⟨⟨-, hs', -⟩, hst⟩, hno⟩
      have hs := hsys.2 ⟨hs', hno⟩
      refine ⟨⟨hd, hs, fun v hv => (hτ v hv).2.2⟩, ?_⟩
      simpa using (exchange τ ∅ hτ (by simp) (by simp) (by simpa using hs) (by simpa using hs')).2
        (by simpa using hst)
  refine ⟨fun u hu v hv => h.injOn (hvert hu.1 u (mem_singleton_self u))
    (hvert hv.1 v (mem_singleton_self v)), fun τ hτ => main τ fun v hv =>
      hvert (hτ v hv).1 v (mem_singleton_self v), fun w hw => ?_⟩
  have hw' := hvert hw.1.1 w (mem_singleton_self w)
  obtain ⟨v, hv, rfl⟩ := h.exists_eq w hw' (by
    have := hw.1.2
    rwa [union_comm, ← insert_eq] at this)
  refine ⟨v, (main {v} fun u hu => ?_).2 (by simpa using hw), rfl⟩
  rw [mem_singleton.1 hu]
  exact hv

end ArcModel

end StableMappingClass.Connectivity
