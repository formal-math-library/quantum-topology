/-
The Euler characteristic of a surface glued from two surfaces along their boundaries.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing

/-!
# Surfaces glued along their boundaries

A compact space that is the union of two closed surfaces meeting in whole boundary circles of each
has the sum of their Euler characteristics: collars on both sides make a seam, and a seam of
circles has Euler characteristic zero.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.hasEulerChar_isClopen_manifoldBoundary`
* `Canon.exists_seam_of_boundaries`
* `Canon.HasEulerChar.union_of_boundaries`
-/

open Set Function Topology

namespace Canon

/-- A clopen part of the boundary of a compact surface has Euler characteristic zero. -/
theorem IsTopologicalManifoldWithBoundary.hasEulerChar_isClopen_manifoldBoundary {S : Type}
    [TopologicalSpace S] [CompactSpace S] (h : IsTopologicalManifoldWithBoundary 2 S)
    {T : Set (manifoldBoundary 2 S)} (hT : IsClopen T) : HasEulerChar T 0 := by
  classical
  obtain ⟨hfin, hc⟩ := h.boundary_circles
  let _ := Fintype.ofFinite (ConnectedComponents (manifoldBoundary 2 S))
  let A : ConnectedComponents (manifoldBoundary 2 S) → Set (manifoldBoundary 2 S) := fun C =>
    ConnectedComponents.mk ⁻¹' {C}
  have hA : ∀ x, A (ConnectedComponents.mk x) = connectedComponent x := fun x =>
    connectedComponents_preimage_singleton
  have hsum := HasEulerChar.iUnion_sum A
    (fun C => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
      rw [hA]
      exact (hc x).1.2)
    (Finset.univ.filter fun C => A C ⊆ T)
    (fun C _ D _ hne => Disjoint.preimage _ (disjoint_singleton.2 hne)) (fun _ => (0 : ℤ))
    fun C _ => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
      rw [hA]
      exact hasEulerChar_circle.of_homeomorph (hc x).2.some.symm
  rw [Finset.sum_const_zero] at hsum
  refine hsum.of_homeomorph (Homeomorph.setCongr (Subset.antisymm
    (iUnion₂_subset fun C hC => (Finset.mem_filter.1 hC).2) fun x hx =>
      mem_iUnion₂.2 ⟨ConnectedComponents.mk x, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hA x).trans_subset (hT.connectedComponent_subset hx)⟩, rfl⟩))

variable {Y : Type} [TopologicalSpace Y]

/-- Two closed surfaces meeting in whole circles of the boundary of each give a seam along their
intersection. -/
theorem exists_seam_of_boundaries [CompactSpace Y] {A C : Set Y} (hA : IsClosed A)
    (hC : IsClosed C) (hcover : A ∪ C = univ) (hAm : IsTopologicalManifoldWithBoundary 2 A)
    (hCm : IsTopologicalManifoldWithBoundary 2 C)
    (hAb : Subtype.val ⁻¹' C ⊆ manifoldBoundary 2 A)
    (hCb : Subtype.val ⁻¹' A ⊆ manifoldBoundary 2 C)
    (hAo : IsOpen (Subtype.val ⁻¹' (Subtype.val ⁻¹' C : Set A) : Set (manifoldBoundary 2 A)))
    (hCo : IsOpen (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set C) : Set (manifoldBoundary 2 C))) :
    ∃ e : ↥(A ∩ C) × ℝ → Y, IsOpenEmbedding e ∧ (∀ p, e p ∈ A ↔ p.2 ≤ 0) ∧
      (∀ p, e p ∈ C ↔ 0 ≤ p.2) ∧ ∀ z, e (z, 0) = z := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  obtain ⟨UA₁, cA₁, hUAo, hUA, hcA₁, hcA0₁, hcA₁', -⟩ := hAm.exists_collar (isCompact_univ (X := A))
  obtain ⟨UC₁, cC₁, hUCo, hUC, hcC₁, hcC0₁, hcC₁', -⟩ := hCm.exists_collar (isCompact_univ (X := C))
  -- the collars over the common part
  let UA : Set UA₁ := {u | (u.1.1.1 : Y) ∈ C}
  let UC : Set UC₁ := {u | (u.1.1.1 : Y) ∈ A}
  have hUA' : IsOpen UA := hAo.preimage continuous_subtype_val
  have hUC' : IsOpen UC := hCo.preimage continuous_subtype_val
  let cA : UA × Ico (0 : ℝ) 1 → A := cA₁ ∘ Prod.map Subtype.val id
  let cC : UC × Ico (0 : ℝ) 1 → C := cC₁ ∘ Prod.map Subtype.val id
  have hcA : IsOpenEmbedding cA :=
    hcA₁.comp (hUA'.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  have hcC : IsOpenEmbedding cC :=
    hcC₁.comp (hUC'.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  have hcA0 : ∀ u : UA, cA (u, ⟨0, by simp⟩) = u.1.1.1 := fun u => hcA0₁ u.1
  have hcC0 : ∀ u : UC, cC (u, ⟨0, by simp⟩) = u.1.1.1 := fun u => hcC0₁ u.1
  let zA : C(↥(A ∩ C), UA) := ⟨fun z => ⟨⟨⟨⟨z, z.2.1⟩, hAb z.2.2⟩, hUA _ trivial⟩, z.2.2⟩, by fun_prop⟩
  let zC : C(↥(A ∩ C), UC) := ⟨fun z => ⟨⟨⟨⟨z, z.2.2⟩, hCb z.2.1⟩, hUC _ trivial⟩, z.2.1⟩, by fun_prop⟩
  let wA : C(UA, ↥(A ∩ C)) := ⟨fun u => ⟨u.1.1.1.1, u.1.1.1.2, u.2⟩, by fun_prop⟩
  let wC : C(UC, ↥(A ∩ C)) := ⟨fun u => ⟨u.1.1.1.1, u.2, u.1.1.1.2⟩, by fun_prop⟩
  -- the height along a collar and its inverse
  let s : ℝ → Ico (0 : ℝ) 1 := fun t => ⟨|t| / (1 + |t|), by positivity,
    (div_lt_one (by positivity)).2 (by linarith)⟩
  have hs : Continuous s :=
    (continuous_abs.div (by fun_prop) fun t => by positivity).subtype_mk _
  let σ : Ico (0 : ℝ) 1 → ℝ := fun r => r / (1 - r)
  have hσ : Continuous σ := continuous_subtype_val.div (by fun_prop) fun r => by
    have := r.2.2; linarith
  have hσ0 : ∀ r, 0 ≤ σ r := fun r => div_nonneg r.2.1 (by have := r.2.2; linarith)
  have hσs : ∀ t, σ (s t) = |t| := fun t => by
    have := abs_nonneg t
    simp only [σ, s]
    field_simp
    ring
  have hsσ : ∀ r t, |t| = σ r → s t = r := fun r t h => Subtype.ext <| by
    have := r.2.2
    simp only [s, h, σ]
    field_simp
    ring
  have hs0 : s 0 = ⟨0, by simp⟩ := Subtype.ext (by simp [s])
  classical
  let e : ↥(A ∩ C) × ℝ → Y := fun p =>
    if p.2 ≤ 0 then (cA (zA p.1, s p.2) : Y) else cC (zC p.1, s p.2)
  have hAmem : ∀ (u : UA) r, ((cA (u, r) : A) : Y) ∈ C → (r : ℝ) = 0 := fun u r h =>
    hcA₁' (u.1, r) (hAb h)
  have hCmem : ∀ (u : UC) r, ((cC (u, r) : C) : Y) ∈ A → (r : ℝ) = 0 := fun u r h =>
    hcC₁' (u.1, r) (hCb h)
  have hpos : ∀ {t : ℝ}, t ≠ 0 → ((s t : ℝ) ≠ 0) := fun {t} ht =>
    (div_pos (abs_pos.2 ht) (by positivity)).ne'
  have heA : ∀ p, e p ∈ A ↔ p.2 ≤ 0 := fun p => by
    by_cases h : p.2 ≤ 0
    · simp [e, if_pos h, h]
    · simp only [e, if_neg h, h, iff_false]
      exact fun hm => hpos (fun h0 => h h0.le) (hCmem _ _ hm)
  have heC : ∀ p, e p ∈ C ↔ 0 ≤ p.2 := fun p => by
    rcases lt_trichotomy p.2 0 with h | h | h
    · simp only [e, if_pos h.le, h.not_ge, iff_false]
      exact fun hm => hpos h.ne (hAmem _ _ hm)
    · simp only [e, h, le_refl, if_true, iff_true]
      rw [hs0, hcA0]
      exact p.1.2.2
    · simp [e, if_neg h.not_ge, h.le]
  have hec : Continuous e := by
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun p (hp : p.2 = 0) => ?_
    · exact continuous_subtype_val.comp (hcA.continuous.comp
        ((zA.continuous.comp continuous_fst).prodMk (hs.comp continuous_snd)))
    · exact continuous_subtype_val.comp (hcC.continuous.comp
        ((zC.continuous.comp continuous_fst).prodMk (hs.comp continuous_snd)))
    · rw [hp, hs0, hcA0, hcC0]
      rfl
  have hinj : Injective e := fun p q h => by
    have h1 : p.2 ≤ 0 ↔ q.2 ≤ 0 := by rw [← heA, ← heA, h]
    by_cases hp : p.2 ≤ 0
    · simp only [e, if_pos hp, if_pos (h1.1 hp)] at h
      have h2 := hcA.injective (Subtype.ext h)
      refine Prod.ext (Subtype.ext (congrArg (fun v => (v.1.1.1.1 : Y)) h2)) ?_
      have h3 := congrArg (fun v => σ v.2) h2
      simp only [hσs, abs_of_nonpos hp, abs_of_nonpos (h1.1 hp)] at h3
      linarith
    · simp only [e, if_neg hp, if_neg (hp ∘ h1.2)] at h
      have h2 := hcC.injective (Subtype.ext h)
      refine Prod.ext (Subtype.ext (congrArg (fun v => (v.1.1.1.1 : Y)) h2)) ?_
      have h3 := congrArg (fun v => σ v.2) h2
      simp only [hσs, abs_of_pos (not_le.1 hp), abs_of_pos (not_le.1 (hp ∘ h1.2))] at h3
      linarith
  refine ⟨e, .of_continuous_injective_isOpenMap hec hinj fun U hU => ?_, heA, heC, fun z => ?_⟩
  · -- the image is open in each piece
    let VA : Set (UA × Ico (0 : ℝ) 1) := (fun q => (wA q.1, -σ q.2)) ⁻¹' U
    let VC : Set (UC × Ico (0 : ℝ) 1) := (fun q => (wC q.1, σ q.2)) ⁻¹' U
    have hVA : cA '' VA = Subtype.val ⁻¹' (e '' U) := by
      ext a
      constructor
      · rintro ⟨⟨u, r⟩, hq, rfl⟩
        refine ⟨_, hq, ?_⟩
        simp only [e, neg_nonpos, hσ0, if_true]
        rw [hsσ r _ (by rw [abs_neg, abs_of_nonneg (hσ0 r)])]
        rfl
      · rintro ⟨⟨z, t⟩, hp, hpa⟩
        have ht : t ≤ 0 := (heA (z, t)).1 (hpa ▸ a.2)
        refine ⟨(zA z, s t), ?_, Subtype.ext ?_⟩
        · show (wA (zA z), -σ (s t)) ∈ U
          rwa [hσs, abs_of_nonpos ht, neg_neg]
        · rw [← hpa]
          exact (if_pos ht).symm
    have hVC : cC '' VC = Subtype.val ⁻¹' (e '' U) := by
      ext a
      constructor
      · rintro ⟨⟨u, r⟩, hq, rfl⟩
        refine ⟨_, hq, ?_⟩
        by_cases hr : σ r ≤ 0
        · have h0 : σ r = 0 := le_antisymm hr (hσ0 r)
          obtain rfl : r = ⟨0, by simp⟩ := by
            rw [← hsσ r 0 (by rw [abs_zero, h0]), hs0]
          simp only [e, h0, le_refl, if_true]
          rw [hs0, hcA0, hcC0]
          rfl
        · simp only [e, hr, if_false]
          rw [hsσ r _ (abs_of_nonneg (hσ0 r))]
          rfl
      · rintro ⟨⟨z, t⟩, hp, hpa⟩
        have ht : 0 ≤ t := (heC (z, t)).1 (hpa ▸ a.2)
        refine ⟨(zC z, s t), ?_, Subtype.ext ?_⟩
        · show (wC (zC z), σ (s t)) ∈ U
          rwa [hσs, abs_of_nonneg ht]
        · rw [← hpa]
          rcases ht.lt_or_eq with h | rfl
          · exact (if_neg h.not_ge).symm
          · simp only [e, le_refl, if_true]
            rw [hs0, hcA0, hcC0]
            rfl
    have hoA : IsOpen (Subtype.val ⁻¹' (e '' U) : Set A) :=
      hVA ▸ hcA.isOpenMap _ (hU.preimage (by fun_prop))
    have hoC : IsOpen (Subtype.val ⁻¹' (e '' U) : Set C) :=
      hVC ▸ hcC.isOpenMap _ (hU.preimage (by fun_prop))
    rw [← isClosed_compl_iff, show (e '' U)ᶜ = Subtype.val '' (Subtype.val ⁻¹' (e '' U) : Set A)ᶜ ∪
      Subtype.val '' (Subtype.val ⁻¹' (e '' U) : Set C)ᶜ from Set.ext fun y => by
        have hy : y ∈ A ∪ C := hcover ▸ mem_univ y
        simp only [mem_compl_iff, mem_union, mem_image, mem_preimage, Subtype.exists, exists_and_left,
          exists_prop, exists_eq_right_right] at hy ⊢
        exact ⟨fun h => hy.imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩]
    exact (hA.isClosedEmbedding_subtypeVal.isClosedMap _ hoA.isClosed_compl).union
      (hC.isClosedEmbedding_subtypeVal.isClosedMap _ hoC.isClosed_compl)
  · simp only [e, le_refl, if_true]
    rw [hs0, hcA0]
    rfl

/-- **Surfaces glued along their boundaries.**  The Euler characteristic of two compact surfaces
meeting in whole circles of the boundary of each is the sum of theirs. -/
theorem HasEulerChar.union_of_boundaries [CompactSpace Y] {A C : Set Y} (hA : IsClosed A)
    (hC : IsClosed C) (hcover : A ∪ C = univ) (hAm : IsTopologicalManifoldWithBoundary 2 A)
    (hCm : IsTopologicalManifoldWithBoundary 2 C)
    (hAb : Subtype.val ⁻¹' C ⊆ manifoldBoundary 2 A)
    (hCb : Subtype.val ⁻¹' A ⊆ manifoldBoundary 2 C)
    (hAo : IsOpen (Subtype.val ⁻¹' (Subtype.val ⁻¹' C : Set A) : Set (manifoldBoundary 2 A)))
    (hCo : IsOpen (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set C) : Set (manifoldBoundary 2 C))) {a c : ℤ} (ha : HasEulerChar A a)
    (hc : HasEulerChar C c) : HasEulerChar Y (a + c) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨e, he, heA, heC, he0⟩ := exists_seam_of_boundaries hA hC hcover hAm hCm hAb hCb hAo hCo
  have hz : HasEulerChar ↥(A ∩ C) 0 :=
    (hAm.hasEulerChar_isClopen_manifoldBoundary (T := Subtype.val ⁻¹' (Subtype.val ⁻¹' C))
      ⟨(hC.preimage continuous_subtype_val).preimage continuous_subtype_val, hAo⟩).of_homeomorph
      { toFun := fun u => ⟨u.1.1.1, u.1.1.2, u.2⟩
        invFun := fun z => ⟨⟨⟨z, z.2.1⟩, hAb z.2.2⟩, z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simpa using HasEulerChar.of_seam hA hC hcover he heA heC
    (fun z hz => ⟨(⟨z, hz⟩, 0), he0 _⟩) ha hc hz

end Canon
