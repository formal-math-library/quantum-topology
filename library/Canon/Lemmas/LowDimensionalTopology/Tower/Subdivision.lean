/-
Triangulations by the signs of finitely many affine functions.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SignCells

/-!
# Triangulation by the signs of affine functions

Finitely many affine functions cut a space into cells on which all their signs are constant.  Let
`X` be bounded and, with each point, contain every point whose signs are those of the point or zero.
One point is chosen in each cell that meets `X`.  The chosen points of the chains of cells, each a
face of the next, span a finite simplicial complex with union `X`: in dimension `d` it has at most
`((2 q + 1) ^ d + 1) ^ (d + 1)` simplices for `q` functions, each function has one weak sign on each
simplex, and every set closed as `X` is a union of simplices.

## Main results

* `LowDimensionalTopology.Tower.sign_triangulation_chainSimplices`: the complex on given points.
* `LowDimensionalTopology.Tower.exists_sign_triangulation`: **the triangulation**.

This file contains auxiliary lemmas only.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

variable {φ : ι → V →ᵃ[ℝ] ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {φ : ι → E →ᵃ[ℝ] ℝ} {X : Set E}

open scoped Classical in
/-- The simplices of the chosen points are the images of the chains of cells. -/
theorem mem_chainSimplices {p : (ι → SignType) → E} {s : Finset E} :
    s ∈ chainSimplices φ X p ↔ ∃ c : Finset (ι → SignType), (∀ σ ∈ c, IsCellOf φ X σ) ∧
      c.Nonempty ∧ (∀ σ ∈ c, ∀ τ ∈ c, IsSignFace σ τ ∨ IsSignFace τ σ) ∧ c.image p = s := by
  simp only [chainSimplices, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_iff, Finset.mem_univ, true_and, and_assoc]

/-- **The triangulation on given points.**  Any choice of a point in each cell of a bounded closed
union spans a complex with the properties of `exists_sign_triangulation`. -/
theorem sign_triangulation_chainSimplices [FiniteDimensional ℝ E] (hX : IsSignClosed φ X)
    (hb : Bornology.IsBounded X) {p : (ι → SignType) → E}
    (hp : ∀ σ, IsCellOf φ X σ → p σ ∈ X ∧ signsAt φ (p σ) = σ) :
    (chainSimplices φ X p).card ≤
      ((2 * Fintype.card ι + 1) ^ Module.finrank ℝ E + 1) ^ (Module.finrank ℝ E + 1) ∧
      (∀ s ∈ chainSimplices φ X p, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧
        (∀ u ⊆ s, u.Nonempty → u ∈ chainSimplices φ X p) ∧ (s : Set E) ⊆ X ∧
        ∃ a ∈ s, ∀ x ∈ convexHull ℝ (s : Set E), IsSignFace (signsAt φ a) (signsAt φ x)) ∧
      (∀ s ∈ chainSimplices φ X p, ∀ u ∈ chainSimplices φ X p,
        convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆ convexHull ℝ ((s : Set E) ∩ u)) ∧
      ∀ Y ⊆ X, IsSignClosed φ Y →
        (∀ s ∈ chainSimplices φ X p, (s : Set E) ⊆ Y → convexHull ℝ (s : Set E) ⊆ Y) ∧
          ∀ x ∈ Y, ∃ s ∈ chainSimplices φ X p, (s : Set E) ⊆ Y ∧ x ∈ convexHull ℝ (s : Set E) := by
  classical
  set T := chainSimplices φ X p
  have hmem : ∀ {s}, s ∈ T ↔ ∃ c : Finset (ι → SignType), (∀ σ ∈ c, IsCellOf φ X σ) ∧ c.Nonempty ∧
      (∀ σ ∈ c, ∀ τ ∈ c, IsSignFace σ τ ∨ IsSignFace τ σ) ∧ c.image p = s := fun {s} =>
    mem_chainSimplices
  refine ⟨?_, fun s hs => ?_, fun s hs u hu => ?_, fun Y hYX hY => ?_⟩
  · have hcells : (Finset.univ.filter (IsCellOf φ X)).card ≤
        (2 * Fintype.card ι + 1) ^ Module.finrank ℝ E := by
      let e := Fintype.equivFin ι
      rw [← Finset.card_map ⟨fun σ : ι → SignType => σ ∘ e.symm,
        fun σ τ h => funext fun i => by simpa using congrFun h (e i)⟩]
      refine card_signsAt_le _ (fun j => φ (e.symm j)) _ fun σ hσ => ?_
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_map.1 hσ
      obtain ⟨x, -, rfl⟩ := (Finset.mem_filter.1 hσ').2
      exact ⟨x, rfl⟩
    refine Finset.card_image_le.trans ((card_small_subsets_le fun c hc => ?_).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hcells 1) _))
    obtain ⟨hcS, -, hchain⟩ := Finset.mem_filter.1 hc
    rw [Finset.mem_powerset] at hcS
    refine ⟨hcS, ?_⟩
    have h := (affineIndependent_chain
      (fun τ hτ => (hp τ (Finset.mem_filter.1 (hcS hτ)).2).2) hchain).card_le_finrank_succ
    rw [Fintype.card_coe] at h
    exact h.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · obtain ⟨c, hcell, hne, hc, rfl⟩ := hmem.1 hs
    have hinj : Set.InjOn p c := fun σ hσ τ hτ e => by
      rw [← (hp σ (hcell σ hσ)).2, e, (hp τ (hcell τ hτ)).2]
    obtain ⟨σ, hσ, hσt⟩ := exists_top hne hc
    refine ⟨hne.image _, ?_, fun u hu hune => ?_, ?_, p σ, Finset.mem_image_of_mem _ hσ, ?_⟩
    · have h := (affineIndependent_chain (fun τ hτ => (hp τ (hcell τ hτ)).2) hc).range
      refine h.mono fun x hx => ?_
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact ⟨⟨τ, hτ⟩, rfl⟩
    · refine hmem.2 ⟨c.filter fun τ => p τ ∈ u, fun τ hτ => hcell τ (Finset.filter_subset _ _ hτ),
        ?_, fun a ha b hb => hc a (Finset.filter_subset _ _ ha) b (Finset.filter_subset _ _ hb), ?_⟩
      · obtain ⟨x, hx⟩ := hune
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (hu hx)
        exact ⟨τ, Finset.mem_filter.2 ⟨hτ, hx⟩⟩
      · ext x
        simp only [Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨τ, ⟨_, h⟩, e⟩ => e ▸ h, fun h => ?_⟩
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (hu h)
        exact ⟨τ, ⟨hτ, h⟩, rfl⟩
    · rw [Finset.coe_image]
      exact image_subset_iff.2 fun τ hτ => (hp τ (hcell τ hτ)).1
    · intro x hx
      rw [Finset.coe_image] at hx
      refine isSignFace_of_mem_convexHull (fun z hz => ?_) hx
      obtain ⟨τ, hτ, rfl⟩ := hz
      rw [(hp σ (hcell σ hσ)).2, (hp τ (hcell τ hτ)).2]
      exact hσt τ hτ
  · obtain ⟨a, hacell, -, ha, rfl⟩ := hmem.1 hs
    obtain ⟨b, hbcell, -, hb', rfl⟩ := hmem.1 hu
    rintro x ⟨hxa, hxb⟩
    rw [Finset.coe_image] at hxa hxb
    have := hull_inter_subset _ le_rfl (fun σ hσ => (hp σ ((Finset.mem_union.1 hσ).elim
      (hacell σ) (hbcell σ))).2) ha hb' x hxa hxb
    refine convexHull_mono ?_ this
    rw [Finset.coe_image, Finset.coe_image, Finset.coe_inter]
    exact image_inter_subset _ _ _
  · refine ⟨fun s hsT hsY => ?_, fun x hx => ?_⟩
    swap
    · obtain ⟨N, hN⟩ : ∃ N, (Finset.univ.filter fun i => signsAt φ x i ≠ 0).card = N := ⟨_, rfl⟩
      induction N using Nat.strong_induction_on generalizing x with
      | _ N ih =>
      obtain ⟨hpX, hpσ⟩ := hp _ ⟨x, hYX hx, rfl⟩
      set q := p (signsAt φ x)
      have hqY : q ∈ Y := hY x hx _ (hpσ.symm ▸ IsSignFace.refl _)
      by_cases hxq : x = q
      · refine ⟨({signsAt φ x} : Finset _).image p,
          hmem.2 ⟨_, fun σ hσ => Finset.mem_singleton.1 hσ ▸ ⟨x, hYX hx, rfl⟩,
            Finset.singleton_nonempty _, fun σ hσ τ hτ => ?_, rfl⟩, ?_, ?_⟩
        · rw [Finset.mem_singleton.1 hσ, Finset.mem_singleton.1 hτ]
          exact .inl (IsSignFace.refl _)
        · simpa using hqY
        · simpa using hxq
      obtain ⟨t, ht, hface, hne⟩ := exists_exit hX hb hpX hpσ.symm hxq
      rw [hpσ] at hface hne
      set y := AffineMap.lineMap q x t
      have hyY : y ∈ Y := hY x hx y hface
      obtain ⟨i, hi0, hi⟩ := hface.exists_zero hne
      obtain ⟨s, hsT, hsY, hys⟩ := (ih _ (hN ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact fun e => hj ((hface j).elim (fun h => h.trans e) id),
          fun e => by
            have hmem' : i ∈ Finset.univ.filter fun j => signsAt φ x j ≠ 0 := by simp [hi]
            rw [← e] at hmem'
            simp [hi0] at hmem'⟩)) y hyY rfl)
      obtain ⟨c, hcell, hcne, hc, rfl⟩ := hmem.1 hsT
      -- only the faces of the exit are needed
      obtain ⟨τ, hτ, hτt⟩ := exists_top hcne hc
      have hsub : ∀ b : Finset (ι → SignType), b ⊆ c → y ∈ convexHull ℝ (p '' (b : Set _)) →
          ∃ b' ⊆ c, y ∈ convexHull ℝ (p '' (b' : Set _)) ∧
            ∀ ρ ∈ b', IsSignFace (signsAt φ y) ρ := by
        intro b hb'
        induction b using Finset.strongInduction with
        | _ b ihb =>
        intro hy
        have hbne : b.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hy
        obtain ⟨ρ, hρ, hρt⟩ := exists_top hbne fun a ha a' ha' => hc a (hb' ha) a' (hb' ha')
        have hpb : ∀ a ∈ b, signsAt φ (p a) = a := fun a ha => (hp a (hcell a (hb' ha))).2
        rcases mem_hull_erase hpb hρ hρt hy with e | ⟨u, hu0, hu1, z, hz, hzf, e⟩
        · exact ⟨b, hb', hy, by rw [e, hpb ρ hρ]; exact hρt⟩
        rcases hu1.lt_or_eq with hu | rfl
        · refine ⟨b, hb', hy, ?_⟩
          rw [e, signsAt_lineMap (by rwa [hpb ρ hρ]) hu0 hu, hpb ρ hρ]
          exact hρt
        · exact ihb _ (Finset.erase_ssubset hρ) ((Finset.erase_subset _ _).trans hb')
            (by rwa [e, AffineMap.lineMap_apply_one])
      obtain ⟨b, hbc, hyb, hbf⟩ := hsub c subset_rfl (by rwa [Finset.coe_image] at hys)
      refine ⟨(insert (signsAt φ x) b).image p, hmem.2
        ⟨_, fun σ hσ => ?_, Finset.insert_nonempty _ _, fun σ hσ σ' hσ' => ?_, rfl⟩, ?_, ?_⟩
      · rcases Finset.mem_insert.1 hσ with rfl | hσ
        exacts [⟨x, hYX hx, rfl⟩, hcell σ (hbc hσ)]
      · rcases Finset.mem_insert.1 hσ with rfl | hσ <;>
          rcases Finset.mem_insert.1 hσ' with rfl | hσ'
        exacts [.inl (IsSignFace.refl _), .inl (hface.trans (hbf σ' hσ')),
          .inr (hface.trans (hbf σ hσ)), hc σ (hbc hσ) σ' (hbc hσ')]
      · intro z hz
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        rcases Finset.mem_insert.1 hσ with rfl | hσ
        exacts [hqY, hsY (Finset.mem_image_of_mem _ (hbc hσ))]
      · rw [Finset.coe_image, Finset.coe_insert, image_insert_eq]
        refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert q _))
          (convexHull_mono (subset_insert _ _) hyb) ?_
        rw [segment_eq_image_lineMap]
        refine ⟨t⁻¹, ⟨by positivity, (inv_le_one₀ (zero_lt_one.trans ht)).2 ht.le⟩, ?_⟩
        simp only [y, AffineMap.lineMap_apply_module', add_sub_cancel_right]
        rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans ht).ne', one_smul, sub_add_cancel]
    · obtain ⟨c, hcell, hne, hc, rfl⟩ := hmem.1 hsT
      obtain ⟨σ, hσ, hσt⟩ := exists_top hne hc
      intro x hx
      rw [Finset.coe_image] at hx
      refine hY (p σ) (hsY (Finset.mem_image_of_mem _ hσ)) x (isSignFace_of_mem_convexHull
        (fun z hz => ?_) hx)
      obtain ⟨τ, hτ, rfl⟩ := hz
      rw [(hp σ (hcell σ hσ)).2, (hp τ (hcell τ hτ)).2]
      exact hσt τ hτ

/-- **The triangulation by signs.**  A bounded closed union of cells of `q` functions carries a
simplicial complex with at most `((2 q + 1) ^ d + 1) ^ (d + 1)` simplices and union the set, in
which every simplex has its functions of one weak sign, and every closed union of cells in it is a
union of simplices. -/
theorem exists_sign_triangulation [FiniteDimensional ℝ E] (hX : IsSignClosed φ X)
    (hb : Bornology.IsBounded X) :
    ∃ T : Finset (Finset E), T.card ≤
      ((2 * Fintype.card ι + 1) ^ Module.finrank ℝ E + 1) ^ (Module.finrank ℝ E + 1) ∧
      (∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧
        (∀ u ⊆ s, u.Nonempty → u ∈ T) ∧ (s : Set E) ⊆ X ∧
        ∃ a ∈ s, ∀ x ∈ convexHull ℝ (s : Set E), IsSignFace (signsAt φ a) (signsAt φ x)) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ u)) ∧
      ∀ Y ⊆ X, IsSignClosed φ Y →
        (∀ s ∈ T, (s : Set E) ⊆ Y → convexHull ℝ (s : Set E) ⊆ Y) ∧
          ∀ x ∈ Y, ∃ s ∈ T, (s : Set E) ⊆ Y ∧ x ∈ convexHull ℝ (s : Set E) := by
  classical
  let p : (ι → SignType) → E := fun σ => if h : IsCellOf φ X σ then h.choose else 0
  have hp : ∀ σ, IsCellOf φ X σ → p σ ∈ X ∧ signsAt φ (p σ) = σ := fun σ h => by
    simp only [p, dif_pos h]
    exact h.choose_spec
  exact ⟨_, sign_triangulation_chainSimplices hX hb hp⟩

end LowDimensionalTopology.Tower
