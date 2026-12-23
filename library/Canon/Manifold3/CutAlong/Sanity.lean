/-
Tests for cutting along a surface.
-/
import Canon.Manifold3.CutAlong
import Canon.Lemmas.Manifold3.CutAlongUnique
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.TopManifold.Boundary

/-!
# Tests for `Manifold3.IsCutAlong`

Values.  Cutting along the empty set leaves everything.  Cutting the product of the torus and the
unit interval along the middle level leaves two slabs, `t ≤ 1/4` and `3/4 ≤ t`, which lie in
different components.  A level of a product is cut in the same way.  Non-examples.  The boundary
level cannot be cut along, and the open complement of the middle level is no cut manifold.
Properties.  The cut manifold is closed and misses the surface, and the surface is closed.  In a
compact Hausdorff space all cuts along a locally connected surface are homeomorphic, so every cut
of the thickened torus along its middle level is a pair of slabs.
-/

namespace Manifold3.CutAlongSanity

open Set Topology
open scoped unitInterval
open LevelTorus

variable {M : Type*} [TopologicalSpace M] {S X : Set M}

/-- The cut manifold is closed. -/
theorem isClosed_of_isCutAlong (h : IsCutAlong S X) : IsClosed X := by
  obtain ⟨c, hc, -, -, rfl⟩ := h
  exact (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl

/-- The cut manifold misses the surface. -/
theorem disjoint_of_isCutAlong (h : IsCutAlong S X) : Disjoint X S := by
  obtain ⟨c, -, h0, -, rfl⟩ := h
  exact disjoint_left.2 fun x hx hxS =>
    hx ⟨(⟨x, hxS⟩, 0), by norm_num, h0 ⟨x, hxS⟩⟩

/-- A surface along which one cuts is closed. -/
theorem isClosed_surface_of_isCutAlong (h : IsCutAlong S X) : IsClosed S := by
  obtain ⟨c, hc, h0, hcl, -⟩ := h
  have hS : S = closure (c '' {p | p.2 = 0}) ∩ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    apply Subset.antisymm
    · exact fun x hx => ⟨subset_closure ⟨(⟨x, hx⟩, 0), rfl, h0 ⟨x, hx⟩⟩,
        ⟨(⟨x, hx⟩, 0), by norm_num, h0 ⟨x, hx⟩⟩⟩
    · rintro x ⟨hx, ⟨⟨s, t⟩, -, rfl⟩⟩
      have ht : ((s, t) : S × ℝ) ∈ closure {p : S × ℝ | p.2 = 0} := by
        rw [hc.isInducing.closure_eq_preimage_closure_image]
        exact hx
      rw [(isClosed_eq continuous_snd continuous_const).closure_eq] at ht
      change t = 0 at ht
      subst ht
      rw [h0 s]
      exact s.2
  rw [hS]
  exact isClosed_closure.inter hcl

/-- Cutting changes nothing away from the product neighbourhood: the points outside it are
interior to the cut manifold, as the band is closed. -/
theorem exists_compl_range_subset_interior (h : IsCutAlong S X) :
    ∃ c : S × ℝ → M, IsOpenEmbedding c ∧ (∀ x : S, c (x, 0) = x) ∧
      (range c)ᶜ ⊆ interior X := by
  obtain ⟨c, hc, h0, hcl, rfl⟩ := h
  refine ⟨c, hc, h0, fun x hx => ?_⟩
  rw [interior_compl, mem_compl_iff]
  intro hmem
  have hband : c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ⊆ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
    image_mono fun p (hp : p.2 ∈ Ioo (-1 : ℝ) 1) => Ioo_subset_Icc_self hp
  obtain ⟨p, -, rfl⟩ := closure_minimal hband hcl hmem
  exact hx (mem_range_self p)

/-- Cutting along the empty set leaves the whole space. -/
theorem isCutAlong_empty_iff : IsCutAlong (∅ : Set M) X ↔ X = univ := by
  constructor
  · rintro ⟨c, -, -, -, rfl⟩
    simp [eq_empty_of_isEmpty]
  · rintro rfl
    exact ⟨fun p => p.1.1,
      ⟨⟨⟨Subsingleton.elim _ _⟩, fun p => isEmptyElim p⟩,
        by rw [range_eq_empty]; exact isOpen_empty⟩,
      fun _ => rfl, by simp [eq_empty_of_isEmpty], by simp [eq_empty_of_isEmpty]⟩

/-- A level of a product, inside an embedded line, is cut by removing an open band. -/
theorem isCutAlong_level {F Y : Type*} [TopologicalSpace F] [TopologicalSpace Y] [T2Space Y]
    (φ : ℝ → Y) (hφ : IsOpenEmbedding φ) :
    IsCutAlong {p : F × Y | p.2 = φ 0} ((univ ×ˢ (φ '' Ioo (-1 : ℝ) 1))ᶜ) := by
  have himage : ∀ A : Set ℝ,
      (fun p : {p : F × Y | p.2 = φ 0} × ℝ => (p.1.1.1, φ p.2)) '' {p | p.2 ∈ A} =
        univ ×ˢ (φ '' A) := by
    intro A
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨s, t⟩, ht, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      exact ⟨mem_univ _, t, ht, rfl⟩
    · rintro ⟨-, t, ht, rfl⟩
      exact ⟨(⟨(x, φ 0), rfl⟩, t), ht, rfl⟩
  refine ⟨fun p => (p.1.1.1, φ p.2), ?_, fun s => Prod.ext rfl s.2.symm, ?_, ?_⟩
  · exact (IsOpenEmbedding.id.prodMap hφ).comp
      ((LevelTorus.levelHomeomorph (F := F) (φ 0)).prodCongr
        (Homeomorph.refl ℝ)).isOpenEmbedding
  · rw [himage]
    exact isClosed_univ.prod (isCompact_Icc.image hφ.continuous).isClosed
  · rw [himage]

/-- The middle level of the thickened torus. -/
def middle : Set ((Circle × Circle) × unitInterval) :=
  {p | p.2 = arctanUnitInterval 0}

/-- The two slabs left on cutting the thickened torus along its middle level. -/
def slabs : Set ((Circle × Circle) × unitInterval) :=
  {p | (p.2 : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (p.2 : ℝ)}

/-- Value: cutting the thickened torus along its middle level leaves two slabs. -/
theorem isCutAlong_middle : IsCutAlong middle slabs := by
  have h := isCutAlong_level (F := Circle × Circle) _ isOpenEmbedding_arctanUnitInterval
  suffices heq : slabs = (univ ×ˢ (arctanUnitInterval '' Ioo (-1 : ℝ) 1))ᶜ by
    rw [heq]
    exact h
  have hpi := Real.pi_pos
  have h4 : Real.arctan 1 / Real.pi = 1 / 4 := by
    rw [Real.arctan_one]
    field_simp
  ext ⟨x, s⟩
  simp only [slabs, mem_setOf_eq, mem_compl_iff, mem_prod, mem_univ, true_and]
  constructor
  · rintro hs ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hlo := Real.arctan_strictMono ht1
    have hhi := Real.arctan_strictMono ht2
    rw [Real.arctan_neg] at hlo
    have hlo' := div_lt_div_of_pos_right hlo hpi
    have hhi' := div_lt_div_of_pos_right hhi hpi
    rw [neg_div, h4] at hlo'
    rw [h4] at hhi'
    rw [coe_arctanUnitInterval] at hs
    rcases hs with hs | hs <;> linarith
  · intro hs
    by_contra hne
    obtain ⟨hne1, hne2⟩ := not_or.1 hne
    rw [not_le] at hne1 hne2
    apply hs
    set a := ((s : ℝ) - 1 / 2) * Real.pi with ha
    have hlt : -(Real.pi / 4) < a ∧ a < Real.pi / 4 := by
      constructor <;> rw [ha] <;> nlinarith
    refine ⟨Real.tan a, ⟨?_, ?_⟩, Subtype.ext ?_⟩
    · rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hlt.1
    · rw [← Real.tan_pi_div_four]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hlt.2
    · rw [coe_arctanUnitInterval, Real.arctan_tan (by linarith) (by linarith), ha]
      field_simp
      ring

/-- The choice of the product neighbourhood is harmless: in a compact Hausdorff space all cuts
along a locally connected surface are homeomorphic. -/
theorem nonempty_homeomorph_of_isCutAlong [CompactSpace M] [T2Space M] [LocallyConnectedSpace S]
    {X' : Set M} (h : IsCutAlong S X) (h' : IsCutAlong S X') : Nonempty (X ≃ₜ X') :=
  h.nonempty_homeomorph h'

/-- Every cut of the thickened torus along its middle level is a pair of slabs. -/
theorem nonempty_homeomorph_slabs {X : Set ((Circle × Circle) × unitInterval)}
    (h : IsCutAlong middle X) : Nonempty (X ≃ₜ slabs) :=
  have : LocallyConnectedSpace middle :=
    have := CodimensionTwo.locallyConnectedSpace_torus
    (levelHomeomorph (F := Circle × Circle) (arctanUnitInterval 0)).locallyConnectedSpace
  h.nonempty_homeomorph isCutAlong_middle

/-- The two slabs are different components of the cut manifold. -/
theorem connectedComponentIn_slabs_ne :
    (((1, 1), 1) : (Circle × Circle) × unitInterval) ∉ connectedComponentIn slabs ((1, 1), 0) := by
  intro h
  have hc := isPreconnected_connectedComponentIn (F := slabs)
    (x := (((1, 1), 0) : (Circle × Circle) × unitInterval))
  have h0 : (((1, 1), 0) : (Circle × Circle) × unitInterval) ∈ slabs := Or.inl (by norm_num)
  have hhalf := (hc.image (fun p => (p.2 : ℝ)) (by fun_prop)).ordConnected.out
    ⟨_, mem_connectedComponentIn h0, rfl⟩ ⟨_, h, rfl⟩ (show (1 / 2 : ℝ) ∈ Icc _ _ by
      constructor <;> norm_num)
  obtain ⟨p, hp, hp'⟩ := hhalf
  rcases connectedComponentIn_subset _ _ hp with h' | h' <;> simp only at hp' <;> linarith

/-- Non-example: the boundary level cannot be cut along. -/
theorem not_isCutAlong_boundaryLevel (X : Set ((Circle × Circle) × unitInterval)) :
    ¬ IsCutAlong {p : (Circle × Circle) × unitInterval | p.2 = 0} X := by
  rintro ⟨c, hc, h0, -, -⟩
  let S : Set ((Circle × Circle) × unitInterval) := {p | p.2 = 0}
  let e : (Circle × Circle) × ℝ ≃ₜ S × ℝ :=
    (LevelTorus.levelHomeomorph (F := Circle × Circle) (0 : unitInterval)).symm.prodCongr
      (Homeomorph.refl ℝ)
  have hb := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    (hc.comp e.isOpenEmbedding) (x := ((1, 1), 0))
  rw [TopManifold.boundary_torus_prod_unitInterval, TorusBoundary.boundary_torus_prod_real] at hb
  refine hb.1 (Or.inl ?_)
  change (c (⟨((1, 1), 0), rfl⟩, 0)).2 = 0
  rw [h0]

/-- Non-example: the open complement of the middle level is no cut manifold. -/
theorem not_isCutAlong_compl_middle : ¬ IsCutAlong middle middleᶜ := fun h => by
  have hopen : IsOpen middle := isClosed_compl_iff.1 (isClosed_of_isCutAlong h)
  have hcl : IsClosed middle := isClosed_eq continuous_snd continuous_const
  have huniv := IsClopen.eq_univ ⟨hcl, hopen⟩
    ⟨((1, 1), arctanUnitInterval 0), rfl⟩
  have h1 : (0 : unitInterval) = arctanUnitInterval 0 :=
    huniv.ge (mem_univ (((1, 1), 0) : (Circle × Circle) × unitInterval))
  have h2 := congrArg Subtype.val h1
  rw [coe_arctanUnitInterval_zero] at h2
  norm_num at h2

end Manifold3.CutAlongSanity
