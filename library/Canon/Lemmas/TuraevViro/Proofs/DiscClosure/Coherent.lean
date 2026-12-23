/-
The positive triples of an oriented triangulated surface.
-/
import Canon.Lemmas.FurtherTheory.SurfaceLinks
import Canon.Lemmas.SimplicialComplex.TriangleSign
import Canon.Lemmas.TuraevViro.Proofs.DiscClosure.Triangles
import Canon.Published2.Pseudomanifold.Boundary
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Fans

/-!
# The positive triples of an oriented triangulated surface

The lists of vertices that an orientation of a triangulated surface with boundary makes positive
satisfy the conditions under which the surface is closed by discs along the edges that have no
positive triangle on their left.

## Main results

* `TuraevViro.DiscClosure.isCoherent_positive`: the conditions.
* `TuraevViro.DiscClosure.mem_boundary_of_isFree`: the edges are those of the boundary.
* `TuraevViro.DiscClosure.ncard_boundary_le_two`: at most two of them meet at a vertex.
-/

noncomputable section

open PreAbstractSimplicialComplex Finset

namespace TuraevViro.DiscClosure

open Geometry.SimplicialComplex Surfaces
open Canon.TriangleSurface (mem_edges)

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
  (hK : (onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifoldWithBoundary 2)
  (ω : (onFinsupp (𝕜 := ℝ) K).Orientation 2)

/-- The triples of vertices that an orientation makes positive. -/
def positive : Set (Fin 3 → Fin n) := {t | ω.toFun (basisList t) = 1}

variable {ω}

include hK in
/-- The third vertex of a triangle at an edge. -/
theorem exists_third (d : K.Dart) :
    ∃ c, d.1.1 ≠ c ∧ d.1.2 ≠ c ∧ {d.1.1, d.1.2, c} ∈ K.faces := by
  obtain ⟨t, ht, hst, h3⟩ := exists_triangle hK d.2.2
  obtain ⟨c, hc, rfl⟩ := exists_eq_insert_iff.2 ⟨hst, by rw [h3, card_pair d.2.1]⟩
  rw [mem_insert, mem_singleton, not_or] at hc
  refine ⟨c, Ne.symm hc.1, Ne.symm hc.2, ?_⟩
  rwa [insert_comm, pair_comm c] at ht

include hK in
/-- An edge has a positive triangle on one of its sides. -/
theorem not_isFree_swap {d : K.Dart} (h : IsFree (positive ω) d) :
    ¬ IsFree (positive ω) d.swap := by
  intro h'
  obtain ⟨c, hac, hbc, hf⟩ := exists_third hK d
  exact (ω.triSign_eq_one_or d.2.1 hac hbc hf).elim (h c) (h' c)

include hK in
/-- An edge with no positive triangle on its left lies on the boundary. -/
theorem mem_boundary_of_isFree {d : K.Dart} (h : IsFree (positive ω) d) :
    {d.1.1, d.1.2} ∈ Published2.Pseudomanifold.boundary K 2 := by
  obtain ⟨c, hac, hbc, hf⟩ := exists_third hK d
  refine ⟨insert_nonempty _ _, _, d.2.2, subset_rfl, card_pair d.2.1, _,
    ⟨hf, by simp [insert_subset_iff], card_eq_three.2 ⟨_, _, _, d.2.1, hac, hbc, rfl⟩⟩, ?_⟩
  rintro u ⟨hu, hsu, hu3⟩
  obtain ⟨c', hc', rfl⟩ := exists_eq_insert_iff.2 ⟨hsu, by rw [hu3, card_pair d.2.1]⟩
  rw [mem_insert, mem_singleton, not_or] at hc'
  rw [insert_comm, pair_comm c'] at hu ⊢
  by_contra hne
  have hcc : c ≠ c' := fun h => hne (by rw [h])
  have h₁ := (ω.triSign_eq_one_or d.2.1 hac hbc hf).resolve_left (h c)
  have h₂ := (ω.triSign_eq_one_or d.2.1 (Ne.symm hc'.1) (Ne.symm hc'.2) hu).resolve_left (h c')
  have := ω.triSign_opposite hcc (h₁.trans_ne one_ne_zero) (h₂.trans_ne one_ne_zero)
  rw [h₁, h₂] at this
  exact absurd this (by decide)

/-- An edge of the boundary has no positive triangle on one of its sides. -/
theorem isFree_or_of_mem_boundary {d : K.Dart}
    (h : {d.1.1, d.1.2} ∈ Published2.Pseudomanifold.boundary K 2) :
    IsFree (positive ω) d ∨ IsFree (positive ω) d.swap := by
  by_contra! hd
  obtain ⟨h₁, h₂⟩ := hd
  obtain ⟨c, hc⟩ := Classical.not_forall_not.1 h₁
  obtain ⟨c', hc'⟩ := Classical.not_forall_not.1 h₂
  obtain ⟨-, t, -, ht, ht2, u, -, hu⟩ := h
  obtain rfl := eq_of_subset_of_card_le ht (by rw [ht2, card_pair d.2.1])
  obtain ⟨hab, hac, hbc, hf⟩ := ω.of_triSign_ne_zero (hc.trans_ne one_ne_zero)
  obtain ⟨-, hbc', hac', hf'⟩ := ω.of_triSign_ne_zero (hc'.trans_ne one_ne_zero)
  have e₁ := hu _ ⟨hf, by simp [insert_subset_iff], card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩⟩
  have e₂ := hu _ ⟨hf', by simp [insert_subset_iff, Dart.swap],
    card_eq_three.2 ⟨_, _, _, hab.symm, hbc', hac', rfl⟩⟩
  have hcc : c = c' := by
    have : c ∈ ({d.1.2, d.1.1, c'} : Finset (Fin n)) := e₂.trans e₁.symm ▸ by simp
    simpa [hac.symm, hbc.symm] using this
  have hs := ω.triSign_swap d.1.1 d.1.2 c
  rw [show ω.triSign d.1.1 d.1.2 c = 1 from hc, hcc,
    show ω.triSign d.1.2 d.1.1 c' = 1 from hc'] at hs
  exact absurd hs (by decide)

include hK in
/-- A vertex lies on at most two edges of the boundary. -/
theorem ncard_boundary_le_two (x : Fin n) :
    {y | x ≠ y ∧ {x, y} ∈ Published2.Pseudomanifold.boundary K 2}.ncard ≤ 2 := by
  let J : (Fin n →₀ ℝ) →ₗ[ℝ] Fin n → ℝ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).toLinearMap
  have hJ : Function.Injective J := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).injective
  let v (i : Fin n) : Fin n → ℝ := J (Finsupp.single i 1)
  have hv : Function.Injective v := hJ.comp single_one_injective
  let C := (onFinsupp (𝕜 := ℝ) K).imageOfInjOn J hJ.injOn
  have hC (t : Finset (Fin n → ℝ)) : t ∈ C.faces ↔ ∃ u ∈ K.faces, u.image v = t := by
    rw [mem_faces_imageOfInjOn]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, image_image.symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, image_image⟩
  let S := {w | v x ≠ w ∧ {v x, w} ∈ C.faces ∧
    {t | t ∈ C.faces ∧ t.card = 3 ∧ v x ∈ t ∧ w ∈ t}.ncard = 1}
  have hS : S ⊆ Set.range v := by
    rintro w ⟨-, hw, -⟩
    obtain ⟨u, -, hu⟩ := (hC _).1 hw
    have hw : w ∈ u.image v := hu ▸ mem_insert_of_mem (mem_singleton_self w)
    exact (mem_image.1 hw).imp fun _ h => h.2
  have h2 : S.ncard ≤ 2 := by
    rcases FurtherTheory.SurfaceLinks.ncard_boundary_edges (hK.imageOfInjOn J hJ) (v x) with h | h
    · exact h.le.trans (Nat.zero_le _)
    · exact h.le
  rw [← Set.ncard_image_of_injective _ hv]
  refine (Set.ncard_le_ncard ?_ ((Set.finite_range v).subset hS)).trans h2
  rintro _ ⟨y, ⟨hxy, -, t, ht, hxt, ht2, u, ⟨hu, htu, hu3⟩, huniq⟩, rfl⟩
  obtain rfl := eq_of_subset_of_card_le hxt (by rw [ht2, card_pair hxy])
  rw [insert_subset_iff, singleton_subset_iff] at htu
  refine ⟨hv.ne hxy, (hC _).2 ⟨_, ht, by simp [v]⟩,
    Set.ncard_eq_one.2 ⟨u.image v, Set.ext fun s => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨hs, h3, hxs, hys⟩
    obtain ⟨s, hs', rfl⟩ := (hC s).1 hs
    exact congrArg (image v) (huniq s ⟨hs', insert_subset (hv.mem_finset_image.1 hxs)
      (singleton_subset_iff.2 (hv.mem_finset_image.1 hys)), by
        rwa [card_image_of_injective _ hv] at h3⟩)
  · rintro rfl
    exact ⟨(hC _).2 ⟨u, hu, rfl⟩, by rw [card_image_of_injective _ hv, hu3],
      mem_image_of_mem v htu.1, mem_image_of_mem v htu.2⟩

variable (ω)

include hK in
/-- **The positive triples of an oriented triangulated surface are coherent.** -/
theorem isCoherent_positive (h0 : ∀ x, {x} ∈ K.faces) : IsCoherent K (positive ω) where
  rotate a b c h := (ω.triSign_rotate a b c).trans h
  triangle a b c h := ω.of_triSign_ne_zero (h.trans_ne one_ne_zero)
  positive a b c hab hac hbc hf := (ω.triSign_eq_one_or hab hac hbc hf).imp_right fun h =>
    (ω.triSign_rotate b a c).trans h
  asymm a b c h h' := by
    have := (ω.triSign_rotate b a c).symm.trans h'
    rw [ω.triSign_swap, show ω.triSign a b c = 1 from h] at this
    exact absurd this (by decide)
  unique a b c c' h h' := by
    by_contra hc
    have := ω.triSign_opposite hc (h.trans_ne one_ne_zero) (h'.trans_ne one_ne_zero)
    rw [show ω.triSign a b c = 1 from h, show ω.triSign a b c' = 1 from h'] at this
    exact absurd this (by decide)
  oneSided d hd := not_isFree_swap hK hd
  twoFree d d' e hd hd' he hdd hed := by
    by_contra hne
    have hswap (f : K.Dart) (hf : IsFree (positive ω) f) (hef : e.1.2 = f.1.1) :
        f.1.2 ≠ e.1.1 := fun h =>
      not_isFree_swap hK hf ((Subtype.ext (Prod.ext h.symm hef) : e = f.swap) ▸ he)
    refine (ncard_boundary_le_two hK d.1.1).not_gt ((Set.two_lt_ncard_iff (Set.toFinite _)).2
      ⟨d.1.2, d'.1.2, e.1.1, ⟨d.2.1, mem_boundary_of_isFree hK hd⟩,
        ⟨hdd ▸ d'.2.1, hdd ▸ mem_boundary_of_isFree hK hd'⟩, ⟨hed ▸ e.2.1.symm, ?_⟩,
        fun h => hne (Subtype.ext (Prod.ext hdd h)), hswap d hd hed, hswap d' hd' (hed.trans hdd)⟩)
    rw [← hed, pair_comm]
    exact mem_boundary_of_isFree hK he
  card_le_three s hs := by
    obtain ⟨t, -, hst, h3⟩ := exists_triangle hK hs
    exact (card_le_card hst).trans h3.le
  dart_at x := by
    obtain ⟨t, ht, hst, h3⟩ := exists_triangle hK (h0 x)
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < t.card) x
    exact ⟨⟨(x, y), hyx.symm, (K.isRelLowerSet_faces ht).2
      (insert_subset (singleton_subset_iff.1 hst) (singleton_subset_iff.2 hy))
      (insert_nonempty _ _)⟩, rfl⟩
  joined w F hF s t hs ht hs3 ht3 hws hwt hFs := by
    have h := (isSurface_triangles hK).star_connected w s (mem_triangles.2 ⟨hs, hs3⟩) hws t
      (mem_triangles.2 ⟨ht, ht3⟩) hwt
    have hstep (s t : Finset (Fin n)) (hst : Canon.TriangleSurface.Adj (triangles K) (w ∈ ·) s t) :
        F s → F t := by
      obtain ⟨hs, ht, e, he, hwe, hes, het⟩ := hst
      rw [mem_triangles] at hs ht
      have he2 := (mem_edges.1 he).1
      obtain ⟨u, hu, rfl⟩ := exists_eq_insert_iff.2
        ⟨singleton_subset_iff.2 hwe, by rw [he2, card_singleton]⟩
      obtain ⟨a, ha, rfl⟩ := exists_eq_insert_iff.2 ⟨hes, by rw [he2, hs.2]⟩
      obtain ⟨b, hb, rfl⟩ := exists_eq_insert_iff.2 ⟨het, by rw [he2, ht.2]⟩
      rw [mem_singleton] at hu
      rw [mem_insert, mem_singleton, not_or] at ha hb
      exact (hF u a b hu ha.1 ha.2 hb.1 hb.2 hs.1 ht.1).1
    clear hs ht hs3 ht3 hws hwt
    induction h with
    | refl => exact hFs
    | tail _ hst ih => exact hstep _ _ hst ih

end TuraevViro.DiscClosure

end
