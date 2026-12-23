import Canon.Other.Proofs.Lemmas.Manifold.Boundary.ArcParam
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Marking
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Discs
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Merging two boundary arcs

A marked boundary point can be forgotten on the boundary: the two boundary arcs at it merge to
one arc. A simple loop in the boundary runs through a whole boundary circle.

## Main results

* `Canon.MarkedSurface.connectedComponentIn_boundary_eq_image_loop`: simple boundary loops.
* `Canon.MarkedSurface.exists_boundary_arc_merge`: the merged boundary arc.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Topology

namespace Canon

namespace MarkedSurface

variable {S : MarkedSurface}

/-- An arc can be run through in the direction that starts at a given end. -/
private lemma exists_oriented (a : IdealArc S) {p q : S.carrier}
    (h : a 0 = p ∧ a 1 = q ∨ a 0 = q ∧ a 1 = p) :
    ∃ u : ℝ → S.carrier, ContinuousOn u (Icc 0 1) ∧ InjOn u (Ioo 0 1) ∧
      u '' Ioo 0 1 = a.inner ∧ u 0 = p ∧ u 1 = q ∧ p ∈ S.marked ∧ q ∈ S.marked := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨a.toFun, a.continuousOn, a.injOn, rfl, h0, h1, h0 ▸ a.zero_mem, h1 ▸ a.one_mem⟩
  · refine ⟨fun t => a (1 - t), a.continuousOn.comp (continuous_sub_left 1).continuousOn
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun s hs t ht e => ?_, ?_,
      by simpa using h1, by simpa using h0, h1 ▸ a.one_mem, h0 ▸ a.zero_mem⟩
    · exact sub_right_injective (a.injOn ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ e)
    · rw [IdealArc.inner, ← image_image a.toFun fun t : ℝ => 1 - t, image_const_sub_Ioo]
      norm_num

/-- Two open arcs that meet only at their common end follow one another as one arc. -/
private lemma exists_joined {X : Type*} [TopologicalSpace X] {u w : ℝ → X} {v : X}
    (hu : ContinuousOn u (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (hui : InjOn u (Ioo 0 1)) (hwi : InjOn w (Ioo 0 1)) (hu1 : u 1 = v) (hw0 : w 0 = v)
    (hd : Disjoint (u '' Ioo 0 1) (w '' Ioo 0 1)) (huv : v ∉ u '' Ioo 0 1)
    (hwv : v ∉ w '' Ioo 0 1) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Ioo 0 1) ∧
      γ '' Ioo 0 1 = u '' Ioo 0 1 ∪ {v} ∪ w '' Ioo 0 1 ∧ γ 0 = u 0 ∧ γ 1 = w 1 := by
  let γ : ℝ → X := fun t => if t ≤ 1 / 2 then u (2 * t) else w (2 * t - 1)
  have h₁ : ContinuousOn γ (Icc 0 (1 / 2)) :=
    (hu.comp (continuous_const_mul (2 : ℝ)).continuousOn
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => if_pos ht.2
  have h₂ : ContinuousOn γ (Icc (1 / 2) 1) := by
    refine (hw.comp
      ((continuous_sub_right (1 : ℝ)).comp (continuous_const_mul (2 : ℝ))).continuousOn
      fun t ht => ⟨by simp only [comp_apply]; linarith [ht.1],
        by simp only [comp_apply]; linarith [ht.2]⟩).congr fun t ht => ?_
    rcases ht.1.eq_or_lt with rfl | h
    · simp [γ, hu1, hw0]
    · simp only [γ, if_neg (not_le.2 h), comp_apply]
  have hcase : ∀ t ∈ Ioo (0 : ℝ) 1,
      (2 * t ∈ Ioo (0 : ℝ) 1 ∧ γ t = u (2 * t)) ∨ (t = 1 / 2 ∧ γ t = v) ∨
        (2 * t - 1 ∈ Ioo (0 : ℝ) 1 ∧ γ t = w (2 * t - 1)) := by
    intro t ht
    rcases lt_trichotomy t (1 / 2) with h | rfl | h
    · exact .inl ⟨⟨by linarith [ht.1], by linarith⟩, if_pos h.le⟩
    · exact .inr (.inl ⟨rfl, by simp [γ, hu1]⟩)
    · exact .inr (.inr ⟨⟨by linarith, by linarith [ht.2]⟩, if_neg (not_le.2 h)⟩)
  refine ⟨γ, ?_, ?_, ?_, by simp [γ], by norm_num [γ]⟩
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)]
    exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
  · intro s hs t ht h
    rcases hcase s hs with ⟨ps, es⟩ | ⟨rs, es⟩ | ⟨ps, es⟩ <;>
      rcases hcase t ht with ⟨pt, et⟩ | ⟨rt, et⟩ | ⟨pt, et⟩ <;> rw [es, et] at h
    · linarith [hui ps pt h]
    · exact absurd ⟨_, ps, h⟩ huv
    · exact absurd ⟨_, pt, h.symm⟩ (disjoint_left.1 hd ⟨_, ps, rfl⟩)
    · exact absurd ⟨_, pt, h.symm⟩ huv
    · exact rs.trans rt.symm
    · exact absurd ⟨_, pt, h.symm⟩ hwv
    · exact absurd ⟨_, ps, h⟩ (disjoint_left.1 hd ⟨_, pt, rfl⟩)
    · exact absurd ⟨_, ps, h⟩ hwv
    · linarith [hwi ps pt h]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      rcases hcase t ht with ⟨p, e⟩ | ⟨-, e⟩ | ⟨p, e⟩ <;> rw [e]
      exacts [.inl (.inl ⟨_, p, rfl⟩), .inl (.inr rfl), .inr ⟨_, p, rfl⟩]
    · rintro _ ((⟨s, hs, rfl⟩ | rfl) | ⟨s, hs, rfl⟩)
      · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        simp only [γ, if_pos (show s / 2 ≤ 1 / 2 by linarith [hs.2]),
          mul_div_cancel₀ s (two_ne_zero' ℝ)]
      · exact ⟨1 / 2, by norm_num, by simp [γ, hu1]⟩
      · refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        simp only [γ, if_neg (show ¬(s + 1) / 2 ≤ 1 / 2 by linarith [hs.1]),
          mul_div_cancel₀ (s + 1) (two_ne_zero' ℝ), add_sub_cancel_right]

/-- A simple loop in the boundary runs through a whole boundary circle. -/
theorem connectedComponentIn_boundary_eq_image_loop {γ : ℝ → S.carrier}
    (hc : ContinuousOn γ (Icc 0 1)) (hb : MapsTo γ (Icc 0 1) S.boundary) (hloop : γ 0 = γ 1)
    (hi : InjOn γ (Ico 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn S.boundary (γ t) = γ '' Icc 0 1 := by
  have hbd : S.boundary = manifoldBoundary 2 S.carrier := manifoldBoundary_eq_boundary.symm
  refine subset_antisymm ?_
    ((isPreconnected_Icc.image _ hc).subset_connectedComponentIn (mem_image_of_mem γ ht)
      (image_subset_iff.2 hb))
  set C := connectedComponentIn S.boundary (γ t)
  let v₀ : manifoldBoundary 2 S.carrier := ⟨γ t, hbd.subset (hb ht)⟩
  obtain ⟨-, hcirc⟩ := (isTopologicalManifold (S := S)).boundary_circles
  obtain ⟨-, ⟨e⟩⟩ := hcirc v₀
  let g : AddCircle (1 : ℝ) → S.carrier := AddCircle.liftIco 1 0 γ
  have hg : Continuous g := AddCircle.liftIco_zero_continuous hloop hc
  have hg' : ∀ z : AddCircle (1 : ℝ),
      ∃ r ∈ Ico (0 : ℝ) 1, (r : AddCircle (1 : ℝ)) = z ∧ g z = γ r :=
    fun z => by
      obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ico (0 : ℝ) 1, (r : AddCircle (1 : ℝ)) = z :=
        ⟨_, by simpa using (AddCircle.equivIco 1 0 z).2,
          (AddCircle.equivIco 1 0).symm_apply_apply z⟩
      exact ⟨r, hr, rfl, AddCircle.liftIco_zero_coe_apply hr⟩
  let γ' : Icc (0 : ℝ) 1 → manifoldBoundary 2 S.carrier := fun r => ⟨γ r, hbd.subset (hb r.2)⟩
  have hγ' : range γ' ⊆ connectedComponent v₀ :=
    (isPreconnected_range (hc.domRestrict.subtype_mk fun r => hbd.subset (hb r.2))
      ).subset_connectedComponent ⟨⟨t, ht⟩, rfl⟩
  have hgb : ∀ z, g z ∈ manifoldBoundary 2 S.carrier := fun z => by
    obtain ⟨r, hr, -, e'⟩ := hg' z
    exact e' ▸ hbd.subset (hb (Ico_subset_Icc_self hr))
  have hgc : ∀ z, (⟨g z, hgb z⟩ : manifoldBoundary 2 S.carrier) ∈ connectedComponent v₀ :=
    fun z => by
    obtain ⟨r, hr, -, e'⟩ := hg' z
    exact hγ' ⟨⟨r, Ico_subset_Icc_self hr⟩, Subtype.ext e'.symm⟩
  let k : Circle → AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm
  have hk : Continuous k := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
  have hsur := surjective_of_injective_circle (h := fun z => e ⟨⟨g (k z), hgb _⟩, hgc _⟩)
    (e.continuous.comp (((hg.comp hk).subtype_mk fun z => hgb _).subtype_mk fun z => hgc _))
    fun z z' h => by
      obtain ⟨r, hr, er, e₁⟩ := hg' (k z)
      obtain ⟨r', hr', er', e₂⟩ := hg' (k z')
      have h' : g (k z) = g (k z') := congrArg (fun x => x.1.1) (e.injective h)
      exact (AddCircle.homeomorphCircle one_ne_zero).symm.injective
        (er.symm.trans (hi hr hr' (e₁.symm.trans (h'.trans e₂)) ▸ er'))
  intro p hp
  have hpb : p ∈ S.boundary := connectedComponentIn_subset _ _ hp
  have hp' : (⟨p, hbd.subset hpb⟩ : manifoldBoundary 2 S.carrier) ∈ connectedComponent v₀ := by
    have hC : IsPreconnected
        (range fun q : C => (⟨q, hbd.subset (connectedComponentIn_subset _ _ q.2)⟩ :
          manifoldBoundary 2 S.carrier)) :=
      haveI := Subtype.preconnectedSpace (isPreconnected_connectedComponentIn : IsPreconnected C)
      isPreconnected_range (continuous_subtype_val.subtype_mk _)
    exact hC.subset_connectedComponent ⟨⟨_, mem_connectedComponentIn (hb ht)⟩, rfl⟩ ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨z, hz⟩ := hsur (e ⟨_, hp'⟩)
  obtain ⟨r, hr, -, e'⟩ := hg' (k z)
  exact ⟨r, Ico_subset_Icc_self hr,
    e'.symm.trans (congrArg (fun x => x.1.1) (e.injective hz))⟩

/-- **Forgetting a marked point of the boundary**: two boundary arcs that meet at it merge to one
arc, and when their other ends agree they make up the boundary circle. -/
theorem exists_boundary_arc_merge [DecidableEq S.carrier] (a b : IdealArc S) (ha : a.IsBoundary)
    (hb : b.IsBoundary) (hab : Disjoint a.inner b.inner) {v x y : S.carrier}
    (ha' : a 0 = x ∧ a 1 = v ∨ a 0 = v ∧ a 1 = x) (hb' : b 0 = y ∧ b 1 = v ∨ b 0 = v ∧ b 1 = y)
    (hx : x ≠ v) (hy : y ≠ v) :
    ∃ c : IdealArc (S.withMarked (S.marked.erase v)), c.inner = a.inner ∪ {v} ∪ b.inner ∧
      c 0 = x ∧ c 1 = y ∧
      (x = y → connectedComponentIn S.boundary v = a.inner ∪ b.inner ∪ {v, x}) := by
  obtain ⟨u, huc, hui, huim, hu0, hu1, hxm, hvm⟩ := exists_oriented a ha'
  obtain ⟨w, hwc, hwi, hwim, hw0, hw1, -, hym⟩ := exists_oriented b (p := v) (q := y) hb'.symm
  have hnm : ∀ (d : IdealArc S) {z}, z ∈ d.inner → z ∉ S.marked := by
    rintro d z ⟨s, hs, rfl⟩
    exact d.notMem_marked s hs
  obtain ⟨γ, hγc, hγi, himage, hγ0, hγ1⟩ := exists_joined huc hwc hui hwi hu1 hw0
    (huim ▸ hwim ▸ hab) (fun h => hnm a (huim ▸ h) hvm) (fun h => hnm b (hwim ▸ h) hvm)
  rw [hu0] at hγ0
  rw [hw1] at hγ1
  rw [huim, hwim] at himage
  have hcl : IsClosed S.boundary :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S.carrier) (n := ∞) (by simp)
  have hvb : v ∈ S.boundary := by
    refine hcl.closure_subset_iff.2 (fun z hz => ha (huim.subset hz)) ?_
    rw [← hu1]
    exact ((huc 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).mem_closure_image
      (by simp [closure_Ioo])
  have hγm : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ S.boundary ∧ γ t ∉ S.marked.erase v := by
    intro t ht
    rcases himage.subset (mem_image_of_mem γ ht) with (h | h) | h
    · exact ⟨ha h, fun h' => hnm a h (Finset.mem_erase.1 h').2⟩
    · exact ⟨mem_singleton_iff.1 h ▸ hvb, fun h' => (Finset.mem_erase.1 h').1 h⟩
    · exact ⟨hb h, fun h' => hnm b h (Finset.mem_erase.1 h').2⟩
  obtain ⟨c, hc, hc0, hc1⟩ := MarkedSurface.exists_idealArc_of_boundary_path
    (S := S.withMarked (S.marked.erase v)) hγc
    (show γ 0 ∈ S.marked.erase v by rw [hγ0]; exact Finset.mem_erase.2 ⟨hx, hxm⟩)
    (show γ 1 ∈ S.marked.erase v by rw [hγ1]; exact Finset.mem_erase.2 ⟨hy, hym⟩) hγi
    fun t ht => ⟨(hγm t ht).1, (hγm t ht).2⟩
  refine ⟨c, hc.trans himage, hc0.trans hγ0, hc1.trans hγ1, fun hxy => ?_⟩
  -- a circle in a circle is all of it
  have hU : γ '' Icc 0 1 = a.inner ∪ b.inner ∪ {v, x} := by
    rw [← Ioo_union_both zero_le_one, image_union, image_pair, himage, hγ0, hγ1, ← hxy]
    ext z
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  have hγb : MapsTo γ (Icc 0 1) S.boundary := fun t ht => by
    refine hcl.closure_subset_iff.2 (image_subset_iff.2 fun s hs => (hγm s hs).1) ?_
    exact ((hγc t ht).mono Ioo_subset_Icc_self).mem_closure_image (by simp [closure_Ioo, ht])
  have hloop : γ 0 = γ 1 := hγ0.trans (hxy.trans hγ1.symm)
  have hinj : InjOn γ (Ico 0 1) := by
    intro s hs t ht h
    rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
    · rfl
    · exact absurd (Finset.mem_erase.2 ⟨hx, hxm⟩) (hγ0 ▸ h ▸ (hγm t ⟨ht0, ht.2⟩).2)
    · exact absurd (Finset.mem_erase.2 ⟨hx, hxm⟩) (hγ0 ▸ h.symm ▸ (hγm s ⟨hs0, hs.2⟩).2)
    · exact hγi ⟨hs0, hs.2⟩ ⟨ht0, ht.2⟩ h
  obtain ⟨t, ht, e⟩ := hU.superset (show v ∈ a.inner ∪ b.inner ∪ {v, x} from .inr (.inl rfl))
  rw [← hU, ← e]
  exact connectedComponentIn_boundary_eq_image_loop hγc hγb hloop hinj ht

end MarkedSurface

end Canon
