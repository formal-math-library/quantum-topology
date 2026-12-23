import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.TreeTracks
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CarriedSlots
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventBend
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventExtend
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.InsertionUnique
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SubBox
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.TrackInsertion
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube

/-!
# A carried tree seen in a sheared box

A word that carries the braid of a tree past further strands has an insertion that moves only in
a sheared box on the slots of the tree. In the chart sheared so, an insertion of it is an
insertion of the tree.

## Main results

* `Canon.SlabTangle.exists_shearChart`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

open PlaneMotion (IsTracks Homotopic rect slots slotPoint slotPoint_injective layerTracks point
  shadow shear shearedTracks slotTracks_slotPoint IsCarried)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N M : ℕ}

private theorem shear_mem {F H : ℝ → ℝ} {E : ℝ} (hF : ∀ x, 0 < deriv F x) (hE : 0 < E)
    (hFmap : MapsTo F (Icc 0 (N + 1)) (Icc 0 (M + 1))) (hH : ∀ x, E + |H x| ≤ 1) :
    MapsTo (shear F H E) (rect N) (rect M) ∧
      MapsTo (shear F H E) (interior (rect N)) (interior (rect M)) := by
  have him : ∀ w : ℂ, |E * w.im + H w.re| ≤ E * |w.im| + |H w.re| := fun w =>
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hE])
  refine ⟨fun w ⟨hre, him'⟩ => ⟨hFmap hre, abs_le.1 ((him w).trans ?_)⟩, fun w hw => ?_⟩
  · have := hH w.re
    have h1 : |w.im| ≤ 1 := abs_le.2 him'
    nlinarith
  · rw [show rect N = Icc (0 : ℝ) (N + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl, Complex.interior_reProdIm,
      interior_Icc, interior_Icc] at hw
    rw [show rect M = Icc (0 : ℝ) (M + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl, Complex.interior_reProdIm,
      interior_Icc, interior_Icc]
    obtain ⟨⟨h0, h1⟩, hi⟩ := hw
    have hm := strictMono_of_deriv_pos hF
    refine ⟨⟨lt_of_le_of_lt (hFmap ⟨le_rfl, by positivity⟩).1 (hm h0),
      lt_of_lt_of_le (hm h1) (hFmap ⟨by positivity, le_rfl⟩).2⟩, abs_lt.1 ((him w).trans_lt ?_)⟩
    have := hH w.re
    have h1 : |w.im| < 1 := abs_lt.2 hi
    nlinarith

/-- An insertion of a carried tree is, in a sheared chart on the slots of the tree, an insertion
of the tree. -/
theorem exists_shearChart {t : BraidWord (N + 2)}
    (ht : BraidWord.IsTreeWord N t ∨ BraidWord.IsTreeWord N (BraidWord.invWord t))
    {ι : Fin (N + 2) → Fin M} {W : BraidWord M} (hW : IsCarried t ι W)
    {obst : Finset (Fin M)} {obst₀ : Finset (Fin (N + 2))}
    (hobst₀ : ∀ p, p ∈ obst₀ ↔ ι p ∈ obst) (hne : obst₀ ≠ Finset.univ) :
    ∃ (j : V → V) (X : Fin M → Set V) (X₀ : Fin (N + 2) → Set V),
      (∀ e, Skein.IsPositiveEmbedding (standardOrientation 3) e →
        Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j)) ∧
      MapsTo j (slotBox (N + 2)) (slotBox M) ∧
      (∀ p z, j (slotLine p z) = slotLine (ι p) z) ∧
      IsInsertion obst (BraidGroup.ofWord W) X ∧
      IsInsertion obst₀ (BraidGroup.ofWord t) X₀ ∧
      ∀ (e : V → V) (γ γ' : SlabTangle n h), IsInserted e obst X γ γ' →
        IsInserted (e ∘ j) obst₀ X₀ γ γ' := by
  have htp : BraidGroup.toPerm (BraidGroup.ofWord t) = 1 := by
    rcases ht with ht | ht
    · exact ht.isPure
    · simpa [BraidWord.braid_invWord] using ht.isPure
  have htn : t ≠ [] := by
    rintro rfl
    rcases ht with ht | ht <;> exact ht.ne_nil (by simp [BraidWord.invWord])
  obtain ⟨F, H, E, ⟨hE, -⟩, hFs, hHs, hFd, hev, hFmap, hH, hFH, hfar, hhom⟩ :=
    hW.exists_homotopic_shear htp htn
  obtain ⟨a, hta, harest, haint⟩ := PlaneMotion.exists_tracks_fixing ht hne
  obtain ⟨X₀, hX₀, hX₀e⟩ := exists_isInsertion_of_homotopic htp hta haint harest
  have hι : Injective ι := hW.strictMono.injective
  obtain ⟨hrect, hrectint⟩ := shear_mem (M := M) hFd hE hFmap hH
  have hslot : ∀ p : Fin (N + 2), shear F H E (slotPoint p) = slotPoint (ι p : ℕ) := fun p => by
    obtain ⟨h1, h2⟩ := hFH p
    simp [shear, slotPoint, h1, h2]
  have hapart : ∀ w ∈ rect (N + 2), ∀ q ∉ range ι, shear F H E w ≠ slotPoint (q : ℕ) := by
    intro w hw q hq he
    simp only [shear, slotPoint, Complex.mk.injEq] at he
    have h4 := hfar q hq w.re he.1
    have h1 : |w.im| ≤ 1 := abs_le.2 hw.2
    rw [show H w.re = -(E * w.im) by linarith [he.2], abs_neg, abs_mul, abs_of_pos hE] at h4
    nlinarith
  have htrack : ∀ {γ p}, shearedTracks ι F H E γ (slotPoint (ι p : ℕ)) =
      fun z => shear F H E (γ (slotPoint (p : ℕ)) z) := fun {γ p} => by
    rw [shearedTracks, slotTracks_slotPoint, hι.extend_apply]
  have hrest : ∀ {γ}, ∀ q ∉ range ι,
      shearedTracks ι F H E γ (slotPoint (q : ℕ)) = fun _ => slotPoint (q : ℕ) := fun {γ} q hq => by
    rw [shearedTracks, slotTracks_slotPoint, extend_apply' _ _ _ hq]
  have hJ : ∀ {γ}, IsTracks (rect (N + 2)) (slots (N + 2)) γ →
      IsTracks (rect M) (slots M) (shearedTracks ι F H E γ) := fun {γ} hγ => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      by_cases hq : q ∈ range ι
      · obtain ⟨p, rfl⟩ := hq
        rw [htrack]
        exact (PlaneMotion.contDiff_shear hFs hHs E).comp (hγ.contDiff _ ⟨p, rfl⟩)
      · rw [hrest q hq]
        exact contDiff_const
    · rintro _ ⟨q, rfl⟩ z hz
      by_cases hq : q ∈ range ι
      · obtain ⟨p, rfl⟩ := hq
        simp only [htrack, hγ.ends _ ⟨p, rfl⟩ z hz, hslot]
      · simp only [hrest q hq]
    · rintro _ ⟨q, rfl⟩ z
      by_cases hq : q ∈ range ι
      · obtain ⟨p, rfl⟩ := hq
        rw [htrack]
        exact hrect (hγ.mem _ ⟨p, rfl⟩ z)
      · rw [hrest q hq]
        exact PlaneMotion.slots_subset ⟨q, rfl⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ z e
      by_cases hq : q ∈ range ι <;> by_cases hq' : q' ∈ range ι
      · obtain ⟨p, rfl⟩ := hq
        obtain ⟨p', rfl⟩ := hq'
        simp only [htrack] at e
        rw [Fin.ext (slotPoint_injective (hγ.injective _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ z
          (PlaneMotion.shear_injective (strictMono_of_deriv_pos hFd).injective hE.ne' e)))]
      · obtain ⟨p, rfl⟩ := hq
        simp only [htrack, hrest q' hq'] at e
        exact absurd e (hapart _ (hγ.mem _ ⟨p, rfl⟩ z) q' hq')
      · obtain ⟨p, rfl⟩ := hq'
        simp only [htrack, hrest q hq] at e
        exact absurd e.symm (hapart _ (hγ.mem _ ⟨p, rfl⟩ z) q hq)
      · simpa only [hrest q hq, hrest q' hq'] using e
  have hshom : Homotopic (rect M) (slots M) (layerTracks (BraidWord.Layer.ofWord W))
      (shearedTracks ι F H E a) := by
    refine hhom.trans (Relation.TransGen.lift (shearedTracks ι F H E) (fun γ δ => ?_) _ _ hta)
    rintro ⟨Γ, hsm, hΓ, h₀, h₁⟩
    refine ⟨fun u => shearedTracks ι F H E (Γ u), ?_, fun u => hJ (hΓ u), ?_, ?_⟩ <;>
      rintro _ ⟨q, rfl⟩ <;> by_cases hq : q ∈ range ι
    · obtain ⟨p, rfl⟩ := hq
      simp only [htrack]
      exact (PlaneMotion.contDiff_shear hFs hHs E).comp (hsm _ ⟨p, rfl⟩)
    · simp only [hrest q hq]
      exact contDiff_const
    all_goals first
      | simp only [hrest q hq]
      | obtain ⟨p, rfl⟩ := hq
        simp only [htrack, h₀ _ ⟨p, rfl⟩, h₁ _ ⟨p, rfl⟩]
  obtain ⟨X, hX, hXe⟩ := exists_isInsertion_of_homotopic (obst := obst) (hW.toPerm_eq_one htp)
    hshom (by
      rintro _ ⟨q, rfl⟩ z
      by_cases hq : q ∈ range ι
      · obtain ⟨p, rfl⟩ := hq
        rw [htrack]
        exact hrectint (haint _ ⟨p, rfl⟩ z)
      · rw [hrest q hq]
        exact PlaneMotion.slots_subset_interior ⟨q, rfl⟩)
    (fun q hq z => by
      by_cases hqr : q ∈ range ι
      · obtain ⟨p, rfl⟩ := hqr
        simp only [htrack, harest p ((hobst₀ p).2 hq), hslot]
      · simp only [hrest q hqr])
  set j : V → V := BraidWord.coordMap F id ∘ (barBend H ∘ Skein.axisAffine ![1, E, 1] 0)
  have hjapp : ∀ x : V, j x = !₂[F (x 0), E * x 1 + H (x 0), x 2] := fun x => by
    ext i
    fin_cases i <;> simp [j, BraidWord.coordMap, barBend_apply, Skein.axisAffine]
  have hjpoint : ∀ w z, j (point w z) = point (shear F H E w) z := fun w z => by
    simp [hjapp, point, shear]
  have hjslot : ∀ p z, j (slotLine p z) = slotLine (ι p) z := fun p z => by
    rw [show slotLine p z = point (slotPoint p) z from (PlaneMotion.point_slotPoint p z).symm,
      show slotLine (ι p) z = point (slotPoint (ι p : ℕ)) z from
        (PlaneMotion.point_slotPoint (ι p) z).symm, hjpoint, hslot]
  have hpos : ∀ e, Skein.IsPositiveEmbedding (standardOrientation 3) e →
      Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j) := fun e he =>
    (isPositiveEmbedding_comp_barBend (isPositiveEmbedding_comp_reparam he hFs hFd) hHs
      (hev.mono fun x hx => hx.2)).comp_axisAffine (fun i => by fin_cases i <;> simp [hE]) 0
  have hjshadow : ∀ x : V, j x = point (shear F H E (shadow x)) (x 2) := fun x => by
    rw [← hjpoint, PlaneMotion.point_shadow]
  have hshadow : ∀ x ∈ slotBox (N + 2), shadow x ∈ rect (N + 2) := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hx
    exact ⟨by simpa [shadow] using h1, by simpa [shadow] using h2⟩
  have hjbox : MapsTo j (slotBox (N + 2)) (slotBox M) := fun x hx => by
    obtain ⟨h1, h2⟩ := hrect (hshadow x hx)
    rw [hjshadow]
    exact ⟨by simpa [point] using h1, by simpa [point] using h2, by simpa [point] using hx.2.2⟩
  -- off the slots of the tree the sheared box has no arc
  have hmiss : ∀ q ∉ range ι, ∀ z, slotLine q z ∉ j '' slotBox (N + 2) := by
    rintro q hq z ⟨x, hx, hxe⟩
    refine hapart _ (hshadow x hx) q hq ?_
    have := congrArg shadow ((hjshadow x).symm.trans hxe)
    rwa [PlaneMotion.shadow_point, show slotLine q z = _ from
      (PlaneMotion.point_slotPoint q z).symm, PlaneMotion.shadow_point] at this
  have hXrest : ∀ q ∉ range ι, X q = slot q := fun q hq => by
    rw [hXe, hrest q hq]
    exact image_congr fun z _ => PlaneMotion.point_slotPoint q z
  have hXι : ∀ p, X (ι p) = j '' X₀ p := fun p => by
    rw [hXe, hX₀e, htrack, image_image]
    exact image_congr fun z _ => (hjpoint _ z).symm
  have hsι : ∀ p, slot (ι p) = j '' slot p := fun p => by
    rw [slot, slot, image_image]
    exact image_congr fun z _ => (hjslot p z).symm
  have hX₀box : ∀ p, X₀ p ⊆ slotBox (N + 2) := fun p => by
    rw [hX₀e]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := interior_subset (haint _ ⟨p, rfl⟩ z)
    exact ⟨by simpa [point] using h1, by simpa [point] using h2, by simpa [point] using hz⟩
  have hunion : ∀ {A : Fin M → Set V} {B : Fin (N + 2) → Set V} {P : Fin M → Prop}
      {Q : Fin (N + 2) → Prop}, (∀ q ∉ range ι, A q = slot q) → (∀ p, A (ι p) = j '' B p) →
      (∀ p, B p ⊆ slotBox (N + 2)) → (∀ p, Q p ↔ P (ι p)) →
      (⋃ (q) (_ : P q), A q) ∩ j '' slotBox (N + 2) = j '' ⋃ (p) (_ : Q p), B p := by
    intro A B P Q hr hA hB hPQ
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hyb⟩
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
      by_cases hqr : q ∈ range ι
      · obtain ⟨p, rfl⟩ := hqr
        rw [hA] at hyq
        exact image_mono (subset_biUnion_of_mem (u := B) ((hPQ p).2 hq)) hyq
      · rw [hr q hqr] at hyq
        obtain ⟨z, -, rfl⟩ := hyq
        exact absurd hyb (hmiss q hqr z)
    · rw [image_iUnion₂]
      refine iUnion₂_subset fun p hp => subset_inter ?_ (image_mono (hB p))
      rw [← hA p]
      exact subset_biUnion_of_mem (u := A) ((hPQ p).1 hp)
  have hout : ∀ p, p ∉ obst₀ ↔ ι p ∉ obst := fun p => not_congr (hobst₀ p)
  have hsbox : ∀ p : Fin (N + 2), slot p ⊆ slotBox (N + 2) := fun p =>
    image_subset_iff.2 fun z hz => slotLine_mem_slotBox p hz
  refine ⟨j, X, X₀, hpos, hjbox, hjslot, hX, hX₀, fun e γ γ' hI => ?_⟩
  have hc₀ := hI.crosses.isInserted_self.crosses_sub (hpos e hI.1) hjbox
    (hunion (fun _ _ => rfl) hsι hsbox hobst₀) (hunion (fun _ _ => rfl) hsι hsbox hout)
  have hinj : Injective e := hI.1.1.injective
  have hWp := hW.toPerm_eq_one htp
  refine ⟨hc₀.isPositiveEmbedding, hc₀.height, hc₀.fixed, hc₀.straight, ?_, fun i => ?_⟩
  · rw [Set.image_comp e j, Set.image_comp e j,
      ← hunion (P := fun q => q ∉ obst) (Q := fun p => p ∉ obst₀) hXrest hXι hX₀box hout,
      image_inter hinj,
      ← hI.2.2.2.2.1, inter_assoc, inter_eq_right.2 (image_mono hjbox.image_subset)]
  · rw [hI.arc_eq hWp hX i]
    conv_lhs => rw [hI.crosses.isInserted_self.arc_eq (map_one _) (isInsertion_slot obst) i]
    rw [union_sdiff_distrib, union_sdiff_distrib]
    congr 1
    rw [Set.image_comp e j, ← image_sdiff hinj, ← image_sdiff hinj]
    congr 1
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, exists_prop]
    constructor <;> rintro ⟨⟨q, hq, hx⟩, hxj⟩ <;> refine ⟨⟨q, hq, ?_⟩, hxj⟩ <;>
      by_cases hqr : q ∈ range ι
    · obtain ⟨p, rfl⟩ := hqr
      rw [hsι] at hx
      exact absurd (image_mono (hsbox p) hx) hxj
    · rwa [hXrest q hqr]
    · obtain ⟨p, rfl⟩ := hqr
      rw [hXι] at hx
      exact absurd (image_mono (hX₀box p) hx) hxj
    · rwa [hXrest q hqr] at hx

end Canon.SlabTangle
