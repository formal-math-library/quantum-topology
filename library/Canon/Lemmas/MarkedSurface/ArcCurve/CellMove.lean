/-
Moving a set inside the image of a closed disc whose open disc is embedded.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Jordan.PushAcross
import Canon.MarkedSurface.CurveDiagram

/-!
# Moves inside a cell of a surface

A cell of a Hausdorff space is given by a map of the closed unit disc which is injective on the
open disc, with open image there, disjoint from the image of the circle.  The circle may be mapped
with identifications: its points may go to marked points, and two of its arcs may have one image.
A homeomorphism of the plane that moves only points of the open disc descends to the space and is
the end of an isotopy; if no marked point lies in the open cell, this is an ambient isotopy of the
marked space.

## Main results

* `MarkedSurface.continuous_cellExtend`: a family of self-maps of the disc fixing the circle
  descends continuously to the space.
* `MarkedSurface.exists_homeomorph_cellMove`: the move.
* `MarkedSurface.ambientIsotopic_of_crosscuts`: a crosscut of a cell is replaced by another with
  the same ends.
-/

open Set Metric Topology Function

namespace MarkedSurface

variable {S : Type*} {ψ : ℂ → S}

open Classical in
/-- The self-map of `S` which is `ψ ∘ R` read through `ψ` on the open cell, and the identity
elsewhere. -/
noncomputable def cellExtend (ψ : ℂ → S) (R : ℂ → ℂ) (x : S) : S :=
  if x ∈ ψ '' ball (0 : ℂ) 1 then ψ (R (invFunOn ψ (ball 0 1) x)) else x

/-- Off the open cell the extension is the identity. -/
theorem cellExtend_of_notMem {R : ℂ → ℂ} {x : S} (hx : x ∉ ψ '' ball (0 : ℂ) 1) :
    cellExtend ψ R x = x :=
  if_neg hx

/-- On the closed cell the extension of a map fixing the circle is the map read through `ψ`. -/
theorem cellExtend_apply (hinj : InjOn ψ (ball (0 : ℂ) 1))
    (hdis : Disjoint (ψ '' ball (0 : ℂ) 1) (ψ '' sphere (0 : ℂ) 1)) {R : ℂ → ℂ}
    (hR : ∀ z, 1 ≤ ‖z‖ → R z = z) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    cellExtend ψ R (ψ z) = ψ (R z) := by
  by_cases hzb : z ∈ ball (0 : ℂ) 1
  · rw [cellExtend, if_pos (mem_image_of_mem ψ hzb), hinj.leftInvOn_invFunOn hzb]
  · have h1 : 1 ≤ ‖z‖ := not_lt.1 fun h => hzb (mem_ball_zero_iff.2 h)
    have hzs : z ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) h1)
    rw [hR z h1, cellExtend_of_notMem fun h => disjoint_left.1 hdis h (mem_image_of_mem ψ hzs)]

variable [TopologicalSpace S]

/-- Maps of the plane fixing everything outside the open disc and mapping it into itself descend
along a cell continuously in a parameter. -/
theorem continuous_cellExtend [T2Space S] (hc : ContinuousOn ψ (closedBall (0 : ℂ) 1))
    (hinj : InjOn ψ (ball (0 : ℂ) 1)) (hopen : IsOpen (ψ '' ball (0 : ℂ) 1))
    (hdis : Disjoint (ψ '' ball (0 : ℂ) 1) (ψ '' sphere (0 : ℂ) 1))
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (R : Y → ℂ → ℂ)
    (hRc : Continuous fun p : Y × ℂ => R p.1 p.2) (hR : ∀ y z, 1 ≤ ‖z‖ → R y z = z)
    (hRm : ∀ y, MapsTo (R y) (closedBall 0 1) (closedBall 0 1)) :
    Continuous fun p : Y × S => cellExtend ψ (R p.1) p.2 := by
  have hD : IsCompact (ψ '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hc
  have hcov : univ ×ˢ (ψ '' closedBall (0 : ℂ) 1) ∪ univ ×ˢ (ψ '' ball (0 : ℂ) 1)ᶜ =
      (univ : Set (Y × S)) := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : p.2 ∈ ψ '' ball (0 : ℂ) 1
    · exact Or.inl ⟨trivial, image_mono ball_subset_closedBall h⟩
    · exact Or.inr ⟨trivial, h⟩
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hD.isClosed)
    (isClosed_univ.prod hopen.isClosed_compl)
  · -- through the quotient map from the product with the closed disc
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    let q : Y × closedBall (0 : ℂ) 1 → (univ ×ˢ (ψ '' closedBall (0 : ℂ) 1) : Set (Y × S)) :=
      fun p => ⟨(p.1, ψ p.2), trivial, mem_image_of_mem ψ p.2.2⟩
    have hψc : Continuous fun p : Y × closedBall (0 : ℂ) 1 => ψ p.2 :=
      hc.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p => p.2.2
    have hqc : Continuous q := (continuous_fst.prodMk hψc).subtype_mk _
    have hqs : Surjective q := by
      rintro ⟨⟨y, x⟩, -, z, hz, hzx⟩
      exact ⟨(y, ⟨z, hz⟩), Subtype.ext (Prod.ext rfl hzx)⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hqc.isClosedMap.isQuotientMap hqc hqs).continuous_iff]
    have hcomp : ((univ ×ˢ (ψ '' closedBall (0 : ℂ) 1)).domRestrict
        fun p : Y × S => cellExtend ψ (R p.1) p.2) ∘ q = fun p => ψ (R p.1 p.2) :=
      funext fun p => cellExtend_apply hinj hdis (hR p.1) p.2.2
    rw [hcomp]
    exact hc.comp_continuous
      (hRc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      fun p => hRm p.1 p.2.2
  · exact continuous_snd.continuousOn.congr fun p hp => cellExtend_of_notMem hp.2

/-- A homeomorphism of the plane which fixes the points outside the open unit disc maps the
closed disc and the open disc into themselves. -/
theorem mapsTo_of_forall_eq (Q : ℂ ≃ₜ ℂ) (hQ : ∀ z : ℂ, 1 ≤ ‖z‖ → Q z = z) :
    MapsTo Q (closedBall 0 1) (closedBall 0 1) ∧ MapsTo Q (ball 0 1) (ball 0 1) := by
  have key : ∀ z, 1 ≤ ‖Q z‖ → Q z = z := fun z h => Q.injective (hQ (Q z) h)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    rw [mem_closedBall_zero_iff] at hz
    rw [key z h.le] at h
    linarith
  · by_contra h
    rw [mem_ball_zero_iff, not_lt] at h
    rw [mem_ball_zero_iff] at hz
    rw [key z h] at h
    linarith

/-- **A move inside a cell.**  Let `ψ` map the closed disc into a Hausdorff space so that the
open disc goes injectively onto an open set which meets neither the image of the circle nor the
set `M`.  For every homeomorphism `P` of the plane that moves only points of the open disc there
is a homeomorphism of the space which is `P` read through `ψ` on the closed cell, the identity
off the open cell, and carries every set to an ambient isotopic one. -/
theorem exists_homeomorph_cellMove [T2Space S] {M : Set S}
    (hc : ContinuousOn ψ (closedBall (0 : ℂ) 1))
    (hinj : InjOn ψ (ball (0 : ℂ) 1)) (hopen : IsOpen (ψ '' ball (0 : ℂ) 1))
    (hdis : Disjoint (ψ '' ball (0 : ℂ) 1) (ψ '' sphere (0 : ℂ) 1))
    (hM : Disjoint (ψ '' ball (0 : ℂ) 1) M) (P : ℂ ≃ₜ ℂ) (hP : ∀ z, 1 ≤ ‖z‖ → P z = z) :
    ∃ h : S ≃ₜ S, (∀ z ∈ closedBall (0 : ℂ) 1, h (ψ z) = ψ (P z)) ∧
      (∀ x ∉ ψ '' ball (0 : ℂ) 1, h x = x) ∧ ∀ K, AmbientIsotopic M K (h '' K) := by
  obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨfix⟩ := Jordan.exists_isotopy_of_forall_one_le_norm P hP
  have hsymm : ∀ t z, 1 ≤ ‖z‖ → (Ψ t).symm z = z := fun t z hz => by
    rw [Homeomorph.symm_apply_eq, hΨfix t z hz]
  have hext : ∀ (Q : ℂ ≃ₜ ℂ), (∀ z : ℂ, 1 ≤ ‖z‖ → Q z = z) →
      LeftInverse (cellExtend ψ Q.symm) (cellExtend ψ Q) ∧ Continuous (cellExtend ψ Q) := by
    intro Q hQ
    have hQs : ∀ z : ℂ, 1 ≤ ‖z‖ → Q.symm z = z := fun z hz => by
      rw [Homeomorph.symm_apply_eq, hQ z hz]
    refine ⟨fun x => ?_, ?_⟩
    · by_cases hx : x ∈ ψ '' ball (0 : ℂ) 1
      · obtain ⟨z, hz, rfl⟩ := hx
        rw [cellExtend_apply hinj hdis hQ (ball_subset_closedBall hz), cellExtend_apply hinj hdis
          hQs (ball_subset_closedBall ((mapsTo_of_forall_eq Q hQ).2 hz)), Q.symm_apply_apply]
      · rw [cellExtend_of_notMem hx, cellExtend_of_notMem hx]
    · exact (continuous_cellExtend hc hinj hopen hdis (fun _ : unitInterval => ⇑Q)
        (Q.continuous.comp continuous_snd) (fun _ => hQ) fun _ => (mapsTo_of_forall_eq Q hQ).1).comp
        ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)
  let h : unitInterval → S ≃ₜ S := fun t =>
    { toFun := cellExtend ψ (Ψ t)
      invFun := cellExtend ψ (Ψ t).symm
      left_inv := (hext _ (hΨfix t)).1
      right_inv := (hext _ (hsymm t)).1
      continuous_toFun := (hext _ (hΨfix t)).2
      continuous_invFun := (hext _ (hsymm t)).2 }
  have hoff : ∀ t, ∀ x ∉ ψ '' ball (0 : ℂ) 1, h t x = x := fun t x hx => cellExtend_of_notMem hx
  have hzero : h 0 = Homeomorph.refl S := by
    ext x
    by_cases hx : x ∈ ψ '' ball (0 : ℂ) 1
    · obtain ⟨z, hz, rfl⟩ := hx
      show cellExtend ψ (Ψ 0) (ψ z) = ψ z
      rw [cellExtend_apply hinj hdis (hΨfix 0) (ball_subset_closedBall hz), hΨ0]
      rfl
    · exact hoff 0 x hx
  refine ⟨h 1, fun z hz => ?_, hoff 1, fun K => ⟨h,
    continuous_cellExtend hc hinj hopen hdis (fun t z => Ψ t z) hΨc hΨfix
      (fun t => (mapsTo_of_forall_eq _ (hΨfix t)).1),
    hzero, fun t x hx => hoff t x fun hx' => disjoint_left.1 hM hx' hx, rfl⟩⟩
  show cellExtend ψ (Ψ 1) (ψ z) = ψ (P z)
  rw [cellExtend_apply hinj hdis (hΨfix 1) hz, hΨ1]

/-- **Replacing a crosscut of a cell.**  If a set meets an open cell of the space in a crosscut, it
is ambient isotopic to the set in which that crosscut is replaced by any other one with the same
ends. -/
theorem ambientIsotopic_of_crosscuts [T2Space S] {M : Set S}
    (hc : ContinuousOn ψ (closedBall (0 : ℂ) 1))
    (hinj : InjOn ψ (ball (0 : ℂ) 1)) (hopen : IsOpen (ψ '' ball (0 : ℂ) 1))
    (hdis : Disjoint (ψ '' ball (0 : ℂ) 1) (ψ '' sphere (0 : ℂ) 1))
    (hM : Disjoint (ψ '' ball (0 : ℂ) 1) M) {C : Set S} {L L' : Set ℂ} {p q : ℂ}
    (hL : Jordan.IsArc L p q) (hL' : Jordan.IsArc L' p q) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hLb : L ⊆ ball (0 : ℂ) 1 ∪ {p, q}) (hL'b : L' ⊆ ball (0 : ℂ) 1 ∪ {p, q})
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ C ↔ z ∈ L) :
    AmbientIsotopic M C (C \ ψ '' ball (0 : ℂ) 1 ∪ ψ '' (L' ∩ ball (0 : ℂ) 1)) := by
  have hfr : ∀ x : ℂ, ‖x‖ = 1 → x ∈ frontier (closedBall (0 : ℂ) 1) := fun x hx => by
    rw [frontier_closedBall _ one_ne_zero]
    exact mem_sphere_zero_iff_norm.2 hx
  obtain ⟨P, hP, hPL⟩ := Jordan.exists_homeomorph_crosscut_of_convex (convex_closedBall (0 : ℂ) 1)
    (isCompact_closedBall 0 1) hL hL' (hfr p hp) (hfr q hq)
    (by rwa [interior_closedBall _ one_ne_zero]) (by rwa [interior_closedBall _ one_ne_zero])
  have hP1 : ∀ z : ℂ, 1 ≤ ‖z‖ → P z = z := fun z hz => hP z (by
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff]
    exact not_lt.2 hz)
  obtain ⟨h, hψ, hoff, hiso⟩ := exists_homeomorph_cellMove hc hinj hopen hdis hM P hP1
  have hball := (mapsTo_of_forall_eq P hP1).2
  suffices himg : h '' C = C \ ψ '' ball (0 : ℂ) 1 ∪ ψ '' (L' ∩ ball (0 : ℂ) 1) by
    rw [← himg]
    exact hiso C
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hyb : y ∈ ψ '' ball (0 : ℂ) 1
    · obtain ⟨z, hz, rfl⟩ := hyb
      rw [hψ z (ball_subset_closedBall hz)]
      exact Or.inr ⟨P z, ⟨hPL ▸ mem_image_of_mem P ((hC z hz).1 hy), hball hz⟩, rfl⟩
    · rw [hoff y hyb]
      exact Or.inl ⟨hy, hyb⟩
  · rintro (⟨hx, hxb⟩ | ⟨_, ⟨hzL, hzb⟩, rfl⟩)
    · exact ⟨x, hx, hoff x hxb⟩
    · rw [← hPL] at hzL
      obtain ⟨z, hz, rfl⟩ := hzL
      have hzb' : z ∈ ball (0 : ℂ) 1 := by
        rcases hLb hz with h' | h' | h'
        · exact h'
        all_goals
          subst h'
          rw [hP1 _ (by linarith)] at hzb
          exact hzb
      exact ⟨ψ z, (hC z hzb').2 hz, hψ z (ball_subset_closedBall hzb')⟩

end MarkedSurface
