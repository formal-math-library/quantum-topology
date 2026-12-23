/-
Top pairs of ends beside an added loop.
-/
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Setup
import Canon.Lemmas.Skein.RogerYangStack
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Resolving the highest pair beside an added loop

A loop in a ball that does not meet the line over `v` is not moved when the two highest ends at
`v` are made standard, so the resolutions of a link with such a loop added are those of the link
with the loop added.

## Main results

* `Skein.RogerYang.Quantum.exists_trivialLoop_resolutions`: for a trivial loop.
* `Skein.RogerYang.Quantum.exists_punctureLoop_resolutions`: for a loop around another puncture.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- A link with the standard annulus of a ball that it does not meet added is a link. -/
theorem exists_link_union_annulus (hφ : IsOrientedBall (thickenedOrientation o) φ₀)
    (hA : ∀ p ∈ standardAnnulus, (φ₀ p).1 ∉ V) {L : Link V}
    (hd : Disjoint (φ₀ '' standardBall) L.1) :
    ∃ L' : Link V, L'.1 = L.1 ∪ φ₀ '' standardAnnulus := by
  obtain ⟨n, m, c, a, hca, hset⟩ := L.2
  set β : Fin 1 → ℝ × ℝ → Sbar × ℝ := fun _ q => φ₀ (tiltedBand 0 q)
  have hband : bandSet β = φ₀ '' standardAnnulus := by
    rw [bandSet_comp φ₀ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hsys : bandSystemSet β (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) = φ₀ '' standardAnnulus := by
    rw [bandSystemSet, hband]
    simp [arcBandSet]
  have hloop : IsLinkParam V β (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) := by
    refine ⟨SkeinModule.isBandFamily_comp_tiltedBand hφ 0, ?_, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    · rw [hband]
      rintro _ ⟨q, hq, rfl⟩
      exact hA q hq
    · simp [arcBandSet]
  have hdis : Disjoint (bandSystemSet c a)
      (bandSystemSet β (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ)) := by
    rw [hsys, ← hset]
    exact (hd.mono_left (image_mono standardAnnulus_subset_standardBall)).symm
  exact ⟨⟨L.1 ∪ φ₀ '' standardAnnulus, _, _, _, _, hca.append hloop hdis,
    by rw [TangleStack.bandSystemSet_append, hsys, ← hset]⟩, rfl⟩

/-- **Resolutions beside an annulus.**  If the ball of an added annulus does not meet the line over
`v`, where the link has two ends, the link and the link with the annulus added have top
resolutions that differ by the annulus, in a ball missed by them. -/
theorem exists_annulus_resolutions (hV : V.Finite) {v : Sbar} (hv : v ∈ V)
    (hφ : IsOrientedBall (thickenedOrientation o) φ₀)
    (hA : ∀ p ∈ standardAnnulus, (φ₀ p).1 ∉ V) (hline : ∀ y, (v, y) ∉ φ₀ '' standardBall)
    {L L' : Link V} (hd : Disjoint (φ₀ '' standardBall) L.1)
    (hL' : L'.1 = L.1 ∪ φ₀ '' standardAnnulus) (h : 1 < endsIn L {v}) :
    ∃ Ll Lr Ll' Lr' : Link V, IsTopResolution o v L Ll Lr ∧ IsTopResolution o v L' Ll' Lr' ∧
      (Disjoint (φ₀ '' standardBall) Ll.1 ∧ Ll'.1 = Ll.1 ∪ φ₀ '' standardAnnulus) ∧
      (Disjoint (φ₀ '' standardBall) Lr.1 ∧ Lr'.1 = Lr.1 ∪ φ₀ '' standardAnnulus) := by
  obtain ⟨n, m, c, a, q, q', hP, hL, hne, hq, hq'⟩ := exists_ends_of_one_lt_endsIn hv h
  set K := φ₀ '' standardBall
  have hK : IsCompact K := isCompact_standardBall.image hφ.1.continuous
  obtain ⟨Ξ, L₁, Ll, Lr, φ, hΞ, hfix, hL₁, hball, hφK, htop, ⟨e1, e2, e3, e4, e5⟩, -⟩ :=
    exists_topTriple o hV hv hP hL hne hq hq' hK hline
  obtain ⟨L₂, hL₂, hmk, -⟩ := hΞ.exists_link L
  obtain rfl : L₂ = L₁ := Subtype.ext (hL₂.trans hL₁.symm)
  obtain ⟨L₁', hL₁', hmk', -⟩ := hΞ.exists_link L'
  set ring := φ₀ '' standardAnnulus
  have hring : ring ⊆ K := image_mono standardAnnulus_subset_standardBall
  have hL₁ring : L₁'.1 = L₂.1 ∪ ring := by
    rw [hL₁', hL', hL₂, image_union]
    congr 1
    exact (image_congr fun x hx => hfix 1 x (hring hx)).trans (image_id' _)
  have hdK : Disjoint K L₂.1 := by
    rw [hL₂, disjoint_left]
    rintro x hx ⟨l, hl, rfl⟩
    have := (Ξ 1).injective (hfix 1 _ hx)
    exact disjoint_left.1 hd (this ▸ hx) hl
  have hres : ∀ {A : Link V},
      L₂.1 \ φ '' standardBall = A.1 \ φ '' standardBall → Disjoint K A.1 := by
    intro A hout
    rw [disjoint_left]
    intro x hx hA'
    by_cases hxφ : x ∈ φ '' standardBall
    · exact disjoint_left.1 hφK hxφ hx
    · exact disjoint_left.1 hdK hx (hout.symm.subset ⟨hA', hxφ⟩).1
  have hin : ∀ A : Set (Sbar × ℝ), (A ∪ ring) ∩ φ '' standardBall = A ∩ φ '' standardBall :=
    fun A => by
      rw [union_inter_distrib_right, (hφK.symm.mono_left hring).inter_eq, union_empty]
  obtain ⟨Ll', hl'⟩ := exists_link_union_annulus hφ hA (hres e4)
  obtain ⟨Lr', hr'⟩ := exists_link_union_annulus hφ hA (hres e5)
  refine ⟨Ll, Lr, Ll', Lr', ⟨φ, L₂, hmk.symm, ⟨hball, e1, e2, e3, e4, e5⟩, htop⟩,
    ⟨φ, L₁', hmk'.symm, ⟨hball, ?_, ?_, ?_, ?_, ?_⟩, fun y hy => ?_⟩,
    ⟨hres e4, hl'⟩, ⟨hres e5, hr'⟩⟩
  · rw [hL₁ring, hin, e1]
  · rw [hl', hin, e2]
  · rw [hr', hin, e3]
  · rw [hL₁ring, hl', union_sdiff_distrib, union_sdiff_distrib, e4]
  · rw [hL₁ring, hr', union_sdiff_distrib, union_sdiff_distrib, e5]
  · rw [hL₁ring] at hy
    exact hy.elim (htop y) fun hy' => absurd (hring hy') (hline y)

/-- A trivial loop is not moved by resolving a highest pair. -/
theorem exists_trivialLoop_resolutions (hV : V.Finite) (v : V) {L L' : Link V}
    (h : IsTrivialLoopUnion o L L') (hv : 1 < endsIn L {v.1}) :
    ∃ Ll Lr Ll' Lr', IsTopResolution o v.1 L Ll Lr ∧ IsTopResolution o v.1 L' Ll' Lr' ∧
      IsTrivialLoopUnion o Ll Ll' ∧ IsTrivialLoopUnion o Lr Lr' := by
  obtain ⟨φ₀, hφ, hb, hd, hL'⟩ := h
  obtain ⟨Ll, Lr, Ll', Lr', hT, hT', ⟨hdl, hl⟩, hdr, hr⟩ :=
    exists_annulus_resolutions hV v.2 hφ
      (fun p hp => hb p (standardAnnulus_subset_standardBall hp))
      (fun y ⟨p, hp, e⟩ => hb p hp (e ▸ v.2)) hd hL' hv
  exact ⟨Ll, Lr, Ll', Lr', hT, hT', ⟨φ₀, hφ, hb, hdl, hl⟩, φ₀, hφ, hb, hdr, hr⟩

/-- A loop around a puncture is not moved by resolving a highest pair at another one. -/
theorem exists_punctureLoop_resolutions (hV : V.Finite) {v v₀ : V} (hne : v₀ ≠ v)
    {L L' : Link V} (h : IsPunctureLoopUnion o v₀.1 L L') (hv : 1 < endsIn L {v.1}) :
    ∃ Ll Lr Ll' Lr', IsTopResolution o v.1 L Ll Lr ∧ IsTopResolution o v.1 L' Ll' Lr' ∧
      IsPunctureLoopUnion o v₀.1 Ll Ll' ∧ IsPunctureLoopUnion o v₀.1 Lr Lr' := by
  obtain ⟨φ₀, hφ, hd, hL'⟩ := h
  obtain ⟨hφo, ψ, g, hg, hψ, hφe, hiff⟩ := hφ
  obtain ⟨Ll, Lr, Ll', Lr', hT, hT', ⟨hdl, hl⟩, hdr, hr⟩ :=
    exists_annulus_resolutions hV v.2 hφo
      (fun p hp hpV => by
        obtain ⟨h0, h1⟩ := (hiff p (standardAnnulus_subset_standardBall hp)).1 hpV
        have := hp.2.1
        rw [h0, h1] at this
        norm_num at this)
      (fun y ⟨p, hp, e⟩ => by
        obtain ⟨h0, h1⟩ := (hiff p hp).1 (e ▸ v.2)
        rw [hφe, h0, h1, hψ] at e
        exact hne (Subtype.ext (congrArg Prod.fst e)))
      hd hL' hv
  exact ⟨Ll, Lr, Ll', Lr', hT, hT', ⟨φ₀, ⟨hφo, ψ, g, hg, hψ, hφe, hiff⟩, hdl, hl⟩,
    φ₀, ⟨hφo, ψ, g, hg, hψ, hφe, hiff⟩, hdr, hr⟩

end Skein.RogerYang.Quantum
