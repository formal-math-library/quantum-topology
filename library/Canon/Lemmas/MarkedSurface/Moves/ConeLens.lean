/-
The disc between two arcs from the centre of a cone patch.
-/
import Canon.Lemmas.MarkedSurface.Moves.Straighten
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.Jordan.Annulus

/-!
# The lens between two arcs of a cone patch

A cone patch at a marked point `m` is the picture `ψ '' T` of a compact set `T` of the plane
under a map `ψ` that is continuous and injective on `T`, with `ψ 0 = m`, in which a diagram `L'`
is a union of arcs from `m` to points `ψ v`, `‖v‖ = 1`, any two of which meet in `m` only.  The
part `Ω` of `T` inside the open unit disc is the target of a chart whose inverse is `ψ`, and the
inside of every compact subset of `insert 0 Ω` through `0` lies in `Ω`.

Let `β` be the first part, from `m` to a point `b`, of one of the arcs and let `α` be another arc
from `m` to `b`, which meets `L'` in `m` and `b` only, both in `ψ '' insert 0 Ω`.  Then the
Jordan curve `α ∪ β` bounds a closed disc in the patch whose interior is open, which contains no
marked point but `m` and which meets `L'` in `β` only: the rest of `L'` in the patch is joined
to the points `ψ v`, which lie outside the curve.

## Main results

* `MarkedSurface.exists_isDisk_of_conePatch`: the disc.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- **The lens of a cone patch.**  Let `ψ` be continuous and injective on the compact set `T` of
the plane, with `ψ 0 = m`, let `Ω ⊆ T` lie in the open unit disc and be the target of a chart
`E` with inverse `ψ`, and let the inside of every compact subset of `insert 0 Ω` through `0` lie
in `Ω`.  Let the part of `L'` in `ψ '' T` be the union of arcs `arc v` from `m` to `ψ v`,
`‖v‖ = 1`, any two of which meet in `m` only, let `arc v₀` be the arc `β` from `m` to `b`
followed by the arc `lam`, and let `α` be an arc from `m` to `b` that meets `L'` in `m` and `b`
only, where `α` and `β` lie in `ψ '' insert 0 Ω`.  Then `α ∪ β` bounds a closed disc `B` with
open interior that meets `M` in `m` only, when `ψ '' T` does, and meets `L'` in `β` only. -/
theorem exists_isDisk_of_conePatch [T2Space S] {M L' α β lam : Set S} {m b : S} {T Ω : Set ℂ}
    {ψ : ℂ → S} {E : OpenPartialHomeomorph S ℂ} {dL : Finset ℂ} {arc : ℂ → Set S} {v₀ : ℂ}
    (hT : IsCompact T) (hψc : ContinuousOn ψ T) (hψi : InjOn ψ T) (hψ0 : ψ 0 = m)
    (hΩ1 : Ω ⊆ ball 0 1) (hΩT : insert 0 Ω ⊆ T) (hEt : E.target = Ω)
    (hEs : ∀ z ∈ Ω, E.symm z = ψ z)
    (hin : ∀ J : Set ℂ, IsCompact J → J ⊆ insert 0 Ω → (0 : ℂ) ∈ J → Jordan.inside J ⊆ Ω)
    (hM : ψ '' T ∩ M = {m}) (hdT : ∀ v ∈ dL, v ∈ T) (hd1 : ∀ v ∈ dL, ‖v‖ = 1)
    (harc : ∀ v ∈ dL, Jordan.IsArc (arc v) m (ψ v))
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ ψ '' T = ⋃ v ∈ dL, arc v) (hv₀ : v₀ ∈ dL) (hβ : Jordan.IsArc β m b)
    (hlam : Jordan.IsArc lam b (ψ v₀)) (hun : β ∪ lam = arc v₀) (hint : β ∩ lam = {b})
    (hα : Jordan.IsArc α m b) (hαL : α ∩ L' = {m, b}) (hαΩ : α ⊆ ψ '' insert 0 Ω)
    (hβΩ : β ⊆ ψ '' insert 0 Ω) :
    ∃ B : Set S, IsDisk B (α ∪ β) ∧ IsOpen (B \ (α ∪ β)) ∧ B ∩ M = {m} ∧ B ∩ L' = β := by
  classical
  have hmb : m ≠ b := hβ.ne
  have h0T : (0 : ℂ) ∈ T := hΩT (mem_insert _ _)
  have hDball : insert (0 : ℂ) Ω ⊆ ball 0 1 :=
    insert_subset (mem_ball_self one_pos) hΩ1
  -- the inverse of `ψ`
  set ι : S → ℂ := Function.invFunOn ψ T with hιdef
  have hι : ContinuousOn ι (ψ '' T) := Jordan.continuousOn_invFunOn hT hψc hψi
  have hιψ : ∀ z ∈ T, ι (ψ z) = z := fun z hz => hψi.leftInvOn_invFunOn hz
  have hψι : ∀ y ∈ ψ '' T, ψ (ι y) = y := fun y hy => Function.invFunOn_eq hy
  have hιi : InjOn ι (ψ '' T) := fun y₁ h₁ y₂ h₂ h => by
    rw [← hψι y₁ h₁, ← hψι y₂ h₂, h]
  have hιm : ι m = 0 := hψ0 ▸ hιψ 0 h0T
  have hDT : ψ '' insert 0 Ω ⊆ ψ '' T := image_mono hΩT
  have hαT : α ⊆ ψ '' T := hαΩ.trans hDT
  have hβT : β ⊆ ψ '' T := hβΩ.trans hDT
  have hιD : ∀ A : Set S, A ⊆ ψ '' insert 0 Ω → ι '' A ⊆ insert 0 Ω := by
    rintro A hA _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hA hy
    rw [hιψ z (hΩT hz)]
    exact hz
  have hψιA : ∀ A : Set S, A ⊆ ψ '' T → ψ '' (ι '' A) = A := by
    intro A hA
    rw [image_image]
    refine Subset.antisymm ?_ fun y hy => ⟨y, hy, hψι y (hA hy)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact show ψ (ι y) ∈ A from (hψι y (hA hy)).symm ▸ hy
  -- the arcs of `L'` in the patch
  have hsubL : ∀ v ∈ dL, arc v ⊆ L' ∩ ψ '' T := fun v hv =>
    hL'.superset.trans' (subset_biUnion_of_mem (u := fun v => arc v) hv)
  have hβarc : β ⊆ arc v₀ := hun ▸ subset_union_left
  have hlamarc : lam ⊆ arc v₀ := hun ▸ subset_union_right
  have hmlam : m ∉ lam := fun h => hmb (hint.subset ⟨hβ.left_mem, h⟩)
  have hαβ : α ∩ β = {m, b} := by
    refine Subset.antisymm (fun y hy => hαL.subset ⟨hy.1, (hsubL v₀ hv₀ (hβarc hy.2)).1⟩) ?_
    rintro y (rfl | rfl)
    · exact ⟨hα.left_mem, hβ.left_mem⟩
    · exact ⟨hα.right_mem, hβ.right_mem⟩
  -- the Jordan curve in the plane
  have hα' : Jordan.IsArc (ι '' α) (ι m) (ι b) := hα.image (hι.mono hαT) (hιi.mono hαT)
  have hβ' : Jordan.IsArc (ι '' β) (ι m) (ι b) := hβ.image (hι.mono hβT) (hιi.mono hβT)
  have hαβ' : ι '' α ∩ ι '' β = {ι m, ι b} := by
    rw [← hιi.image_inter hαT hβT, hαβ, image_pair]
  have hJ : Jordan.IsJordanCurve (ι '' α ∪ ι '' β) := hα'.isJordanCurve_union hβ'.symm hαβ'
  set J : Set ℂ := ι '' α ∪ ι '' β with hJdef
  have hJD : J ⊆ insert 0 Ω := union_subset (hιD α hαΩ) (hιD β hβΩ)
  have h0J : (0 : ℂ) ∈ J := Or.inl ⟨m, hα.left_mem, hιm⟩
  have hinΩ : Jordan.inside J ⊆ Ω := hin J hJ.isCompact hJD h0J
  have hcellD : Jordan.cell J ⊆ insert 0 Ω :=
    union_subset (hinΩ.trans (subset_insert _ _)) hJD
  have hcellT : Jordan.cell J ⊆ T := hcellD.trans hΩT
  have hψJ : ψ '' J = α ∪ β := by
    rw [hJdef, image_union, hψιA α hαT, hψιA β hβT]
  have hout : (ball (0 : ℂ) 1)ᶜ ⊆ Jordan.outside J :=
    Jordan.compl_ball_subset_outside hJ.isCompact (hJD.trans hDball)
  -- a connected set off the curve which reaches the unit circle misses the disc
  have key : ∀ A : Set S, IsPreconnected A → A ⊆ ψ '' T → Disjoint A (α ∪ β) → ∀ w ∈ T,
      ‖w‖ = 1 → ψ w ∈ A → ∀ z ∈ Jordan.cell J, ψ z ∉ A := by
    intro A hA hAT hdis w hwT hw1 hwA z hz hzA
    have hdis' : Disjoint (ι '' A) J := by
      rw [disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ hyJ
      have hmem : ∃ y' ∈ α ∪ β, ι y' = ι y := by
        rcases hyJ with ⟨y', hy', h⟩ | ⟨y', hy', h⟩
        · exact ⟨y', Or.inl hy', h⟩
        · exact ⟨y', Or.inr hy', h⟩
      obtain ⟨y', hy', h⟩ := hmem
      have hy'T : y' ∈ ψ '' T := hy'.elim (fun h => hαT h) fun h => hβT h
      rw [hιi hy'T (hAT hy) h] at hy'
      exact hdis.le_bot ⟨hy, hy'⟩
    have hsub : ι '' A ⊆ Jordan.outside J :=
      Jordan.subset_outside_of_isPreconnected (hA.image ι (hι.mono hAT)) hdis'
        ⟨ψ w, hwA, hιψ w hwT⟩ (hout (by simp [hw1]))
    exact (Jordan.disjoint_cell_outside J).le_bot ⟨hz, hsub ⟨ψ z, hzA, hιψ z (hcellT hz)⟩⟩
  refine ⟨ψ '' Jordan.cell J, ?_, ?_, ?_, ?_⟩
  · exact hψJ ▸ (isDisk_cell hJ).image_of_injOn (hψc.mono hcellT) (hψi.mono hcellT)
  · have heq : ψ '' Jordan.cell J \ (α ∪ β) = E.symm '' Jordan.inside J := by
      rw [← hψJ, ← (hψi.mono hcellT).image_sdiff_subset (Jordan.subset_cell J)]
      have hdiff : Jordan.cell J \ J = Jordan.inside J := by
        ext z
        refine ⟨fun hz => hz.1.resolve_right hz.2, fun hz => ⟨Or.inl hz, ?_⟩⟩
        exact Jordan.inside_subset_compl hz
      rw [hdiff]
      exact (image_congr fun z hz => hEs z (hinΩ hz)).symm
    rw [heq]
    exact E.isOpen_image_symm_of_subset_target hJ.isOpen_inside (hinΩ.trans hEt.ge)
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨⟨z, hz, rfl⟩, hyM⟩
      exact hM.subset ⟨⟨z, hcellT hz, rfl⟩, hyM⟩
    · rintro y rfl
      exact ⟨⟨0, Jordan.subset_cell J h0J, hψ0⟩, (hM.superset rfl).2⟩
  · refine Subset.antisymm ?_ fun y hy => ⟨?_, (hsubL v₀ hv₀ (hβarc hy)).1⟩
    · rintro y ⟨⟨z, hz, rfl⟩, hyL⟩
      obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 (hL'.subset ⟨hyL, ⟨z, hcellT hz, rfl⟩⟩)
      by_contra hyβ
      by_cases hwv : w = v₀
      · subst hwv
        have hylam : ψ z ∈ lam := (hun.superset hyw).resolve_left hyβ
        have hyb : ψ z ≠ b := fun h => hyβ (h ▸ hβ.right_mem)
        refine key (lam \ {b}) hlam.isPreconnected_diff_left
          (sdiff_subset.trans (hlamarc.trans ((hsubL w hw).trans inter_subset_right))) ?_
          w (hdT w hw) (hd1 w hw) ⟨hlam.right_mem, hlam.ne.symm⟩ z hz ⟨hylam, hyb⟩
        rw [disjoint_left]
        rintro x ⟨hxlam, hxb⟩ (hxα | hxβ)
        · rcases hαL.subset ⟨hxα, (hsubL w hw (hlamarc hxlam)).1⟩ with rfl | rfl
          · exact hmlam hxlam
          · exact hxb rfl
        · exact hxb (hint.subset ⟨hxβ, hxlam⟩)
      · have hym : ψ z ≠ m := fun h => hyβ (h ▸ hβ.left_mem)
        have hmeet : ∀ x ∈ arc w, x ∈ arc v₀ → x = m := fun x hx hx' =>
          (hdisj w hw v₀ hv₀ hwv).subset ⟨hx, hx'⟩
        refine key (arc w \ {m}) (harc w hw).isPreconnected_diff_left
          (sdiff_subset.trans ((hsubL w hw).trans inter_subset_right)) ?_
          w (hdT w hw) (hd1 w hw) ⟨(harc w hw).right_mem, (harc w hw).ne.symm⟩ z hz ⟨hyw, hym⟩
        rw [disjoint_left]
        rintro x ⟨hxw, hxm⟩ (hxα | hxβ)
        · rcases hαL.subset ⟨hxα, (hsubL w hw hxw).1⟩ with rfl | rfl
          · exact hxm rfl
          · exact hxm (hmeet x hxw (hβarc hβ.right_mem))
        · exact hxm (hmeet x hxw (hβarc hxβ))
    · exact ⟨ι y, Jordan.subset_cell J (Or.inr ⟨y, hy, rfl⟩), hψι y (hβT hy)⟩

end MarkedSurface
