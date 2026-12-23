/-
The presented mirror group of a listed complex is the mirror group of its walk subgroups.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Presentation
import Canon.Lemmas.LowDimensionalTopology.Mirror.Group

/-!
# Mirrors at the classes of a sublist

Choose one label in each class of labels joined by walks of the sublist.  The presented group with
a mirror at every label is then the mirror group of the presented group of the list for the
subgroups of closed walks at the chosen labels, the mirror of a class being the mirror at its
label; along a walk of the sublist the mirrors are conjugate by the value of the walk.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.walkSubgroup`, `mem_walkSubgroup`: the values of closed walks.
* `LowDimensionalTopology.ListedGroup.exists_mirrorEquiv`: the isomorphism.
-/

open NormalSurfaces.Conjugacy (walkVal)

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)} {P L : List (List ℕ)} {a v w : ℕ}

/-- The value of a walk in the presented group of the list. -/
def walkElt (c : ℕ × List (List ℕ)) (P : List (List ℕ)) (l : List ℕ) :
    listedGroup (listPresentation c P) :=
  toListed c P (walkVal (stepVal c) l)

/-- A walk in a sublist each member of which lies in a member is a walk. -/
theorem isWalk_of_sublist (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) {l : List ℕ}
    (h : isWalk (c.1, L) v w l) : isWalk c v w l := by
  have hsame : ∀ {x y}, SameMember (c.1, L) x y → SameMember c x y :=
    fun ⟨hx, hy, m, hm, hxm, hym⟩ =>
      let ⟨M, hM, hsub⟩ := hL m hm
      ⟨hx, hy, M, hM, hsub hxm, hsub hym⟩
  induction h using walk_induction with
  | base hb => exact isWalk_singleton.2 ⟨rfl, rfl, hsame (sameMember_left hb)⟩
  | step x y r hw hxy hr ih => exact isWalk_cons_cons.2 ⟨rfl, hsame hxy, ih⟩

/-- The subgroup of the closed walks of the sublist at a label. -/
def walkSubgroup (c : ℕ × List (List ℕ)) (P L : List (List ℕ)) (v : ℕ) :
    Subgroup (listedGroup (listPresentation c P)) :=
  Subgroup.closure {g | ∃ l, isWalk (c.1, L) v v l ∧ walkElt c P l = g}

/-- Closed walks form the subgroup. -/
theorem mem_walkSubgroup (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) (hv : SameMember (c.1, L) v v)
    {g : listedGroup (listPresentation c P)} :
    g ∈ walkSubgroup c P L v ↔ ∃ l, isWalk (c.1, L) v v l ∧ walkElt c P l = g := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩, map_one _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨l', hl', rfl⟩ := hy
    refine ⟨_, (isWalk_append hl hl').1, ?_⟩
    rw [walkElt, (isWalk_append (isWalk_of_sublist hL hl) (isWalk_of_sublist hL hl')).2, map_mul]
    rfl
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine ⟨_, (isWalk_reverse hl).1, ?_⟩
    rw [walkElt, (isWalk_reverse (isWalk_of_sublist hL hl)).2, map_inv]
    rfl

/-- **The presented mirror group is the mirror group of the walk subgroups**, for one label in
each class of the sublist. -/
theorem exists_mirrorEquiv (h : treeTest c a P = true) (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M)
    {ι : Type*} (rep : ι → ℕ) (hmem : ∀ j, SameMember (c.1, L) (rep j) (rep j))
    (hrep : ∀ v, SameMember (c.1, L) v v → ∃! j, ∃ l, isWalk (c.1, L) (rep j) v l) :
    ∃ e : listedGroup (mirrorPresentation c P L) ≃*
        MirrorGroup (fun j => walkSubgroup c P L (rep j)),
      (∀ g, e (mirrorIncl h L g) = MirrorGroup.incl _ g) ∧
      (∀ j, e (mirrorVal c P L (rep j)) = MirrorGroup.mirror _ j) ∧
      ∀ j l v, isWalk (c.1, L) (rep j) v l → e (mirrorVal c P L v) =
        MirrorGroup.incl _ (walkElt c P l)⁻¹ * MirrorGroup.mirror _ j *
          MirrorGroup.incl _ (walkElt c P l) := by
  classical
  set H := fun j => walkSubgroup c P L (rep j) with hH
  let s : ℕ → MirrorGroup H := fun v =>
    if hv : SameMember (c.1, L) v v then
      MirrorGroup.incl H (walkElt c P (hrep v hv).exists.choose_spec.choose)⁻¹ *
        MirrorGroup.mirror H (hrep v hv).exists.choose *
        MirrorGroup.incl H (walkElt c P (hrep v hv).exists.choose_spec.choose)
    else 1
  have hs : ∀ j l v, isWalk (c.1, L) (rep j) v l → s v =
      MirrorGroup.incl H (walkElt c P l)⁻¹ * MirrorGroup.mirror H j *
        MirrorGroup.incl H (walkElt c P l) := by
    intro j l v hl
    have hv := sameMember_right hl
    simp only [s, dif_pos hv]
    have hspec := (hrep v hv).exists.choose_spec.choose_spec
    obtain rfl : j = (hrep v hv).exists.choose := (hrep v hv).unique ⟨l, hl⟩ ⟨_, hspec⟩
    generalize (hrep v hv).exists.choose_spec.choose = l₀ at hspec ⊢
    have hin : walkElt c P l₀ * (walkElt c P l)⁻¹ ∈ H (hrep v hv).exists.choose := by
      refine (mem_walkSubgroup hL (hmem _)).2 ⟨_, (isWalk_append hspec (isWalk_reverse hl).1).1, ?_⟩
      rw [walkElt, (isWalk_append (isWalk_of_sublist hL hspec)
        (isWalk_reverse (isWalk_of_sublist hL hl)).1).2,
        (isWalk_reverse (isWalk_of_sublist hL hl)).2, map_mul, map_inv]
      rfl
    generalize hu : walkElt c P l₀ * (walkElt c P l)⁻¹ = u at hin
    rw [← inv_mul_cancel_right (walkElt c P l₀) (walkElt c P l),
      show walkElt c P l₀ * (walkElt c P l)⁻¹ = u from hu]
    have hcomm := (MirrorGroup.commute_mirror H hin).eq
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc] at hcomm ⊢
    rw [← mul_assoc (MirrorGroup.mirror H _) (MirrorGroup.incl H u), ← hcomm, mul_assoc,
      inv_mul_cancel_left]
  have hsq : ∀ v, SameMember (c.1, L) v v → s v * s v = 1 := by
    intro v hv
    simp only [s, dif_pos hv, map_inv]
    set u := MirrorGroup.incl H (walkElt c P (hrep v hv).exists.choose_spec.choose)
    calc u⁻¹ * MirrorGroup.mirror H _ * u * (u⁻¹ * MirrorGroup.mirror H _ * u) =
        u⁻¹ * (MirrorGroup.mirror H (hrep v hv).exists.choose *
          MirrorGroup.mirror H (hrep v hv).exists.choose) * u := by group
      _ = 1 := by simp
  obtain ⟨F, hFincl, hFs⟩ := exists_mirrorHom h (MirrorGroup.incl H) s hsq
    (fun v _ hv => dif_neg hv) fun x y hxy => by
      obtain ⟨j, ⟨l, hl⟩, -⟩ := hrep x hxy.left
      obtain ⟨hl', -⟩ := isWalk_concat hl hxy
      have hxy' : SameMember c x y :=
        let ⟨hx, hy, m, hm, hxm, hym⟩ := hxy
        let ⟨M, hM, hsub⟩ := hL m hm
        ⟨hx, hy, M, hM, hsub hxm, hsub hym⟩
      have hval : walkElt c P (l ++ [y]) = walkElt c P l * toListed c P (stepVal c x y) := by
        rw [walkElt, (isWalk_concat (isWalk_of_sublist hL hl) hxy').2, map_mul]
        rfl
      rw [hs j l x hl, hs j _ y hl', hval]
      simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
      group
  let B : MirrorGroup H →* listedGroup (mirrorPresentation c P L) :=
    MirrorGroup.lift (mirrorIncl h L) (fun j => mirrorVal c P L (rep j))
      (fun j => mirrorVal_sq _ (hmem j).1) fun j g hg => by
        obtain ⟨l, hl, rfl⟩ := (mem_walkSubgroup hL (hmem j)).1 hg
        exact (mirrorVal_walk h hl).symm
  have hBincl : ∀ g, B (MirrorGroup.incl H g) = mirrorIncl h L g :=
    fun g => MirrorGroup.lift_incl (mirrorIncl h L) _ _ _ g
  have hFj : ∀ j, F (mirrorVal c P L (rep j)) = MirrorGroup.mirror H j := fun j => by
    rw [hFs _ (hmem j).1, hs j [rep j] _ (isWalk_singleton.2 ⟨rfl, rfl, hmem j⟩)]
    simp [walkElt, walkVal]
  have h1 : B.comp F = MonoidHom.id _ := by
    refine mirrorHom_ext h ?_ fun v hv => ?_
    · rw [MonoidHom.comp_assoc, hFincl, MonoidHom.id_comp]
      exact MonoidHom.ext hBincl
    · rw [MonoidHom.comp_apply, hFs v hv, MonoidHom.id_apply]
      by_cases hm : SameMember (c.1, L) v v
      · obtain ⟨j, ⟨l, hl⟩, -⟩ := hrep v hm
        rw [hs j l v hl, map_mul, map_mul, show B (MirrorGroup.mirror H j) =
          mirrorVal c P L (rep j) from MirrorGroup.lift_mirror .., hBincl, hBincl, mul_assoc,
          show mirrorVal c P L (rep j) * mirrorIncl h L (walkElt c P l) = _ from
          mirrorVal_walk h hl, map_inv]
        exact inv_mul_cancel_left _ _
      · rw [show s v = 1 from dif_neg hm, map_one, mirrorVal_eq_one hv hm]
  have h2 : F.comp B = MonoidHom.id _ := by
    refine MirrorGroup.hom_ext ?_ fun j => ?_
    · rw [MonoidHom.comp_assoc, show B.comp (MirrorGroup.incl H) = mirrorIncl h L from
        MonoidHom.ext hBincl, hFincl, MonoidHom.id_comp]
    · rw [MonoidHom.comp_apply, show B (MirrorGroup.mirror H j) =
        mirrorVal c P L (rep j) from MirrorGroup.lift_mirror .., hFj, MonoidHom.id_apply]
  refine ⟨MonoidHom.toMulEquiv F B h1 h2, fun g => DFunLike.congr_fun hFincl g, hFj,
    fun j l v hl => ?_⟩
  exact (hFs v (sameMember_right hl).1).trans (hs j l v hl)

end LowDimensionalTopology.ListedGroup
