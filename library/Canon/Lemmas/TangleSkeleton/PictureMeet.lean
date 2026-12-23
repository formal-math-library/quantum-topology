/-
Pictures of two arcs of a family of tangles: they meet for all members of the family or for
none, when they are nowhere tangent.
-/
import Canon.Lemmas.TangleSkeleton.Ends
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Pictures of two arcs that meet

The picture of an arc of a tangle is its projection to the `(x, z)`-plane. In a smooth family of
tangles in which the pictures of two arcs are nowhere tangent to each other, the two pictures
meet in all the tangles of the family or in none: the set of the parameters for which they meet
is closed, because the arcs are compact, and open, because a transverse intersection persists.

## Main statements

* `Tangle.mem_Ioo_of_arc_picture_eq`: the pictures of two arcs of a tangle do not meet at the
  end points of the arcs.
* `Tangle.eventually_exists_zero`: a zero of a smooth map of three variables at which the
  derivative in the last two variables is invertible persists when the first variable moves.
* `Tangle.eventually_exists_arc_picture_eq`: a crossing of the pictures of two arcs persists.
* `Tangle.exists_arc_picture_eq_iff_of_family`: the pictures of two arcs meet in all the tangles
  of a family without tangencies or in none.
* `Tangle.exists_arc_picture_lt_iff_of_family`: an arc meets two other arcs in the same order
  in all the tangles of a family without tangencies and without triple points.
* `Tangle.exists_arc_picture_under_iff_of_family`: the arc with the smaller coordinate `y` at a
  point where the pictures of two arcs meet is the same in all the tangles of a family without
  tangencies.
-/

open Set Filter Topology
open scoped ContDiff

namespace Tangle

variable {X : TangleSkeleton}

/-- The picture of an arc does not pass through the picture of an end point of another arc. -/
theorem arc_end_picture_ne (T : Tangle X) {j j' : Fin X.arcs} (hne : j ≠ j') (b : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : T.arc j (if b then 1 else 0) 0 = T.arc j' t 0)
    (hz : T.arc j (if b then 1 else 0) 2 = T.arc j' t 2) : False := by
  have hend := T.arc_end j b
  have key : ∀ b' : Bool, t = (if b' then 1 else 0) → False := by
    intro b' hb'
    subst hb'
    have hend' := T.arc_end j' b'
    rw [hend, hend'] at hx hz
    have hjb : X.ends (j, b) ≠ X.ends (j', b') := fun e =>
      hne (congrArg Prod.fst (X.ends.injective e))
    rcases h1 : X.ends (j, b) with k | k <;> rcases h2 : X.ends (j', b') with k' | k' <;>
      rw [h1, h2] at hx hz hjb
    · exact hjb (congrArg Sum.inl (T.topX_strictMono.injective (by simpa using hx)))
    · exact T.height_pos.ne' (by simpa using hz)
    · exact T.height_pos.ne' (by simpa using hz.symm)
    · exact hjb (congrArg Sum.inr (T.bottomX_strictMono.injective (by simpa using hx)))
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact key false h0.symm
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact key true h1
  have hm := (T.arc_mem j' t ⟨h0, h1⟩).2.2
  rw [← hz, hend] at hm
  rcases h3 : X.ends (j, b) with k | k <;> rw [h3] at hm
  · exact lt_irrefl T.height (by simpa using hm.2)
  · exact lt_irrefl (0 : ℝ) (by simpa using hm.1)

/-- The pictures of two arcs of a tangle do not meet at the end points of the arcs: a point of
the skeleton where they meet has both its parameters inside the interval. -/
theorem mem_Ioo_of_arc_picture_eq (T : Tangle X) {j j' : Fin X.arcs} (hne : j ≠ j') {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hx : T.arc j s 0 = T.arc j' t 0)
    (hz : T.arc j s 2 = T.arc j' t 2) : s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ {j j' : Fin X.arcs}, j ≠ j' → ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      T.arc j s 0 = T.arc j' t 0 → T.arc j s 2 = T.arc j' t 2 → s ∈ Ioo (0 : ℝ) 1 := by
    intro j j' hne s t hs ht hx hz
    refine ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, lt_of_le_of_ne hs.2 fun h1 => ?_⟩
    · subst h0
      exact T.arc_end_picture_ne hne false ht hx hz
    · subst h1
      exact T.arc_end_picture_ne hne true ht hx hz
  exact ⟨key hne hs ht hx hz, key hne.symm ht hs hx.symm hz.symm⟩

/-- A zero of a smooth map `F` of three variables `(u, s, t)` with values in the plane, at which
the derivatives in `s` and in `t` are linearly independent, persists: for every `u` near `u₀`
the map has a zero `(u, s, t)` with `(s, t)` in a given neighbourhood of `(s₀, t₀)`. -/
theorem eventually_exists_zero {F : ℝ × ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F) {u₀ s₀ t₀ : ℝ}
    (h0 : F (u₀, s₀, t₀) = 0) {p q p' q' : ℝ}
    (hs : HasDerivAt (fun s => F (u₀, s, t₀)) (p, q) s₀)
    (ht : HasDerivAt (fun t => F (u₀, s₀, t)) (p', q') t₀) (hD : p * q' - q * p' ≠ 0)
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 (s₀, t₀)) : ∀ᶠ u in 𝓝 u₀, ∃ x ∈ V, F (u, x) = 0 := by
  have hFd : HasStrictFDerivAt F (fderiv ℝ F (u₀, s₀, t₀)) (u₀, s₀, t₀) :=
    hF.contDiffAt.hasStrictFDerivAt (by simp)
  generalize fderiv ℝ F (u₀, s₀, t₀) = F' at hFd
  have e1 : F' (0, 1, 0) = (p, q) := by
    have hc : HasDerivAt (fun s : ℝ => (u₀, s, t₀)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) s₀ :=
      (hasDerivAt_const s₀ u₀).prodMk ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ t₀))
    exact (hFd.hasFDerivAt.comp_hasDerivAt s₀ hc).unique hs
  have e2 : F' (0, 0, 1) = (p', q') := by
    have hc : HasDerivAt (fun t : ℝ => (u₀, s₀, t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ u₀).prodMk ((hasDerivAt_const t₀ s₀).prodMk (hasDerivAt_id t₀))
    exact (hFd.hasFDerivAt.comp_hasDerivAt t₀ hc).unique ht
  have hG : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, F x))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod F') (u₀, s₀, t₀) :=
    hasStrictFDerivAt_fst.prodMk hFd
  have hsurj : ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod F').range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨a, b, c⟩ := y
    obtain ⟨w₁, w₂, hw⟩ : ∃ w₁ w₂ : ℝ, F' (a, 0, 0) = (w₁, w₂) := ⟨_, _, rfl⟩
    have hdec : ∀ ds dt : ℝ, F' (a, ds, dt) = (w₁, w₂) + ds • (p, q) + dt • (p', q') := by
      intro ds dt
      have e : ((a, ds, dt) : ℝ × ℝ × ℝ) =
          (a, 0, 0) + ds • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + dt • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [e, map_add, map_add, map_smul, map_smul, e1, e2, hw]
    refine ⟨(a, ((b - w₁) * q' - (c - w₂) * p') / (p * q' - q * p'),
      ((c - w₂) * p - (b - w₁) * q) / (p * q' - q * p')), ?_⟩
    refine Prod.ext rfl ((hdec _ _).trans (Prod.ext ?_ ?_))
    · show w₁ + _ * p + _ * p' = b
      linear_combination (b - w₁) * div_self hD
    · show w₂ + _ * q + _ * q' = c
      linear_combination (c - w₂) * div_self hD
  have hmap := hG.map_nhds_eq_of_surj hsurj
  have hVV : {x : ℝ × ℝ × ℝ | x.2 ∈ V} ∈ 𝓝 (u₀, s₀, t₀) :=
    continuous_snd.continuousAt.preimage_mem_nhds hV
  have him : (fun x : ℝ × ℝ × ℝ => (x.1, F x)) '' {x : ℝ × ℝ × ℝ | x.2 ∈ V} ∈
      𝓝 (u₀, (0 : ℝ × ℝ)) := by
    have h := image_mem_map (m := fun x : ℝ × ℝ × ℝ => (x.1, F x)) hVV
    rw [hmap, h0] at h
    exact h
  have hcont : ContinuousAt (fun u : ℝ => (u, (0 : ℝ × ℝ))) u₀ :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hcont.preimage_mem_nhds him] with u hu
  obtain ⟨x, hxV, hxu⟩ := hu
  have h1 : x.1 = u := congrArg Prod.fst hxu
  have h2 : F x = 0 := congrArg Prod.snd hxu
  refine ⟨x.2, hxV, ?_⟩
  rw [← h1]
  exact h2

/-- The map `(u, s, t) ↦ p (H u).arc j s - p (H u).arc j' t` of a smooth family `H` of tangles,
with `p` the projection to the `(x, z)`-plane, is smooth. -/
theorem contDiff_arc_picture_sub (H : ℝ → Tangle X) (j j' : Fin X.arcs)
    (hsm : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((H p.1).arc j p.2.1 0 - (H p.1).arc j' p.2.2 0,
      (H p.1).arc j p.2.1 2 - (H p.1).arc j' p.2.2 2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (H p.1).arc j p.2.1 :=
    (hsm j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (H p.1).arc j' p.2.2 :=
    (hsm j').comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact ((contDiff_euclidean.1 h1 0).sub (contDiff_euclidean.1 h2 0)).prodMk
    ((contDiff_euclidean.1 h1 2).sub (contDiff_euclidean.1 h2 2))

/-- **A crossing persists**: in a smooth family `H` of tangles, a point where the pictures of
two arcs of `H u₀` meet without being tangent is followed, for every `u` near `u₀`, by a point
where the pictures of the two arcs of `H u` meet, in any given neighbourhood of the
parameters. -/
theorem eventually_exists_arc_picture_eq (H : ℝ → Tangle X) (j j' : Fin X.arcs)
    (hsm : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2) {u₀ s₀ t₀ : ℝ}
    (hx : (H u₀).arc j s₀ 0 = (H u₀).arc j' t₀ 0) (hz : (H u₀).arc j s₀ 2 = (H u₀).arc j' t₀ 2)
    (hD : deriv ((H u₀).arc j) s₀ 0 * deriv ((H u₀).arc j') t₀ 2 -
      deriv ((H u₀).arc j) s₀ 2 * deriv ((H u₀).arc j') t₀ 0 ≠ 0)
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 (s₀, t₀)) :
    ∀ᶠ u in 𝓝 u₀, ∃ x ∈ V, (H u).arc j x.1 0 = (H u).arc j' x.2 0 ∧
      (H u).arc j x.1 2 = (H u).arc j' x.2 2 := by
  have hF := contDiff_arc_picture_sub H j j' hsm
  have h0 : ((H u₀).arc j s₀ 0 - (H u₀).arc j' t₀ 0,
      (H u₀).arc j s₀ 2 - (H u₀).arc j' t₀ 2) = (0 : ℝ × ℝ) :=
    Prod.ext (sub_eq_zero.2 hx) (sub_eq_zero.2 hz)
  have hds : HasDerivAt (fun s => ((H u₀).arc j s 0 - (H u₀).arc j' t₀ 0,
      (H u₀).arc j s 2 - (H u₀).arc j' t₀ 2))
      (deriv ((H u₀).arc j) s₀ 0, deriv ((H u₀).arc j) s₀ 2) s₀ :=
    (((H u₀).hasDerivAt_arc_apply j 0 s₀).sub_const ((H u₀).arc j' t₀ 0)).prodMk
      (((H u₀).hasDerivAt_arc_apply j 2 s₀).sub_const ((H u₀).arc j' t₀ 2))
  have hdt : HasDerivAt (fun t => ((H u₀).arc j s₀ 0 - (H u₀).arc j' t 0,
      (H u₀).arc j s₀ 2 - (H u₀).arc j' t 2))
      (-deriv ((H u₀).arc j') t₀ 0, -deriv ((H u₀).arc j') t₀ 2) t₀ :=
    (((H u₀).hasDerivAt_arc_apply j' 0 t₀).const_sub ((H u₀).arc j s₀ 0)).prodMk
      (((H u₀).hasDerivAt_arc_apply j' 2 t₀).const_sub ((H u₀).arc j s₀ 2))
  have hD' : deriv ((H u₀).arc j) s₀ 0 * -deriv ((H u₀).arc j') t₀ 2 -
      deriv ((H u₀).arc j) s₀ 2 * -deriv ((H u₀).arc j') t₀ 0 ≠ 0 := fun h =>
    hD (by linarith)
  filter_upwards [eventually_exists_zero hF h0 hds hdt hD' hV] with u hu
  obtain ⟨x, hxV, hFx⟩ := hu
  exact ⟨x, hxV, sub_eq_zero.1 (congrArg Prod.fst hFx), sub_eq_zero.1 (congrArg Prod.snd hFx)⟩

/-- **The pictures of two arcs meet in all the tangles of a family or in none**, when the arcs
move smoothly and their pictures are nowhere tangent to each other. -/
theorem exists_arc_picture_eq_iff_of_family (H : ℝ → Tangle X) {j j' : Fin X.arcs}
    (hne : j ≠ j') (hsm : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2)
    (htr : ∀ u, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (H u).arc j s 0 = (H u).arc j' t 0 →
      (H u).arc j s 2 = (H u).arc j' t 2 →
        deriv ((H u).arc j) s 0 * deriv ((H u).arc j') t 2 -
          deriv ((H u).arc j) s 2 * deriv ((H u).arc j') t 0 ≠ 0) (u u' : ℝ) :
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, (H u).arc j s 0 = (H u).arc j' t 0 ∧
        (H u).arc j s 2 = (H u).arc j' t 2) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, (H u').arc j s 0 = (H u').arc j' t 0 ∧
        (H u').arc j s 2 = (H u').arc j' t 2 := by
  have hF := contDiff_arc_picture_sub H j j' hsm
  set M : Set ℝ := {u | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
    (H u).arc j s 0 = (H u).arc j' t 0 ∧ (H u).arc j s 2 = (H u).arc j' t 2} with hM
  have hclosed : IsClosed M := by
    have hg : Continuous fun p : ℝ × unitInterval × unitInterval =>
        ((p.1, (p.2.1 : ℝ), (p.2.2 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    have hcl : IsClosed {p : ℝ × unitInterval × unitInterval |
        ((H p.1).arc j (p.2.1 : ℝ) 0 - (H p.1).arc j' (p.2.2 : ℝ) 0,
          (H p.1).arc j (p.2.1 : ℝ) 2 - (H p.1).arc j' (p.2.2 : ℝ) 2) = (0 : ℝ × ℝ)} :=
      isClosed_eq (hF.continuous.comp hg) continuous_const
    have e : M = Prod.fst '' {p : ℝ × unitInterval × unitInterval |
        ((H p.1).arc j (p.2.1 : ℝ) 0 - (H p.1).arc j' (p.2.2 : ℝ) 0,
          (H p.1).arc j (p.2.1 : ℝ) 2 - (H p.1).arc j' (p.2.2 : ℝ) 2) = (0 : ℝ × ℝ)} := by
      ext u
      constructor
      · rintro ⟨s, hs, t, ht, hx, hz⟩
        exact ⟨(u, ⟨s, hs⟩, ⟨t, ht⟩), Prod.ext (sub_eq_zero.2 hx) (sub_eq_zero.2 hz), rfl⟩
      · rintro ⟨⟨u', s, t⟩, h, rfl⟩
        exact ⟨s, s.2, t, t.2, sub_eq_zero.1 (congrArg Prod.fst h),
          sub_eq_zero.1 (congrArg Prod.snd h)⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ hcl
  have hopen : IsOpen M := by
    refine isOpen_iff_mem_nhds.2 fun u₀ hu₀ => ?_
    obtain ⟨s₀, hs₀, t₀, ht₀, hx, hz⟩ := hu₀
    obtain ⟨hs₀', ht₀'⟩ := (H u₀).mem_Ioo_of_arc_picture_eq hne hs₀ ht₀ hx hz
    have hV : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 (s₀, t₀) :=
      prod_mem_nhds (Ioo_mem_nhds hs₀'.1 hs₀'.2) (Ioo_mem_nhds ht₀'.1 ht₀'.2)
    filter_upwards [eventually_exists_arc_picture_eq H j j' hsm hx hz
      (htr u₀ s₀ hs₀ t₀ ht₀ hx hz) hV] with u hu
    obtain ⟨x, hxV, hFx⟩ := hu
    exact ⟨x.1, Ioo_subset_Icc_self hxV.1, x.2, Ioo_subset_Icc_self hxV.2, hFx⟩
  show u ∈ M ↔ u' ∈ M
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h <;> rw [h] <;> simp

/-- **An arc meets two other arcs in the same order in all the tangles of a family**, when the
arcs move smoothly, the pictures of the first arc and of each of the other two are nowhere
tangent to each other, and the three pictures never pass through one point: that some point
where the first arc meets the second comes before some point where it meets the third holds
for all the tangles of the family or for none. -/
theorem exists_arc_picture_lt_iff_of_family (H : ℝ → Tangle X) {j j₁ j₂ : Fin X.arcs}
    (h₁ : j ≠ j₁) (h₂ : j ≠ j₂) (hsm : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2)
    (htr : ∀ j' ∈ ({j₁, j₂} : Set (Fin X.arcs)), ∀ u, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (H u).arc j s 0 = (H u).arc j' t 0 → (H u).arc j s 2 = (H u).arc j' t 2 →
        deriv ((H u).arc j) s 0 * deriv ((H u).arc j') t 2 -
          deriv ((H u).arc j) s 2 * deriv ((H u).arc j') t 0 ≠ 0)
    (htriple : ∀ u, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      (H u).arc j s 0 = (H u).arc j₁ t₁ 0 → (H u).arc j s 2 = (H u).arc j₁ t₁ 2 →
        (H u).arc j s 0 = (H u).arc j₂ t₂ 0 → (H u).arc j s 2 = (H u).arc j₂ t₂ 2 → False)
    (u u' : ℝ) :
    (∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, ∃ t₂ ∈ Icc (0 : ℝ) 1,
        s₁ < s₂ ∧ ((H u).arc j s₁ 0 = (H u).arc j₁ t₁ 0 ∧ (H u).arc j s₁ 2 = (H u).arc j₁ t₁ 2) ∧
          (H u).arc j s₂ 0 = (H u).arc j₂ t₂ 0 ∧ (H u).arc j s₂ 2 = (H u).arc j₂ t₂ 2) ↔
      ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, ∃ t₂ ∈ Icc (0 : ℝ) 1,
        s₁ < s₂ ∧ ((H u').arc j s₁ 0 = (H u').arc j₁ t₁ 0 ∧
          (H u').arc j s₁ 2 = (H u').arc j₁ t₁ 2) ∧
          (H u').arc j s₂ 0 = (H u').arc j₂ t₂ 0 ∧ (H u').arc j s₂ 2 = (H u').arc j₂ t₂ 2 := by
  have hF₁ := contDiff_arc_picture_sub H j j₁ hsm
  have hF₂ := contDiff_arc_picture_sub H j j₂ hsm
  set M : Set ℝ := {u | ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1,
    ∃ t₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ ∧
      ((H u).arc j s₁ 0 = (H u).arc j₁ t₁ 0 ∧ (H u).arc j s₁ 2 = (H u).arc j₁ t₁ 2) ∧
        (H u).arc j s₂ 0 = (H u).arc j₂ t₂ 0 ∧ (H u).arc j s₂ 2 = (H u).arc j₂ t₂ 2} with hM
  have hclosed : IsClosed M := by
    set C : Set (ℝ × (unitInterval × unitInterval) × unitInterval × unitInterval) :=
      {p | (p.2.1.1 : ℝ) ≤ (p.2.2.1 : ℝ)} ∩
        ({p | ((H p.1).arc j (p.2.1.1 : ℝ) 0 - (H p.1).arc j₁ (p.2.1.2 : ℝ) 0,
          (H p.1).arc j (p.2.1.1 : ℝ) 2 - (H p.1).arc j₁ (p.2.1.2 : ℝ) 2) = (0 : ℝ × ℝ)} ∩
        {p | ((H p.1).arc j (p.2.2.1 : ℝ) 0 - (H p.1).arc j₂ (p.2.2.2 : ℝ) 0,
          (H p.1).arc j (p.2.2.1 : ℝ) 2 - (H p.1).arc j₂ (p.2.2.2 : ℝ) 2) = (0 : ℝ × ℝ)})
      with hC
    have hg₁ : Continuous
        fun p : ℝ × (unitInterval × unitInterval) × unitInterval × unitInterval =>
          ((p.1, (p.2.1.1 : ℝ), (p.2.1.2 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    have hg₂ : Continuous
        fun p : ℝ × (unitInterval × unitInterval) × unitInterval × unitInterval =>
          ((p.1, (p.2.2.1 : ℝ), (p.2.2.2 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    have hcl : IsClosed C :=
      (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_eq (hF₁.continuous.comp hg₁) continuous_const).inter
          (isClosed_eq (hF₂.continuous.comp hg₂) continuous_const))
    have e : M = Prod.fst '' C := by
      ext u
      constructor
      · rintro ⟨s₁, hs₁, t₁, ht₁, s₂, hs₂, t₂, ht₂, hlt, ⟨hx₁, hz₁⟩, hx₂, hz₂⟩
        exact ⟨(u, (⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩), ⟨s₂, hs₂⟩, ⟨t₂, ht₂⟩), ⟨hlt.le,
          Prod.ext (sub_eq_zero.2 hx₁) (sub_eq_zero.2 hz₁),
          Prod.ext (sub_eq_zero.2 hx₂) (sub_eq_zero.2 hz₂)⟩, rfl⟩
      · rintro ⟨⟨u', ⟨s₁, t₁⟩, s₂, t₂⟩, ⟨hle, e₁, e₂⟩, rfl⟩
        have hx₁ := sub_eq_zero.1 (congrArg Prod.fst e₁)
        have hz₁ := sub_eq_zero.1 (congrArg Prod.snd e₁)
        have hx₂ := sub_eq_zero.1 (congrArg Prod.fst e₂)
        have hz₂ := sub_eq_zero.1 (congrArg Prod.snd e₂)
        refine ⟨s₁, s₁.2, t₁, t₁.2, s₂, s₂.2, t₂, t₂.2, lt_of_le_of_ne hle fun e => ?_,
          ⟨hx₁, hz₁⟩, hx₂, hz₂⟩
        have e' : (s₁ : ℝ) = (s₂ : ℝ) := e
        simp only at hx₁ hz₁ hx₂ hz₂
        rw [← e'] at hx₂ hz₂
        exact htriple u' s₁ s₁.2 t₁ t₁.2 t₂ t₂.2 hx₁ hz₁ hx₂ hz₂
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ hcl
  have hopen : IsOpen M := by
    refine isOpen_iff_mem_nhds.2 fun u₀ hu₀ => ?_
    obtain ⟨s₁, hs₁, t₁, ht₁, s₂, hs₂, t₂, ht₂, hlt, ⟨hx₁, hz₁⟩, hx₂, hz₂⟩ := hu₀
    obtain ⟨hs₁', ht₁'⟩ := (H u₀).mem_Ioo_of_arc_picture_eq h₁ hs₁ ht₁ hx₁ hz₁
    obtain ⟨hs₂', ht₂'⟩ := (H u₀).mem_Ioo_of_arc_picture_eq h₂ hs₂ ht₂ hx₂ hz₂
    have hV₁ : Ioo (0 : ℝ) ((s₁ + s₂) / 2) ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 (s₁, t₁) :=
      prod_mem_nhds (Ioo_mem_nhds hs₁'.1 (by linarith)) (Ioo_mem_nhds ht₁'.1 ht₁'.2)
    have hV₂ : Ioo ((s₁ + s₂) / 2) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 (s₂, t₂) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith) hs₂'.2) (Ioo_mem_nhds ht₂'.1 ht₂'.2)
    filter_upwards [eventually_exists_arc_picture_eq H j j₁ hsm hx₁ hz₁
        (htr j₁ (Or.inl rfl) u₀ s₁ hs₁ t₁ ht₁ hx₁ hz₁) hV₁,
      eventually_exists_arc_picture_eq H j j₂ hsm hx₂ hz₂
        (htr j₂ (Or.inr rfl) u₀ s₂ hs₂ t₂ ht₂ hx₂ hz₂) hV₂] with u hu₁ hu₂
    obtain ⟨x, hxV, hFx⟩ := hu₁
    obtain ⟨y, hyV, hFy⟩ := hu₂
    exact ⟨x.1, ⟨hxV.1.1.le, by linarith [hxV.1.2, hs₂'.2, hs₁'.2]⟩, x.2,
      Ioo_subset_Icc_self hxV.2, y.1, ⟨by linarith [hyV.1.1, hs₁'.1, hs₂'.1], hyV.1.2.le⟩, y.2,
      Ioo_subset_Icc_self hyV.2, hxV.1.2.trans hyV.1.1, hFx, hFy⟩
  show u ∈ M ↔ u' ∈ M
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h <;> rw [h] <;> simp

/-- **The arc that passes on the side of the smaller `y` is the same in all the tangles of a
family**, when the arcs move smoothly and their pictures are nowhere tangent to each other:
that at some point where the pictures of two arcs meet the first arc has the smaller
coordinate `y` holds for all the tangles of the family or for none. -/
theorem exists_arc_picture_under_iff_of_family (H : ℝ → Tangle X) {j j' : Fin X.arcs}
    (hne : j ≠ j') (hsm : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2)
    (htr : ∀ u, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (H u).arc j s 0 = (H u).arc j' t 0 →
      (H u).arc j s 2 = (H u).arc j' t 2 →
        deriv ((H u).arc j) s 0 * deriv ((H u).arc j') t 2 -
          deriv ((H u).arc j) s 2 * deriv ((H u).arc j') t 0 ≠ 0) (u u' : ℝ) :
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ((H u).arc j s 0 = (H u).arc j' t 0 ∧
        (H u).arc j s 2 = (H u).arc j' t 2) ∧ (H u).arc j s 1 < (H u).arc j' t 1) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ((H u').arc j s 0 = (H u').arc j' t 0 ∧
        (H u').arc j s 2 = (H u').arc j' t 2) ∧ (H u').arc j s 1 < (H u').arc j' t 1 := by
  have hF := contDiff_arc_picture_sub H j j' hsm
  have hy : Continuous fun p : ℝ × ℝ × ℝ => (H p.1).arc j' p.2.2 1 - (H p.1).arc j p.2.1 1 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (H p.1).arc j p.2.1 :=
      (hsm j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (H p.1).arc j' p.2.2 :=
      (hsm j').comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
    exact ((contDiff_euclidean.1 h2 1).sub (contDiff_euclidean.1 h1 1)).continuous
  set M : Set ℝ := {u | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
    ((H u).arc j s 0 = (H u).arc j' t 0 ∧ (H u).arc j s 2 = (H u).arc j' t 2) ∧
      (H u).arc j s 1 < (H u).arc j' t 1} with hM
  have hclosed : IsClosed M := by
    have hg : Continuous fun p : ℝ × unitInterval × unitInterval =>
        ((p.1, (p.2.1 : ℝ), (p.2.2 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    set C : Set (ℝ × unitInterval × unitInterval) :=
      {p | ((H p.1).arc j (p.2.1 : ℝ) 0 - (H p.1).arc j' (p.2.2 : ℝ) 0,
          (H p.1).arc j (p.2.1 : ℝ) 2 - (H p.1).arc j' (p.2.2 : ℝ) 2) = (0 : ℝ × ℝ)} ∩
        {p | 0 ≤ (H p.1).arc j' (p.2.2 : ℝ) 1 - (H p.1).arc j (p.2.1 : ℝ) 1} with hC
    have hcl : IsClosed C :=
      (isClosed_eq (hF.continuous.comp hg) continuous_const).inter
        (isClosed_le continuous_const (hy.comp hg))
    have e : M = Prod.fst '' C := by
      ext u
      constructor
      · rintro ⟨s, hs, t, ht, ⟨hx, hz⟩, hlt⟩
        exact ⟨(u, ⟨s, hs⟩, ⟨t, ht⟩), ⟨Prod.ext (sub_eq_zero.2 hx) (sub_eq_zero.2 hz),
          (sub_pos.2 hlt).le⟩, rfl⟩
      · rintro ⟨⟨u', s, t⟩, ⟨h, hle⟩, rfl⟩
        have hx := sub_eq_zero.1 (congrArg Prod.fst h)
        have hz := sub_eq_zero.1 (congrArg Prod.snd h)
        refine ⟨s, s.2, t, t.2, ⟨hx, hz⟩, lt_of_le_of_ne (sub_nonneg.1 hle) fun hy1 => ?_⟩
        have e3 : (H u').toFun (.inr (j, s)) = (H u').toFun (.inr (j', t)) := by
          ext k
          fin_cases k
          · exact hx
          · exact hy1
          · exact hz
        exact hne (congrArg Prod.fst (Sum.inr_injective ((H u').injective e3)))
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ hcl
  have hopen : IsOpen M := by
    refine isOpen_iff_mem_nhds.2 fun u₀ hu₀ => ?_
    obtain ⟨s₀, hs₀, t₀, ht₀, ⟨hx, hz⟩, hlt⟩ := hu₀
    obtain ⟨hs₀', ht₀'⟩ := (H u₀).mem_Ioo_of_arc_picture_eq hne hs₀ ht₀ hx hz
    have hW : (fun p : ℝ × ℝ × ℝ => (H p.1).arc j' p.2.2 1 - (H p.1).arc j p.2.1 1) ⁻¹' Ioi 0 ∈
        𝓝 (u₀, s₀, t₀) :=
      (isOpen_Ioi.preimage hy).mem_nhds (sub_pos.2 hlt)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
    have hV' : V ∩ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 (s₀, t₀) :=
      inter_mem hV (prod_mem_nhds (Ioo_mem_nhds hs₀'.1 hs₀'.2) (Ioo_mem_nhds ht₀'.1 ht₀'.2))
    filter_upwards [eventually_exists_arc_picture_eq H j j' hsm hx hz
      (htr u₀ s₀ hs₀ t₀ ht₀ hx hz) hV', hU] with u hu huU
    obtain ⟨x, hxV, hFx⟩ := hu
    exact ⟨x.1, Ioo_subset_Icc_self hxV.2.1, x.2, Ioo_subset_Icc_self hxV.2.2, hFx,
      sub_pos.1 (hUV (mk_mem_prod huU hxV.1))⟩
  show u ∈ M ↔ u' ∈ M
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h <;> rw [h] <;> simp

end Tangle
