/-
The track of an isotopy acts on loops by conjugation, a point push isotopic to the identity has
a central track, and the two loops of the pair of pants do not commute.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Surface.Disc
import Canon.Surface.MappingClassGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.Perm.Basic

/-!
# Point pushes and the centre of the fundamental group

Let `F t` be an isotopy of a space `S` starting at the identity, and let `p` be the loop
`t ↦ F t x₀` along which it moves the point `x₀`.

* `Surface.PointPush.homotopic_trans_track_of_isotopy`,
  `Surface.PointPush.fromPath_map_eq_conj_of_isotopy`,
  `Surface.PointPush.mapOfEq_eq_conj_of_isotopy`: the end `F 1` of the isotopy acts on the
  loops at `x₀`, and on the fundamental group at `x₀`, as the conjugation by the class of `p`.
* `Surface.PointPush.mapOfEq_eq_of_smoothIsotopicThrough`: homeomorphisms smoothly isotopic
  through diffeomorphisms fixing `x₀` induce the same map on the fundamental group at `x₀`.
* `Surface.PointPush.homotopic_trans_comm_of_isotopy`,
  `Surface.PointPush.fromPath_mem_center_of_isotopy`: if `F 1` is smoothly isotopic to the
  identity through diffeomorphisms fixing `x₀`, then the class of `p` is central in the
  fundamental group of `S` at `x₀`.
* `Surface.PointPush.exists_monoidHom_pantsLoop`: in the plane without the points `0` and `1`,
  the classes of the loop around `0` and of the loop around `1` can be sent to any two elements
  of any group by a homomorphism of the fundamental group; this is read off from the
  Seifert-van Kampen theorem with the winding numbers around the two points.
* `Surface.PointPush.not_homotopic_pantsLoop_comm`, `Surface.PointPush.not_commute_pantsLoop`,
  `Surface.PointPush.pantsLoop_conj_ne_conj_inv`: hence the two loops do not commute, and
  conjugating one by the other differs from conjugating it by the inverse of the other.
* `Surface.PointPush.not_smoothIsotopicThrough_of_homotopic_pantsLoopZero`: hence the end of an
  isotopy of the plane without `0` and `1` that drags the point `1/2` once around `0` is not
  isotopic to the identity relative to `1/2`.
-/

open Set
open scoped Manifold ContDiff

namespace Surface.PointPush

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- **The track of a homotopy conjugates loops.**  Let `H` be a homotopy from the identity of
`X` to a map `g`, let `q` be the loop along which `H` moves the point `x₀`, and let `c` be a
loop at `x₀`, with image loop `gc` under `g`.  Then `c` followed by `q` is homotopic to `q`
followed by `gc`. -/
theorem homotopic_trans_track {g : C(X, X)} (H : (ContinuousMap.id X).Homotopy g) {x₀ : X}
    {q : Path x₀ x₀} (hq : ∀ t, q t = H (t, x₀)) (c : Path x₀ x₀) {gc : Path x₀ x₀}
    (hgc : ∀ t, gc t = g (c t)) : (c.trans q).Homotopic (q.trans gc) := by
  refine Path.Homotopic.of_forall_eq ?_ ?_ (Path.Homotopic.map_trans_evalAt H c)
  · intro t
    simp only [Path.trans_apply]
    split_ifs
    · rfl
    · exact hq _
  · intro t
    simp only [Path.trans_apply]
    split_ifs
    · exact hq _
    · exact hgc _

/-- The loop along which a homotopy from the identity to the identity moves a point commutes,
up to homotopy, with every loop at that point. -/
theorem homotopic_trans_comm_track (H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X))
    {x₀ : X} {q : Path x₀ x₀} (hq : ∀ t, q t = H (t, x₀)) (c : Path x₀ x₀) :
    (c.trans q).Homotopic (q.trans c) :=
  homotopic_trans_track H hq c fun _ => rfl

/-- The class of the loop along which a homotopy from the identity to the identity moves a point
lies in the centre of the fundamental group at that point. -/
theorem fromPath_track_mem_center (H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X))
    {x₀ : X} {q : Path x₀ x₀} (hq : ∀ t, q t = H (t, x₀)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∈
      Subgroup.center (FundamentalGroup X x₀) := by
  rw [Subgroup.mem_center_iff]
  intro g
  induction g using Path.Homotopic.Quotient.ind with | _ c
  show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  exact (homotopic_trans_comm_track H hq c).symm

/-- Two maps joined by a homotopy that does not move the point `x₀` have homotopic images of
every loop at `x₀`. -/
theorem homotopic_map_of_homotopy_fixing {f g : C(X, X)} (H : f.Homotopy g) {x₀ : X}
    (hH : ∀ t, H (t, x₀) = x₀) (c : Path x₀ x₀) {fc gc : Path x₀ x₀}
    (hfc : ∀ t, fc t = f (c t)) (hgc : ∀ t, gc t = g (c t)) : fc.Homotopic gc := by
  refine ⟨{ toFun := fun q : unitInterval × unitInterval => H (q.1, c q.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun t => by simp [hfc]
            map_one_left := fun t => by simp [hgc]
            prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | rfl
  · simp [hH]
  · simp [hH]

end Topological

section Isotopy

variable {S : Type*} [TopologicalSpace S]

/-- **The track of an isotopy conjugates loops.**  Let `F t` be homeomorphisms of `S`, continuous
in time and point together, with `F 0` the identity, and let `p` be the loop along which the
point `x₀` moves.  For a loop `c` at `x₀` with image loop `fc` under `F 1`, the loop `c` followed
by `p` is homotopic to `p` followed by `fc`: the end of the isotopy acts on loops at `x₀` as the
conjugation by the track. -/
theorem homotopic_trans_track_of_isotopy {F : ℝ → S ≃ₜ S}
    (hFc : Continuous fun q : ℝ × S => F q.1 q.2) (hF0 : F 0 = 1) {x₀ : S} {p : Path x₀ x₀}
    (hp : ∀ t : unitInterval, p t = F t x₀) (c : Path x₀ x₀) {fc : Path x₀ x₀}
    (hfc : ∀ t, fc t = F 1 (c t)) : (c.trans p).Homotopic (p.trans fc) := by
  let H : (ContinuousMap.id S).Homotopy (⟨F 1, (F 1).continuous⟩ : C(S, S)) :=
    { toFun := fun q : unitInterval × S => F q.1 q.2
      continuous_toFun :=
        hFc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [hF0]
      map_one_left := fun x => by simp }
  exact homotopic_trans_track H (fun t => hp t) c hfc

/-- The class in the fundamental group of the track of an isotopy from the identity acts on
the class of a loop `c` as the end of the isotopy does: the class of the image of `c` under
`F 1` is the conjugate of the class of `c` by the class of the track. -/
theorem fromPath_map_eq_conj_of_isotopy {F : ℝ → S ≃ₜ S}
    (hFc : Continuous fun q : ℝ × S => F q.1 q.2) (hF0 : F 0 = 1) {x₀ : S} {p : Path x₀ x₀}
    (hp : ∀ t : unitInterval, p t = F t x₀) (c : Path x₀ x₀) {fc : Path x₀ x₀}
    (hfc : ∀ t, fc t = F 1 (c t)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk fc) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, FundamentalGroup.mul_def, FundamentalGroup.mul_def,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq]
  exact (homotopic_trans_track_of_isotopy hFc hF0 hp c hfc).symm

/-- **The end of an isotopy acts on the fundamental group as the conjugation by its track.**
Let `F t` be homeomorphisms of `S`, continuous in time and point together, with `F 0` the
identity and `F 1` fixing `x₀`, and let `p` be the loop along which `x₀` moves.  The map
induced by `F 1` on the fundamental group at `x₀` is `a ↦ γ * a * γ⁻¹`, for `γ` the class of
`p`. -/
theorem mapOfEq_eq_conj_of_isotopy {F : ℝ → S ≃ₜ S}
    (hFc : Continuous fun q : ℝ × S => F q.1 q.2) (hF0 : F 0 = 1) {x₀ : S} {p : Path x₀ x₀}
    (hp : ∀ t : unitInterval, p t = F t x₀) (hx : F 1 x₀ = x₀) (a : FundamentalGroup S x₀) :
    FundamentalGroup.mapOfEq ((F 1 : S ≃ₜ S) : C(S, S)) hx a =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) * a *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))⁻¹ := by
  induction a using Path.Homotopic.Quotient.ind with | _ c
  rw [FundamentalGroup.mapOfEq_apply]
  exact fromPath_map_eq_conj_of_isotopy hFc hF0 hp c
    (fc := (c.map (F 1).continuous).cast hx.symm hx.symm) (fun t => rfl)

end Isotopy

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The kernel of the point push lies in the centre.**  Let `F` be a smooth isotopy of `S`
from the identity, and let `p` be the loop along which the point `x₀` moves.  If the end `F 1`
is smoothly isotopic to the identity through diffeomorphisms that fix `x₀`, then the loop `p`
commutes, up to homotopy, with every loop at `x₀`. -/
theorem homotopic_trans_comm_of_isotopy (o : Manifold.Orientation I S) {x₀ : S} {F : ℝ → S ≃ₜ S}
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => F q.1 q.2)) (hF0 : F 0 = 1)
    {p : Path x₀ x₀} (hp : ∀ t : unitInterval, p t = F t x₀)
    (h1 : SmoothIsotopicThrough I (diffeoGroup o {x₀}) (F 1) 1) (c : Path x₀ x₀) :
    (c.trans p).Homotopic (p.trans c) := by
  obtain ⟨G, hG, hGs, hG0, hG1⟩ := h1
  have hGx : ∀ t, G t x₀ = x₀ := by
    intro t
    have h2 : (G t) '' {x₀} = {x₀} := (hG t).2
    rw [Set.image_singleton] at h2
    exact Set.singleton_eq_singleton_iff.1 h2
  have hFc : Continuous fun q : ℝ × S => F q.1 q.2 := hFs.continuous
  have hGc : Continuous fun q : ℝ × S => G q.1 q.2 := hGs.continuous
  let H₁ : (ContinuousMap.id S).Homotopy (⟨F 1, (F 1).continuous⟩ : C(S, S)) :=
    { toFun := fun q : unitInterval × S => F q.1 q.2
      continuous_toFun :=
        hFc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [hF0]
      map_one_left := fun x => by simp }
  let H₂ : (⟨F 1, (F 1).continuous⟩ : C(S, S)).Homotopy (ContinuousMap.id S) :=
    { toFun := fun q : unitInterval × S => G q.1 q.2
      continuous_toFun :=
        hGc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [hG0]
      map_one_left := fun x => by simp [hG1] }
  have hq : ∀ t, (p.trans (Path.refl x₀)) t = (H₁.trans H₂) (t, x₀) := by
    intro t
    rw [Path.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hp _
    · exact (hGx _).symm
  have h3 := homotopic_trans_comm_track (H₁.trans H₂) hq c
  have e : (p.trans (Path.refl x₀)).Homotopic p := ⟨Path.Homotopy.transRefl p⟩
  exact (Path.Homotopic.hcomp (Path.Homotopic.refl c) e.symm).trans
    (h3.trans (Path.Homotopic.hcomp e (Path.Homotopic.refl c)))

/-- **The kernel of the point push lies in the centre**, in the fundamental group: if the end
of a smooth isotopy from the identity is smoothly isotopic to the identity through
diffeomorphisms that fix `x₀`, then the class of the loop along which `x₀` moves is central. -/
theorem fromPath_mem_center_of_isotopy (o : Manifold.Orientation I S) {x₀ : S} {F : ℝ → S ≃ₜ S}
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => F q.1 q.2)) (hF0 : F 0 = 1)
    {p : Path x₀ x₀} (hp : ∀ t : unitInterval, p t = F t x₀)
    (h1 : SmoothIsotopicThrough I (diffeoGroup o {x₀}) (F 1) 1) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∈
      Subgroup.center (FundamentalGroup S x₀) := by
  rw [Subgroup.mem_center_iff]
  intro g
  induction g using Path.Homotopic.Quotient.ind with | _ c
  show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  exact (homotopic_trans_comm_of_isotopy o hFs hF0 hp h1 c).symm

/-- Two homeomorphisms that are smoothly isotopic through diffeomorphisms fixing `x₀` induce
the same map on the fundamental group at `x₀`. -/
theorem mapOfEq_eq_of_smoothIsotopicThrough (o : Manifold.Orientation I S) {x₀ : S}
    {f g : S ≃ₜ S} (h : SmoothIsotopicThrough I (diffeoGroup o {x₀}) f g) (hf : f x₀ = x₀)
    (hg : g x₀ = x₀) (a : FundamentalGroup S x₀) :
    FundamentalGroup.mapOfEq (f : C(S, S)) hf a = FundamentalGroup.mapOfEq (g : C(S, S)) hg a := by
  obtain ⟨G, hG, hGs, hG0, hG1⟩ := h
  have hGx : ∀ t, G t x₀ = x₀ := by
    intro t
    have h2 : (G t) '' {x₀} = {x₀} := (hG t).2
    rw [Set.image_singleton] at h2
    exact Set.singleton_eq_singleton_iff.1 h2
  have hGc : Continuous fun q : ℝ × S => G q.1 q.2 := hGs.continuous
  let K : (f : C(S, S)).Homotopy (g : C(S, S)) :=
    { toFun := fun q : unitInterval × S => G q.1 q.2
      continuous_toFun :=
        hGc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [hG0]
      map_one_left := fun x => by simp [hG1] }
  induction a using Path.Homotopic.Quotient.ind with | _ c
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.eq.2 (homotopic_map_of_homotopy_fixing K (fun t => hGx t) c
    (fc := (c.map f.continuous).cast hf.symm hf.symm)
    (gc := (c.map g.continuous).cast hg.symm hg.symm) (fun t => rfl) (fun t => rfl))

end Smooth

section Winding

variable {Y : Type*} [TopologicalSpace Y]

/-- Two loops of the circle with the same points have the same class in the fundamental
group. -/
theorem fundamentalGroupEquiv_congr {z z' : Circle} (γ : Path z z) (γ' : Path z' z')
    (h : ∀ t, γ t = γ' t) :
    Circle.fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Circle.fundamentalGroupEquiv z'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) := by
  have hz : z = z' := by simpa using h 0
  subst hz
  rw [show γ = γ' from Path.ext (funext h)]

/-- A loop whose image under a map to the circle runs once around the circle can be sent to any
prescribed element of any group by a homomorphism of the fundamental group. -/
theorem exists_monoidHom_apply_eq (d : C(Y, Circle)) {y : Y} (l : Path y y) {θ : ℝ}
    (hl : ∀ t, d (l t) = Circle.loop θ 1 t) {G : Type*} [Group G] (g : G) :
    ∃ φ : FundamentalGroup Y y →* G,
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = g := by
  refine ⟨(zpowersHom G g).comp ((Circle.fundamentalGroupEquiv (d y)).toMonoidHom.comp
    (FundamentalGroup.map d y)), ?_⟩
  have h1 : FundamentalGroup.map d y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map d.continuous)) := rfl
  show zpowersHom G g (Circle.fundamentalGroupEquiv (d y) (FundamentalGroup.map d y _)) = g
  rw [h1, fundamentalGroupEquiv_congr (l.map d.continuous) (Circle.loop θ 1) hl,
    Circle.fundamentalGroupEquiv_loop, zpowersHom_apply, toAdd_ofAdd, zpow_one]

end Winding

section Pants

/-- The open half-plane `re z < 2/3` without the origin is path-connected. -/
theorem isPathConnected_halfPlane_diff_zero :
    IsPathConnected {z : ℂ | z.re < 2 / 3 ∧ z ≠ 0} := by
  have hA : IsPathConnected ({z : ℂ | z.re < 2 / 3} ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_halfSpace_re_lt _).inter (convex_halfSpace_im_gt _)).isPathConnected
      ⟨Complex.I, by norm_num, by norm_num⟩
  have hL : IsPathConnected {z : ℂ | z.re < 0} :=
    (convex_halfSpace_re_lt 0).isPathConnected ⟨-1, by norm_num⟩
  have hB : IsPathConnected ({z : ℂ | z.re < 2 / 3} ∩ {z : ℂ | z.im < 0}) :=
    ((convex_halfSpace_re_lt _).inter (convex_halfSpace_im_lt _)).isPathConnected
      ⟨-Complex.I, by norm_num, by norm_num⟩
  have hR : IsPathConnected ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 2 / 3}) :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPathConnected
      ⟨1 / 3 + Complex.I, by norm_num, by norm_num⟩
  have h1 := hA.union hL ⟨-1 + Complex.I, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h2 := h1.union hB ⟨-1 - Complex.I, Or.inr (by norm_num), ⟨by norm_num, by norm_num⟩⟩
  have h3 := h2.union hR
    ⟨1 / 3 + Complex.I, Or.inl (Or.inl ⟨by norm_num, by norm_num⟩), ⟨by norm_num, by norm_num⟩⟩
  have e : {z : ℂ | z.re < 2 / 3 ∧ z ≠ 0} =
      ({z : ℂ | z.re < 2 / 3} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.re < 0} ∪
        {z : ℂ | z.re < 2 / 3} ∩ {z : ℂ | z.im < 0}) ∪
        {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 2 / 3} := by
    ext z
    constructor
    · rintro ⟨h, hz⟩
      rcases lt_trichotomy z.im 0 with hi | hi | hi
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · rcases lt_trichotomy z.re 0 with hr | hr | hr
        · exact Or.inl (Or.inl (Or.inr hr))
        · exact absurd (Complex.ext hr hi) hz
        · exact Or.inr ⟨hr, h⟩
      · exact Or.inl (Or.inl (Or.inl ⟨h, hi⟩))
    · rintro (((⟨h, hi⟩ | hr) | ⟨h, hi⟩) | ⟨hr, h⟩)
      · refine ⟨h, fun hz => ?_⟩
        have hi' : (0 : ℝ) < z.im := hi
        rw [hz] at hi'
        exact lt_irrefl _ hi'
      · have hr' : z.re < 0 := hr
        refine ⟨by linarith, fun hz => ?_⟩
        rw [hz] at hr'
        exact lt_irrefl _ hr'
      · refine ⟨h, fun hz => ?_⟩
        have hi' : z.im < 0 := hi
        rw [hz] at hi'
        exact lt_irrefl _ hi'
      · refine ⟨h, fun hz => ?_⟩
        have hr' : (0 : ℝ) < z.re := hr
        rw [hz] at hr'
        exact lt_irrefl _ hr'
  rw [e]
  exact h3

/-- The open half-plane `1/3 < re z` without the point `1` is path-connected. -/
theorem isPathConnected_halfPlane_diff_one :
    IsPathConnected {z : ℂ | 1 / 3 < z.re ∧ z ≠ 1} := by
  have h := isPathConnected_halfPlane_diff_zero.image (f := fun z : ℂ => 1 - z) (by fun_prop)
  have e : (fun z : ℂ => 1 - z) '' {z : ℂ | z.re < 2 / 3 ∧ z ≠ 0} =
      {z : ℂ | 1 / 3 < z.re ∧ z ≠ 1} := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      refine ⟨?_, fun h1 => hz0 ?_⟩
      · show 1 / 3 < (1 - z).re
        rw [Complex.sub_re, Complex.one_re]
        linarith
      · linear_combination -h1
    · rintro ⟨hw, hw1⟩
      refine ⟨1 - w, ⟨?_, fun h0 => hw1 ?_⟩, by ring⟩
      · show (1 - w).re < 2 / 3
        rw [Complex.sub_re, Complex.one_re]
        linarith
      · linear_combination -h0
  rw [← e]
  exact h

/-- The plane without the points `0` and `1`, an open subset of the plane: a sphere with three
punctures, or pair of pants. -/
def twicePuncturedPlane : TopologicalSpace.Opens ℂ :=
  ⟨{0, 1}ᶜ, (Set.toFinite {(0 : ℂ), 1}).isClosed.isOpen_compl⟩

/-- A point lies in the plane without `0` and `1` exactly when it is neither `0` nor `1`. -/
theorem mem_twicePuncturedPlane {z : ℂ} : z ∈ twicePuncturedPlane ↔ z ≠ 0 ∧ z ≠ 1 := by
  show z ∈ ({0, 1}ᶜ : Set ℂ) ↔ _
  simp

/-- For `u` on the unit circle, the point `u / 2` is neither `0` nor `1`. -/
theorem half_mul_mem (u : Circle) : (1 / 2 : ℂ) * (u : ℂ) ∈ twicePuncturedPlane := by
  have hn : ‖(1 / 2 : ℂ) * (u : ℂ)‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe]
    norm_num
  rintro (h | h)
  · rw [h] at hn
    norm_num at hn
  · have h' : (1 / 2 : ℂ) * (u : ℂ) = 1 := h
    rw [h'] at hn
    norm_num at hn

/-- For `u` on the unit circle, the point `1 + u / 2` is neither `0` nor `1`. -/
theorem one_add_half_mul_mem (u : Circle) : 1 + (1 / 2 : ℂ) * (u : ℂ) ∈ twicePuncturedPlane := by
  have hn : ‖(1 / 2 : ℂ) * (u : ℂ)‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe]
    norm_num
  rintro (h | h)
  · have h' : (1 / 2 : ℂ) * (u : ℂ) = -1 := by linear_combination h
    rw [h'] at hn
    norm_num at hn
  · have h1 : 1 + (1 / 2 : ℂ) * (u : ℂ) = 1 := h
    have h' : (1 / 2 : ℂ) * (u : ℂ) = 0 := by linear_combination h1
    rw [h'] at hn
    norm_num at hn

/-- The point `1/2` of the plane without the points `0` and `1`. -/
noncomputable def pantsBase : ↥twicePuncturedPlane :=
  ⟨1 / 2, mem_twicePuncturedPlane.2 ⟨by norm_num, by norm_num⟩⟩

/-- The loop `t ↦ exp (2πit) / 2` at `1/2` in the plane without the points `0` and `1`: it runs
once around the point `0`. -/
noncomputable def pantsLoopZero : Path pantsBase pantsBase where
  toFun t := ⟨(1 / 2 : ℂ) * (Circle.loop 0 1 t : ℂ), half_mul_mem _⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp [pantsBase])
  target' := Subtype.ext (by simp [pantsBase])

/-- The loop `t ↦ 1 - exp (2πit) / 2` at `1/2` in the plane without the points `0` and `1`: it
runs once around the point `1`. -/
noncomputable def pantsLoopOne : Path pantsBase pantsBase where
  toFun t := ⟨1 + (1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ), one_add_half_mul_mem _⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp [pantsBase]; norm_num)
  target' := Subtype.ext (by simp [pantsBase]; norm_num)

/-- The real part of `u / 2`, for `u` on the unit circle, is at most `1/2` in absolute value. -/
theorem abs_re_half_mul_le (u : Circle) : |((1 / 2 : ℂ) * (u : ℂ)).re| ≤ 1 / 2 := by
  have hn : ‖(1 / 2 : ℂ) * (u : ℂ)‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe]
    norm_num
  exact (Complex.abs_re_le_norm _).trans hn.le

/-- The direction from `0` of the point `u / 2` is `u`, for `u` on the unit circle. -/
theorem direction_half_mul (u : Circle) (h : (1 / 2 : ℂ) * (u : ℂ) - 0 ≠ 0) :
    Disc.direction ⟨(1 / 2 : ℂ) * (u : ℂ) - 0, h⟩ = u := by
  apply Subtype.ext
  rw [Disc.coe_direction]
  have hn : ‖(1 / 2 : ℂ) * (u : ℂ) - 0‖ = 1 / 2 := by
    rw [sub_zero, norm_mul, Circle.norm_coe]
    norm_num
  show ((1 / 2 : ℂ) * (u : ℂ) - 0) / ((‖(1 / 2 : ℂ) * (u : ℂ) - 0‖ : ℝ) : ℂ) = u
  rw [hn]
  push_cast
  ring

/-- The direction from `1` of the point `1 + u / 2` is `u`, for `u` on the unit circle. -/
theorem direction_one_add_half_mul (u : Circle) (h : 1 + (1 / 2 : ℂ) * (u : ℂ) - 1 ≠ 0) :
    Disc.direction ⟨1 + (1 / 2 : ℂ) * (u : ℂ) - 1, h⟩ = u := by
  apply Subtype.ext
  rw [Disc.coe_direction]
  have hn : ‖1 + (1 / 2 : ℂ) * (u : ℂ) - 1‖ = 1 / 2 := by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe]
    norm_num
  show (1 + (1 / 2 : ℂ) * (u : ℂ) - 1) / ((‖1 + (1 / 2 : ℂ) * (u : ℂ) - 1‖ : ℝ) : ℂ) = u
  rw [hn]
  push_cast
  ring

/-- A point of the plane without `0` and `1` is not `0`. -/
theorem coe_ne_zero (x : ↥twicePuncturedPlane) : (x : ℂ) ≠ 0 :=
  (mem_twicePuncturedPlane.1 x.2).1

/-- A point of the plane without `0` and `1` is not `1`. -/
theorem coe_ne_one (x : ↥twicePuncturedPlane) : (x : ℂ) ≠ 1 :=
  (mem_twicePuncturedPlane.1 x.2).2

/-- The left part of the plane without `0` and `1`: its points of real part less than `2/3`. -/
def pantsLeft : Set ↥twicePuncturedPlane := {x | (x : ℂ).re < 2 / 3}

/-- The right part of the plane without `0` and `1`: its points of real part greater than
`1/3`. -/
def pantsRight : Set ↥twicePuncturedPlane := {x | 1 / 3 < (x : ℂ).re}

/-- The left part of the plane without `0` and `1` is open. -/
theorem isOpen_pantsLeft : IsOpen pantsLeft :=
  isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const

/-- The right part of the plane without `0` and `1` is open. -/
theorem isOpen_pantsRight : IsOpen pantsRight :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)

/-- The left and the right part cover the plane without `0` and `1`. -/
theorem pantsLeft_union_pantsRight : pantsLeft ∪ pantsRight = univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  rcases lt_or_ge (x : ℂ).re (1 / 2) with h | h
  · exact Or.inl (show (x : ℂ).re < 2 / 3 by linarith)
  · exact Or.inr (show 1 / 3 < (x : ℂ).re by linarith)

/-- The left part consists of the points of the half-plane `re z < 2/3` other than `0`. -/
theorem pantsLeft_eq_preimage :
    pantsLeft = Subtype.val ⁻¹' {z : ℂ | z.re < 2 / 3 ∧ z ≠ 0} := by
  ext x
  exact ⟨fun h => ⟨h, coe_ne_zero x⟩, fun h => h.1⟩

/-- The right part consists of the points of the half-plane `1/3 < re z` other than `1`. -/
theorem pantsRight_eq_preimage :
    pantsRight = Subtype.val ⁻¹' {z : ℂ | 1 / 3 < z.re ∧ z ≠ 1} := by
  ext x
  exact ⟨fun h => ⟨h, coe_ne_one x⟩, fun h => h.1⟩

/-- The left part of the plane without `0` and `1` is path-connected. -/
theorem isPathConnected_pantsLeft : IsPathConnected pantsLeft := by
  rw [pantsLeft_eq_preimage]
  refine isPathConnected_halfPlane_diff_zero.preimage_coe ?_
  rintro z ⟨hz, hz0⟩
  refine mem_twicePuncturedPlane.2 ⟨hz0, fun h => ?_⟩
  rw [h] at hz
  norm_num at hz

/-- The right part of the plane without `0` and `1` is path-connected. -/
theorem isPathConnected_pantsRight : IsPathConnected pantsRight := by
  rw [pantsRight_eq_preimage]
  refine isPathConnected_halfPlane_diff_one.preimage_coe ?_
  rintro z ⟨hz, hz1⟩
  refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, hz1⟩
  rw [h] at hz
  norm_num at hz

/-- The left and the right part meet in the strip `1/3 < re z < 2/3`. -/
theorem pantsLeft_inter_pantsRight :
    pantsLeft ∩ pantsRight =
      Subtype.val ⁻¹' ({z : ℂ | 1 / 3 < z.re} ∩ {z : ℂ | z.re < 2 / 3}) := by
  ext x
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The strip `1/3 < re z < 2/3` contains neither `0` nor `1`. -/
theorem strip_subset_twicePuncturedPlane :
    {z : ℂ | 1 / 3 < z.re} ∩ {z : ℂ | z.re < 2 / 3} ⊆ (twicePuncturedPlane : Set ℂ) := by
  rintro z ⟨hz, hz'⟩
  have hz2 : (1 : ℝ) / 3 < z.re := hz
  have hz3 : z.re < 2 / 3 := hz'
  refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at hz2
    norm_num at hz2
  · rw [h] at hz3
    norm_num at hz3

/-- The intersection of the left and the right part is path-connected. -/
theorem isPathConnected_pantsLeft_inter_pantsRight :
    IsPathConnected (pantsLeft ∩ pantsRight) := by
  rw [pantsLeft_inter_pantsRight]
  exact (((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPathConnected
    ⟨1 / 2, by norm_num, by norm_num⟩).preimage_coe strip_subset_twicePuncturedPlane

/-- The intersection of the left and the right part is simply connected: it is a convex strip. -/
theorem simplyConnectedSpace_pantsLeft_inter_pantsRight :
    SimplyConnectedSpace ↥(pantsLeft ∩ pantsRight) := by
  have hT : Convex ℝ ({z : ℂ | 1 / 3 < z.re} ∩ {z : ℂ | z.re < 2 / 3}) :=
    (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have h1 : ContractibleSpace ↥({z : ℂ | 1 / 3 < z.re} ∩ {z : ℂ | z.re < 2 / 3}) :=
    hT.contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 : IsSimplyConnected ({z : ℂ | 1 / 3 < z.re} ∩ {z : ℂ | z.re < 2 / 3}) :=
    (inferInstance : SimplyConnectedSpace ↥({z : ℂ | 1 / 3 < z.re} ∩ {z : ℂ | z.re < 2 / 3}))
  have h3 : Subtype.val '' (pantsLeft ∩ pantsRight) =
      {z : ℂ | 1 / 3 < z.re} ∩ {z : ℂ | z.re < 2 / 3} := by
    rw [pantsLeft_inter_pantsRight]
    exact (Subtype.image_preimage_coe (twicePuncturedPlane : Set ℂ) _).trans
      (inter_eq_right.2 strip_subset_twicePuncturedPlane)
  exact Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.1 (h3 ▸ h2)

/-- The base point `1/2` lies in the left part. -/
theorem pantsBase_mem_pantsLeft : pantsBase ∈ pantsLeft := by
  show ((1 / 2 : ℂ)).re < 2 / 3
  norm_num

/-- The base point `1/2` lies in the right part. -/
theorem pantsBase_mem_pantsRight : pantsBase ∈ pantsRight := by
  show 1 / 3 < ((1 / 2 : ℂ)).re
  norm_num

/-- The loop around `0` stays in the left part. -/
theorem pantsLoopZero_mem_pantsLeft (t : unitInterval) : pantsLoopZero t ∈ pantsLeft := by
  have h := (abs_le.1 (abs_re_half_mul_le (Circle.loop 0 1 t))).2
  show ((1 / 2 : ℂ) * (Circle.loop 0 1 t : ℂ)).re < 2 / 3
  linarith

/-- The loop around `1` stays in the right part. -/
theorem pantsLoopOne_mem_pantsRight (t : unitInterval) : pantsLoopOne t ∈ pantsRight := by
  have h := (abs_le.1 (abs_re_half_mul_le (Circle.loop Real.pi 1 t))).1
  show 1 / 3 < (1 + (1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ)).re
  rw [Complex.add_re, Complex.one_re]
  linarith

/-- The inclusion of the left part into the plane. -/
def pantsLeftCoe : C(↥pantsLeft, ℂ) :=
  ⟨fun y => ((y : ↥twicePuncturedPlane) : ℂ), continuous_subtype_val.comp continuous_subtype_val⟩

/-- The inclusion of the right part into the plane. -/
def pantsRightCoe : C(↥pantsRight, ℂ) :=
  ⟨fun y => ((y : ↥twicePuncturedPlane) : ℂ), continuous_subtype_val.comp continuous_subtype_val⟩

/-- The direction from `0` of the loop around `0`, seen in the left part, runs once around the
circle. -/
theorem directionFrom_pantsLoopZero (t : unitInterval) :
    Disc.directionFrom 0 pantsLeftCoe (fun y => coe_ne_zero y.1)
      (pantsLoopZero.subtypeMk pantsLoopZero_mem_pantsLeft t) = Circle.loop 0 1 t :=
  direction_half_mul _ _

/-- The direction from `1` of the loop around `1`, seen in the right part, runs once around the
circle. -/
theorem directionFrom_pantsLoopOne (t : unitInterval) :
    Disc.directionFrom 1 pantsRightCoe (fun y => coe_ne_one y.1)
      (pantsLoopOne.subtypeMk pantsLoopOne_mem_pantsRight t) = Circle.loop Real.pi 1 t :=
  direction_one_add_half_mul _ _

/-- **The two loops of the pair of pants can be sent anywhere.**  For any two elements `g` and
`g'` of any group there is a homomorphism from the fundamental group of the plane without the
points `0` and `1` that sends the class of the loop around `0` to `g` and the class of the loop
around `1` to `g'`. -/
theorem exists_monoidHom_pantsLoop {G : Type*} [Group G] (g g' : G) :
    ∃ φ : FundamentalGroup ↥twicePuncturedPlane pantsBase →* G,
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)) = g ∧
        φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne)) = g' := by
  have hsc := simplyConnectedSpace_pantsLeft_inter_pantsRight
  obtain ⟨f, hf⟩ := exists_monoidHom_apply_eq
    (Disc.directionFrom 0 pantsLeftCoe fun y => coe_ne_zero y.1)
    (pantsLoopZero.subtypeMk pantsLoopZero_mem_pantsLeft) directionFrom_pantsLoopZero g
  obtain ⟨k, hk⟩ := exists_monoidHom_apply_eq
    (Disc.directionFrom 1 pantsRightCoe fun y => coe_ne_one y.1)
    (pantsLoopOne.subtypeMk pantsLoopOne_mem_pantsRight) directionFrom_pantsLoopOne g'
  obtain ⟨h, ⟨hhf, hhk⟩, -⟩ := FundamentalGroup.existsUnique_monoidHom_of_isOpen_union
    isOpen_pantsLeft isOpen_pantsRight pantsLeft_union_pantsRight isPathConnected_pantsLeft
    isPathConnected_pantsRight isPathConnected_pantsLeft_inter_pantsRight pantsBase_mem_pantsLeft
    pantsBase_mem_pantsRight f k (fun c => by
      rw [Subsingleton.elim c 1, map_one, map_one]
      exact (map_one f).trans (map_one k).symm)
  refine ⟨h, ?_, ?_⟩
  · rw [← hf, ← hhf]
    rfl
  · rw [← hk, ← hhk]
    rfl

/-- **The two loops of the pair of pants do not commute.**  In the plane without the points `0`
and `1`, the loop around `0` followed by the loop around `1` is not homotopic to the loop
around `1` followed by the loop around `0`. -/
theorem not_homotopic_pantsLoop_comm :
    ¬ (pantsLoopZero.trans pantsLoopOne).Homotopic (pantsLoopOne.trans pantsLoopZero) := by
  intro hcomm
  obtain ⟨h, ha, hb⟩ :=
    exists_monoidHom_pantsLoop (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have hab : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) := by
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    exact hcomm
  have h3 := congrArg h hab
  rw [map_mul, map_mul, ha, hb] at h3
  exact absurd h3 (by decide)

/-- The classes of the loop around `0` and of the loop around `1` do not commute in the
fundamental group of the plane without the points `0` and `1`. -/
theorem not_commute_pantsLoop :
    ¬ Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne)) := by
  intro h
  have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) := h
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq] at h2
  exact not_homotopic_pantsLoop_comm h2.symm

/-- In the fundamental group of the plane without the points `0` and `1`, the conjugate of the
class of the loop around `1` by the class of the loop around `0` differs from its conjugate by
the inverse class. -/
theorem pantsLoop_conj_ne_conj_inv :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero))⁻¹ ≠
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) := by
  intro hab
  obtain ⟨h, ha, hb⟩ := exists_monoidHom_pantsLoop
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1)
  have h3 := congrArg h hab
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, ha, hb] at h3
  exact absurd h3 (by decide)

/-- The class of the loop around `0` is not in the centre of the fundamental group of the plane
without the points `0` and `1`. -/
theorem fromPath_pantsLoopZero_notMem_center :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) ∉
      Subgroup.center (FundamentalGroup ↥twicePuncturedPlane pantsBase) := fun h =>
  not_commute_pantsLoop (Subgroup.mem_center_iff.1 h _).symm

/-- The class of the loop around `1` is not in the centre of the fundamental group of the plane
without the points `0` and `1`. -/
theorem fromPath_pantsLoopOne_notMem_center :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) ∉
      Subgroup.center (FundamentalGroup ↥twicePuncturedPlane pantsBase) := fun h =>
  not_commute_pantsLoop (Subgroup.mem_center_iff.1 h _)

/-- **A point push that is not trivial.**  Let `F` be a smooth isotopy, starting at the
identity, of the plane without the points `0` and `1`, and suppose that the loop along which it
moves the point `1/2` is homotopic to the loop once around `0`.  Then the end `F 1` is not
smoothly isotopic to the identity through diffeomorphisms that fix `1/2`, whatever the
orientation. -/
theorem not_smoothIsotopicThrough_of_homotopic_pantsLoopZero
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ↥twicePuncturedPlane)
    {F : ℝ → ↥twicePuncturedPlane ≃ₜ ↥twicePuncturedPlane}
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ↥twicePuncturedPlane => F q.1 q.2))
    (hF0 : F 0 = 1) {p : Path pantsBase pantsBase}
    (hp : ∀ t : unitInterval, p t = F t pantsBase) (hpa : p.Homotopic pantsLoopZero) :
    ¬ SmoothIsotopicThrough 𝓘(ℝ, ℂ) (diffeoGroup o {pantsBase}) (F 1) 1 := by
  intro h1
  have h2 := fromPath_mem_center_of_isotopy o hFs hF0 hp h1
  rw [Path.Homotopic.Quotient.eq.2 hpa] at h2
  exact fromPath_pantsLoopZero_notMem_center h2

end Pants

end Surface.PointPush
