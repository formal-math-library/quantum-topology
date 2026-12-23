/-
The half-plane without two boundary points: a surface with three boundary edges, two arcs with
one common edge, and the gauged end weights of their two stacks.
-/
import Canon.Lemmas.Skein.PuncturedEndWeight
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.TangleMonoid

/-!
# A surface with three boundary edges

The closed half-plane `{x₀ ≥ 0}` without the boundary points `(0, 0)` and `(0, 3)` is a disc
without three points of its boundary circle.  Its boundary has three connected components, the
open half-line `x₁ < 0`, the open segment `0 < x₁ < 3` and the open half-line `3 < x₁` of the
boundary line: its three boundary edges.  The arc of parabola around `(0, 0)` joins the first
edge to the second, and the arc of parabola around `(0, 3)` joins the second edge to the third.

For a gauge that places the ends over the three edges one above the other, the gauged end weights
of the two stacks of these arcs are opposite, and they are not zero for suitable signs of the
edges: on the common edge the two stacks differ by the order of two ends.

## Main definitions and statements

* `Skein.EndWeight.weight_two`: the weight of two arcs through the six signs of the differences
  of the heights of their four ends.
* `Skein.ThreeEdges.surface`: the half-plane without the points `(0, 0)` and `(0, 3)`.
* `Skein.ThreeEdges.connectedComponentIn_eq_iff`: the three boundary edges.
* `Skein.ThreeEdges.gauge s₁ s₃`: a gauge of the ends, with the signs `s₁`, `1`, `s₃` of the
  three edges.
* `Skein.ThreeEdges.lowArc μ ν`, `Skein.ThreeEdges.highArc μ ν`: the arcs around `(0, 0)` and
  around `(0, 3)` as stated tangles; `Skein.ThreeEdges.mem_lowArc_bands`,
  `Skein.ThreeEdges.mem_lowArc_ends`, `Skein.ThreeEdges.mem_highArc_bands`,
  `Skein.ThreeEdges.mem_highArc_ends`: their bands and their ends.
* `Skein.ThreeEdges.edgeWeight s₁ s₃`: when `3 = 0` and `r² = -1` in the ring of coefficients,
  the gauged end weight is a linear form on the stated skein module of the surface;
  `Skein.ThreeEdges.edgeWeight_mk_stack_lowArc_highArc`,
  `Skein.ThreeEdges.edgeWeight_mk_stack_highArc_lowArc`: its values on the two stacks of the arcs
  are opposite.
* `Skein.ThreeEdges.mk_stack_lowArc_highArc_ne`: the two stacks have different classes.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace EndWeight

variable {R : Type*} [CommRing R]

/-- The weight of two arcs: the constant squared, the two differences of labels, and the six
signs of the differences of the heights of the four ends. -/
theorem weight_two (c : R) (h : Fin 2 × Bool → ℝ) (ε : Fin 2 × Bool → ℤˣ) :
    weight c 2 h ε = c ^ 2 * ((((ε (0, false) : ℤ) : R) - ((ε (0, true) : ℤ) : R)) *
        (((ε (1, false) : ℤ) : R) - ((ε (1, true) : ℤ) : R))) *
      (((SignType.sign (h (0, true) - h (0, false)) : ℤ) *
        (SignType.sign (h (1, false) - h (0, false)) : ℤ) *
        (SignType.sign (h (1, true) - h (0, false)) : ℤ) *
        (SignType.sign (h (1, false) - h (0, true)) : ℤ) *
        (SignType.sign (h (1, true) - h (0, true)) : ℤ) *
        (SignType.sign (h (1, true) - h (1, false)) : ℤ) : ℤ) : R) := by
  have hcons : (h ∘ (endIdx 2).symm : Fin (2 * 2) → ℝ) =
      Fin.cons (h (0, false)) (Fin.cons (h (0, true)) (Fin.cons (h (1, false))
        (Fin.cons (h (1, true)) (fun i : Fin 0 => i.elim0)))) := by
    funext k
    fin_cases k <;> rfl
  have hv : vsign (h ∘ (endIdx 2).symm) =
      (SignType.sign (h (0, true) - h (0, false)) : ℤ) *
        (SignType.sign (h (1, false) - h (0, false)) : ℤ) *
        (SignType.sign (h (1, true) - h (0, false)) : ℤ) *
        (SignType.sign (h (1, false) - h (0, true)) : ℤ) *
        (SignType.sign (h (1, true) - h (0, true)) : ℤ) *
        (SignType.sign (h (1, true) - h (1, false)) : ℤ) := by
    rw [hcons, vsign_cons, vsign_cons, vsign_cons, vsign_cons]
    simp [Fin.prod_univ_succ, vsign]
    ring
  rw [weight, hv, Fin.prod_univ_two]

end EndWeight

namespace ThreeEdges

open PuncturedHalfPlane TangleStack

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The closed half-plane `{x₀ ≥ 0}` without the two boundary points `(0, 0)` and `(0, 3)`, as
an open subset of the half-plane. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{bd 0, bd 3}ᶜ, (Set.toFinite {bd 0, bd 3}).isClosed.isOpen_compl⟩

/-- A point of the half-plane lies in the surface when it is neither `(0, 0)` nor `(0, 3)`. -/
theorem mem_surface_iff (x : EuclideanHalfSpace 2) : x ∈ surface ↔ x ≠ bd 0 ∧ x ≠ bd 3 := by
  change x ∉ ({bd 0, bd 3} : Set (EuclideanHalfSpace 2)) ↔ _
  rw [mem_insert_iff, mem_singleton_iff, not_or]

/-- A point of the half-plane lies in the surface exactly when it is not a boundary point with
second coordinate `0` or `3`. -/
theorem mem_surface_iff_val (x : EuclideanHalfSpace 2) :
    x ∈ surface ↔ ¬(x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 3)) := by
  rw [mem_surface_iff]
  constructor
  · rintro ⟨h0, h3⟩ ⟨hx, h | h⟩
    · exact h0 (ext_val (by rw [hx, bd, pt_val_zero]) (by rw [h, bd, pt_val_one]))
    · exact h3 (ext_val (by rw [hx, bd, pt_val_zero]) (by rw [h, bd, pt_val_one]))
  · intro h
    constructor <;> rintro rfl <;> refine h ⟨by rw [bd, pt_val_zero], ?_⟩
    · exact Or.inl (by rw [bd, pt_val_one])
    · exact Or.inr (by rw [bd, pt_val_one])

/-- A point of the half-plane with positive first coordinate lies in the surface. -/
theorem mem_surface_of_pos {x : EuclideanHalfSpace 2} (h : 0 < x.val 0) : x ∈ surface := by
  rw [mem_surface_iff]
  constructor <;> rintro rfl <;> rw [bd, pt_val_zero] at h <;> exact lt_irrefl _ h

/-- A point of the half-plane whose second coordinate is neither `0` nor `3` lies in the
surface. -/
theorem mem_surface_of_val_one {x : EuclideanHalfSpace 2} (h0 : x.val 1 ≠ 0) (h3 : x.val 1 ≠ 3) :
    x ∈ surface := by
  rw [mem_surface_iff]
  constructor
  · rintro rfl
    exact h0 (by rw [bd, pt_val_one])
  · rintro rfl
    exact h3 (by rw [bd, pt_val_one])

/-- A point of the surface lies on its boundary exactly when its first coordinate vanishes. -/
theorem mem_boundary_iff (y : surface) :
    y ∈ (𝓡∂ 2).boundary surface ↔ (y : EuclideanHalfSpace 2).val 0 = 0 := by
  rw [← Manifold.mem_boundary_euclideanHalfSpace_iff]
  change (𝓡∂ 2).IsBoundaryPoint y ↔ (𝓡∂ 2).IsBoundaryPoint (y : EuclideanHalfSpace 2)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  rfl

/-- The second coordinate of a boundary point of the surface is not `0`. -/
theorem val_one_ne_zero {y : surface} (hy : y ∈ (𝓡∂ 2).boundary surface) :
    (y : EuclideanHalfSpace 2).val 1 ≠ 0 := fun h1 =>
  ((mem_surface_iff _).1 y.2).1
    (ext_val (by rw [(mem_boundary_iff y).1 hy, bd, pt_val_zero]) (by rw [h1, bd, pt_val_one]))

/-- The second coordinate of a boundary point of the surface is not `3`. -/
theorem val_one_ne_three {y : surface} (hy : y ∈ (𝓡∂ 2).boundary surface) :
    (y : EuclideanHalfSpace 2).val 1 ≠ 3 := fun h1 =>
  ((mem_surface_iff _).1 y.2).2
    (ext_val (by rw [(mem_boundary_iff y).1 hy, bd, pt_val_zero]) (by rw [h1, bd, pt_val_one]))

/-- The identity of the half-plane as a map to the surface.  The two points `(0, 0)` and
`(0, 3)`, which have no image, are sent to the point `(1, 0)`. -/
def toSurface (x : EuclideanHalfSpace 2) : surface :=
  open Classical in
  if h : x ∈ surface then ⟨x, h⟩
  else ⟨pt 1 0 zero_le_one, mem_surface_of_pos (by rw [pt_val_zero]; exact zero_lt_one)⟩

/-- On the surface the map `toSurface` is the identity. -/
theorem coe_toSurface {x : EuclideanHalfSpace 2} (h : x ∈ surface) :
    (toSurface x : EuclideanHalfSpace 2) = x := by
  simp [toSurface, h]

/-- A point of the surface is its own image. -/
theorem toSurface_coe (y : surface) : toSurface y = y := by
  have h : (y : EuclideanHalfSpace 2) ∈ surface := y.2
  simp [toSurface, h]

/-- The map `toSurface` is continuous on the surface. -/
theorem continuousOn_toSurface :
    ContinuousOn toSurface (surface : Set (EuclideanHalfSpace 2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (surface : Set (EuclideanHalfSpace 2)).domRestrict toSurface = id :=
    funext fun x => toSurface_coe x
  rw [h]
  exact continuous_id

/-! ### The three boundary edges -/

/-- A boundary point of the surface is the point `(0, s)` for its second coordinate `s`. -/
theorem eq_toSurface_bd {y : surface} (hy : y ∈ (𝓡∂ 2).boundary surface) :
    y = toSurface (bd ((y : EuclideanHalfSpace 2).val 1)) := by
  have h : (y : EuclideanHalfSpace 2) = bd ((y : EuclideanHalfSpace 2).val 1) :=
    ext_val (by rw [(mem_boundary_iff y).1 hy, bd, pt_val_zero]) (by rw [bd, pt_val_one])
  rw [← h]
  exact (toSurface_coe y).symm

/-- The points `(0, s)` with `s` in a preconnected set of numbers without `0` and `3` form a
preconnected set of boundary points of the surface. -/
theorem isPreconnected_image_bd {Z : Set ℝ} (hZ : IsPreconnected Z) (h0 : (0 : ℝ) ∉ Z)
    (h3 : (3 : ℝ) ∉ Z) :
    IsPreconnected ((fun s => toSurface (bd s)) '' Z) ∧
      (fun s => toSurface (bd s)) '' Z ⊆ (𝓡∂ 2).boundary surface := by
  have hmem : ∀ s ∈ Z, bd s ∈ surface := fun s hs =>
    mem_surface_of_val_one (by rw [bd, pt_val_one]; exact fun h => h0 (h ▸ hs))
      (by rw [bd, pt_val_one]; exact fun h => h3 (h ▸ hs))
  refine ⟨hZ.image _ (continuousOn_toSurface.comp continuous_bd.continuousOn hmem), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_boundary_iff, coe_toSurface (hmem s hs), bd, pt_val_zero]

/-- **The three boundary edges.**  Two boundary points of the surface lie on the same connected
component of the boundary exactly when their second coordinates lie on the same side of `0` and
on the same side of `3`. -/
theorem connectedComponentIn_eq_iff {x y : surface} (hx : x ∈ (𝓡∂ 2).boundary surface)
    (hy : y ∈ (𝓡∂ 2).boundary surface) :
    connectedComponentIn ((𝓡∂ 2).boundary surface) x =
        connectedComponentIn ((𝓡∂ 2).boundary surface) y ↔
      (0 < (x : EuclideanHalfSpace 2).val 1 ↔ 0 < (y : EuclideanHalfSpace 2).val 1) ∧
        (3 < (x : EuclideanHalfSpace 2).val 1 ↔ 3 < (y : EuclideanHalfSpace 2).val 1) := by
  have hf : Continuous fun z : surface => (z : EuclideanHalfSpace 2).val 1 :=
    continuous_val_one.comp continuous_subtype_val
  constructor
  · intro h
    have hmem : y ∈ connectedComponentIn ((𝓡∂ 2).boundary surface) x := by
      rw [h]
      exact mem_connectedComponentIn hy
    have himg := (isPreconnected_connectedComponentIn
      (F := (𝓡∂ 2).boundary surface) (x := x)).image _ hf.continuousOn
    have hno : ∀ c : ℝ,
        (∀ z ∈ (𝓡∂ 2).boundary surface, (z : EuclideanHalfSpace 2).val 1 ≠ c) →
        ∀ a b : surface, a ∈ connectedComponentIn ((𝓡∂ 2).boundary surface) x →
        b ∈ connectedComponentIn ((𝓡∂ 2).boundary surface) x →
        c < (a : EuclideanHalfSpace 2).val 1 → c < (b : EuclideanHalfSpace 2).val 1 := by
      intro c hc a b ha hb hpos
      by_contra hneg
      obtain ⟨z, hz, e⟩ := himg.Icc_subset ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
        (⟨not_lt.1 hneg, hpos.le⟩ : c ∈ Icc _ _)
      exact hc z (connectedComponentIn_subset _ _ hz) e
    have hxm := mem_connectedComponentIn hx
    exact ⟨⟨hno 0 (fun z hz => val_one_ne_zero hz) x y hxm hmem,
        hno 0 (fun z hz => val_one_ne_zero hz) y x hmem hxm⟩,
      ⟨hno 3 (fun z hz => val_one_ne_three hz) x y hxm hmem,
        hno 3 (fun z hz => val_one_ne_three hz) y x hmem hxm⟩⟩
  · rintro ⟨h0, h3⟩
    have key : ∀ Z : Set ℝ, IsPreconnected Z → (0 : ℝ) ∉ Z → (3 : ℝ) ∉ Z →
        (x : EuclideanHalfSpace 2).val 1 ∈ Z → (y : EuclideanHalfSpace 2).val 1 ∈ Z →
        connectedComponentIn ((𝓡∂ 2).boundary surface) x =
          connectedComponentIn ((𝓡∂ 2).boundary surface) y := by
      intro Z hZ hZ0 hZ3 hxZ hyZ
      obtain ⟨hpre, hsub⟩ := isPreconnected_image_bd hZ hZ0 hZ3
      have hxA : x ∈ (fun s => toSurface (bd s)) '' Z := ⟨_, hxZ, (eq_toSurface_bd hx).symm⟩
      have hyA : y ∈ (fun s => toSurface (bd s)) '' Z := ⟨_, hyZ, (eq_toSurface_bd hy).symm⟩
      exact connectedComponentIn_eq (hpre.subset_connectedComponentIn hxA hsub hyA)
    by_cases hx3 : 3 < (x : EuclideanHalfSpace 2).val 1
    · exact key (Ioi 3) isPreconnected_Ioi (fun h => by norm_num at h)
        (fun h => lt_irrefl (3 : ℝ) h) hx3 (h3.1 hx3)
    · have hy3 : ¬3 < (y : EuclideanHalfSpace 2).val 1 := fun h => hx3 (h3.2 h)
      have hx3' : (x : EuclideanHalfSpace 2).val 1 < 3 :=
        lt_of_le_of_ne (not_lt.1 hx3) (val_one_ne_three hx)
      have hy3' : (y : EuclideanHalfSpace 2).val 1 < 3 :=
        lt_of_le_of_ne (not_lt.1 hy3) (val_one_ne_three hy)
      by_cases hx0 : 0 < (x : EuclideanHalfSpace 2).val 1
      · exact key (Ioo 0 3) isPreconnected_Ioo (fun h => lt_irrefl (0 : ℝ) h.1)
          (fun h => lt_irrefl (3 : ℝ) h.2) ⟨hx0, hx3'⟩ ⟨h0.1 hx0, hy3'⟩
      · have hxn : (x : EuclideanHalfSpace 2).val 1 < 0 :=
          lt_of_le_of_ne (not_lt.1 hx0) (val_one_ne_zero hx)
        have hyn : (y : EuclideanHalfSpace 2).val 1 < 0 :=
          lt_of_le_of_ne (not_lt.1 fun h => hx0 (h0.2 h)) (val_one_ne_zero hy)
        exact key (Iio 0) isPreconnected_Iio (fun h => lt_irrefl (0 : ℝ) h)
          (fun h => by norm_num at h) hxn hyn

/-! ### A gauge of the ends -/

/-- The quotient `v / |v|` of a non-zero real number is `1` or `-1`. -/
theorem div_abs_eq_ite {v : ℝ} (hv : v ≠ 0) : v / |v| = if 0 < v then 1 else -1 := by
  by_cases hpos : 0 < v
  · rw [if_pos hpos, abs_of_pos hpos, div_self hv]
  · have hn : v < 0 := lt_of_le_of_ne (not_lt.1 hpos) hv
    rw [if_neg hpos, abs_of_neg hn, div_neg, div_self hv]

/-- **A gauge of the ends of the half-plane without two boundary points.**  The gauged height of
a point at the height `t` is `-4 + arctan t` over the boundary edge `x₁ < 0`, `arctan t` over
the edge `0 < x₁ < 3` and `4 + arctan t` over the edge `3 < x₁`: the ends over a later edge lie
above the ends over an earlier one.  The signs of the three edges are `s₁`, `1` and `s₃`. -/
def gauge (s₁ s₃ : ℤˣ) : EndGauge ((𝓡∂ 2).boundary surface) where
  height p := 2 * ((p.1 : EuclideanHalfSpace 2).val 1 / |(p.1 : EuclideanHalfSpace 2).val 1|) +
    2 * (((p.1 : EuclideanHalfSpace 2).val 1 - 3) / |(p.1 : EuclideanHalfSpace 2).val 1 - 3|) +
    Real.arctan p.2
  sign y := if 3 < (y : EuclideanHalfSpace 2).val 1 then s₃
    else if 0 < (y : EuclideanHalfSpace 2).val 1 then 1 else s₁
  continuousOn_height := by
    have hf : Continuous fun p : surface × ℝ => (p.1 : EuclideanHalfSpace 2).val 1 :=
      continuous_val_one.comp (continuous_subtype_val.comp continuous_fst)
    have hg : Continuous fun p : surface × ℝ => (p.1 : EuclideanHalfSpace 2).val 1 - 3 :=
      hf.sub continuous_const
    refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.mul continuousOn_const
      (hf.continuousOn.div hf.abs.continuousOn fun p hp => abs_ne_zero.2 (val_one_ne_zero hp.1)))
      (ContinuousOn.mul continuousOn_const
        (hg.continuousOn.div hg.abs.continuousOn fun p hp =>
          abs_ne_zero.2 (sub_ne_zero.2 (val_one_ne_three hp.1)))))
      (Real.continuous_arctan.comp continuous_snd).continuousOn
  height_lt_iff := by
    intro x hx y hy hcc t u
    obtain ⟨h0, h3⟩ := (connectedComponentIn_eq_iff hx hy).1 hcc
    change 2 * _ + 2 * _ + Real.arctan t < 2 * _ + 2 * _ + Real.arctan u ↔ t < u
    rw [div_abs_eq_ite (val_one_ne_zero hx), div_abs_eq_ite (val_one_ne_zero hy),
      div_abs_eq_ite (sub_ne_zero.2 (val_one_ne_three hx)),
      div_abs_eq_ite (sub_ne_zero.2 (val_one_ne_three hy)), if_congr h0 rfl rfl,
      if_congr (sub_pos.trans (h3.trans sub_pos.symm)) rfl rfl, add_lt_add_iff_left,
      Real.arctan_lt_arctan_iff]
  height_ne := by
    intro x hx y hy hcc t u
    have h : ¬((0 < (x : EuclideanHalfSpace 2).val 1 ↔ 0 < (y : EuclideanHalfSpace 2).val 1) ∧
        (3 < (x : EuclideanHalfSpace 2).val 1 ↔ 3 < (y : EuclideanHalfSpace 2).val 1)) :=
      fun h => hcc ((connectedComponentIn_eq_iff hx hy).2 h)
    change 2 * _ + 2 * _ + Real.arctan t ≠ 2 * _ + 2 * _ + Real.arctan u
    rw [div_abs_eq_ite (val_one_ne_zero hx), div_abs_eq_ite (val_one_ne_zero hy),
      div_abs_eq_ite (sub_ne_zero.2 (val_one_ne_three hx)),
      div_abs_eq_ite (sub_ne_zero.2 (val_one_ne_three hy))]
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 := Real.neg_pi_div_two_lt_arctan u
    have h4 := Real.arctan_lt_pi_div_two u
    have h5 := Real.pi_le_four
    intro e
    apply h
    by_cases hx0 : 0 < (x : EuclideanHalfSpace 2).val 1 <;>
      by_cases hy0 : 0 < (y : EuclideanHalfSpace 2).val 1 <;>
      by_cases hx3 : 0 < (x : EuclideanHalfSpace 2).val 1 - 3 <;>
      by_cases hy3 : 0 < (y : EuclideanHalfSpace 2).val 1 - 3 <;>
      simp only [hx0, hy0, hx3, hy3, if_true, if_false] at e <;>
      first
        | exact ⟨⟨fun _ => hy0, fun _ => hx0⟩, ⟨fun _ => sub_pos.1 hy3, fun _ => sub_pos.1 hx3⟩⟩
        | exact ⟨⟨fun _ => hy0, fun _ => hx0⟩,
            ⟨fun h' => absurd (sub_pos.2 h') hx3, fun h' => absurd (sub_pos.2 h') hy3⟩⟩
        | exact ⟨⟨fun h' => absurd h' hx0, fun h' => absurd h' hy0⟩,
            ⟨fun _ => sub_pos.1 hy3, fun _ => sub_pos.1 hx3⟩⟩
        | exact ⟨⟨fun h' => absurd h' hx0, fun h' => absurd h' hy0⟩,
            ⟨fun h' => absurd (sub_pos.2 h') hx3, fun h' => absurd (sub_pos.2 h') hy3⟩⟩
        | (exfalso; linarith)
  sign_eq := by
    intro x hx y hy hcc
    obtain ⟨h0, h3⟩ := (connectedComponentIn_eq_iff hx hy).1 hcc
    exact if_congr h3 rfl (if_congr h0 rfl rfl)

/-! ### The two arcs -/

/-- For `b = -1` and for `b = 2`, the points of the arc of parabola `t ↦ (t (1 - t), 2 t + b)`
with `t ∈ [0, 1]` lie in the surface. -/
theorem arch_mem_surface {b : ℝ} (hb : b = -1 ∨ b = 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arch (fun t => 2 * t + b) t ∈ surface := by
  by_cases h0 : t = 0 ∨ t = 1
  · refine mem_surface_of_val_one ?_ ?_ <;> rw [arch_val_one] <;>
      rcases hb with rfl | rfl <;> rcases h0 with rfl | rfl <;> norm_num
  · refine mem_surface_of_pos ?_
    rw [arch_val_zero]
    rw [not_or] at h0
    have h1 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0.1)
    have h2 : t < 1 := lt_of_le_of_ne ht.2 h0.2
    exact lt_max_of_lt_left (mul_pos h1 (by linarith))

/-- The arc of parabola `t ↦ (t (1 - t), 2 t + b)` as a curve of the surface.  For `b = -1` it
runs from the boundary point `(0, -1)` to the boundary point `(0, 1)` around the point `(0, 0)`,
and for `b = 2` from `(0, 2)` to `(0, 4)` around the point `(0, 3)`. -/
def curve (b : ℝ) (t : ℝ) : surface :=
  toSurface (arch (fun t => 2 * t + b) t)

/-- The curve is the arc of parabola. -/
theorem coe_curve {b : ℝ} (hb : b = -1 ∨ b = 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curve b t : EuclideanHalfSpace 2) = arch (fun t => 2 * t + b) t :=
  coe_toSurface (arch_mem_surface hb ht)

/-- A map into the surface is smooth within a set at a point if it is so as a map into the
half-plane. -/
theorem contMDiffWithinAt_surface_of_coe {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : N → surface} {s : Set N} {x : N}
    (h : ContMDiffWithinAt J (𝓡∂ 2) ∞ (fun y => (f y : EuclideanHalfSpace 2)) s x) :
    ContMDiffWithinAt J (𝓡∂ 2) ∞ f s x := by
  rw [contMDiffWithinAt_iff_target] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.1, h.2⟩

/-- The curve is smooth on `[0, 1]`. -/
theorem contMDiffOn_curve {b : ℝ} (hb : b = -1 ∨ b = 2) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (curve b) (Icc 0 1) := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => 2 * t + b := by fun_prop
  intro t ht
  refine contMDiffWithinAt_surface_of_coe ?_
  exact (contMDiffOn_arch hg t ht).congr (fun u hu => coe_curve hb hu) (coe_curve hb ht)

/-- The second coordinate of the point of the curve with parameter `t ∈ [0, 1]`. -/
theorem curve_val_one {b : ℝ} (hb : b = -1 ∨ b = 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curve b t : EuclideanHalfSpace 2).val 1 = 2 * t + b := by
  rw [coe_curve hb ht, arch_val_one]

/-- The vertical band over the arc of parabola around `(0, 0)` (for `b = -1`) or around `(0, 3)`
(for `b = 2`), with heights going from `0` to `1` and half-width `1/4`, is a boundary tangle of
the thickened surface. -/
theorem isTangleParam_arc {b : ℝ} (hb : b = -1 ∨ b = 2) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary surface) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (curve b) (fun t => t) (1 / 4)) := by
  have hsm := contMDiffOn_curve hb
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, (curve b t ∈ (𝓡∂ 2).boundary surface ↔ t = 0 ∨ t = 1) := by
    intro t ht
    rw [mem_boundary_iff, coe_curve hb ht, ← Manifold.mem_boundary_euclideanHalfSpace_iff]
    exact arch_mem_boundary_iff _ ht
  refine isTangleParam_verticalArc _ hsm ?_ contDiffOn_id (by norm_num) ?_ hbd
    ((hbd 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((hbd 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)) (fun _ => by norm_num)
  · intro t ht
    have hπ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (fun y : surface => (y : EuclideanHalfSpace 2).val 1) (curve b t) :=
      (Manifold.mdifferentiableAt_halfSpace_coord 1 _).comp _
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := 2) hπ
      (hsm.mdifferentiableOn (by simp) t ht) (uniqueDiffOn_Icc zero_lt_one t ht) ?_ two_ne_zero
    have h1 : HasDerivAt (fun s : ℝ => 2 * s + b) (2 * 1) t :=
      ((hasDerivAt_id t).const_mul 2).add_const b
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt.congr (fun u hu => curve_val_one hb hu) (curve_val_one hb ht)
  · intro t ht t' ht' e
    have h1 := congrArg (fun y : surface => (y : EuclideanHalfSpace 2).val 1) e
    simp only [curve_val_one hb ht, curve_val_one hb ht'] at h1
    linarith

/-- The bands of the two arcs: a point of the thickened surface lies on the band exactly when it
lies over the arc of parabola `4 x₀ = (x₁ - b) (b + 2 - x₁)` and its height differs from
`(x₁ - b) / 2` by at most `1/4`. -/
theorem mem_arc_bands {b : ℝ} (hb : b = -1 ∨ b = 2) (μ ν : ℤˣ) (p : surface × ℝ) :
    p ∈ (arcTangle (isTangleParam_arc hb) μ ν).1.1 ↔
      4 * (p.1 : EuclideanHalfSpace 2).val 0 =
          ((p.1 : EuclideanHalfSpace 2).val 1 - b) * (b + 2 - (p.1 : EuclideanHalfSpace 2).val 1) ∧
        |p.2 - ((p.1 : EuclideanHalfSpace 2).val 1 - b) / 2| ≤ 1 / 4 := by
  rw [arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    rw [e, coe_curve hb ht, arch_val_zero, arch_val_one, max_eq_left h0]
    refine ⟨by ring, ?_⟩
    have e2 : (2 * t + b - b) / 2 = t := by ring
    rw [e2]
    exact hp
  · rintro ⟨h1, h2⟩
    have hx : 0 ≤ (p.1 : EuclideanHalfSpace 2).val 0 := (p.1 : EuclideanHalfSpace 2).2
    have hu : 0 ≤ ((p.1 : EuclideanHalfSpace 2).val 1 - b) *
        (2 - ((p.1 : EuclideanHalfSpace 2).val 1 - b)) := by nlinarith
    have ht : ((p.1 : EuclideanHalfSpace 2).val 1 - b) / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · by_contra hneg
        rw [not_le] at hneg
        nlinarith
      · by_contra hgt
        rw [not_le] at hgt
        nlinarith
    refine ⟨((p.1 : EuclideanHalfSpace 2).val 1 - b) / 2, ht, ?_, h2⟩
    refine Subtype.ext ?_
    rw [coe_curve hb ht]
    have h0 : 0 ≤ ((p.1 : EuclideanHalfSpace 2).val 1 - b) / 2 *
        (1 - ((p.1 : EuclideanHalfSpace 2).val 1 - b) / 2) :=
      mul_nonneg ht.1 (by linarith [ht.2])
    refine ext_val ?_ ?_
    · rw [arch_val_zero, max_eq_left h0]
      linarith
    · rw [arch_val_one]
      ring

/-- The ends of the two arcs: the end with the label `μ` is the vertical segment of heights
`[-1/4, 1/4]` over the boundary point `(0, b)`, and the end with the label `ν` is the vertical
segment of heights `[3/4, 5/4]` over the boundary point `(0, b + 2)`. -/
theorem mem_arc_ends {b : ℝ} (hb : b = -1 ∨ b = 2) (μ ν l : ℤˣ) (p : surface × ℝ) :
    p ∈ (arcTangle (isTangleParam_arc hb) μ ν).1.2 l ↔
      ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = b ∧
          |p.2| ≤ 1 / 4) ∧ μ = l ∨
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = b + 2 ∧
          |p.2 - 1| ≤ 1 / 4) ∧ ν = l := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have a0 : (curve b 0 : EuclideanHalfSpace 2).val 0 = 0 := by
    rw [coe_curve hb hI0, arch_val_zero]
    norm_num
  have a1 : (curve b 0 : EuclideanHalfSpace 2).val 1 = b := by
    rw [curve_val_one hb hI0]
    ring
  have b0 : (curve b 1 : EuclideanHalfSpace 2).val 0 = 0 := by
    rw [coe_curve hb hI1, arch_val_zero]
    norm_num
  have b1 : (curve b 1 : EuclideanHalfSpace 2).val 1 = b + 2 := by
    rw [curve_val_one hb hI1]
    ring
  rw [mem_arcTangle_ends]
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine Or.inl ⟨⟨a0, a1, ?_⟩, hl⟩
      change |0 + 1 / 4 * s| ≤ 1 / 4
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · refine Or.inr ⟨⟨b0, b1, ?_⟩, hl⟩
      change |1 + 1 / 4 * s - 1| ≤ 1 / 4
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
  · rintro (⟨⟨h0, h1, h2⟩, hl⟩ | ⟨⟨h0, h1, h2⟩, hl⟩)
    · rw [abs_le] at h2
      refine ⟨4 * p.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨hl, ?_⟩⟩
      refine Prod.ext (Subtype.ext (ext_val (a0.trans h0.symm) (a1.trans h1.symm))) ?_
      change 0 + 1 / 4 * (4 * p.2) = p.2
      ring
    · rw [abs_le] at h2
      refine ⟨4 * (p.2 - 1), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨hl, ?_⟩⟩
      refine Prod.ext (Subtype.ext (ext_val (b0.trans h0.symm) (b1.trans h1.symm))) ?_
      change 1 + 1 / 4 * (4 * (p.2 - 1)) = p.2
      ring

/-- The arc around the point `(0, 0)` as a stated tangle: the vertical ribbon of half-width
`1/4` over the arc of parabola from `(0, -1)` to `(0, 1)`, with the label `μ` on its end over
`(0, -1)`, at height `0`, and the label `ν` on its end over `(0, 1)`, at height `1`.  It joins
the boundary edge `x₁ < 0` to the boundary edge `0 < x₁ < 3`. -/
def lowArc (μ ν : ℤˣ) : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary surface) ℤˣ :=
  arcTangle (isTangleParam_arc (Or.inl rfl)) μ ν

/-- The arc around the point `(0, 3)` as a stated tangle: the vertical ribbon of half-width
`1/4` over the arc of parabola from `(0, 2)` to `(0, 4)`, with the label `μ` on its end over
`(0, 2)`, at height `0`, and the label `ν` on its end over `(0, 4)`, at height `1`.  It joins
the boundary edge `0 < x₁ < 3` to the boundary edge `3 < x₁`. -/
def highArc (μ ν : ℤˣ) : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary surface) ℤˣ :=
  arcTangle (isTangleParam_arc (Or.inr rfl)) μ ν

/-- The bands of the arc around `(0, 0)`: the points over the arc of parabola
`4 x₀ = (x₁ + 1) (1 - x₁)` whose height differs from `(x₁ + 1) / 2` by at most `1/4`. -/
theorem mem_lowArc_bands (μ ν : ℤˣ) (p : surface × ℝ) :
    p ∈ (lowArc μ ν).1.1 ↔
      4 * (p.1 : EuclideanHalfSpace 2).val 0 =
          ((p.1 : EuclideanHalfSpace 2).val 1 + 1) * (1 - (p.1 : EuclideanHalfSpace 2).val 1) ∧
        |p.2 - ((p.1 : EuclideanHalfSpace 2).val 1 + 1) / 2| ≤ 1 / 4 := by
  have h := mem_arc_bands (Or.inl rfl) μ ν p
  have e1 : (-1 : ℝ) + 2 - (p.1 : EuclideanHalfSpace 2).val 1 =
      1 - (p.1 : EuclideanHalfSpace 2).val 1 := by ring
  rwa [sub_neg_eq_add, e1] at h

/-- The ends of the arc around `(0, 0)`: the end with the label `μ` is the vertical segment of
heights `[-1/4, 1/4]` over the boundary point `(0, -1)`, and the end with the label `ν` is the
vertical segment of heights `[3/4, 5/4]` over the boundary point `(0, 1)`. -/
theorem mem_lowArc_ends (μ ν l : ℤˣ) (p : surface × ℝ) :
    p ∈ (lowArc μ ν).1.2 l ↔
      ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = -1 ∧
          |p.2| ≤ 1 / 4) ∧ μ = l ∨
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 1 ∧
          |p.2 - 1| ≤ 1 / 4) ∧ ν = l := by
  have h := mem_arc_ends (Or.inl rfl) μ ν l p
  have e1 : (-1 : ℝ) + 2 = 1 := by norm_num
  rwa [e1] at h

/-- The bands of the arc around `(0, 3)`: the points over the arc of parabola
`4 x₀ = (x₁ - 2) (4 - x₁)` whose height differs from `(x₁ - 2) / 2` by at most `1/4`. -/
theorem mem_highArc_bands (μ ν : ℤˣ) (p : surface × ℝ) :
    p ∈ (highArc μ ν).1.1 ↔
      4 * (p.1 : EuclideanHalfSpace 2).val 0 =
          ((p.1 : EuclideanHalfSpace 2).val 1 - 2) * (4 - (p.1 : EuclideanHalfSpace 2).val 1) ∧
        |p.2 - ((p.1 : EuclideanHalfSpace 2).val 1 - 2) / 2| ≤ 1 / 4 := by
  have h := mem_arc_bands (Or.inr rfl) μ ν p
  have e1 : (2 : ℝ) + 2 = 4 := by norm_num
  rwa [e1] at h

/-- The ends of the arc around `(0, 3)`: the end with the label `μ` is the vertical segment of
heights `[-1/4, 1/4]` over the boundary point `(0, 2)`, and the end with the label `ν` is the
vertical segment of heights `[3/4, 5/4]` over the boundary point `(0, 4)`. -/
theorem mem_highArc_ends (μ ν l : ℤˣ) (p : surface × ℝ) :
    p ∈ (highArc μ ν).1.2 l ↔
      ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 2 ∧
          |p.2| ≤ 1 / 4) ∧ μ = l ∨
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 4 ∧
          |p.2 - 1| ≤ 1 / 4) ∧ ν = l := by
  have h := mem_arc_ends (Or.inr rfl) μ ν l p
  have e1 : (2 : ℝ) + 2 = 4 := by norm_num
  rwa [e1] at h

variable {R : Type*} [CommRing R]

/-! ### The two stacks of the arcs -/

/-- The stack of two of the arcs is parametrised by the two vertical bands, the first pushed to
the positive and the second to the negative heights. -/
theorem isTangleParam_stack {b b' : ℝ} (hb : b = -1 ∨ b = 2) (hb' : b' = -1 ∨ b' = 2) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary surface)
      (Fin.append (fun i : Fin 0 => Prod.map (id : surface → surface) Height.up ∘ i.elim0)
        (fun i : Fin 0 => Prod.map (id : surface → surface) Height.down ∘ i.elim0))
      (Fin.append
        (fun _ : Fin 1 => Prod.map (id : surface → surface) Height.up ∘
          verticalBand (curve b) (fun t => t) (1 / 4))
        (fun _ : Fin 1 => Prod.map (id : surface → surface) Height.down ∘
          verticalBand (curve b') (fun t => t) (1 / 4))) :=
  isTangleParam_layers (isTangleParam_arc hb) (isTangleParam_arc hb') Height.contDiff_up
    Height.deriv_up_pos Height.contDiff_down Height.deriv_down_pos
    fun p _ q _ => Height.up_ne_down p.2 q.2

/-- The gauged end weight of the stack of two of the arcs is the gauged weight of this
parametrisation. -/
theorem gaugedEndWeight_stack {b b' : ℝ} (hb : b = -1 ∨ b = 2) (hb' : b' = -1 ∨ b' = 2)
    (s₁ s₃ : ℤˣ) (ρ : ℤˣ → R) (c₀ : R) (μ ν μ' ν' : ℤˣ) :
    ((arcTangle (isTangleParam_arc hb) μ ν).stack
      (arcTangle (isTangleParam_arc hb') μ' ν')).gaugedEndWeight (gauge s₁ s₃) ρ c₀ =
      (gauge s₁ s₃).paramWeight ρ c₀ (Fin.append
        (fun _ : Fin 1 => Prod.map (id : surface → surface) Height.up ∘
          verticalBand (curve b) (fun t => t) (1 / 4))
        (fun _ : Fin 1 => Prod.map (id : surface → surface) Height.down ∘
          verticalBand (curve b') (fun t => t) (1 / 4)))
        (Fin.append (fun (_ : Fin 1) (e : Bool) => bif e then ν else μ)
          (fun (_ : Fin 1) (e : Bool) => bif e then ν' else μ')) := by
  refine StatedTangle.gaugedEndWeight_eq (gauge s₁ s₃) ρ c₀ _ (isTangleParam_stack hb hb') ?_ ?_
  · rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp]
    rfl
  · funext l
    rw [bandEnds_append, bandEnds_comp, bandEnds_comp]
    rfl


/-- The sign of a boundary point on the edge `x₁ < 0`. -/
theorem gauge_sign_of_neg (s₁ s₃ : ℤˣ) {y : surface}
    (hy : (y : EuclideanHalfSpace 2).val 1 < 0) : (gauge s₁ s₃).sign y = s₁ := by
  change (if 3 < (y : EuclideanHalfSpace 2).val 1 then s₃
    else if 0 < (y : EuclideanHalfSpace 2).val 1 then 1 else s₁) = s₁
  rw [if_neg (by linarith), if_neg (by linarith)]

/-- The sign of a boundary point on the edge `0 < x₁ < 3`. -/
theorem gauge_sign_of_mem_Ioo (s₁ s₃ : ℤˣ) {y : surface}
    (h0 : 0 < (y : EuclideanHalfSpace 2).val 1) (h3 : (y : EuclideanHalfSpace 2).val 1 < 3) :
    (gauge s₁ s₃).sign y = 1 := by
  change (if 3 < (y : EuclideanHalfSpace 2).val 1 then s₃
    else if 0 < (y : EuclideanHalfSpace 2).val 1 then 1 else s₁) = 1
  rw [if_neg (by linarith), if_pos h0]

/-- The sign of a boundary point on the edge `3 < x₁`. -/
theorem gauge_sign_of_gt (s₁ s₃ : ℤˣ) {y : surface}
    (hy : 3 < (y : EuclideanHalfSpace 2).val 1) : (gauge s₁ s₃).sign y = s₃ := by
  change (if 3 < (y : EuclideanHalfSpace 2).val 1 then s₃
    else if 0 < (y : EuclideanHalfSpace 2).val 1 then 1 else s₁) = s₃
  rw [if_pos hy]

/-- The gauged height of a point over a point of the surface with second coordinate `v`, neither
`0` nor `3`. -/
theorem gauge_height (s₁ s₃ : ℤˣ) {y : surface} (h0 : (y : EuclideanHalfSpace 2).val 1 ≠ 0)
    (h3 : (y : EuclideanHalfSpace 2).val 1 ≠ 3) (t : ℝ) :
    (gauge s₁ s₃).height (y, t) =
      2 * (if 0 < (y : EuclideanHalfSpace 2).val 1 then 1 else -1) +
        2 * (if 3 < (y : EuclideanHalfSpace 2).val 1 then 1 else -1) + Real.arctan t := by
  change 2 * ((y : EuclideanHalfSpace 2).val 1 / |(y : EuclideanHalfSpace 2).val 1|) +
    2 * (((y : EuclideanHalfSpace 2).val 1 - 3) / |(y : EuclideanHalfSpace 2).val 1 - 3|) +
    Real.arctan t = _
  rw [div_abs_eq_ite h0, div_abs_eq_ite (sub_ne_zero.2 h3), if_congr sub_pos rfl rfl]

/-- **The gauged weight of the stack with the arc around `(0, 0)` above the arc around
`(0, 3)`**: on the common boundary edge the end of the first arc lies above the end of the
second, so that the four ends, in the order of their gauged heights, alternate between the two
arcs, and the sign is `-1`. -/
theorem paramWeight_stack_low_high (s₁ s₃ : ℤˣ) (ρ : ℤˣ → R) (c₀ : R) (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    (gauge s₁ s₃).paramWeight ρ c₀ (Fin.append
        (fun _ : Fin 1 => Prod.map (id : surface → surface) Height.up ∘
          verticalBand (curve (-1)) (fun t => t) (1 / 4))
        (fun _ : Fin 1 => Prod.map (id : surface → surface) Height.down ∘
          verticalBand (curve 2) (fun t => t) (1 / 4)))
        (Fin.append (fun (_ : Fin 1) (e : Bool) => bif e then μ₂ else μ₁)
          (fun (_ : Fin 1) (e : Bool) => bif e then ν₃ else ν₂)) =
      -(ρ s₁ * ρ 1 * (ρ 1 * ρ s₃) * (c₀ ^ 2 * ((((s₁ * μ₁ : ℤˣ) : ℤ) : R) - ((μ₂ : ℤ) : R)) *
        (((ν₂ : ℤ) : R) - (((s₃ * ν₃ : ℤˣ) : ℤ) : R)))) := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have vA0 : (curve (-1) 0 : EuclideanHalfSpace 2).val 1 = -1 := by
    rw [curve_val_one (Or.inl rfl) hI0]; norm_num
  have vA1 : (curve (-1) 1 : EuclideanHalfSpace 2).val 1 = 1 := by
    rw [curve_val_one (Or.inl rfl) hI1]; norm_num
  have vB0 : (curve 2 0 : EuclideanHalfSpace 2).val 1 = 2 := by
    rw [curve_val_one (Or.inr rfl) hI0]; norm_num
  have vB1 : (curve 2 1 : EuclideanHalfSpace 2).val 1 = 4 := by
    rw [curve_val_one (Or.inr rfl) hI1]; norm_num
  have sA0 : (gauge s₁ s₃).sign (curve (-1) 0) = s₁ :=
    gauge_sign_of_neg s₁ s₃ (by rw [vA0]; norm_num)
  have sA1 : (gauge s₁ s₃).sign (curve (-1) 1) = 1 :=
    gauge_sign_of_mem_Ioo s₁ s₃ (by rw [vA1]; norm_num) (by rw [vA1]; norm_num)
  have sB0 : (gauge s₁ s₃).sign (curve 2 0) = 1 :=
    gauge_sign_of_mem_Ioo s₁ s₃ (by rw [vB0]; norm_num) (by rw [vB0]; norm_num)
  have sB1 : (gauge s₁ s₃).sign (curve 2 1) = s₃ :=
    gauge_sign_of_gt s₁ s₃ (by rw [vB1]; norm_num)
  have hA0 : ∀ t : ℝ, (gauge s₁ s₃).height (curve (-1) 0, t) = -4 + Real.arctan t := by
    intro t
    rw [gauge_height s₁ s₃ (by rw [vA0]; norm_num) (by rw [vA0]; norm_num), vA0]
    norm_num
  have hA1 : ∀ t : ℝ, (gauge s₁ s₃).height (curve (-1) 1, t) = Real.arctan t := by
    intro t
    rw [gauge_height s₁ s₃ (by rw [vA1]; norm_num) (by rw [vA1]; norm_num), vA1]
    norm_num
  have hB0 : ∀ t : ℝ, (gauge s₁ s₃).height (curve 2 0, t) = Real.arctan t := by
    intro t
    rw [gauge_height s₁ s₃ (by rw [vB0]; norm_num) (by rw [vB0]; norm_num), vB0]
    norm_num
  have hB1 : ∀ t : ℝ, (gauge s₁ s₃).height (curve 2 1, t) = 4 + Real.arctan t := by
    intro t
    rw [gauge_height s₁ s₃ (by rw [vB1]; norm_num) (by rw [vB1]; norm_num), vB1]
    norm_num
  have e0 : ∀ (α : Type) (f g : Fin 1 → α), Fin.append f g (0 : Fin (1 + 1)) = f 0 :=
    fun _ _ _ => rfl
  have e1 : ∀ (α : Type) (f g : Fin 1 → α), Fin.append f g (1 : Fin (1 + 1)) = g 0 :=
    fun _ _ _ => rfl
  rw [EndGauge.paramWeight, EndGauge.endFactor,
    show EndWeight.weight c₀ (1 + 1) _ _ = _ from EndWeight.weight_two c₀ _ _,
    Fintype.prod_prod_type, Fin.prod_univ_two, Fintype.prod_bool, Fintype.prod_bool]
  simp only [EndGauge.endHeight, EndGauge.endLabel, e0, e1, Function.comp_apply, verticalBand,
    endParam, cond_true, cond_false, Prod.map_apply, id, mul_zero, add_zero, sA0, sA1, sB0, sB1,
    hA0, hA1, hB0, hB1, one_mul]
  have b1 := Real.arctan_lt_pi_div_two (Height.up 0)
  have b2 := Real.arctan_lt_pi_div_two (Height.up 1)
  have b3 := Real.neg_pi_div_two_lt_arctan (Height.down 0)
  have b4 := Real.neg_pi_div_two_lt_arctan (Height.down 1)
  have b5 : 0 < Real.arctan (Height.up 0) := Real.arctan_pos.2 (Height.up_pos 0)
  have b6 : 0 < Real.arctan (Height.up 1) := Real.arctan_pos.2 (Height.up_pos 1)
  have b7 : Real.arctan (Height.down 0) < 0 := Real.arctan_lt_zero.2 (Height.down_neg 0)
  have b8 : Real.arctan (Height.down 1) < 0 := Real.arctan_lt_zero.2 (Height.down_neg 1)
  have b9 := Real.pi_le_four
  rw [sign_pos (by linarith), sign_pos (by linarith), sign_pos (by linarith),
    sign_neg (by linarith), sign_pos (by linarith), sign_pos (by linarith)]
  simp only [SignType.coe_one, SignType.coe_neg_one, mul_one, one_mul, Int.cast_neg,
    Int.cast_one]
  ring

/-- **The gauged weight of the stack with the arc around `(0, 3)` above the arc around
`(0, 0)`**: on the common boundary edge the end of the second arc lies below the end of the
first, the four ends are in the order of the arcs, and the sign is `1`. -/
theorem paramWeight_stack_high_low (s₁ s₃ : ℤˣ) (ρ : ℤˣ → R) (c₀ : R) (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    (gauge s₁ s₃).paramWeight ρ c₀ (Fin.append
        (fun _ : Fin 1 => Prod.map (id : surface → surface) Height.up ∘
          verticalBand (curve 2) (fun t => t) (1 / 4))
        (fun _ : Fin 1 => Prod.map (id : surface → surface) Height.down ∘
          verticalBand (curve (-1)) (fun t => t) (1 / 4)))
        (Fin.append (fun (_ : Fin 1) (e : Bool) => bif e then ν₃ else ν₂)
          (fun (_ : Fin 1) (e : Bool) => bif e then μ₂ else μ₁)) =
      ρ s₁ * ρ 1 * (ρ 1 * ρ s₃) * (c₀ ^ 2 * ((((s₁ * μ₁ : ℤˣ) : ℤ) : R) - ((μ₂ : ℤ) : R)) *
        (((ν₂ : ℤ) : R) - (((s₃ * ν₃ : ℤˣ) : ℤ) : R))) := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have vA0 : (curve (-1) 0 : EuclideanHalfSpace 2).val 1 = -1 := by
    rw [curve_val_one (Or.inl rfl) hI0]; norm_num
  have vA1 : (curve (-1) 1 : EuclideanHalfSpace 2).val 1 = 1 := by
    rw [curve_val_one (Or.inl rfl) hI1]; norm_num
  have vB0 : (curve 2 0 : EuclideanHalfSpace 2).val 1 = 2 := by
    rw [curve_val_one (Or.inr rfl) hI0]; norm_num
  have vB1 : (curve 2 1 : EuclideanHalfSpace 2).val 1 = 4 := by
    rw [curve_val_one (Or.inr rfl) hI1]; norm_num
  have sA0 : (gauge s₁ s₃).sign (curve (-1) 0) = s₁ :=
    gauge_sign_of_neg s₁ s₃ (by rw [vA0]; norm_num)
  have sA1 : (gauge s₁ s₃).sign (curve (-1) 1) = 1 :=
    gauge_sign_of_mem_Ioo s₁ s₃ (by rw [vA1]; norm_num) (by rw [vA1]; norm_num)
  have sB0 : (gauge s₁ s₃).sign (curve 2 0) = 1 :=
    gauge_sign_of_mem_Ioo s₁ s₃ (by rw [vB0]; norm_num) (by rw [vB0]; norm_num)
  have sB1 : (gauge s₁ s₃).sign (curve 2 1) = s₃ :=
    gauge_sign_of_gt s₁ s₃ (by rw [vB1]; norm_num)
  have hA0 : ∀ t : ℝ, (gauge s₁ s₃).height (curve (-1) 0, t) = -4 + Real.arctan t := by
    intro t
    rw [gauge_height s₁ s₃ (by rw [vA0]; norm_num) (by rw [vA0]; norm_num), vA0]
    norm_num
  have hA1 : ∀ t : ℝ, (gauge s₁ s₃).height (curve (-1) 1, t) = Real.arctan t := by
    intro t
    rw [gauge_height s₁ s₃ (by rw [vA1]; norm_num) (by rw [vA1]; norm_num), vA1]
    norm_num
  have hB0 : ∀ t : ℝ, (gauge s₁ s₃).height (curve 2 0, t) = Real.arctan t := by
    intro t
    rw [gauge_height s₁ s₃ (by rw [vB0]; norm_num) (by rw [vB0]; norm_num), vB0]
    norm_num
  have hB1 : ∀ t : ℝ, (gauge s₁ s₃).height (curve 2 1, t) = 4 + Real.arctan t := by
    intro t
    rw [gauge_height s₁ s₃ (by rw [vB1]; norm_num) (by rw [vB1]; norm_num), vB1]
    norm_num
  have e0 : ∀ (α : Type) (f g : Fin 1 → α), Fin.append f g (0 : Fin (1 + 1)) = f 0 :=
    fun _ _ _ => rfl
  have e1 : ∀ (α : Type) (f g : Fin 1 → α), Fin.append f g (1 : Fin (1 + 1)) = g 0 :=
    fun _ _ _ => rfl
  rw [EndGauge.paramWeight, EndGauge.endFactor,
    show EndWeight.weight c₀ (1 + 1) _ _ = _ from EndWeight.weight_two c₀ _ _,
    Fintype.prod_prod_type, Fin.prod_univ_two, Fintype.prod_bool, Fintype.prod_bool]
  simp only [EndGauge.endHeight, EndGauge.endLabel, e0, e1, Function.comp_apply, verticalBand,
    endParam, cond_true, cond_false, Prod.map_apply, id, mul_zero, add_zero, sA0, sA1, sB0, sB1,
    hA0, hA1, hB0, hB1, one_mul]
  have b1 := Real.arctan_lt_pi_div_two (Height.up 0)
  have b2 := Real.arctan_lt_pi_div_two (Height.up 1)
  have b3 := Real.neg_pi_div_two_lt_arctan (Height.down 0)
  have b4 := Real.neg_pi_div_two_lt_arctan (Height.down 1)
  have b5 : 0 < Real.arctan (Height.up 0) := Real.arctan_pos.2 (Height.up_pos 0)
  have b6 : 0 < Real.arctan (Height.up 1) := Real.arctan_pos.2 (Height.up_pos 1)
  have b7 : Real.arctan (Height.down 0) < 0 := Real.arctan_lt_zero.2 (Height.down_neg 0)
  have b8 : Real.arctan (Height.down 1) < 0 := Real.arctan_lt_zero.2 (Height.down_neg 1)
  have b9 := Real.pi_le_four
  rw [sign_pos (by linarith), sign_neg (by linarith), sign_neg (by linarith),
    sign_neg (by linarith), sign_neg (by linarith), sign_pos (by linarith)]
  simp only [SignType.coe_one, SignType.coe_neg_one, mul_one, one_mul]
  ring

variable {r : Rˣ}

/-- **The linear forms on the stated skein module of the half-plane without two boundary
points**, over a ring with `3 = 0` and for a unit `r` with `r² = -1`: the gauged end weight for
the gauge `Skein.ThreeEdges.gauge s₁ s₃`. -/
def edgeWeight (s₁ s₃ : ℤˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein (halfPlaneOrientation.restrictOpens surface) R r →ₗ[R] R :=
  StatedSkein.gaugedEndWeightFunctional _ (gauge s₁ s₃) (signRoot r) (signRoot_sq_mul hr) r h3 hr

/-- The value of the linear forms on the class of the stack with the arc around `(0, 0)` above
the arc around `(0, 3)`. -/
theorem edgeWeight_mk_stack_lowArc_highArc (s₁ s₃ : ℤˣ) (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    edgeWeight s₁ s₃ h3 hr
        (StatedSkein.mk _ R r ((lowArc μ₁ μ₂).stack (highArc ν₂ ν₃))) =
      -(signRoot r s₁ * signRoot r 1 * (signRoot r 1 * signRoot r s₃) *
        (((r⁻¹ : Rˣ) : R) ^ 2 * ((((s₁ * μ₁ : ℤˣ) : ℤ) : R) - ((μ₂ : ℤ) : R)) *
          (((ν₂ : ℤ) : R) - (((s₃ * ν₃ : ℤˣ) : ℤ) : R)))) := by
  rw [edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk]
  exact (gaugedEndWeight_stack (Or.inl rfl) (Or.inr rfl) s₁ s₃ _ _ μ₁ μ₂ ν₂ ν₃).trans
    (paramWeight_stack_low_high s₁ s₃ _ _ μ₁ μ₂ ν₂ ν₃)

/-- The value of the linear forms on the class of the stack with the arc around `(0, 3)` above
the arc around `(0, 0)`: the opposite of the value on the other stack. -/
theorem edgeWeight_mk_stack_highArc_lowArc (s₁ s₃ : ℤˣ) (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    edgeWeight s₁ s₃ h3 hr
        (StatedSkein.mk _ R r ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂))) =
      signRoot r s₁ * signRoot r 1 * (signRoot r 1 * signRoot r s₃) *
        (((r⁻¹ : Rˣ) : R) ^ 2 * ((((s₁ * μ₁ : ℤˣ) : ℤ) : R) - ((μ₂ : ℤ) : R)) *
          (((ν₂ : ℤ) : R) - (((s₃ * ν₃ : ℤˣ) : ℤ) : R))) := by
  rw [edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk]
  exact (gaugedEndWeight_stack (Or.inr rfl) (Or.inl rfl) s₁ s₃ _ _ ν₂ ν₃ μ₁ μ₂).trans
    (paramWeight_stack_high_low s₁ s₃ _ _ μ₁ μ₂ ν₂ ν₃)

/-- **The order of the heights on a boundary edge matters.**  In the stated skein module of the
half-plane without two boundary points, over a non-trivial ring with `3 = 0` and for a unit `r`
with `r² = -1`, the two stacks of the arc around `(0, 0)` and the arc around `(0, 3)` have
different classes, whatever the states of the four ends: the two stacks differ only by the order
of the heights of the two ends on the boundary edge between the two points. -/
theorem mk_stack_lowArc_highArc_ne [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens surface) R r
        ((lowArc μ₁ μ₂).stack (highArc ν₂ ν₃)) ≠
      StatedSkein.mk (halfPlaneOrientation.restrictOpens surface) R r
        ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂)) := by
  intro h
  have h1 := congrArg (edgeWeight (-(μ₁ * μ₂)) (-(ν₂ * ν₃)) h3 hr) h
  rw [edgeWeight_mk_stack_lowArc_highArc, edgeWeight_mk_stack_highArc_lowArc] at h1
  have e1 : -(μ₁ * μ₂) * μ₁ = -μ₂ := by
    rcases Int.units_eq_one_or μ₁ with rfl | rfl <;> simp
  have e3 : -(ν₂ * ν₃) * ν₃ = -ν₂ := by
    rcases Int.units_eq_one_or ν₃ with rfl | rfl <;> simp
  rw [e1, e3] at h1
  have hρ : ∀ s : ℤˣ, IsUnit (signRoot r s) := fun s =>
    IsUnit.of_mul_eq_one (signRoot r s * ((s : ℤ) : R))
      (by linear_combination signRoot_sq_mul hr s)
  have hsq : ∀ s : ℤˣ, ((s : ℤ) : R) * ((s : ℤ) : R) = 1 := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have ha : IsUnit ((((-μ₂ : ℤˣ) : ℤ) : R) - ((μ₂ : ℤ) : R)) := by
    refine IsUnit.of_mul_eq_one ((((-μ₂ : ℤˣ) : ℤ) : R) - ((μ₂ : ℤ) : R)) ?_
    rw [Units.val_neg, Int.cast_neg]
    linear_combination 4 * hsq μ₂ + h3
  have hb : IsUnit (((ν₂ : ℤ) : R) - (((-ν₂ : ℤˣ) : ℤ) : R)) := by
    refine IsUnit.of_mul_eq_one (((ν₂ : ℤ) : R) - (((-ν₂ : ℤˣ) : ℤ) : R)) ?_
    rw [Units.val_neg, Int.cast_neg]
    linear_combination 4 * hsq ν₂ + h3
  have hK := (((hρ (-(μ₁ * μ₂))).mul (hρ 1)).mul ((hρ 1).mul (hρ (-(ν₂ * ν₃))))).mul
    ((((r⁻¹).isUnit.pow 2).mul ha).mul hb)
  have h2 : (2 : R) = 0 := (hK.mul_left_eq_zero).1 (by linear_combination (-1 : R) * h1)
  exact one_ne_zero (by linear_combination h3 - h2 : (1 : R) = 0)

end ThreeEdges

end Skein
