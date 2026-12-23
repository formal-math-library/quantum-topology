/-
Vertical arcs over an open part of a surface with plane coordinates on a convex region.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.HalfPlaneReturnArc
import Canon.Lemmas.Skein.MullerEmbedding

/-!
# Vertical arcs over an open part with plane coordinates

Let `V` be an open part of an oriented surface `S` with boundary, and suppose that `V` has
global plane coordinates (`Skein.IsPlaneCoordinates`) whose interior region `K` is a convex part
of the open half-plane `x₀ > 0`, the boundary points of `V` having their coordinates on the line
`x₀ = 0`: a half-disc around a boundary point, or around a boundary puncture, is such a part.
This file shows that two vertical arcs (`Skein.StatedSurfaceTangle.IsVerticalArc`) of `S` which
lie over `V`, which start in one convex piece of the boundary line and finish in another one,
disjoint from the first, and which carry the same states, are isotopic stated tangles of `S`,
provided that their ends have the same order of heights when the two pieces lie in one component
of the boundary of `S`.

The isotopy is made inside the thickening of `V`, but the classes are those of `S`: the ends of
the two arcs may lie on one boundary component of `S` although they lie on two components of the
boundary of `V`, and then the order of their heights is kept all along.  The proof is the one of
the closed half-plane (`Skein.StatedTangle.class_eq_of_returnArc_halfPlane`): the classification
of vertical planar bands of a convex region, applied to the class in `S` of the band with given
plane coordinates, brings each arc to the standard band over an arc of parabola, and the arcs of
parabola are moved into each other by sliding their ends.

## Main definitions and statements

* `Skein.IsTangleParam.subtype_val_arc`: a rectangle of the thickening of `V` which is a
  boundary tangle of `V` is one of `S`, as soon as its ends have different heights when they lie
  over one component of the end locus of `S`.
* `Skein.localBand`, `Skein.IsPlaneCoordinates.localBandClass`: the band of `S × ℝ` with given
  plane coordinates in `V`, and its class.
* `Skein.IsPlaneCoordinates.localBandClass_eq_of_family`: a smooth family of planar bands gives
  one class.
* `Skein.IsPlaneCoordinates.class_eq_of_isVerticalArc_opens`: the theorem.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Skein

open Surface DiscArc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {V : TopologicalSpace.Opens S}

/-! ### Rectangles over an open part -/

/-- The inclusion of an open part of an oriented surface is an embedding of marked surfaces when
no point of the open part is marked. -/
theorem isMarkedEmbedding_subtype_val_empty (o : Manifold.Orientation (𝓡∂ 2) S)
    (V : TopologicalSpace.Opens S) (X : Set S) :
    IsMarkedEmbedding (o.restrictOpens V) o (∅ : Set V) X (Subtype.val : V → S) where
  contMDiff := contMDiff_subtype_val
  injective := Subtype.val_injective
  preserves := o.restrictOpens_preserves V
  boundary := fun x hx => by
    have h : (𝓡∂ 2).IsBoundaryPoint x := hx
    change (𝓡∂ 2).IsBoundaryPoint (x : S)
    rw [ModelWithCorners.isBoundaryPoint_iff] at h ⊢
    exact h
  mapsTo := fun x hx => absurd hx (notMem_empty x)
  component := fun x hx => absurd hx (notMem_empty x)

/-- **A rectangle over an open part is a boundary tangle of the surface.**  Let `a` be a
rectangle of the thickening of the open part `V` of the oriented surface `S` which is a boundary
tangle of `V`, with end locus the part of `X` in `V`.  If no height of its first end is a height
of its second end whenever the two ends lie over one connected component of `X`, then `a` is a
boundary tangle of `S` with end locus `X`. -/
theorem IsTangleParam.subtype_val_arc (o : Manifold.Orientation (𝓡∂ 2) S) {X : Set S}
    {a : ℝ × ℝ → V × ℝ}
    (h : IsTangleParam (𝓡∂ 2) (Subtype.val ⁻¹' X : Set V) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => a))
    (hne : connectedComponentIn X ((a (0, 0)).1 : S) = connectedComponentIn X ((a (1, 0)).1 : S) →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, (a (0, s)).2 ≠ (a (1, s')).2) :
    IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) ∘ a) := by
  have hsys := (isMarkedEmbedding_subtype_val_empty o V X).isBandSystem h.1
  have hc : (fun i : Fin 0 => Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) ∘
      (i.elim0 : ℝ × ℝ → V × ℝ)) = fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ) :=
    funext fun i => i.elim0
  rw [hc] at hsys
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hfst : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (a (t, s)).1 = (a (t, 0)).1 :=
    fun t ht s hs => (h.2.1 0 t ht s hs).2
  refine ⟨hsys, fun j t ht s hs => ⟨(h.2.1 0 t ht s hs).1,
    congrArg Subtype.val (h.2.1 0 t ht s hs).2⟩, fun j t ht => h.2.2.1 0 t ht, ?_⟩
  intro x hx y hy hxb hyb hcomp hxy
  rw [bandSystemSet_fin_zero_one] at hx hy
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  have hp' := (hsys.2.2.2.2.1 0 p hp).1 hxb
  have hq' := (hsys.2.2.2.2.1 0 q hq).1 hyb
  have ep : p = (p.1, p.2) := rfl
  have eq : q = (q.1, q.2) := rfl
  have hmono : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      (a (t, s)).2 = (a (t, s')).2 → s = s' := fun t ht s hs s' hs' e =>
    (h.2.2.1 0 t ht).injOn hs hs' e
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq'
  · rw [ep, eq, hp', hq'] at hxy ⊢
    rw [hmono 0 h0 _ hp.2 _ hq.2 hxy]
  · rw [ep, eq, hp', hq'] at hxy hcomp
    have e0 : ((a (0, p.2)).1 : S) = (a (0, 0)).1 := congrArg Subtype.val (hfst 0 h0 _ hp.2)
    have e1 : ((a (1, q.2)).1 : S) = (a (1, 0)).1 := congrArg Subtype.val (hfst 1 h1 _ hq.2)
    change connectedComponentIn X ((a (0, p.2)).1 : S) =
      connectedComponentIn X ((a (1, q.2)).1 : S) at hcomp
    rw [e0, e1] at hcomp
    exact absurd hxy (hne hcomp _ hp.2 _ hq.2)
  · rw [ep, eq, hp', hq'] at hxy hcomp
    have e0 : ((a (0, q.2)).1 : S) = (a (0, 0)).1 := congrArg Subtype.val (hfst 0 h0 _ hq.2)
    have e1 : ((a (1, p.2)).1 : S) = (a (1, 0)).1 := congrArg Subtype.val (hfst 1 h1 _ hp.2)
    change connectedComponentIn X ((a (1, p.2)).1 : S) =
      connectedComponentIn X ((a (0, q.2)).1 : S) at hcomp
    rw [e0, e1] at hcomp
    exact absurd hxy.symm (hne hcomp.symm _ hq.2 _ hp.2)
  · rw [ep, eq, hp', hq'] at hxy ⊢
    rw [hmono 1 h1 _ hp.2 _ hq.2 hxy]

/-! ### Bands with plane coordinates in an open part -/

/-- The band of the thickened surface `S × ℝ` whose points lie over the open part `V`, with plane
coordinates `g` there, and whose height is `z`. -/
def localBand (par : EuclideanSpace ℝ (Fin 2) → V) (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
    (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : S × ℝ :=
  ((par (g p) : S), z p)

namespace IsPlaneCoordinates

variable {K D : Set (EuclideanSpace ℝ (Fin 2))} {par : EuclideanSpace ℝ (Fin 2) → V}
  {pl : V → EuclideanSpace ℝ (Fin 2)} {P Q : EuclideanSpace ℝ (Fin 2)}
  {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of `D` outside `K` is the coordinate of a boundary point of the surface. -/
theorem par_mem_boundary (hc : IsPlaneCoordinates K D par pl) (hP : P ∈ D) (hP' : P ∉ K) :
    (par P : S) ∈ (𝓡∂ 2).boundary S := by
  have h : par P ∈ (𝓡∂ 2).boundary V := (hc.mem_boundary_iff _).2 (by rwa [hc.pl_par P hP])
  have h' : (𝓡∂ 2).IsBoundaryPoint (par P) := h
  change (𝓡∂ 2).IsBoundaryPoint (par P : S)
  rw [ModelWithCorners.isBoundaryPoint_iff] at h' ⊢
  exact h'

/-- **A planar band of an open part is a boundary tangle of the surface.**  If the two end points
of a planar band of `K` lie in `D` outside `K` and, when their images lie in one connected
component of the boundary of `S`, no height of the first end is a height of the second, then the
band of `S × ℝ` with these plane coordinates in `V` is a boundary tangle of `S` with one
rectangle. -/
theorem isTangleParam_localBand (o : Manifold.Orientation (𝓡∂ 2) S)
    (hc : IsPlaneCoordinates K D par pl) (h : IsPlanarBand K P Q g z) (hP : P ∈ D) (hP' : P ∉ K)
    (hQ : Q ∈ D) (hQ' : Q ∉ K)
    (hord : connectedComponentIn ((𝓡∂ 2).boundary S) (par P : S) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (par Q : S) →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z (0, s) ≠ z (1, s')) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => localBand par g z) := by
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hV := hc.isTangleParam_planeBand (X := (Subtype.val ⁻¹' (𝓡∂ 2).boundary S : Set V)) h hP
    hP' hQ hQ' (hc.par_mem_boundary hP hP') (hc.par_mem_boundary hQ hQ')
    fun hcomp => hord (connectedComponentIn_val_eq hcomp)
  refine IsTangleParam.subtype_val_arc o hV fun hcomp s hs s' hs' => ?_
  have e0 : (planeBand par g z (0, 0)).1 = par P := by rw [planeBand, h.start 0 hzero]
  have e1 : (planeBand par g z (1, 0)).1 = par Q := by rw [planeBand, h.finish 0 hzero]
  rw [e0, e1] at hcomp
  exact hord hcomp s hs s' hs'

open Classical in
/-- The isotopy class, among the stated tangles of the surface `S`, of the band of `S × ℝ` with
plane coordinates `g` in the open part `V` and with height `z`, its two ends labelled `ε₁` and
`ε₂`, when this band is a boundary tangle of `S`; `none` when it is not. -/
def localBandClass (par : EuclideanSpace ℝ (Fin 2) → V) {L : Type*} (ε₁ ε₂ : L)
    (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ → ℝ) :
    Option (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) L) :=
  if h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => localBand par g z)
  then some (Quot.mk _ (arcTangle h ε₁ ε₂)) else none

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The class of a band over an open part depends on its coordinates and its height only through
their values on the rectangle. -/
theorem localBandClass_congr (par : EuclideanSpace ℝ (Fin 2) → V) {L : Type*} (ε₁ ε₂ : L)
    {g g' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z z' : ℝ × ℝ → ℝ} (hg : EqOn g g' bandRect)
    (hz : EqOn z z' bandRect) :
    localBandClass par ε₁ ε₂ g z = localBandClass par ε₁ ε₂ g' z' := by
  have hb : EqOn (localBand par g z) (localBand par g' z') bandRect := fun p hp => by
    rw [localBand, localBand, hg hp, hz hp]
  by_cases h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => localBand par g z)
  · have h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => localBand par g' z') := h.congr_arcs fun _ p hp => (hb hp).symm
    rw [localBandClass, dif_pos h, localBandClass, dif_pos h', arcTangle_congr h h' hb]
  · have h' : ¬ IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => localBand par g' z') := fun h' => h (h'.congr_arcs fun _ p hp => hb hp)
    rw [localBandClass, dif_neg h, localBandClass, dif_neg h']

/-- **A smooth family of planar bands of an open part gives one class.**  Let `(G u, Z u)`,
`u ∈ [0, 1]`, be planar bands of `K` from `A u` to `B u`, depending smoothly on `u` jointly with
the variables of the rectangle, whose end points lie in `D` outside `K`, the heights of the two
ends being different whenever the images of the end points lie in one connected component of the
boundary of `S`.  Then the bands of `S × ℝ` at the parameters `0` and `1` have the same class.
The end points may move. -/
theorem localBandClass_eq_of_family (o : Manifold.Orientation (𝓡∂ 2) S)
    (hc : IsPlaneCoordinates K D par pl) {L : Type*}
    {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ}
    {A B : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hZ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Z q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsPlanarBand K (A u) (B u) (G u) (Z u))
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, A u ∈ D ∧ A u ∉ K) (hB : ∀ u ∈ Icc (0 : ℝ) 1, B u ∈ D ∧ B u ∉ K)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn ((𝓡∂ 2).boundary S) (par (A u) : S) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (par (B u) : S) →
        ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, Z u (0, s) ≠ Z u (1, s'))
    (ε₁ ε₂ : L) :
    localBandClass par ε₁ ε₂ (G 0) (Z 0) = localBandClass par ε₁ ε₂ (G 1) (Z 1) := by
  have hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => localBand par (G u) (Z u)) := fun u hu =>
    hc.isTangleParam_localBand o (hband u hu) (hA u hu).1 (hA u hu).2 (hB u hu).1 (hB u hu).2
      (hends u hu)
  have h0 := hpar 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hpar 1 ⟨zero_le_one, le_rfl⟩
  have hρ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  rw [localBandClass, dif_pos h0, localBandClass, dif_pos h1]
  refine congrArg some (Quot.sound ⟨0, 1, fun _ i => i.elim0,
    fun u _ => localBand par (G (Real.smoothTransition u)) (Z (Real.smoothTransition u)),
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => hpar _ (hρ u),
    ?_, ?_⟩)
  · have hmap : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2))
        ((univ : Set ℝ) ×ˢ bandRect) (Icc (0 : ℝ) 1 ×ˢ bandRect) := fun p hp => ⟨hρ p.1, hp.2⟩
    have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2)) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hG' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => G (Real.smoothTransition p.1) p.2)
        ((univ : Set ℝ) ×ˢ bandRect) := hG.comp hsm.contDiffOn hmap
    have hZ' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Z (Real.smoothTransition p.1) p.2)
        ((univ : Set ℝ) ×ˢ bandRect) := hZ.comp hsm.contDiffOn hmap
    refine ContMDiffOn.prodMk (contMDiff_subtype_val.comp_contMDiffOn
      (hc.contMDiffOn_par.comp hG'.contMDiffOn fun p hp => ?_)) hZ'.contMDiffOn
    exact band_mem hc.subset (hband _ (hρ p.1)) (hA _ (hρ p.1)).1 (hB _ (hρ p.1)).1 hp.2
  · beta_reduce
    rw [Real.smoothTransition.zero]
    rfl
  · beta_reduce
    rw [Real.smoothTransition.one]
    rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The class of the band over an open part with the coordinates and the height of a rectangle
over the open part which is a boundary tangle of the surface is the class of that rectangle. -/
theorem localBandClass_of_isTangleParam (hc : IsPlaneCoordinates K D par pl) {L : Type*}
    {a : ℝ × ℝ → V × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) ∘ a)) (ε₁ ε₂ : L) :
    localBandClass par ε₁ ε₂ (fun p => pl (a p).1) (fun p => (a p).2) =
      some (Quot.mk _ (arcTangle ha ε₁ ε₂)) := by
  have key : ∀ (b : ℝ × ℝ → S × ℝ) (e : b = Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) ∘ a)
      (hb : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => b)), arcTangle hb ε₁ ε₂ = arcTangle ha ε₁ ε₂ := by
    rintro b rfl hb
    rfl
  have e : localBand par (fun p => pl (a p).1) (fun p => (a p).2) =
      Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) ∘ a :=
    funext fun p => Prod.ext (congrArg Subtype.val (hc.par_pl _)) rfl
  have h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => localBand par (fun p => pl (a p).1) (fun p => (a p).2)) := by
    rw [e]
    exact ha
  rw [localBandClass, dif_pos h]
  exact congrArg some (congrArg (Quot.mk _) (key _ e h))

end IsPlaneCoordinates

/-! ### Arcs of parabola in a convex region -/

/-- The arc of parabola between two points of the closure of a convex open region, with its
control point in the region, runs in the region between its ends. -/
theorem _root_.Surface.bezierArc_mem_of_convex {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hKo : IsOpen K) {P M Q : EuclideanSpace ℝ (Fin 2)} (hM : M ∈ K)
    (hP : P ∈ closure K) (hQ : Q ∈ closure K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    bezierArc P M Q t ∈ K := by
  have hMi : M ∈ interior K := by rwa [hKo.interior_eq]
  have h1 : t • M + (1 - t) • P ∈ K := by
    have := hK.combo_interior_closure_mem_interior hMi hP ht.1 (by linarith [ht.2])
      (by ring : t + (1 - t) = 1)
    rwa [hKo.interior_eq] at this
  have h2 : (1 - t) • M + t • Q ∈ K := by
    have := hK.combo_interior_closure_mem_interior hMi hQ (by linarith [ht.2] : 0 < 1 - t)
      ht.1.le (by ring : 1 - t + t = 1)
    rwa [hKo.interior_eq] at this
  have h3 := hK h1 h2 (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring : 1 - t + t = 1)
  rwa [add_comm (t • M) ((1 - t) • P)] at h3

/-- The arc of parabola between two different points of the boundary line of the half-plane which
lie in the closure of a convex open region of the open half-plane, with its control point in the
region, is an embedded arc of the region. -/
theorem _root_.Surface.isArc_bezierArc_of_convex {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hKo : IsOpen K) (hpos : K ⊆ {x | 0 < x 0})
    {P M Q : EuclideanSpace ℝ (Fin 2)} (hM : M ∈ K) (hP : P ∈ closure K) (hQ : Q ∈ closure K)
    (hP0 : P 0 = 0) (hQ0 : Q 0 = 0) (hne : P 1 ≠ Q 1) : IsArc K P Q (bezierArc P M Q) := by
  have h := isArc_bezierArc_halfPlane hP0 hQ0 (hpos hM) hne
  exact ⟨h.contDiffOn, h.injOn, h.deriv_ne_zero,
    fun t ht => bezierArc_mem_of_convex hK hKo hM hP hQ ht, h.start, h.finish⟩

/-! ### Vertical arcs over an open part -/

namespace IsPlaneCoordinates

variable {K D : Set (EuclideanSpace ℝ (Fin 2))} {par : EuclideanSpace ℝ (Fin 2) → V}
  {pl : V → EuclideanSpace ℝ (Fin 2)}

/-- **A vertical arc over an open part has the class of a standard band over an arc of
parabola.**  Let the open part `V` of the oriented surface `S` have plane coordinates whose
interior region `K` is convex and lies in the open half-plane, the points of `D` outside `K`
lying on the boundary line and in the closure of `K`.  A vertical arc of `S` over `V`, from the
point with coordinates `P` to the point with coordinates `Q`, has the class of the standard band
over the arc of parabola from `P` to `Q` with any control point in `K`, with the slope `3` or
`-3` of the heights; if the two ends lie over one component of the boundary of `S`, the slope has
the sign of the difference of the heights of the second and of the first end. -/
theorem localBandClass_bezierArc_of_isVerticalArc (o : Manifold.Orientation (𝓡∂ 2) S)
    (hc : IsPlaneCoordinates K D par pl) (hKc : Convex ℝ K) (hpos : K ⊆ {x | 0 < x 0})
    (hDK : ∀ x ∈ D, x ∉ K → x 0 = 0 ∧ x ∈ closure K) {T : StatedSurfaceTangle (𝓡∂ 2) S}
    {p₁ p₂ : S × ℝ} {ε ε' : ℤˣ} (hT : T.IsVerticalArc p₁ p₂ ε ε') (hTV : ∀ p ∈ T.1.1, p.1 ∈ V)
    {P Q : EuclideanSpace ℝ (Fin 2)} (hPD : P ∈ D) (hP : (par P : S) = p₁.1) (hQD : Q ∈ D)
    (hQ : (par Q : S) = p₂.1) {M : EuclideanSpace ℝ (Fin 2)} (hM : M ∈ K) {σ : ℝ}
    (hσ : σ = 3 ∨ σ = -3)
    (hord : connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1 → 0 < (p₂.2 - p₁.2) * σ) :
    localBandClass par ε ε' (fun p => bezierArc P M Q p.1) (fun p => σ * p.1 + 1 * p.2) =
      some (Quot.mk _ T) := by
  obtain ⟨a, ha, hTa, hvert, -, hinj, h0, h1⟩ := hT
  obtain rfl : T = arcTangle ha ε ε' := Subtype.ext hTa
  subst h0 h1
  have m00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have m10 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  -- the rectangle, as a map into the thickening of the open part
  have haV : ∀ p ∈ bandRect, (a p).1 ∈ V := fun p hp =>
    hTV _ (by rw [arcTangle_bands]; exact ⟨p, hp, rfl⟩)
  classical
  set a' : ℝ × ℝ → V × ℝ := fun p =>
    if h : (a p).1 ∈ V then (⟨(a p).1, h⟩, (a p).2) else (par P, 0) with ha'_def
  have ha'eq : ∀ p ∈ bandRect, Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) (a' p) = a p :=
    fun p hp => by simp only [ha'_def, dif_pos (haV p hp), Prod.map_apply, id_eq]
  have hfst : ∀ p ∈ bandRect, ((a' p).1 : S) = (a p).1 := fun p hp =>
    congrArg Prod.fst (ha'eq p hp)
  have hsnd : ∀ p ∈ bandRect, (a' p).2 = (a p).2 := fun p hp => congrArg Prod.snd (ha'eq p hp)
  have ha' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) ∘ a') :=
    ha.congr_arcs fun _ p hp => ha'eq p hp
  have hTeq : arcTangle ha ε ε' = arcTangle ha' ε ε' :=
    arcTangle_congr ha ha' (fun p hp => (ha'eq p hp).symm) ε ε'
  have haV' : IsTangleParam (𝓡∂ 2) (Subtype.val ⁻¹' (𝓡∂ 2).boundary S : Set V)
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a') := by
    have hc0 : (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) = fun (i : Fin 0) (p : ℝ × ℝ) =>
        ((((i.elim0 : ℝ × ℝ → V × ℝ) p).1 : S), ((i.elim0 : ℝ × ℝ → V × ℝ) p).2) :=
      funext fun i => i.elim0
    have h := ha'
    rw [hc0] at h
    exact IsTangleParam.of_thickened_val h
  -- the coordinates of the two ends
  have e0 : (a' (0, 0)).1 = par P := Subtype.ext ((hfst _ m00).trans hP.symm)
  have e1 : (a' (1, 0)).1 = par Q := Subtype.ext ((hfst _ m10).trans hQ.symm)
  have hb := hc.isPlanarBand_of_isTangleParam haV'
  obtain ⟨hPK, hQK⟩ := hc.pl_end_of_isTangleParam haV'
  rw [e0, hc.pl_par P hPD] at hb hPK
  rw [e1, hc.pl_par Q hQD] at hb hQK
  obtain ⟨hP0, hPc⟩ := hDK P hPD hPK
  obtain ⟨hQ0, hQc⟩ := hDK Q hQD hQK
  have hne : P 1 ≠ Q 1 := fun e => by
    have hPQ : P = Q := by
      ext i
      fin_cases i
      · exact hP0.trans hQ0.symm
      · exact e
    exact zero_ne_one (hinj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (hP.symm.trans ((congrArg (fun x => (par x : S)) hPQ).trans hQ)))
  have hβ : IsArc K P Q (bezierArc P M Q) :=
    isArc_bezierArc_of_convex hKc hc.isOpen hpos hM hPc hQc hP0 hQ0 hne
  have hb' := hβ.isPlanarBand_vertical σ one_pos
  have hinv : IsPathInvariant K P Q
      (connectedComponentIn ((𝓡∂ 2).boundary S) (par P : S) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (par Q : S))
      (localBandClass par ε ε') :=
    ⟨fun hg hz => localBandClass_congr par ε ε' hg hz, fun hpath =>
      hc.localBandClass_eq_of_family o (A := fun _ => P) (B := fun _ => Q) hpath.contDiffOn_fst
        hpath.contDiffOn_snd hpath.band (fun _ _ => ⟨hPD, hPK⟩) (fun _ _ => ⟨hQD, hQK⟩)
        (fun u hu hcomp => hpath.ends hcomp u hu) ε ε'⟩
  have hin : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = v 0 := fun v => by
    simp [EuclideanSpace.inner_single_left]
  have hplinj : Function.Injective pl := fun y y' e => by
    rw [← hc.par_pl y, ← hc.par_pl y', e]
  have hM0 : 0 < M 0 := hpos hM
  have key := hinv.eq_of_vertical hc.isOpen hKc hPK hQK hβ
    (e₀ := EuclideanSpace.single 0 1) (e₁ := EuclideanSpace.single 0 1)
    (fun x hx => by rw [hin, PiLp.sub_apply, hP0, sub_zero]; exact le_of_lt (hpos hx))
    (by rw [hin, PiLp.sub_apply, hP0, hQ0, sub_zero])
    (fun x hx => by rw [hin, PiLp.sub_apply, hQ0, sub_zero]; exact le_of_lt (hpos hx))
    (by rw [hin, PiLp.sub_apply, hP0, hQ0, sub_zero])
    (by
      rw [hin, derivWithin_bezierArc_apply _ _ _ ⟨le_rfl, zero_le_one⟩, hP0]
      linarith)
    (by
      rw [hin, derivWithin_bezierArc_apply _ _ _ ⟨zero_le_one, le_rfl⟩, hQ0]
      linarith)
    hb hb'
    (fun p hp => congrArg pl (Subtype.ext ((hfst p hp).trans
      ((hvert p.1 hp.1 p.2 hp.2).trans (hfst (p.1, 0) ⟨hp.1, hzero⟩).symm))))
    (fun _ _ => rfl)
    (fun t ht t' ht' e => hinj ht ht' ((hfst (t, 0) ⟨ht, hzero⟩).symm.trans
      ((congrArg Subtype.val (hplinj e)).trans (hfst (t', 0) ⟨ht', hzero⟩))))
    hβ.injOn
    (fun hcomp s hs s' hs' => by
      rw [hsnd _ ⟨⟨le_rfl, zero_le_one⟩, hs⟩, hsnd _ ⟨⟨zero_le_one, le_rfl⟩, hs'⟩]
      exact ha.end_heights_ne (by rwa [hP, hQ] at hcomp) hs hs')
    (fun _ s hs s' hs' => by
      change σ * (0 : ℝ) + 1 * s ≠ σ * 1 + 1 * s'
      intro e
      rcases hσ with rfl | rfl <;> linarith [hs.1, hs.2, hs'.1, hs'.2])
    (fun hcomp => by
      have h := hord (by rwa [hP, hQ] at hcomp)
      change 0 < ((a' (0, 0)).2 - (a' (1, 0)).2) * (σ * (0 : ℝ) + 1 * 0 - (σ * 1 + 1 * 0))
      rw [hsnd _ m00, hsnd _ m10]
      linarith)
  rw [← key, hTeq]
  exact hc.localBandClass_of_isTangleParam ha' ε ε'

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The image of a convex set of points of `D` outside `K` lies in one component of the boundary
of the surface. -/
theorem connectedComponentIn_val_par_eq (hc : IsPlaneCoordinates K D par pl)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : Convex ℝ A) (hAD : A ⊆ D \ K)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hy : y ∈ A) :
    connectedComponentIn ((𝓡∂ 2).boundary S) (par x : S) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (par y : S) := by
  have hsub : (fun x => (par x : S)) '' A ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hc.par_mem_boundary (hAD hz).1 (hAD hz).2
  have hpre : IsPreconnected ((fun x => (par x : S)) '' A) :=
    hA.isPreconnected.image _ (continuous_subtype_val.comp_continuousOn
      (hc.contMDiffOn_par.continuousOn.mono fun z hz => (hAD hz).1))
  exact connectedComponentIn_eq
    (hpre.subset_connectedComponentIn (mem_image_of_mem _ hx) hsub (mem_image_of_mem _ hy))

/-- **Vertical arcs over an open part with convex plane coordinates are isotopic.**  Let the open
part `V` of the oriented surface `S` have plane coordinates whose interior region `K` is convex
and lies in the open half-plane `x₀ > 0`, the points of `D` outside `K` lying on the line
`x₀ = 0` and in the closure of `K`; let `A` and `B` be two disjoint convex sets of such points.
Two vertical arcs of `S` whose bands lie over `V`, which start at points with coordinates in `A`
and finish at points with coordinates in `B`, with the same states at their ends, are isotopic
stated tangles of `S`, provided that, when the two ends of the first arc lie over one component
of the boundary of `S`, the ends of the two arcs have the same order of heights.  The arcs may be
tangent to the boundary at their ends; their end points and heights are arbitrary otherwise. -/
theorem class_eq_of_isVerticalArc_opens (o : Manifold.Orientation (𝓡∂ 2) S)
    (hc : IsPlaneCoordinates K D par pl) (hKc : Convex ℝ K) (hpos : K ⊆ {x | 0 < x 0})
    (hDK : ∀ x ∈ D, x ∉ K → x 0 = 0 ∧ x ∈ closure K) {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hAD : A ⊆ D \ K) (hBD : B ⊆ D \ K)
    (hAB : Disjoint A B) {T T' : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ q₁ q₂ : S × ℝ}
    {ε ε' : ℤˣ} (hT : T.IsVerticalArc p₁ p₂ ε ε') (hT' : T'.IsVerticalArc q₁ q₂ ε ε')
    (hTV : ∀ p ∈ T.1.1, p.1 ∈ V) (hTV' : ∀ p ∈ T'.1.1, p.1 ∈ V)
    (hp₁ : ∃ x ∈ A, (par x : S) = p₁.1) (hp₂ : ∃ x ∈ B, (par x : S) = p₂.1)
    (hq₁ : ∃ x ∈ A, (par x : S) = q₁.1) (hq₂ : ∃ x ∈ B, (par x : S) = q₂.1)
    (hord : connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1 → 0 < (p₁.2 - p₂.2) * (q₁.2 - q₂.2)) :
    (Quot.mk _ T : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) = Quot.mk _ T' := by
  obtain ⟨P, hPA, hP⟩ := hp₁
  obtain ⟨Q, hQB, hQ⟩ := hp₂
  obtain ⟨P', hPA', hP'⟩ := hq₁
  obtain ⟨Q', hQB', hQ'⟩ := hq₂
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  -- a control point
  obtain ⟨M, hM⟩ : K.Nonempty :=
    closure_nonempty_iff.1 ⟨P, (hDK P (hAD hPA).1 (hAD hPA).2).2⟩
  -- the heights of two ends over one component are different
  have hheight : ∀ {L : StatedSurfaceTangle (𝓡∂ 2) S} {r₁ r₂ : S × ℝ},
      L.IsVerticalArc r₁ r₂ ε ε' → connectedComponentIn ((𝓡∂ 2).boundary S) r₁.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) r₂.1 → r₁.2 ≠ r₂.2 := by
    rintro L r₁ r₂ ⟨a, ha, -, -, -, -, rfl, rfl⟩ hcomp
    exact ha.end_heights_ne hcomp hzero hzero
  -- the two arcs have their ends over the same components
  have hcomp' : connectedComponentIn ((𝓡∂ 2).boundary S) q₁.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) q₂.1 →
      connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1 := fun h => by
    rw [← hP, ← hQ, hc.connectedComponentIn_val_par_eq hA hAD hPA hPA',
      hc.connectedComponentIn_val_par_eq hB hBD hQB hQB', hP', hQ']
    exact h
  -- the slope of the standard heights
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ : ∃ σ : ℝ, (σ = 3 ∨ σ = -3) ∧
      (connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1 → 0 < (p₂.2 - p₁.2) * σ) ∧
      (connectedComponentIn ((𝓡∂ 2).boundary S) q₁.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) q₂.1 → 0 < (q₂.2 - q₁.2) * σ) := by
    by_cases hlt : p₂.2 < p₁.2
    · refine ⟨-3, Or.inr rfl, fun _ => by linarith, fun h => ?_⟩
      have h1 := hord (hcomp' h)
      have h2 : 0 < q₁.2 - q₂.2 := by
        by_contra hn
        have := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hlt).le (not_lt.1 hn)
        linarith
      linarith
    · refine ⟨3, Or.inl rfl, fun h => ?_, fun h => ?_⟩
      · have := lt_of_le_of_ne (not_lt.1 hlt) (hheight hT h)
        linarith
      · have h0 := lt_of_le_of_ne (not_lt.1 hlt) (hheight hT (hcomp' h))
        have h1 := hord (hcomp' h)
        have h2 : q₁.2 - q₂.2 < 0 := by
          by_contra hn
          have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h0.le) (not_lt.1 hn)
          linarith
        linarith
  have e₁ := hc.localBandClass_bezierArc_of_isVerticalArc o hKc hpos hDK hT hTV (hAD hPA).1 hP
    (hBD hQB).1 hQ hM hσ hσ₁
  have e₂ := hc.localBandClass_bezierArc_of_isVerticalArc o hKc hpos hDK hT' hTV' (hAD hPA').1 hP'
    (hBD hQB').1 hQ' hM hσ hσ₂
  -- the arcs of parabola between the points which slide in the two convex sets
  set a : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • P + u • P' with ha_def
  set b : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • Q + u • Q' with hb_def
  have haA : ∀ u ∈ Icc (0 : ℝ) 1, a u ∈ A := fun u hu =>
    hA hPA hPA' (by linarith [hu.2]) hu.1 (by ring)
  have hbB : ∀ u ∈ Icc (0 : ℝ) 1, b u ∈ B := fun u hu =>
    hB hQB hQB' (by linarith [hu.2]) hu.1 (by ring)
  have hline : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ D \ K → x 0 = 0 ∧ x ∈ closure K :=
    fun {x} hx => hDK x hx.1 hx.2
  have hab : ∀ u ∈ Icc (0 : ℝ) 1, a u 1 ≠ b u 1 := fun u hu e =>
    Set.disjoint_left.1 hAB (haA u hu) (by
      have : a u = b u := by
        ext i
        fin_cases i
        · exact (hline (hAD (haA u hu))).1.trans (hline (hBD (hbB u hu))).1.symm
        · exact e
      rw [this]
      exact hbB u hu)
  have hfam := hc.localBandClass_eq_of_family o
    (G := fun u p => bezierArc (a u) M (b u) p.1) (Z := fun _ p => σ * p.1 + 1 * p.2)
    (A := a) (B := b)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => bezierArc (a q.1) M (b q.1) q.2.1) := by
        simp only [bezierArc, ha_def, hb_def]
        fun_prop
      exact this.contDiffOn)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => σ * q.2.1 + 1 * q.2.2) := by fun_prop
      exact this.contDiffOn)
    (fun u hu => (isArc_bezierArc_of_convex hKc hc.isOpen hpos hM
      (hline (hAD (haA u hu))).2 (hline (hBD (hbB u hu))).2 (hline (hAD (haA u hu))).1
      (hline (hBD (hbB u hu))).1 (hab u hu)).isPlanarBand_vertical σ one_pos)
    (fun u hu => hAD (haA u hu)) (fun u hu => hBD (hbB u hu))
    (fun u hu _ s hs s' hs' => by
      change σ * (0 : ℝ) + 1 * s ≠ σ * 1 + 1 * s'
      intro e
      rcases hσ with rfl | rfl <;> linarith [hs.1, hs.2, hs'.1, hs'.2])
    ε ε'
  have ha0 : a 0 = P := by simp [ha_def]
  have ha1 : a 1 = P' := by simp [ha_def]
  have hb0 : b 0 = Q := by simp [hb_def]
  have hb1 : b 1 = Q' := by simp [hb_def]
  simp only [ha0, ha1, hb0, hb1] at hfam
  rw [e₁, e₂] at hfam
  exact Option.some.inj hfam

end IsPlaneCoordinates

end Skein
