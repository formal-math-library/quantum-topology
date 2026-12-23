/-
Vertical arcs in an embedded punctured half-disc of a surface: the class of an arc which runs
from the lower boundary ray to the upper one, lower end first.
-/
import Canon.Lemmas.Skein.HalfPlaneReturnArc
import Canon.Lemmas.Skein.ShearEmbedding

/-!
# Vertical arcs around a boundary puncture

Let `N` be an oriented surface with boundary and `j : V → N` an embedding of a surface `V` with
global plane coordinates (`Skein.IsPlaneCoordinates`) in which `V` is a half-disc without its
centre: the interior of `V` is the open half-disc `{0 < x₀, ‖x‖ < ρ}` and its boundary consists
of the two rays `{x₀ = 0, x₁ < 0}` and `{x₀ = 0, 0 < x₁}` of the punctured diameter.  The centre
stands for a boundary puncture of `N`.  The two rays may lie on one and the same boundary edge
of `N`, so that an isotopy of tangles of `V` need not be an isotopy of tangles of `N`: the
heights of the two ends of an arc may not cross in `N`.

This file shows that the vertical arcs of `V` which go around the puncture from the lower ray
to the upper ray, with the first end lower than the second, all have the same class in `N`, for
given states.  The open half-disc is convex, so the classification of vertical planar bands of a
convex region (`Skein.DiscArc.IsPathInvariant.eq_of_vertical`) applies to the class in `N` of
the image of a band, which is invariant along the planar paths that keep the heights of the two
ends apart; the ends then slide along their rays.

## Main statements

* `Skein.IsPlaneCoordinates.isTangleParam_planeBand_comp`: the image in `N` of a planar band
  whose ends have different heights is a boundary tangle.
* `Skein.IsPlaneCoordinates.class_eq_of_family_comp`: a smooth family of such bands is an
  isotopy in `N`.
* `Skein.IsPlaneCoordinates.class_eq_of_halfDisc`: the theorem.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Skein

open Surface DiscArc

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N] {V : Type*} [TopologicalSpace V]
  [ChartedSpace (EuclideanHalfSpace 2) V] [IsManifold (𝓡∂ 2) ∞ V]
  {oV : Manifold.Orientation (𝓡∂ 2) V} {o : Manifold.Orientation (𝓡∂ 2) N} {P₀ : Set V}
  {P₀' : Set N} {j : V → N} {K D : Set (EuclideanSpace ℝ (Fin 2))}
  {par : EuclideanSpace ℝ (Fin 2) → V} {pl : V → EuclideanSpace ℝ (Fin 2)}
  {P Q : EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ}

namespace IsPlaneCoordinates

/-! ### Images of planar bands under an embedding -/

/-- **The image of a planar band under an embedding is a boundary tangle.**  Let `V` be a
surface with global plane coordinates and `j` an embedding of `V` into the surface `N`.  A
planar band between two boundary points of `V`, no height of the first end being a height of the
second, goes to a boundary tangle of `N`, also when the two end points go to one component of
the boundary of `N`. -/
theorem isTangleParam_planeBand_comp (hc : IsPlaneCoordinates K D par pl)
    (hj : IsMarkedEmbedding oV o P₀ P₀' j) (h : IsPlanarBand K P Q g z) (hP : P ∈ D)
    (hP' : P ∉ K) (hQ : Q ∈ D) (hQ' : Q ∉ K)
    (hne : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z (0, s) ≠ z (1, s')) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand (j ∘ par) g z) := by
  have hbP : par P ∈ (𝓡∂ 2).boundary V := (hc.mem_boundary_iff _).2 (by rwa [hc.pl_par P hP])
  have hbQ : par Q ∈ (𝓡∂ 2).boundary V := (hc.mem_boundary_iff _).2 (by rwa [hc.pl_par Q hQ])
  have hV := hc.isTangleParam_planeBand (X := (𝓡∂ 2).boundary V) h hP hP' hQ hQ' hbP hbQ
    fun _ => hne
  have hfst : ∀ p ∈ bandRect, pl (planeBand par g z p).1 = g p := fun p hp =>
    hc.pl_planeBand h hP hQ hp
  have hsh := hj.isTangleParam_shear (g := fun _ => (0 : ℝ)) contMDiff_const hV (by
    intro p hp q hq hpb hqb _ hpq
    rw [HalfPlaneBand.bandSystemSet_single] at hp hq
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := hq
    rw [add_zero, add_zero] at hpq
    have hp' := (band_notMem_iff h hP' hQ' hp).1 (by
      rw [← hfst p hp]
      exact (hc.mem_boundary_iff _).1 hpb)
    have hq' := (band_notMem_iff h hP' hQ' hq).1 (by
      rw [← hfst q hq]
      exact (hc.mem_boundary_iff _).1 hqb)
    have ep : p = (p.1, p.2) := rfl
    have eq : q = (q.1, q.2) := rfl
    change z p = z q at hpq
    rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq'
    · rw [ep, eq, hp', hq'] at hpq ⊢
      rw [h.strictMonoOn_start.injOn hp.2 hq.2 hpq]
    · rw [ep, eq, hp', hq'] at hpq
      exact absurd hpq (hne _ hp.2 _ hq.2)
    · rw [ep, eq, hp', hq'] at hpq
      exact absurd hpq.symm (hne _ hq.2 _ hp.2)
    · rw [ep, eq, hp', hq'] at hpq ⊢
      rw [h.strictMonoOn_finish.injOn hp.2 hq.2 hpq])
  have e : (fun i : Fin 0 => shearMap j (fun _ => (0 : ℝ)) ∘ (i.elim0 : ℝ × ℝ → V × ℝ)) =
      fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  rw [e] at hsh
  refine hsh.congr_arcs fun _ p _ => ?_
  change (j (par (g p)), z p) = (j (par (g p)), z p + 0)
  rw [add_zero]

/-- **A smooth family of planar bands is an isotopy in the target of an embedding.**  Let
`(G u, Z u)`, `u ∈ [0, 1]`, be planar bands of `K` from `A u` to `B u`, depending smoothly on `u`
jointly with the variables of the rectangle, whose end points are boundary points and whose two
ends never have a height in common.  Then the images in `N` of the bands at the parameters `0`
and `1` have the same isotopy class.  The end points may move. -/
theorem class_eq_of_family_comp (hc : IsPlaneCoordinates K D par pl)
    (hj : IsMarkedEmbedding oV o P₀ P₀' j) {L : Type*}
    {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ}
    {A B : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hZ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Z q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsPlanarBand K (A u) (B u) (G u) (Z u))
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, A u ∈ D ∧ A u ∉ K) (hB : ∀ u ∈ Icc (0 : ℝ) 1, B u ∈ D ∧ B u ∉ K)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      Z u (0, s) ≠ Z u (1, s'))
    (h0 : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand (j ∘ par) (G 0) (Z 0)))
    (h1 : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand (j ∘ par) (G 1) (Z 1))) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle h0 ε₁ ε₂) : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary N) L) =
      Quot.mk _ (arcTangle h1 ε₁ ε₂) := by
  have hρ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine Quot.sound ⟨0, 1, fun _ i => i.elim0,
    fun u _ => planeBand (j ∘ par) (G (Real.smoothTransition u)) (Z (Real.smoothTransition u)),
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => ?_, ?_, ?_⟩
  · have hmap : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2))
        ((univ : Set ℝ) ×ˢ bandRect) (Icc (0 : ℝ) 1 ×ˢ bandRect) := fun p hp => ⟨hρ p.1, hp.2⟩
    have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2)) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hG' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => G (Real.smoothTransition p.1) p.2)
        ((univ : Set ℝ) ×ˢ bandRect) := hG.comp hsm.contDiffOn hmap
    have hZ' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Z (Real.smoothTransition p.1) p.2)
        ((univ : Set ℝ) ×ˢ bandRect) := hZ.comp hsm.contDiffOn hmap
    refine ContMDiffOn.prodMk (hj.contMDiff.comp_contMDiffOn
      (hc.contMDiffOn_par.comp hG'.contMDiffOn fun p hp => ?_)) hZ'.contMDiffOn
    exact band_mem hc.subset (hband _ (hρ p.1)) (hA _ (hρ p.1)).1 (hB _ (hρ p.1)).1 hp.2
  · exact hc.isTangleParam_planeBand_comp hj (hband _ (hρ u)) (hA _ (hρ u)).1 (hA _ (hρ u)).2
      (hB _ (hρ u)).1 (hB _ (hρ u)).2 (hends _ (hρ u))
  · beta_reduce
    rw [Real.smoothTransition.zero]
    rfl
  · beta_reduce
    rw [Real.smoothTransition.one]
    rfl

/-- The two ends of a smooth family of planar bands whose ends never have a height in common
have the same class in the target of an embedding. -/
theorem bandClass_eq_of_family_comp (hc : IsPlaneCoordinates K D par pl)
    (hj : IsMarkedEmbedding oV o P₀ P₀' j) {L : Type*}
    {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ}
    {A B : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hZ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Z q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsPlanarBand K (A u) (B u) (G u) (Z u))
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, A u ∈ D ∧ A u ∉ K) (hB : ∀ u ∈ Icc (0 : ℝ) 1, B u ∈ D ∧ B u ∉ K)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      Z u (0, s) ≠ Z u (1, s')) (ε₁ ε₂ : L) :
    bandClass (j ∘ par) ((𝓡∂ 2).boundary N) ε₁ ε₂ (G 0) (Z 0) =
      bandClass (j ∘ par) ((𝓡∂ 2).boundary N) ε₁ ε₂ (G 1) (Z 1) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := hc.isTangleParam_planeBand_comp hj (hband 0 m0) (hA 0 m0).1 (hA 0 m0).2 (hB 0 m0).1
    (hB 0 m0).2 (hends 0 m0)
  have h1 := hc.isTangleParam_planeBand_comp hj (hband 1 m1) (hA 1 m1).1 (hA 1 m1).2 (hB 1 m1).1
    (hB 1 m1).2 (hends 1 m1)
  rw [bandClass, dif_pos h0, bandClass, dif_pos h1,
    hc.class_eq_of_family_comp hj hG hZ hband hA hB hends h0 h1]

omit [IsManifold (𝓡∂ 2) ∞ N] [IsManifold (𝓡∂ 2) ∞ V] in
/-- The class in the target of an embedding of the band with the coordinates and the height of
a map into the thickened surface is the class of the image of that map, when this image is a
boundary tangle. -/
theorem bandClass_comp_of_isTangleParam (hc : IsPlaneCoordinates K D par pl) {L : Type*}
    {a : ℝ × ℝ → V × ℝ}
    (hN : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Prod.map j (id : ℝ → ℝ) ∘ a)) (ε₁ ε₂ : L) :
    bandClass (j ∘ par) ((𝓡∂ 2).boundary N) ε₁ ε₂ (fun p => pl (a p).1) (fun p => (a p).2) =
      some (Quot.mk _ (arcTangle hN ε₁ ε₂)) := by
  have e : planeBand (j ∘ par) (fun p => pl (a p).1) (fun p => (a p).2) =
      Prod.map j (id : ℝ → ℝ) ∘ a := funext fun p => by
    change (j (par (pl (a p).1)), (a p).2) = (j (a p).1, (a p).2)
    rw [hc.par_pl]
  have key : ∀ (b : ℝ × ℝ → N × ℝ) (_ : b = Prod.map j (id : ℝ → ℝ) ∘ a)
      (hb : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => b)), arcTangle hb ε₁ ε₂ = arcTangle hN ε₁ ε₂ := by
    rintro b rfl hb
    rfl
  have h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand (j ∘ par) (fun p => pl (a p).1) (fun p => (a p).2)) := by
    rw [e]
    exact hN
  rw [bandClass, dif_pos h]
  exact congrArg some (congrArg (Quot.mk _) (key _ e h))

end IsPlaneCoordinates

/-! ### The punctured half-disc -/

/-- The open half-disc of radius `ρ` is convex. -/
theorem convex_openHalfDisc (ρ : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ} := by
  have e : {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ} =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} ∩ Metric.ball 0 ρ := by
    ext x
    simp
  rw [e]
  exact convex_openHalfPlane.inter (convex_ball 0 ρ)

/-- The arc of parabola between two different points of the diameter of the half-disc of radius
`ρ`, with its control point in the open half-disc, is an embedded arc of the open half-disc. -/
theorem isArc_bezierArc_halfDisc {P M Q : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hP : P 0 = 0)
    (hQ : Q 0 = 0) (hM : 0 < M 0) (hne : P 1 ≠ Q 1) (hPρ : ‖P‖ < ρ) (hMρ : ‖M‖ < ρ)
    (hQρ : ‖Q‖ < ρ) :
    IsArc {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ} P Q (bezierArc P M Q) := by
  have h := isArc_bezierArc_halfPlane hP hQ hM hne
  refine ⟨h.contDiffOn, h.injOn, h.deriv_ne_zero, fun t ht => ⟨h.mem t ht, ?_⟩, h.start,
    h.finish⟩
  have hb : ∀ {x : EuclideanSpace ℝ (Fin 2)}, ‖x‖ < ρ → x ∈ Metric.ball (0 : _) ρ :=
    fun hx => mem_ball_zero_iff.2 hx
  have h1 : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
  have e1 := convex_ball (0 : EuclideanSpace ℝ (Fin 2)) ρ (hb hPρ) (hb hMρ) h1 ht.1.le
    (by ring)
  have e2 := convex_ball (0 : EuclideanSpace ℝ (Fin 2)) ρ (hb hMρ) (hb hQρ) h1 ht.1.le
    (by ring)
  exact mem_ball_zero_iff.1 (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) ρ e1 e2 h1 ht.1.le
    (by ring))

namespace IsPlaneCoordinates

variable {ρ : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ V] in
/-- A boundary point of a surface whose plane coordinates fill the half-disc of radius `ρ`
without its centre has its coordinates on the diameter. -/
theorem halfDisc_apply_zero
    (hc : IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < ρ} par pl) {y : V}
    (hy : pl y ∉ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ}) : pl y 0 = 0 := by
  obtain ⟨h0, -, hlt⟩ := hc.pl_mem y
  exact le_antisymm (not_lt.1 fun h => hy ⟨h, hlt⟩) h0

/-- **A vertical arc around the puncture has the class of the standard band over an arc of
parabola.**  In a surface `V` whose plane coordinates fill the half-disc of radius `ρ` without
its centre, embedded in `N`, let `a` be a vertical band from the lower ray of the diameter to
the upper one whose first end is the lower one.  Then its image in `N` has the class of the
image of the standard band, rising from the first end to the second, over the arc of parabola
between its end points, with any control point in the open half-disc. -/
theorem bandClass_bezierArc_of_halfDisc
    (hc : IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < ρ} par pl)
    (hj : IsMarkedEmbedding oV o P₀ P₀' j) {L : Type*} {X : Set V} {a : ℝ × ℝ → V × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hvert : ∀ p ∈ bandRect, (a p).1 = (a (p.1, 0)).1)
    (hinj : InjOn (fun t => (a (t, 0)).1) (Icc 0 1))
    (h0 : pl (a (0, 0)).1 1 < 0) (h1 : 0 < pl (a (1, 0)).1 1)
    (hlt : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, (a (0, s)).2 < (a (1, s')).2)
    (hN : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Prod.map j (id : ℝ → ℝ) ∘ a)) (ε₁ ε₂ : L)
    {M : EuclideanSpace ℝ (Fin 2)} (hM : 0 < M 0) (hMρ : ‖M‖ < ρ) :
    bandClass (j ∘ par) ((𝓡∂ 2).boundary N) ε₁ ε₂
      (fun p => bezierArc (pl (a (0, 0)).1) M (pl (a (1, 0)).1) p.1)
      (fun p => 3 * p.1 + 1 * p.2) = some (Quot.mk _ (arcTangle hN ε₁ ε₂)) := by
  obtain ⟨hPK, hQK⟩ := hc.pl_end_of_isTangleParam ha
  set P := pl (a (0, 0)).1 with hP_def
  set Q := pl (a (1, 0)).1 with hQ_def
  have hPD := hc.pl_mem (a (0, 0)).1
  have hQD := hc.pl_mem (a (1, 0)).1
  have hP : P 0 = 0 := hc.halfDisc_apply_zero hPK
  have hQ : Q 0 = 0 := hc.halfDisc_apply_zero hQK
  have hne : P 1 ≠ Q 1 := by
    intro e
    rw [e] at h0
    linarith
  have hb := hc.isPlanarBand_of_isTangleParam ha
  have hβ : IsArc {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ} P Q (bezierArc P M Q) :=
    isArc_bezierArc_halfDisc hP hQ hM hne hPD.2.2 hMρ hQD.2.2
  have hb' := hβ.isPlanarBand_vertical 3 one_pos
  have hinv : IsPathInvariant {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ} P Q True
      (bandClass (j ∘ par) ((𝓡∂ 2).boundary N) ε₁ ε₂) :=
    ⟨fun hg hz => bandClass_congr _ _ ε₁ ε₂ hg hz, fun hpath =>
      hc.bandClass_eq_of_family_comp hj (A := fun _ => P) (B := fun _ => Q)
        hpath.contDiffOn_fst hpath.contDiffOn_snd hpath.band (fun _ _ => ⟨hPD, hPK⟩)
        (fun _ _ => ⟨hQD, hQK⟩) (fun u hu => hpath.ends trivial u hu) ε₁ ε₂⟩
  have hin : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = v 0 := fun v => by
    simp [EuclideanSpace.inner_single_left]
  have hz0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key := hinv.eq_of_vertical hc.isOpen (convex_openHalfDisc ρ) hPK hQK hβ
    (e₀ := EuclideanSpace.single 0 1) (e₁ := EuclideanSpace.single 0 1)
    (fun x hx => by rw [hin, PiLp.sub_apply, hP, sub_zero]; exact le_of_lt hx.1)
    (by rw [hin, PiLp.sub_apply, hP, hQ, sub_zero])
    (fun x hx => by rw [hin, PiLp.sub_apply, hQ, sub_zero]; exact le_of_lt hx.1)
    (by rw [hin, PiLp.sub_apply, hP, hQ, sub_zero])
    (by
      rw [hin, derivWithin_bezierArc_apply _ _ _ ⟨le_rfl, zero_le_one⟩, hP]
      linarith)
    (by
      rw [hin, derivWithin_bezierArc_apply _ _ _ ⟨zero_le_one, le_rfl⟩, hQ]
      linarith)
    hb hb' (fun p hp => congrArg pl (hvert p hp)) (fun _ _ => rfl)
    (fun t ht t' ht' e => hinj ht ht' (by
      change (a (t, 0)).1 = (a (t', 0)).1
      rw [← hc.par_pl (a (t, 0)).1, ← hc.par_pl (a (t', 0)).1]
      exact congrArg par e)) hβ.injOn
    (fun _ s hs s' hs' => (hlt s hs s' hs').ne)
    (fun _ s hs s' hs' => by
      change 3 * (0 : ℝ) + 1 * s ≠ 3 * 1 + 1 * s'
      intro e
      linarith [hs.2, hs'.1])
    (fun _ => mul_pos_of_neg_of_neg (sub_neg.2 (hlt 0 hz0 0 hz0)) (by norm_num))
  rw [← key]
  exact hc.bandClass_comp_of_isTangleParam hN ε₁ ε₂

/-- **Vertical arcs around a boundary puncture, lower end first, have one class.**  Let `V` be a
surface whose plane coordinates fill the half-disc of radius `ρ` without its centre, and `j` an
embedding of `V` into the surface `N`.  Two vertical bands of `V` which run from the lower ray
of the diameter to the upper one, every height of the first end being lower than every height
of the second, have images in `N` with the same isotopy class, for any labels of the two ends.
The two rays may go to one and the same boundary edge of `N`. -/
theorem class_eq_of_halfDisc
    (hc : IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < ρ} par pl)
    (hj : IsMarkedEmbedding oV o P₀ P₀' j) {L : Type*} {X X' : Set V} {a a' : ℝ × ℝ → V × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (ha' : IsTangleParam (𝓡∂ 2) X' (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    (hvert : ∀ p ∈ bandRect, (a p).1 = (a (p.1, 0)).1)
    (hvert' : ∀ p ∈ bandRect, (a' p).1 = (a' (p.1, 0)).1)
    (hinj : InjOn (fun t => (a (t, 0)).1) (Icc 0 1))
    (hinj' : InjOn (fun t => (a' (t, 0)).1) (Icc 0 1))
    (h0 : pl (a (0, 0)).1 1 < 0) (h1 : 0 < pl (a (1, 0)).1 1)
    (h0' : pl (a' (0, 0)).1 1 < 0) (h1' : 0 < pl (a' (1, 0)).1 1)
    (hlt : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, (a (0, s)).2 < (a (1, s')).2)
    (hlt' : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, (a' (0, s)).2 < (a' (1, s')).2)
    (hN : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Prod.map j (id : ℝ → ℝ) ∘ a))
    (hN' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary N) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Prod.map j (id : ℝ → ℝ) ∘ a')) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle hN ε₁ ε₂) : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary N) L) =
      Quot.mk _ (arcTangle hN' ε₁ ε₂) := by
  obtain ⟨hPK, hQK⟩ := hc.pl_end_of_isTangleParam ha
  obtain ⟨hPK', hQK'⟩ := hc.pl_end_of_isTangleParam ha'
  set P := pl (a (0, 0)).1 with hP_def
  set Q := pl (a (1, 0)).1 with hQ_def
  set P' := pl (a' (0, 0)).1 with hP'_def
  set Q' := pl (a' (1, 0)).1 with hQ'_def
  have hPD := hc.pl_mem (a (0, 0)).1
  have hQD := hc.pl_mem (a (1, 0)).1
  have hPD' := hc.pl_mem (a' (0, 0)).1
  have hQD' := hc.pl_mem (a' (1, 0)).1
  have hP : P 0 = 0 := hc.halfDisc_apply_zero hPK
  have hQ : Q 0 = 0 := hc.halfDisc_apply_zero hQK
  have hP' : P' 0 = 0 := hc.halfDisc_apply_zero hPK'
  have hQ' : Q' 0 = 0 := hc.halfDisc_apply_zero hQK'
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg P) hPD.2.2
  -- the control point
  set M : EuclideanSpace ℝ (Fin 2) := (ρ / 2) • EuclideanSpace.single 0 1 with hM_def
  have hM : 0 < M 0 := by
    rw [hM_def, PiLp.smul_apply, smul_eq_mul]
    simp only [PiLp.single_apply, if_true, mul_one]
    linarith
  have hMρ : ‖M‖ < ρ := by
    rw [hM_def, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have e₁ := hc.bandClass_bezierArc_of_halfDisc hj ha hvert hinj h0 h1 hlt hN ε₁ ε₂ hM hMρ
  have e₂ := hc.bandClass_bezierArc_of_halfDisc hj ha' hvert' hinj' h0' h1' hlt' hN' ε₁ ε₂ hM hMρ
  -- the arcs of parabola between the points which slide along the two rays
  set A : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • P + u • P' with hA_def
  set B : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • Q + u • Q' with hB_def
  have hA : ∀ u, A u 0 = 0 := fun u => by simp [hA_def, hP, hP']
  have hB : ∀ u, B u 0 = 0 := fun u => by simp [hB_def, hQ, hQ']
  have hA1 : ∀ u, A u 1 = (1 - u) * P 1 + u * P' 1 := fun u => by simp [hA_def]
  have hB1 : ∀ u, B u 1 = (1 - u) * Q 1 + u * Q' 1 := fun u => by simp [hB_def]
  have hAneg : ∀ u ∈ Icc (0 : ℝ) 1, A u 1 < 0 := by
    intro u hu
    rw [hA1]
    by_cases hu1 : u < 1
    · linarith [mul_neg_of_pos_of_neg (sub_pos.2 hu1) h0,
        mul_nonpos_of_nonneg_of_nonpos hu.1 h0'.le]
    · obtain rfl : u = 1 := le_antisymm hu.2 (not_lt.1 hu1)
      linarith
  have hBpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < B u 1 := by
    intro u hu
    rw [hB1]
    by_cases hu1 : u < 1
    · linarith [mul_pos (sub_pos.2 hu1) h1, mul_nonneg hu.1 h1'.le]
    · obtain rfl : u = 1 := le_antisymm hu.2 (not_lt.1 hu1)
      linarith
  have hb : ∀ {x : EuclideanSpace ℝ (Fin 2)}, ‖x‖ < ρ → x ∈ Metric.ball (0 : _) ρ :=
    fun hx => mem_ball_zero_iff.2 hx
  have hAρ : ∀ u ∈ Icc (0 : ℝ) 1, ‖A u‖ < ρ := fun u hu => mem_ball_zero_iff.1
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) ρ (hb hPD.2.2) (hb hPD'.2.2)
      (by linarith [hu.2]) hu.1 (by ring))
  have hBρ : ∀ u ∈ Icc (0 : ℝ) 1, ‖B u‖ < ρ := fun u hu => mem_ball_zero_iff.1
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) ρ (hb hQD.2.2) (hb hQD'.2.2)
      (by linarith [hu.2]) hu.1 (by ring))
  have hmem : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x 0 = 0 → x 1 ≠ 0 → ‖x‖ < ρ →
      x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < ρ} ∧
        x ∉ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < ρ} := fun {x} hx hx1 hxρ =>
    ⟨⟨hx.ge, fun e => hx1 (by rw [e]; rfl), hxρ⟩, fun h => (ne_of_gt h.1) hx⟩
  have hfam := hc.bandClass_eq_of_family_comp hj
    (G := fun u p => bezierArc (A u) M (B u) p.1) (Z := fun _ p => 3 * p.1 + 1 * p.2)
    (A := A) (B := B)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => bezierArc (A q.1) M (B q.1) q.2.1) := by
        simp only [bezierArc, hA_def, hB_def]
        fun_prop
      exact this.contDiffOn)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => 3 * q.2.1 + 1 * q.2.2) := by fun_prop
      exact this.contDiffOn)
    (fun u hu => (isArc_bezierArc_halfDisc (hA u) (hB u) hM
      (by have := hAneg u hu; have := hBpos u hu; intro e; linarith) (hAρ u hu) hMρ
      (hBρ u hu)).isPlanarBand_vertical 3 one_pos)
    (fun u hu => hmem (hA u) (hAneg u hu).ne (hAρ u hu))
    (fun u hu => hmem (hB u) (hBpos u hu).ne' (hBρ u hu))
    (fun u _ s hs s' hs' => by
      change 3 * (0 : ℝ) + 1 * s ≠ 3 * 1 + 1 * s'
      intro e
      linarith [hs.2, hs'.1])
    ε₁ ε₂
  have hA0 : A 0 = P := by simp [hA_def]
  have hA1' : A 1 = P' := by simp [hA_def]
  have hB0 : B 0 = Q := by simp [hB_def]
  have hB1' : B 1 = Q' := by simp [hB_def]
  simp only [hA0, hA1', hB0, hB1'] at hfam
  rw [e₁, e₂] at hfam
  exact Option.some.inj hfam

end IsPlaneCoordinates

end Skein
