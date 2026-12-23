/-
Surfaces with global plane coordinates: bands of the plane and boundary tangles with one arc.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.DiscArc.PlanarBand
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.TangleParamOpens

/-!
# Planar bands in a surface with global plane coordinates

Let `S` be a surface with boundary which is parametrised by a region of the plane: there are a
map `par` from the plane to `S`, smooth on a set `D`, and a smooth map `pl` from `S` to the plane
with values in `D`, inverse to each other, such that the interior points of `S` are the points
with coordinates in an open set `K ⊆ D` (`Skein.IsPlaneCoordinates`).  The closed disc with its
inclusion into the plane and an ideal triangle with the coordinates of its parametrisation are
such surfaces.

A boundary tangle of the thickened surface `S × ℝ` made of one rectangle is then the same as a
planar band of `K` (`Skein.DiscArc.IsPlanarBand`) between two points of `D` outside `K`, and a
smooth family of planar bands whose ends move in `D` outside `K` gives an isotopy of tangles.

## Main definitions and statements

* `Skein.IsPlaneCoordinates K D par pl`: global plane coordinates on a surface.
* `Skein.planeBand par g z`: the band of `S × ℝ` with plane coordinates `g` and height `z`.
* `Skein.IsPlaneCoordinates.isTangleParam_planeBand`: a planar band is a boundary tangle.
* `Skein.IsPlaneCoordinates.isPlanarBand_of_isTangleParam`: a boundary tangle with one
  rectangle is a planar band.
* `Skein.IsPlaneCoordinates.class_eq_of_family`: a smooth family of planar bands with moving
  ends is an isotopy.
* `Skein.IsPlaneCoordinates.bandClass`: the isotopy class of a band, with
  `Skein.IsPlaneCoordinates.bandClass_eq_of_family`,
  `Skein.IsPlaneCoordinates.bandClass_eq_of_isPlanarPath` and
  `Skein.IsPlaneCoordinates.bandClass_congr`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Skein

open DiscArc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The maps `par` and `pl` are *global plane coordinates* on the surface `S`: the map `par` from
the plane to `S` is smooth on the set `D`, the map `pl` from `S` to the plane is smooth with
values in `D`, the two are inverse to each other between `D` and `S`, and a point of `S` is an
interior point exactly when its coordinates lie in the open subset `K` of `D`. -/
structure IsPlaneCoordinates (K D : Set (EuclideanSpace ℝ (Fin 2)))
    (par : EuclideanSpace ℝ (Fin 2) → S) (pl : S → EuclideanSpace ℝ (Fin 2)) : Prop where
  isOpen : IsOpen K
  subset : K ⊆ D
  contMDiffOn_par : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ par D
  contMDiff_pl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ pl
  pl_par : ∀ x ∈ D, pl (par x) = x
  par_pl : ∀ y, par (pl y) = y
  pl_mem : ∀ y, pl y ∈ D
  mem_boundary_iff : ∀ y, y ∈ (𝓡∂ 2).boundary S ↔ pl y ∉ K

/-- The band of the thickened surface with plane coordinates `g` and height `z`. -/
def planeBand (par : EuclideanSpace ℝ (Fin 2) → S) (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
    (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : S × ℝ :=
  (par (g p), z p)

namespace IsPlaneCoordinates

variable {K D : Set (EuclideanSpace ℝ (Fin 2))} {par : EuclideanSpace ℝ (Fin 2) → S}
  {pl : S → EuclideanSpace ℝ (Fin 2)} {P Q : EuclideanSpace ℝ (Fin 2)}
  {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A planar band of `K` between two points of `D` stays in `D`. -/
theorem band_mem (hKD : K ⊆ D) (h : IsPlanarBand K P Q g z) (hP : P ∈ D)
    (hQ : Q ∈ D) {p : ℝ × ℝ} (hp : p ∈ bandRect) : g p ∈ D := by
  rcases hp.1.1.eq_or_lt with h0 | h0
  · have e : p = (0, p.2) := Prod.ext h0.symm rfl
    rw [e, h.start p.2 hp.2]
    exact hP
  rcases hp.1.2.eq_or_lt with h1 | h1
  · have e : p = (1, p.2) := Prod.ext h1 rfl
    rw [e, h.finish p.2 hp.2]
    exact hQ
  · exact hKD (h.mem p hp h0 h1)

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A planar band of `K` between two points outside `K` leaves `K` exactly along its two ends. -/
theorem band_notMem_iff (h : IsPlanarBand K P Q g z) (hP : P ∉ K) (hQ : Q ∉ K) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : g p ∉ K ↔ p.1 = 0 ∨ p.1 = 1 := by
  constructor
  · intro hn
    by_contra hne
    rw [not_or] at hne
    exact hn (h.mem p hp (lt_of_le_of_ne hp.1.1 (Ne.symm hne.1)) (lt_of_le_of_ne hp.1.2 hne.2))
  · rintro (h0 | h1)
    · have e : p = (0, p.2) := Prod.ext h0 rfl
      rw [e, h.start p.2 hp.2]
      exact hP
    · have e : p = (1, p.2) := Prod.ext h1 rfl
      rw [e, h.finish p.2 hp.2]
      exact hQ

/-- On the rectangle, the plane coordinates of the band of a planar band are the given ones. -/
theorem pl_planeBand (hc : IsPlaneCoordinates K D par pl) (h : IsPlanarBand K P Q g z) (hP : P ∈ D)
    (hQ : Q ∈ D) {p : ℝ × ℝ} (hp : p ∈ bandRect) : pl (planeBand par g z p).1 = g p :=
  hc.pl_par _ (band_mem hc.subset h hP hQ hp)

/-- The band of a planar band is smooth on the rectangle. -/
theorem contMDiffOn_planeBand (hc : IsPlaneCoordinates K D par pl) (h : IsPlanarBand K P Q g z)
    (hP : P ∈ D) (hQ : Q ∈ D) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (planeBand par g z) bandRect :=
  ContMDiffOn.prodMk
    (hc.contMDiffOn_par.comp h.contDiffOn_fst.contMDiffOn fun _ hp =>
      band_mem hc.subset h hP hQ hp)
    h.contDiffOn_snd.contMDiffOn

/-- The derivative within the rectangle of the plane coordinates of a smooth map into the
thickened surface is the image of its manifold derivative under the differential of the plane
coordinates. -/
theorem fderivWithin_pl_fst (hc : IsPlaneCoordinates K D par pl) {a : ℝ × ℝ → S × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (v : ℝ × ℝ) :
    fderivWithin ℝ (fun q => pl (a q).1) bandRect p v =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl (a p).1
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p v).1 := by
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl (a p).1 :=
    (hc.contMDiff_pl (a p).1).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (Prod.fst : S × ℝ → S) (a p) := mdifferentiableAt_fst
  have hcomp : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (pl ∘ Prod.fst) (a p) := hval.comp (a p) hfst
  have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p :=
    (ha p hp).mdifferentiableWithinAt (by simp)
  have h1 := mfderiv_comp_mfderivWithin p hcomp hda (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ (fun q => pl (a q).1) bandRect p v = _ := DFunLike.congr_fun h1 v
  rw [h2, mfderiv_comp (a p) hval hfst, mfderiv_fst]
  rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The derivative within the rectangle of the height of a smooth map into the thickened surface
is the second component of its manifold derivative. -/
theorem fderivWithin_snd [ChartedSpace (EuclideanHalfSpace 2) S] {a : ℝ × ℝ → S × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (v : ℝ × ℝ) :
    fderivWithin ℝ (fun q => (a q).2) bandRect p v =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p v).2 := by
  have hsnd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (Prod.snd : S × ℝ → ℝ) (a p) := mdifferentiableAt_snd
  have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p :=
    (ha p hp).mdifferentiableWithinAt (by simp)
  have h1 := mfderiv_comp_mfderivWithin p hsnd hda (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ (fun q => (a q).2) bandRect p v = _ := DFunLike.congr_fun h1 v
  rw [h2, mfderiv_snd]
  rfl

/-- The differential of the plane coordinates is injective at every point. -/
theorem injective_mfderiv_pl (hc : IsPlaneCoordinates K D par pl) (y : S) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl y) := by
  have hpar : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) par D (pl y) :=
    (hc.contMDiffOn_par (pl y) (hc.pl_mem y)).mdifferentiableWithinAt (by simp)
  have hpl : MDifferentiableWithinAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl univ y :=
    ((hc.contMDiff_pl y).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have h1 := mfderivWithin_comp y hpar hpl (fun x _ => hc.pl_mem x)
    (uniqueMDiffWithinAt_univ (𝓡∂ 2))
  have h2 : par ∘ pl = id := funext hc.par_pl
  rw [h2, mfderivWithin_univ, mfderivWithin_univ, mfderiv_id] at h1
  intro v w hvw
  have h3 : (v : EuclideanSpace ℝ (Fin 2)) =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) par D (pl y)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl y v) := DFunLike.congr_fun h1 v
  have h4 : (w : EuclideanSpace ℝ (Fin 2)) =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) par D (pl y)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl y w) := DFunLike.congr_fun h1 w
  change (v : EuclideanSpace ℝ (Fin 2)) = w
  rw [h3, h4, hvw]

/-- **A planar band is a boundary tangle.**  If its two end points lie in `D` outside `K` and
go to the end locus `X` and, when their images lie in one connected component of `X`, no height
of the first end is a height of the second, then the band of the thickened surface with the same
coordinates is a boundary tangle with one rectangle. -/
theorem isTangleParam_planeBand (hc : IsPlaneCoordinates K D par pl) {X : Set S}
    (h : IsPlanarBand K P Q g z) (hP : P ∈ D) (hP' : P ∉ K) (hQ : Q ∈ D) (hQ' : Q ∉ K)
    (hPX : par P ∈ X) (hQX : par Q ∈ X)
    (hord : connectedComponentIn X (par P) = connectedComponentIn X (par Q) →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z (0, s) ≠ z (1, s')) :
    IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => planeBand par g z) := by
  have hsm := hc.contMDiffOn_planeBand h hP hQ
  have hfst : ∀ p ∈ bandRect, pl (planeBand par g z p).1 = g p := fun p hp =>
    hc.pl_planeBand h hP hQ hp
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hstart : ∀ s ∈ Icc (-1 : ℝ) 1, planeBand par g z (0, s) = (par P, z (0, s)) :=
    fun s hs => by rw [planeBand, h.start s hs]
  have hfinish : ∀ s ∈ Icc (-1 : ℝ) 1, planeBand par g z (1, s) = (par Q, z (1, s)) :=
    fun s hs => by rw [planeBand, h.finish s hs]
  have hbd : ∀ p ∈ bandRect, (planeBand par g z p ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) := by
    intro p hp
    rw [ModelWithCorners.boundary_of_boundaryless_right, ← band_notMem_iff h hP' hQ' hp,
      ← hfst p hp, ← hc.mem_boundary_iff]
    exact ⟨fun hb => hb.1, fun hb => ⟨hb, mem_univ _⟩⟩
  have hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand par g z) := by
    refine HalfPlaneBand.isBandSystem_single hsm (fun p hp v w hvw => ?_) (fun p hp q hq e => ?_)
      hbd
    · have hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (planeBand par g z) bandRect p
          (v - w) = 0 := by
        rw [map_sub, hvw, sub_self]
      have h1 := hc.fderivWithin_pl_fst hsm hp (v - w)
      have h2 := fderivWithin_snd hsm hp (v - w)
      rw [hv] at h1 h2
      have e1 : fderivWithin ℝ g bandRect p (v - w) = 0 := by
        rw [← fderivWithin_congr (fun q hq => hfst q hq) (hfst p hp), h1]
        exact map_zero _
      have e2 : fderivWithin ℝ z bandRect p (v - w) = 0 := h2
      exact sub_eq_zero.1 (h.immersion p hp _ e1 e2)
    · refine h.injOn p hp q hq ?_ (congrArg Prod.snd e)
      rw [← hfst p hp, ← hfst q hq, e]
  refine ⟨hsys, ?_, ?_, ?_⟩
  · rintro j t (rfl | rfl) s hs
    · change (planeBand par g z (0, s)).1 ∈ X ∧
        (planeBand par g z (0, s)).1 = (planeBand par g z (0, 0)).1
      rw [hstart s hs, hstart 0 hzero]
      exact ⟨hPX, rfl⟩
    · change (planeBand par g z (1, s)).1 ∈ X ∧
        (planeBand par g z (1, s)).1 = (planeBand par g z (1, 0)).1
      rw [hfinish s hs, hfinish 0 hzero]
      exact ⟨hQX, rfl⟩
  · rintro j t (rfl | rfl)
    · exact h.strictMonoOn_start
    · exact h.strictMonoOn_finish
  · intro x hx y hy hxb hyb hcomp hxy
    rw [HalfPlaneBand.bandSystemSet_single] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    have hp' := (hbd p hp).1 hxb
    have hq' := (hbd q hq).1 hyb
    have ep : p = (p.1, p.2) := rfl
    have eq : q = (q.1, q.2) := rfl
    rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq'
    · rw [ep, eq, hp', hq'] at hxy ⊢
      rw [hstart _ hp.2, hstart _ hq.2] at hxy ⊢
      have := h.strictMonoOn_start.injOn hp.2 hq.2 hxy
      rw [this]
    · rw [ep, eq, hp', hq'] at hxy hcomp
      rw [hstart _ hp.2, hfinish _ hq.2] at hxy hcomp
      exact absurd hxy (hord hcomp _ hp.2 _ hq.2)
    · rw [ep, eq, hp', hq'] at hxy hcomp
      rw [hfinish _ hp.2, hstart _ hq.2] at hxy hcomp
      exact absurd hxy.symm (hord hcomp.symm _ hq.2 _ hp.2)
    · rw [ep, eq, hp', hq'] at hxy ⊢
      rw [hfinish _ hp.2, hfinish _ hq.2] at hxy ⊢
      have := h.strictMonoOn_finish.injOn hp.2 hq.2 hxy
      rw [this]

/-- **A smooth family of planar bands is an isotopy of tangles.**  Let `(G u, Z u)`,
`u ∈ [0, 1]`, be planar bands of `K` from `A u` to `B u`, depending smoothly on `u` jointly with
the variables of the rectangle, whose end points lie in `D` outside `K` and go to the end locus
`X`, the heights of the two ends being different whenever the images of the end points lie in
one connected component of `X`.  Then the bands of the thickened surface at the parameters `0`
and `1` have the same isotopy class.  The end points may move. -/
theorem class_eq_of_family (hc : IsPlaneCoordinates K D par pl) {X : Set S} {L : Type*}
    {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ}
    {A B : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hZ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Z q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsPlanarBand K (A u) (B u) (G u) (Z u))
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, A u ∈ D ∧ A u ∉ K ∧ par (A u) ∈ X)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, B u ∈ D ∧ B u ∉ K ∧ par (B u) ∈ X)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn X (par (A u)) = connectedComponentIn X (par (B u)) →
        ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, Z u (0, s) ≠ Z u (1, s'))
    (h0 : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand par (G 0) (Z 0)))
    (h1 : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand par (G 1) (Z 1))) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle h0 ε₁ ε₂) : StatedTangle.Class (𝓡∂ 2) X L) =
      Quot.mk _ (arcTangle h1 ε₁ ε₂) := by
  have hρ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine Quot.sound ⟨0, 1, fun _ i => i.elim0,
    fun u _ => planeBand par (G (Real.smoothTransition u)) (Z (Real.smoothTransition u)),
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => ?_, ?_, ?_⟩
  · have hmap : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2))
        ((univ : Set ℝ) ×ˢ bandRect) (Icc (0 : ℝ) 1 ×ˢ bandRect) := fun p hp => ⟨hρ p.1, hp.2⟩
    have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2)) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hG' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => G (Real.smoothTransition p.1) p.2)
        ((univ : Set ℝ) ×ˢ bandRect) := hG.comp hsm.contDiffOn hmap
    have hZ' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Z (Real.smoothTransition p.1) p.2)
        ((univ : Set ℝ) ×ˢ bandRect) := hZ.comp hsm.contDiffOn hmap
    refine ContMDiffOn.prodMk (hc.contMDiffOn_par.comp hG'.contMDiffOn fun p hp => ?_)
      hZ'.contMDiffOn
    exact band_mem hc.subset (hband _ (hρ p.1)) (hA _ (hρ p.1)).1 (hB _ (hρ p.1)).1 hp.2
  · exact hc.isTangleParam_planeBand (hband _ (hρ u)) (hA _ (hρ u)).1 (hA _ (hρ u)).2.1
      (hB _ (hρ u)).1 (hB _ (hρ u)).2.1 (hA _ (hρ u)).2.2 (hB _ (hρ u)).2.2 (hends _ (hρ u))
  · beta_reduce
    rw [Real.smoothTransition.zero]
    rfl
  · beta_reduce
    rw [Real.smoothTransition.one]
    rfl

/-- **A boundary tangle with one rectangle is a planar band.**  Its plane coordinates and its
height form a planar band of `K`, between the coordinates of the points under its two ends. -/
theorem isPlanarBand_of_isTangleParam (hc : IsPlaneCoordinates K D par pl) {X : Set S}
    {a : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) :
    IsPlanarBand K (pl (a (0, 0)).1) (pl (a (1, 0)).1) (fun p => pl (a p).1)
      (fun p => (a p).2) := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect := ha.1.2.1 0
  refine ⟨?_, ?_, fun p hp q hq e1 e2 => ?_, fun p hp v h1 h2 => ?_, fun p hp h0 h1 => ?_,
    fun s hs => ?_, fun s hs => ?_, ha.2.2.1 0 0 (by simp), ha.2.2.1 0 1 (by simp)⟩
  · exact contMDiffOn_iff_contDiffOn.1
      (hc.contMDiff_pl.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hsm))
  · exact contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hsm)
  · have e3 : (a p).1 = (a q).1 := by
      rw [← hc.par_pl (a p).1, ← hc.par_pl (a q).1]
      exact congrArg par e1
    exact (ha.1.2.2.2.1 0 0 p hp q hq (Prod.ext e3 e2)).2
  · rw [hc.fderivWithin_pl_fst hsm hp] at h1
    rw [fderivWithin_snd hsm hp] at h2
    have h1' := hc.injective_mfderiv_pl (a p).1 (h1.trans (map_zero _).symm)
    have hw : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p v = 0 :=
      Prod.ext h1' h2
    exact ha.1.2.2.1 0 p hp (hw.trans (map_zero _).symm)
  · have hb := ha.1.2.2.2.2.1 0 p hp
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
    by_contra hn
    rcases hb.1 ⟨(hc.mem_boundary_iff _).2 hn, mem_univ _⟩ with h | h
    · exact h0.ne' h
    · exact h1.ne h
  · exact congrArg pl (ha.2.1 0 0 (by simp) s hs).2
  · exact congrArg pl (ha.2.1 0 1 (by simp) s hs).2

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The band with the coordinates and the height of a map into the thickened surface is that
map. -/
theorem planeBand_pl [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (hc : IsPlaneCoordinates K D par pl) (a : ℝ × ℝ → S × ℝ) :
    planeBand par (fun p => pl (a p).1) (fun p => (a p).2) = a :=
  funext fun _ => Prod.ext (hc.par_pl _) rfl

/-- The two ends of a boundary tangle with one rectangle lie over boundary points, whose
coordinates are in `D` outside `K`. -/
theorem pl_end_of_isTangleParam (hc : IsPlaneCoordinates K D par pl) {X : Set S}
    {a : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) :
    pl (a (0, 0)).1 ∉ K ∧ pl (a (1, 0)).1 ∉ K := by
  have h0 := (ha.1.2.2.2.2.1 0 (0, 0) ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩).2
    (Or.inl rfl)
  have h1 := (ha.1.2.2.2.2.1 0 (1, 0) ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩).2
    (Or.inr rfl)
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h0 h1
  exact ⟨(hc.mem_boundary_iff _).1 h0.1, (hc.mem_boundary_iff _).1 h1.1⟩

/-! ### The class of a band -/

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The stated tangle with one rectangle depends on its parametrisation only through the values
on the rectangle. -/
theorem arcTangle_congr [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {X : Set S} {L : Type*} {a a' : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (h' : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    (haa' : EqOn a a' bandRect) (ε₁ ε₂ : L) : arcTangle h ε₁ ε₂ = arcTangle h' ε₁ ε₂ := by
  have hs : ∀ s ∈ Icc (-1 : ℝ) 1, a (0, s) = a' (0, s) ∧ a (1, s) = a' (1, s) := fun s hs =>
    ⟨haa' ⟨⟨le_rfl, zero_le_one⟩, hs⟩, haa' ⟨⟨zero_le_one, le_rfl⟩, hs⟩⟩
  refine Subtype.ext (Prod.ext ?_ (funext fun l => Set.ext fun p => ?_))
  · exact (arcTangle_bands h ε₁ ε₂).trans
      ((image_congr haa').trans (arcTangle_bands h' ε₁ ε₂).symm)
  · rw [mem_arcTangle_ends, mem_arcTangle_ends]
    constructor
    · rintro ⟨s, hs', e⟩
      exact ⟨s, hs', by rwa [← (hs s hs').1, ← (hs s hs').2]⟩
    · rintro ⟨s, hs', e⟩
      exact ⟨s, hs', by rwa [(hs s hs').1, (hs s hs').2]⟩

open Classical in
/-- The isotopy class of the band of the thickened surface with plane coordinates `g` and height
`z`, its two ends labelled `ε₁` and `ε₂`, when this band is a boundary tangle; `none` when it is
not. -/
def bandClass (par : EuclideanSpace ℝ (Fin 2) → S) (X : Set S) {L : Type*} (ε₁ ε₂ : L)
    (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ → ℝ) :
    Option (StatedTangle.Class (𝓡∂ 2) X L) :=
  if h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => planeBand par g z)
  then some (Quot.mk _ (arcTangle h ε₁ ε₂)) else none

/-- The class of the band with the coordinates and the height of a boundary tangle with one
rectangle is the class of that tangle. -/
theorem bandClass_of_isTangleParam (hc : IsPlaneCoordinates K D par pl) {X : Set S} {L : Type*}
    {a : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) (ε₁ ε₂ : L) :
    bandClass par X ε₁ ε₂ (fun p => pl (a p).1) (fun p => (a p).2) =
      some (Quot.mk _ (arcTangle ha ε₁ ε₂)) := by
  have key : ∀ (b : ℝ × ℝ → S × ℝ) (e : b = a)
      (hb : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b)),
      arcTangle hb ε₁ ε₂ = arcTangle ha ε₁ ε₂ := by
    rintro b rfl hb
    rfl
  have h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand par (fun p => pl (a p).1) (fun p => (a p).2)) := by
    rw [hc.planeBand_pl]
    exact ha
  rw [bandClass, dif_pos h]
  exact congrArg some (congrArg (Quot.mk _) (key _ (hc.planeBand_pl a) h))

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The class of a band depends on its coordinates and its height only through their values on
the rectangle. -/
theorem bandClass_congr [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (par : EuclideanSpace ℝ (Fin 2) → S) (X : Set S) {L : Type*} (ε₁ ε₂ : L)
    {g g' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z z' : ℝ × ℝ → ℝ} (hg : EqOn g g' bandRect)
    (hz : EqOn z z' bandRect) : bandClass par X ε₁ ε₂ g z = bandClass par X ε₁ ε₂ g' z' := by
  have hb : EqOn (planeBand par g z) (planeBand par g' z') bandRect := fun p hp => by
    rw [planeBand, planeBand, hg hp, hz hp]
  by_cases h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand par g z)
  · have h' : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => planeBand par g' z') := h.congr_arcs fun _ p hp => (hb hp).symm
    rw [bandClass, dif_pos h, bandClass, dif_pos h', arcTangle_congr h h' hb]
  · have h' : ¬ IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => planeBand par g' z') := fun h' => h (h'.congr_arcs fun _ p hp => hb hp)
    rw [bandClass, dif_neg h, bandClass, dif_neg h']

/-- **The two ends of a smooth family of planar bands have the same class.**  The end points of
the bands may move in `D` outside `K`; their images lie in the end locus, and the heights of the
two ends are different whenever these images lie in one connected component of it. -/
theorem bandClass_eq_of_family (hc : IsPlaneCoordinates K D par pl) {X : Set S} {L : Type*}
    {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ}
    {A B : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hZ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Z q.1 q.2) (Icc 0 1 ×ˢ bandRect))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsPlanarBand K (A u) (B u) (G u) (Z u))
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, A u ∈ D ∧ A u ∉ K ∧ par (A u) ∈ X)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, B u ∈ D ∧ B u ∉ K ∧ par (B u) ∈ X)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn X (par (A u)) = connectedComponentIn X (par (B u)) →
        ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, Z u (0, s) ≠ Z u (1, s'))
    (ε₁ ε₂ : L) :
    bandClass par X ε₁ ε₂ (G 0) (Z 0) = bandClass par X ε₁ ε₂ (G 1) (Z 1) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := hc.isTangleParam_planeBand (hband 0 m0) (hA 0 m0).1 (hA 0 m0).2.1 (hB 0 m0).1
    (hB 0 m0).2.1 (hA 0 m0).2.2 (hB 0 m0).2.2 (hends 0 m0)
  have h1 := hc.isTangleParam_planeBand (hband 1 m1) (hA 1 m1).1 (hA 1 m1).2.1 (hB 1 m1).1
    (hB 1 m1).2.1 (hA 1 m1).2.2 (hB 1 m1).2.2 (hends 1 m1)
  rw [bandClass, dif_pos h0, bandClass, dif_pos h1,
    hc.class_eq_of_family hG hZ hband hA hB hends h0 h1]

/-- **The two ends of a planar path have the same class.** -/
theorem bandClass_eq_of_isPlanarPath (hc : IsPlaneCoordinates K D par pl) {X : Set S} {L : Type*}
    {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ}
    (h : IsPlanarPath K P Q
      (connectedComponentIn X (par P) = connectedComponentIn X (par Q)) G Z)
    (hP : P ∈ D) (hP' : P ∉ K) (hQ : Q ∈ D) (hQ' : Q ∉ K) (hPX : par P ∈ X) (hQX : par Q ∈ X)
    (ε₁ ε₂ : L) :
    bandClass par X ε₁ ε₂ (G 0) (Z 0) = bandClass par X ε₁ ε₂ (G 1) (Z 1) :=
  hc.bandClass_eq_of_family (A := fun _ => P) (B := fun _ => Q) h.contDiffOn_fst
    h.contDiffOn_snd h.band (fun _ _ => ⟨hP, hP', hPX⟩) (fun _ _ => ⟨hQ, hQ', hQX⟩)
    (fun u hu hcomp => h.ends hcomp u hu) ε₁ ε₂

end IsPlaneCoordinates

end Skein
