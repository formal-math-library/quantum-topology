/-
Vertical arcs between two corners of a planar region mapped into a surface.
-/
import Canon.Lemmas.Skein.DiscArc.Convex
import Canon.Lemmas.Skein.PlaneChartBand

/-!
# Vertical arcs between two corners of a planar region of a surface

Let `K` be an open convex region of the plane, `P` and `Q` two points outside `K` and `Φ` a map
of the plane to a surface `S` which is smooth on `K` with the two corners `P` and `Q` adjoined,
has smooth left inverses there near every point, is injective on `K`, sends `K` to interior
points and the two corners to boundary points (`Skein.IsCornerPairChart`).  The two corners may
go to one point of `S`: the side of a triangle that closes up to a loop at a marked point is
read in this way.

A planar band of `K` from `P` to `Q` gives a boundary tangle of `S` as soon as the heights of
its two ends differ when they lie over one component of the end locus, and conversely a vertical
band of `S` over the image of an arc of `K` from `P` to `Q` is such a planar band.  So the
classification of the vertical planar bands of a convex region applies: two vertical arcs of `S`
over images of arcs of `K` from `P` to `Q`, with their ends in the same order of heights, are
isotopic (`Skein.IsCornerPairChart.class_eq_of_lift`).

## Main definitions and statements

* `Skein.IsCornerPairChart`: the hypothesis on `Φ`.
* `Skein.IsCornerPairChart.isTangleParam_planeBand`: a planar band gives a boundary tangle.
* `Skein.IsCornerPairChart.isPlanarBand_of_lift`: a vertical band over the image of a curve of
  `K` is a planar band.
* `Skein.IsCornerPairChart.class_eq_of_lift`: the theorem.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter

noncomputable section

namespace Skein

open DiscArc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The map `Φ` is a *chart of a pair of corners*: on the region `K` of the plane with the two
points `P` and `Q` adjoined it is smooth and has a smooth left inverse near every point; it is
injective on `K`, sends `K` into the interior of `S` and the points `P` and `Q`, which are not
in `K`, to the boundary. -/
structure IsCornerPairChart (Φ : EuclideanSpace ℝ (Fin 2) → S)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (P Q : EuclideanSpace ℝ (Fin 2)) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ Φ (insert P (insert Q K))
  exists_leftInverse : ∀ x ∈ insert P (insert Q K), ∃ ψ : S → EuclideanSpace ℝ (Fin 2),
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ (Φ x) ∧
      ∀ᶠ y in 𝓝[insert P (insert Q K)] x, ψ (Φ y) = y
  injOn : InjOn Φ K
  notMem_boundary : ∀ x ∈ K, Φ x ∉ (𝓡∂ 2).boundary S
  mem_boundary_left : Φ P ∈ (𝓡∂ 2).boundary S
  mem_boundary_right : Φ Q ∈ (𝓡∂ 2).boundary S
  notMem_left : P ∉ K
  notMem_right : Q ∉ K

namespace IsCornerPairChart

variable {Φ : EuclideanSpace ℝ (Fin 2) → S} {K : Set (EuclideanSpace ℝ (Fin 2))}
  {P Q : EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A planar band of `K` stays in `K` with the two corners adjoined. -/
theorem mem_of_isPlanarBand (h : IsPlanarBand K P Q g z) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    g p ∈ insert P (insert Q K) := by
  rcases hp.1.1.eq_or_lt with h0 | h0
  · rw [show p = (0, p.2) from Prod.ext h0.symm rfl, h.start p.2 hp.2]
    exact mem_insert _ _
  rcases hp.1.2.eq_or_lt with h1 | h1
  · rw [show p = (1, p.2) from Prod.ext h1 rfl, h.finish p.2 hp.2]
    exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (h.mem p hp h0 h1))

/-- The band of a planar band lies over the boundary exactly along its two ends. -/
theorem planeBand_mem_boundary_iff (hΦ : IsCornerPairChart Φ K P Q) (h : IsPlanarBand K P Q g z)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    planeBand Φ g z p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  constructor
  · rintro ⟨hb, -⟩
    by_contra hne
    rw [not_or] at hne
    exact hΦ.notMem_boundary _ (h.mem p hp (lt_of_le_of_ne hp.1.1 (Ne.symm hne.1))
      (lt_of_le_of_ne hp.1.2 hne.2)) hb
  · rintro (e | e)
    · refine ⟨?_, mem_univ _⟩
      change Φ (g p) ∈ _
      rw [show p = (0, p.2) from Prod.ext e rfl, h.start p.2 hp.2]
      exact hΦ.mem_boundary_left
    · refine ⟨?_, mem_univ _⟩
      change Φ (g p) ∈ _
      rw [show p = (1, p.2) from Prod.ext e rfl, h.finish p.2 hp.2]
      exact hΦ.mem_boundary_right

/-- The band of a planar band is smooth on the rectangle. -/
theorem contMDiffOn_planeBand (hΦ : IsCornerPairChart Φ K P Q) (h : IsPlanarBand K P Q g z) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (planeBand Φ g z) bandRect :=
  ContMDiffOn.prodMk
    (hΦ.contMDiffOn.comp h.contDiffOn_fst.contMDiffOn fun _ hp => mem_of_isPlanarBand h hp)
    h.contDiffOn_snd.contMDiffOn

/-- The band of a planar band is immersed. -/
theorem injective_mfderivWithin_planeBand (hΦ : IsCornerPairChart Φ K P Q)
    (h : IsPlanarBand K P Q g z) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (planeBand Φ g z) bandRect p) := by
  obtain ⟨ψ, hψ, hev⟩ := hΦ.exists_leftInverse _ (mem_of_isPlanarBand h hp)
  set Ψ : S × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun y => (ψ y.1, y.2) with hΨ
  have hΨd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) Ψ
      (planeBand Φ g z p) :=
    (((show ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ (planeBand Φ g z p).1
      from hψ).comp (planeBand Φ g z p) contMDiffAt_fst).prodMk_space
      contMDiffAt_snd).mdifferentiableAt (by simp)
  have hb := (hΦ.contMDiffOn_planeBand h p hp).mdifferentiableWithinAt (n := ∞) (by simp)
  have hu := HalfPlaneBand.uniqueMDiffOn_bandRect p hp
  have hchain := mfderiv_comp_mfderivWithin p hΨd hb hu
  have hg : Tendsto g (𝓝[bandRect] p) (𝓝[insert P (insert Q K)] g p) :=
    (h.contDiffOn_fst.continuousOn p hp).tendsto_nhdsWithin fun _ hq => mem_of_isPlanarBand h hq
  have heq : Ψ ∘ planeBand Φ g z =ᶠ[𝓝[bandRect] p] fun q => (g q, z q) := by
    filter_upwards [hg.eventually hev] with q hq
    exact Prod.ext hq rfl
  have heq0 : (Ψ ∘ planeBand Φ g z) p = (g p, z p) :=
    Prod.ext (hev.self_of_nhdsWithin (mem_of_isPlanarBand h hp)) rfl
  rw [mfderivWithin_eq_fderivWithin, heq.fderivWithin_eq heq0,
    (h.contDiffOn_fst.differentiableOn (by simp) p hp).fderivWithin_prodMk
      (h.contDiffOn_snd.differentiableOn (by simp) p hp)
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu)] at hchain
  intro v w hvw
  have hv := congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) Ψ
    (planeBand Φ g z p)) hvw
  have h1 : (fderivWithin ℝ g bandRect p).prod (fderivWithin ℝ z bandRect p) v =
      (fderivWithin ℝ g bandRect p).prod (fderivWithin ℝ z bandRect p) w :=
    (DFunLike.congr_fun hchain v).trans (hv.trans (DFunLike.congr_fun hchain w).symm)
  have key : ∀ v w : ℝ × ℝ,
      (fderivWithin ℝ g bandRect p).prod (fderivWithin ℝ z bandRect p) v =
        (fderivWithin ℝ g bandRect p).prod (fderivWithin ℝ z bandRect p) w → v = w :=
    fun v w e => sub_eq_zero.1 (h.immersion p hp (v - w)
      (by rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst e)
      (by rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd e))
  exact key v w h1

/-- **A planar band is a boundary tangle.**  If the images of the two corners lie in the end
locus and, when they lie in one component of it, no height of the first end is a height of the
second, then the band of the surface with the same coordinates is a boundary tangle with one
rectangle.  The two corners may have one image. -/
theorem isTangleParam_planeBand (hΦ : IsCornerPairChart Φ K P Q) {X : Set S}
    (h : IsPlanarBand K P Q g z) (hPX : Φ P ∈ X) (hQX : Φ Q ∈ X)
    (hord : connectedComponentIn X (Φ P) = connectedComponentIn X (Φ Q) →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z (0, s) ≠ z (1, s')) :
    IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => planeBand Φ g z) := by
  have hbd : ∀ p ∈ bandRect, (planeBand Φ g z p ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) := fun p hp =>
    hΦ.planeBand_mem_boundary_iff h hp
  have hends : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → q.1 = 0 ∨ q.1 = 1 →
      connectedComponentIn X (Φ (g p)) = connectedComponentIn X (Φ (g q)) → z p = z q →
        p = q := by
    rintro ⟨t, s⟩ ⟨-, hs⟩ ⟨t', s'⟩ ⟨-, hs'⟩ hp' hq' hc e
    rcases hp' with a | a <;> rcases hq' with b | b <;> dsimp only at a b <;> subst a b
    · exact congrArg (Prod.mk 0) (h.strictMonoOn_start.injOn hs hs' e)
    · rw [h.start s hs, h.finish s' hs'] at hc
      exact absurd e (hord hc s hs s' hs')
    · rw [h.start s' hs', h.finish s hs] at hc
      exact absurd e.symm (hord hc.symm s' hs' s hs)
    · exact congrArg (Prod.mk 1) (h.strictMonoOn_finish.injOn hs hs' e)
  have hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand Φ g z) := by
    refine HalfPlaneBand.isBandSystem_single (hΦ.contMDiffOn_planeBand h)
      (fun p hp => hΦ.injective_mfderivWithin_planeBand h hp) (fun p hp q hq e => ?_) hbd
    have eΦ : Φ (g p) = Φ (g q) := congrArg Prod.fst e
    have ez : z p = z q := congrArg Prod.snd e
    by_cases hp' : p.1 = 0 ∨ p.1 = 1
    · exact hends p hp q hq hp' ((hbd q hq).1 (e ▸ (hbd p hp).2 hp')) (by rw [eΦ]) ez
    · have hq' : ¬(q.1 = 0 ∨ q.1 = 1) := fun hq' => hp' ((hbd p hp).1 (e ▸ (hbd q hq).2 hq'))
      rw [not_or] at hp' hq'
      exact h.injOn p hp q hq (hΦ.injOn
        (h.mem p hp (lt_of_le_of_ne hp.1.1 (Ne.symm hp'.1)) (lt_of_le_of_ne hp.1.2 hp'.2))
        (h.mem q hq (lt_of_le_of_ne hq.1.1 (Ne.symm hq'.1)) (lt_of_le_of_ne hq.1.2 hq'.2)) eΦ) ez
  refine ⟨hsys, ?_, ?_, ?_⟩
  · have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    rintro j t (rfl | rfl) s hs
    · simp only [planeBand, h.start s hs, h.start 0 hzero]
      exact ⟨hPX, trivial⟩
    · simp only [planeBand, h.finish s hs, h.finish 0 hzero]
      exact ⟨hQX, trivial⟩
  · rintro j t (rfl | rfl)
    · exact h.strictMonoOn_start
    · exact h.strictMonoOn_finish
  · intro x hx y hy hxb hyb hcomp hxy
    rw [HalfPlaneBand.bandSystemSet_single] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    rw [hends p hp q hq ((hbd p hp).1 hxb) ((hbd q hq).1 hyb) hcomp hxy]

open IsPlaneCoordinates in
/-- **The class of the band is invariant along planar paths.** -/
theorem isPathInvariant_bandClass (hΦ : IsCornerPairChart Φ K P Q) {X : Set S} {L : Type*}
    (ε₁ ε₂ : L) (hPX : Φ P ∈ X) (hQX : Φ Q ∈ X) :
    IsPathInvariant K P Q (connectedComponentIn X (Φ P) = connectedComponentIn X (Φ Q))
      (bandClass Φ X ε₁ ε₂) := by
  refine ⟨fun hg hz => bandClass_congr Φ X ε₁ ε₂ hg hz, fun {G Z} hpath => ?_⟩
  have hρ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand Φ (G u) (Z u)) := fun u hu =>
    hΦ.isTangleParam_planeBand (hpath.band u hu) hPX hQX fun hc => hpath.ends hc u hu
  rw [bandClass, dif_pos (hu 0 ⟨le_rfl, zero_le_one⟩), bandClass,
    dif_pos (hu 1 ⟨zero_le_one, le_rfl⟩)]
  refine congrArg some (Quot.sound ⟨0, 1, fun _ i => i.elim0,
    fun u _ => planeBand Φ (G (Real.smoothTransition u)) (Z (Real.smoothTransition u)),
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => hu _ (hρ u),
    ?_, ?_⟩)
  · have hmap : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2))
        ((univ : Set ℝ) ×ˢ bandRect) (Icc (0 : ℝ) 1 ×ˢ bandRect) := fun p hp => ⟨hρ p.1, hp.2⟩
    have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2)) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact ContMDiffOn.prodMk
      (hΦ.contMDiffOn.comp (hpath.contDiffOn_fst.comp hsm.contDiffOn hmap).contMDiffOn
        fun p hp => mem_of_isPlanarBand (hpath.band _ (hρ p.1)) hp.2)
      (hpath.contDiffOn_snd.comp hsm.contDiffOn hmap).contMDiffOn
  · beta_reduce
    rw [Real.smoothTransition.zero]
    rfl
  · beta_reduce
    rw [Real.smoothTransition.one]
    rfl

/-- **A vertical band over the image of a curve of `K` is a planar band.**  Let `a` be a
boundary tangle with one rectangle which stands vertically over the image of a continuous curve
`c` from `P` to `Q` through `K`.  Then the curve and the height of `a` form a planar band. -/
theorem isPlanarBand_of_lift [IsManifold (𝓡∂ 2) ∞ S] (hΦ : IsCornerPairChart Φ K P Q) {X : Set S}
    {a : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContinuousOn c (Icc 0 1))
    (hcK : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ K) (hc0 : c 0 = P) (hc1 : c 1 = Q)
    (hac : ∀ p ∈ bandRect, (a p).1 = Φ (c p.1)) :
    IsPlanarBand K P Q (fun p => c p.1) (fun p => (a p).2) := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect := ha.1.2.1 0
  have hmemc : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ insert P (insert Q K) := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · exact Or.inl (h0 ▸ hc0)
    rcases ht.2.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl (h1 ▸ hc1))
    · exact mem_insert_of_mem _ (mem_insert_of_mem _ (hcK t ⟨h0, h1⟩))
  have hgs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c p.1) bandRect := by
    intro p hp
    obtain ⟨ψ, hψ, hev⟩ := hΦ.exists_leftInverse _ (hmemc p.1 hp.1)
    have ht : Tendsto (fun q : ℝ × ℝ => c q.1) (𝓝[bandRect] p)
        (𝓝[insert P (insert Q K)] c p.1) :=
      ((hc p.1 hp.1).comp continuous_fst.continuousWithinAt
        fun _ hq => hq.1).tendsto_nhdsWithin fun q hq => hmemc q.1 hq.1
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q => ψ (a q).1) bandRect p := by
      have hψ' : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ (a p).1 := by
        rw [hac p hp]
        exact hψ
      exact hψ'.comp_contMDiffWithinAt p (contMDiffAt_fst.comp_contMDiffWithinAt p (hsm p hp))
    refine (contMDiffWithinAt_iff_contDiffWithinAt.1 h1).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [ht.eventually hev, self_mem_nhdsWithin] with q hq hqr
      rw [hac q hqr, hq]
    · rw [hac p hp, hev.self_of_nhdsWithin (hmemc p.1 hp.1)]
  have hzs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (a p).2) bandRect :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hsm)
  refine ⟨hgs, hzs, fun p hp q hq e1 e2 => ?_, fun p hp v h1 h2 => ?_,
    fun p _ h0 h1 => hcK p.1 ⟨h0, h1⟩, fun s _ => hc0, fun s _ => hc1,
    ha.2.2.1 0 0 (by simp), ha.2.2.1 0 1 (by simp)⟩
  · refine (ha.1.2.2.2.1 0 0 p hp q hq (Prod.ext ?_ e2)).2
    rw [hac p hp, hac q hq]
    exact congrArg Φ e1
  · have hu := HalfPlaneBand.uniqueMDiffOn_bandRect p hp
    have hband : EqOn a (planeBand Φ (fun q => c q.1) fun q => (a q).2) bandRect := fun q hq =>
      Prod.ext (hac q hq) rfl
    have hda : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p v = 0 := by
      rw [hband.eventuallyEq_nhdsWithin.mfderivWithin_eq (hband hp)]
      have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun q : ℝ × ℝ => c q.1) bandRect p :=
        ((contMDiffOn_iff_contDiffOn.2 hgs) p hp).mdifferentiableWithinAt (by simp)
      have hΦd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φ
          (insert P (insert Q K)) (c p.1) :=
        (hΦ.contMDiffOn _ (hmemc p.1 hp.1)).mdifferentiableWithinAt (by simp)
      have hz : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (a q).2) bandRect p :=
        ((contMDiffOn_iff_contDiffOn.2 hzs) p hp).mdifferentiableWithinAt (by simp)
      have hcomp := mfderivWithin_comp p hΦd hg (fun q hq => hmemc q.1 hq.1) hu
      have hΦg := hΦd.comp p hg fun q hq => hmemc q.1 hq.1
      have hprod := (hΦg.hasMFDerivWithinAt.prodMk hz.hasMFDerivWithinAt).mfderivWithin hu
      refine (DFunLike.congr_fun hprod v).trans (Prod.ext ?_ ?_)
      · refine (DFunLike.congr_fun hcomp v).trans ?_
        have hgv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (fun q : ℝ × ℝ => c q.1) bandRect p v = 0 := by
          rw [mfderivWithin_eq_fderivWithin]
          exact h1
        exact (congrArg (fun u => mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φ
          (insert P (insert Q K)) (c p.1) u) hgv).trans (ContinuousLinearMap.map_zero _)
      · change mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) _ bandRect p v = 0
        rw [mfderivWithin_eq_fderivWithin]
        exact h2
    exact ha.1.2.2.1 0 p hp (hda.trans (map_zero _).symm)

/-- No height of the first end of a band with one rectangle is a height of its second end, when
the two ends lie over one component of the end locus. -/
theorem heights_ne {X : Set S} {a : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hcomp : connectedComponentIn X (a (0, 0)).1 = connectedComponentIn X (a (1, 0)).1)
    {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) :
    (a (0, s)).2 ≠ (a (1, s')).2 := by
  intro e
  have m0 : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have m1 : ((1 : ℝ), s') ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hs'⟩
  have hmem : ∀ p ∈ bandRect,
      a p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) := fun p hp => by
    rw [bandSystemSet_fin_zero_one]
    exact ⟨p, hp, rfl⟩
  have e0 : (a (0, s)).1 = (a (0, 0)).1 := (ha.2.1 0 0 (by simp) s hs).2
  have e1 : (a (1, s')).1 = (a (1, 0)).1 := (ha.2.1 0 1 (by simp) s' hs').2
  have h := ha.2.2.2 _ (hmem _ m0) _ (hmem _ m1) ((ha.1.2.2.2.2.1 0 _ m0).2 (Or.inl rfl))
    ((ha.1.2.2.2.2.1 0 _ m1).2 (Or.inr rfl)) (by rw [e0, e1]; exact hcomp) e
  exact zero_ne_one (congrArg Prod.fst (ha.1.2.2.2.1 0 0 _ m0 _ m1 h).2)

open IsPlaneCoordinates in
/-- The class of the band with the lifted curve and the height of a tangle is the class of that
tangle. -/
theorem bandClass_of_lift {X : Set S} {L : Type*} {a : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hac : ∀ p ∈ bandRect, (a p).1 = Φ (c p.1)) (ε₁ ε₂ : L) :
    bandClass Φ X ε₁ ε₂ (fun p => c p.1) (fun p => (a p).2) =
      some (Quot.mk _ (arcTangle ha ε₁ ε₂)) := by
  have hband : EqOn a (planeBand Φ (fun q => c q.1) fun q => (a q).2) bandRect := fun q hq =>
    Prod.ext (hac q hq) rfl
  have h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand Φ (fun q => c q.1) fun q => (a q).2) :=
    ha.congr_arcs fun _ p hp => (hband hp).symm
  rw [bandClass, dif_pos h]
  exact congrArg some (congrArg (Quot.mk _) (arcTangle_congr h ha hband.symm ε₁ ε₂))

/-- **Vertical arcs over images of arcs of `K` from `P` to `Q` are classified by the order of
their ends.**  Let `a` and `a'` be boundary tangles with one rectangle which stand vertically
over the images of embedded curves `c`, `c'` from `P` to `Q` through `K`, and let their ends be
in the same order of heights when the images of `P` and `Q` lie in one component of the end
locus.  If some arc `β` of `K` leaves `P` and reaches `Q` transversally to supporting lines, the
two tangles are isotopic. -/
theorem class_eq_of_lift [IsManifold (𝓡∂ 2) ∞ S] (hΦ : IsCornerPairChart Φ K P Q)
    (hK : IsOpen K) (hKc : Convex ℝ K) {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hβ : IsArc K P Q β)
    {e₀ e₁ : EuclideanSpace ℝ (Fin 2)}
    (he₀ : ∀ x ∈ K, 0 ≤ ⟪e₀, x - P⟫_ℝ) (he₀Q : 0 ≤ ⟪e₀, Q - P⟫_ℝ)
    (he₁ : ∀ x ∈ K, 0 ≤ ⟪e₁, x - Q⟫_ℝ) (he₁P : 0 ≤ ⟪e₁, P - Q⟫_ℝ)
    (hβ₀ : 0 < ⟪e₀, derivWithin β (Icc 0 1) 0⟫_ℝ) (hβ₁ : ⟪e₁, derivWithin β (Icc 0 1) 1⟫_ℝ < 0)
    {X : Set S} {L : Type*} {a a' : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (ha' : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    {c c' : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContinuousOn c (Icc 0 1))
    (hc' : ContinuousOn c' (Icc 0 1)) (hcK : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ K)
    (hcK' : ∀ t ∈ Ioo (0 : ℝ) 1, c' t ∈ K) (hc0 : c 0 = P) (hc0' : c' 0 = P) (hc1 : c 1 = Q)
    (hc1' : c' 1 = Q) (hci : InjOn c (Ioo 0 1)) (hci' : InjOn c' (Ioo 0 1))
    (hac : ∀ p ∈ bandRect, (a p).1 = Φ (c p.1)) (hac' : ∀ p ∈ bandRect, (a' p).1 = Φ (c' p.1))
    (hord : connectedComponentIn X (Φ P) = connectedComponentIn X (Φ Q) →
      0 < ((a (0, 0)).2 - (a (1, 0)).2) * ((a' (0, 0)).2 - (a' (1, 0)).2)) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle ha ε₁ ε₂) : StatedTangle.Class (𝓡∂ 2) X L) =
      Quot.mk _ (arcTangle ha' ε₁ ε₂) := by
  have m0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have m1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
  have hends : ∀ {b : ℝ × ℝ → S × ℝ} {d : ℝ → EuclideanSpace ℝ (Fin 2)},
      (∀ p ∈ bandRect, (b p).1 = Φ (d p.1)) → d 0 = P → d 1 = Q →
      (b (0, 0)).1 = Φ P ∧ (b (1, 0)).1 = Φ Q := fun hbd h0 h1 =>
    ⟨by rw [hbd _ m0, h0], by rw [hbd _ m1, h1]⟩
  have hinjOn : ∀ {d : ℝ → EuclideanSpace ℝ (Fin 2)}, InjOn d (Ioo 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, d t ∈ K) → d 0 = P → d 1 = Q → InjOn d (Icc 0 1) := by
    intro d hd hdK h0 h1 t ht t' ht' e
    have hPQ : P ≠ Q := fun h => zero_ne_one (hβ.injOn ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ (by rw [hβ.start, hβ.finish, h]))
    have key : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x = 0 ∨ x = 1 ∨ x ∈ Ioo (0 : ℝ) 1 := fun hx => by
      rcases hx.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      rcases hx.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    rcases key ht with rfl | rfl | hti <;> rcases key ht' with rfl | rfl | hti'
    · rfl
    · exact absurd (h0.symm.trans (e.trans h1)) hPQ
    · exact absurd (hdK _ hti') (by rw [← e, h0]; exact hΦ.notMem_left)
    · exact absurd (h0.symm.trans (e.symm.trans h1)) hPQ
    · rfl
    · exact absurd (hdK _ hti') (by rw [← e, h1]; exact hΦ.notMem_right)
    · exact absurd (hdK _ hti) (by rw [e, h0]; exact hΦ.notMem_left)
    · exact absurd (hdK _ hti) (by rw [e, h1]; exact hΦ.notMem_right)
    · exact hd hti hti' e
  obtain ⟨eP, eQ⟩ := hends hac hc0 hc1
  obtain ⟨eP', eQ'⟩ := hends hac' hc0' hc1'
  have key := (hΦ.isPathInvariant_bandClass ε₁ ε₂
    (eP ▸ (ha.2.1 0 0 (by simp) 0 m0.2).1) (eQ ▸ (ha.2.1 0 1 (by simp) 0 m1.2).1)).eq_of_vertical
    hK hKc hΦ.notMem_left hΦ.notMem_right hβ he₀ he₀Q he₁ he₁P hβ₀ hβ₁
    (hΦ.isPlanarBand_of_lift ha hc hcK hc0 hc1 hac)
    (hΦ.isPlanarBand_of_lift ha' hc' hcK' hc0' hc1' hac')
    (fun _ _ => rfl) (fun _ _ => rfl) (hinjOn hci hcK hc0 hc1) (hinjOn hci' hcK' hc0' hc1')
    (fun hcc _ hs _ hs' => heights_ne ha (by rw [eP, eQ]; exact hcc) hs hs')
    (fun hcc _ hs _ hs' => heights_ne ha' (by rw [eP', eQ']; exact hcc) hs hs') hord
  exact Option.some.inj
    ((bandClass_of_lift ha hac ε₁ ε₂).symm.trans (key.trans (bandClass_of_lift ha' hac' ε₁ ε₂)))

end IsCornerPairChart

end Skein
