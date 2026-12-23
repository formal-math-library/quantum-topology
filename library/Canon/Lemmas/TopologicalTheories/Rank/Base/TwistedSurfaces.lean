/-
The surfaces of a solution from a band with twice twisted framing.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.GraphTorusDual
import Canon.Lemmas.TopologicalTheories.Rank.Base.InversionTube
import Canon.Lemmas.TopologicalTheories.Rank.Base.SolidRotation
import Canon.Lemmas.Knot.HalfSolvable.Slice.Surfaces
import Canon.Lemmas.TopologicalTheories.Rank.Base.GluedSurface

/-!
# A surface of genus at least one and its dual torus in `B⁴ ∪ (H × S¹)`

Let `B⁴` and `H × S¹`, for the solid torus `H`, be glued along a band `carrier × [-1, 1]` on the
sphere, and let a knot have a tube that is, in the band, the turned meridian times an interval, with
parallels that link twice.  Read in `H × S¹ = D² × S¹ × S¹`, the meridian disc and the torus over
the centre meet once; resolved, the point gives a punctured torus whose boundary has, in the tube, a
framing that links zero times.  With a pushed Seifert surface it gives a closed framed surface,
which meets the torus over `1/2` once, transversely.

## Main results

* `FarTopology.Rank.Base.exists_surfaces_of_twisted_tube`: the two surfaces.
-/

open Set Metric Topology Function
open Surface.StandardSolid
open Knot.CappedTube (Sphere₃)
open Knot.SliceBoundary (arcPoint isOpenEmbedding_arcPoint)
open Knot.BentPush (shrink)
open Knot (Link Tube linkingIntegral curveLinkingNumber stereoInv IsSeifertSurface)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

/-- The solid times the circle as the disc times the torus. -/
def torusSolid : closedBall (0 : ℂ) 1 × (Circle × Circle) ≃ₜ
    Manifold3.smoothHandlebody 1 × Circle :=
  (Homeomorph.prodAssoc _ _ _).symm.trans (solidHomeomorph.prodCongr (Homeomorph.refl Circle))

/-- The identification regroups a point of the disc and the two circles. -/
theorem torusSolid_apply (u : closedBall (0 : ℂ) 1) (x : Circle × Circle) :
    torusSolid (u, x) = (solidHomeomorph (u, x.1), x.2) := rfl

/-- Small turns and the arc make a chart of the torus. -/
theorem isOpenEmbedding_torusChart (L : ℂ ≃ₗᵢ[ℝ] ℂ) {w : ℝ → ℝ} (hw : IsOpenEmbedding w)
    (hwb : ∀ x, |w x| < 1 / 4) {s : ℝ → Ioo (-1 : ℝ) 1} (hs : IsOpenEmbedding s) :
    IsOpenEmbedding fun ζ : ℂ => (Circle.exp (w (L ζ).re), arcPoint (s (L ζ).im)) := by
  have hexp : IsOpenEmbedding fun x => Circle.exp (w x) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (Circle.exp.continuous.comp hw.continuous) (fun x y h => ?_)
      (isLocalHomeomorph_circleExp.isOpenMap.comp hw.isOpenMap)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hx := abs_lt.1 (hwb x)
    have hy := abs_lt.1 (hwb y)
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 h'
        nlinarith [Real.pi_gt_three]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h'
        nlinarith [Real.pi_gt_three]
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact hw.injective hm
  exact ((hexp.prodMap (isOpenEmbedding_arcPoint.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp hs))).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding).comp L.toHomeomorph.isOpenEmbedding

/-- **The surfaces from a tube with twice linked parallels.**  A pushed Seifert surface and the
resolved point make a framed surface; it meets the torus over `1/2` once, transversely. -/
theorem exists_surfaces_of_twisted_tube {L₀ : Link (𝓡 3) Sphere₃ 1} {T : Tube L₀}
    (β : C(Surface.StandardCut.carrier 1 × ℝ, T.exterior)) {W : Type*} [TopologicalSpace W]
    [T2Space W] {j : (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) → W} (hj : IsClosedEmbedding j)
    {j₂ : Manifold3.smoothHandlebody 1 × Circle → W} (hj₂ : IsClosedEmbedding j₂)
    (hcov : range j ∪ range j₂ = univ)
    (hmeet : ∀ x y, j x = j₂ y →
      ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 ∧ (y.1 : EuclideanSpace ℝ (Fin 3)) ∈ Surface.standard 1)
    (hglue : ∀ (a : Surface.StandardCut.carrier 1) (s : ℝ), |s| ≤ 1 →
      j ⟨(β (a, s)).1, sphere_subset_closedBall (β (a, s)).1.2⟩ =
        j₂ (⟨a, Surface.StandardSolid.standard_subset_solid 1 a.2.1⟩, arcPoint s))
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (Tk : Tube K)
    (hlk : (curveLinkingNumber (K 0) fun t => Tk 0 (t, 1)).natAbs = 2)
    {w : ℝ → ℝ} (hw : IsOpenEmbedding w) (hwb : ∀ x, |w x| < 1 / 4)
    {s : ℝ → Ioo (-1 : ℝ) 1} (hs : IsOpenEmbedding s)
    (htube : ∀ t (z : ℂ), stereoInv (Tk 0 (t, z)) = (β (⟨rotate (Circle.exp (w z.re))
      (meridianPoint 0 t 0), rotate_meridianPoint_mem t (hwb z.re).le⟩, s z.im)).1) :
    ∃ F : Fin 1 ⊕ Fin 1 → Set W,
      (∀ s, TopManifold.IsFramedDerivedSurface (TopManifold.surfaceDepth 0 s) (F s)) ∧
        TopManifold.MeetInPairs F := by
  obtain ⟨L, K', T', hT', hpar⟩ := exists_inversion_tube Tk hlk
  let ι : ℂ → Circle × Circle := fun ζ => (Circle.exp (w (L ζ).re), arcPoint (s (L ζ).im))
  have hι : IsOpenEmbedding ι := isOpenEmbedding_torusChart L hw hwb hs
  let hX := Surface.torusHomeomorphStandard
  obtain ⟨c, hc, -, -, S, hS, Γ, hΓo, hΓn, hΓb, -⟩ :=
    Knot.exists_disjoint_pushes_of_unlinked (g := 1) (fun _ => K') (fun _ => T')
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hpar)
      (fun i j hij => absurd (Subsingleton.elim i j) hij.ne) 1 one_pos
  obtain ⟨g, hType⟩ := (hS 0).2.1.1
  -- the boundary circle of the pushed surface
  have hcar : ∀ x, x ∈ K'.carrier ↔ ∃ t, K' 0 t = x := fun x => by simp [Link.carrier]
  let a : Circle → ↥(S 0) := fun z => ⟨T' 0 (Complex.arg (z : ℂ), 0),
    (hS 0).2.2 ((hcar _).2 ⟨_, (T'.core 0 (Complex.arg (z : ℂ))).symm⟩)⟩
  have hac : Continuous a :=
    (T'.isOpenEmbedding_apply_arg.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  have hai : Injective a := fun z z' e => congrArg Prod.fst (T'.isOpenEmbedding_apply_arg.injective
    (a₁ := (z, (0 : ℂ))) (a₂ := (z', (0 : ℂ))) (congrArg Subtype.val e))
  have hacar : ∀ z, (a z : EuclideanSpace ℝ (Fin 3)) ∈ K'.carrier := fun z =>
    (hcar _).2 ⟨_, (T'.core 0 (Complex.arg (z : ℂ))).symm⟩
  have harange : ∀ p : ↥(S 0), (p : EuclideanSpace ℝ (Fin 3)) ∈ K'.carrier → p ∈ range a :=
      fun p hp => by
    rw [← T'.image_apply_arg_core] at hp
    obtain ⟨⟨z, v⟩, hv, hzv⟩ := hp
    refine ⟨z, Subtype.ext ?_⟩
    rw [← hzv, show v = 0 from hv]
  have hab : ∀ z, ¬ Surface.IsPlanarAt (a z) := fun z =>
    Knot.IsSurfaceWithEdgeAt.not_isPlanarAt ((hS 0).2.1.2.2 _ (hacar z)) (hacar z)
  -- the parameters of the tubes
  let e₂ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  let q : EuclideanSpace ℝ (Fin 2) → ℂ := fun v =>
    Complex.equivRealProdCLM.symm (shrink c (e₂ v).1, shrink c (e₂ v).2)
  have hq : IsOpenEmbedding q :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
      (((Knot.BentPush.isOpenEmbedding_shrink hc).prodMap
        (Knot.BentPush.isOpenEmbedding_shrink hc)).comp e₂.isOpenEmbedding)
  have hq0 : q 0 = 0 := by
    simp [q, e₂, EuclideanSpace.equiv, Knot.BentPush.shrink, Knot.BentPush.coe_squash]
  -- the two tubes
  let ΓA : ↥(S 0) × EuclideanSpace ℝ (Fin 2) → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => Γ 0 (p.1, e₂ p.2)
  have hΓA : IsOpenEmbedding ΓA :=
    (hΓo 0).comp ((Homeomorph.refl _).prodCongr e₂).isOpenEmbedding
  let ΓB : ↥(ι '' ball 0 1)ᶜ × EuclideanSpace ℝ (Fin 2) →
      closedBall (0 : ℂ) 1 × (Circle × Circle) :=
    fun p => graphTube hι (p.1, q p.2)
  have hΓB : IsOpenEmbedding ΓB :=
    (isOpenEmbedding_graphTube hι).comp (IsOpenEmbedding.id.prodMap hq)
  have hk : IsClosedEmbedding (j₂ ∘ torusSolid) := hj₂.comp torusSolid.isClosedEmbedding
  have hcov' : range j ∪ range (j₂ ∘ torusSolid) = univ := by
    rwa [torusSolid.surjective.range_comp]
  -- on the circle the tubes agree
  have hag : ∀ z v, j (ΓA (a z, v)) = (j₂ ∘ torusSolid) (ΓB (edgePoint hι z, v)) := fun z v => by
    have hΓeq : (ΓA (a z, v) : EuclideanSpace ℝ (Fin 4)) =
        stereoInv (T' 0 (Complex.arg (z : ℂ), q v)) := by
      rw [show q v = ((shrink c (e₂ v).1 : ℝ) : ℂ) + ((shrink c (e₂ v).2 : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [q]]
      simp only [Knot.BentPush.shrink, Knot.BentPush.coe_squash]
      exact hΓb 0 (a z, e₂ v) _ (T'.core 0 (Complex.arg (z : ℂ)))
    set η := L ((z : ℂ) - halfBall (q v))⁻¹ with hη
    have hTη : T' 0 (Complex.arg (z : ℂ), q v) = Tk 0 (Complex.arg (z : ℂ), η) := by
      rw [hT', Circle.exp_arg]
    obtain ⟨h1, h2⟩ := graphTube_edgePoint hι z (q v)
    set A : Surface.StandardCut.carrier 1 := ⟨rotate (Circle.exp (w η.re))
      (meridianPoint 0 (Complex.arg (z : ℂ)) 0), rotate_meridianPoint_mem _ (hwb η.re).le⟩
    have hball : ΓA (a z, v) = (⟨(β (A, (s η.im : ℝ))).1,
        sphere_subset_closedBall (β (A, _)).1.2⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Subtype.ext (by rw [hΓeq, hTη, htube])
    rw [hball, hglue A _ (abs_lt.2 (s η.im).2).le, comp_apply,
      show ΓB (edgePoint hι z, v) = (⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩,
        ι ((z : ℂ) - halfBall (q v))⁻¹) from Prod.ext (Subtype.ext h1) h2, torusSolid_apply]
    refine congrArg j₂ (Prod.ext (Subtype.ext ?_) rfl)
    show rotate (Circle.exp (w η.re)) (meridianPoint 0 (Complex.arg (z : ℂ)) 0) =
      rotate (Circle.exp (w η.re)) (discPoint 0 0 (z : ℂ))
    rw [meridianPoint, Circle.exp_arg]
  have mA : ∀ p v, j (ΓA (p, v)) ∈ range (j₂ ∘ torusSolid) → p ∈ range a := fun p v hv => by
    obtain ⟨y, hy⟩ := hv
    exact harange p ((hΓn 0 (p, e₂ v)).1 (hmeet _ _ hy.symm).1)
  have hnorm : ∀ y, (j₂ ∘ torusSolid) y ∈ range j → ‖(y.1 : ℂ)‖ = 1 := fun y hy => by
    obtain ⟨x, hx⟩ := hy
    exact (solidHomeomorph_mem_standard_iff (y.1, y.2.1)).1 (hmeet x _ hx).2
  have mB : ∀ p v, (j₂ ∘ torusSolid) (ΓB (p, v)) ∈ range j → p ∈ range (edgePoint hι) :=
    fun p v hv => mem_range_edgePoint_of_norm hι (p, q v) (hnorm _ hv)
  -- the surface and the torus
  have hsurf := isFramedDerivedSurface_zero_glued hj hk hcov' hType
    (isOfType_compl_chartBall hι hX).1 hac hai hab (not_isPlanarAt_edgePoint hι hX) hΓA hΓB hag
    mA mB
  set F₁ : Set W := (range fun p => j (ΓA (p, 0))) ∪
    range fun p => (j₂ ∘ torusSolid) (ΓB (p, 0)) with hF₁
  have hU : IsOpenEmbedding ((openSolid (Circle × Circle)).domRestrict (j₂ ∘ torusSolid)) := by
    refine ⟨hk.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    have e : range ((openSolid (Circle × Circle)).domRestrict (j₂ ∘ torusSolid)) =
        (range j ∪ (j₂ ∘ torusSolid) '' (openSolid (Circle × Circle))ᶜ)ᶜ := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩ (hy | ⟨x', hx', e⟩)
        · exact (hnorm x hy).not_lt hx
        · exact hx' (hk.injective e ▸ hx)
      · intro hy
        rcases hcov'.symm.subset (mem_univ y) with h | ⟨x, rfl⟩
        · exact absurd (Or.inl h) hy
        · exact ⟨⟨x, by_contra fun hx => hy (Or.inr ⟨x, hx, rfl⟩)⟩, rfl⟩
    rw [e]
    exact (hj.isClosed_range.union
      (hk.isClosedMap _ isOpen_openSolid.isClosed_compl)).isOpen_compl
  have hopen : IsOpen ((j₂ ∘ torusSolid) '' openSolid (Circle × Circle)) := by
    rw [← range_domRestrict (j₂ ∘ torusSolid) (openSolid (Circle × Circle))]
    exact hU.isOpen_range
  let G : C(closedBall (0 : ℂ) 1 × (Circle × Circle), W) := ⟨j₂ ∘ torusSolid, hk.continuous⟩
  refine ⟨Sum.elim (fun _ => F₁) fun _ => G '' dualTorus (Circle × Circle), ?_, fun _ => ?_, ?_⟩
  · rintro (i | i)
    · exact hsurf
    · exact (isFramedDerivedSurface_dualTorus hX).image G isOpen_openSolid
        dualTorus_subset_openSolid hU
  · refine ((meetOnceTransversely_graphTube hι).image G isOpen_openSolid inter_subset_right
      dualTorus_subset_openSolid hU).congr_open hopen ?_ ?_ ?_ rfl
    · exact inter_subset_right.trans (image_mono dualTorus_subset_openSolid)
    · exact inter_subset_right.trans (image_mono dualTorus_subset_openSolid)
    · have hz : ∀ p, ΓB (p, 0) = graphTube hι (p, 0) := fun p => by
        show graphTube hι (p, q 0) = _
        rw [hq0]
      ext y
      constructor
      · rintro ⟨⟨p, hp⟩ | ⟨p, hp⟩, x, hx, rfl⟩
        · exact absurd hx fun h => (hnorm x ⟨_, hp⟩).not_lt h
        · obtain rfl := hk.injective hp
          exact ⟨⟨_, ⟨⟨p, (hz p).symm⟩, hx⟩, rfl⟩, _, hx, rfl⟩
      · rintro ⟨⟨x, ⟨⟨p, rfl⟩, hx⟩, rfl⟩, hy⟩
        exact ⟨Or.inr ⟨p, congrArg G (hz p)⟩, hy⟩
  · intro x y hne hsw
    rcases x with i | i <;> rcases y with i' | i' <;> obtain rfl := Subsingleton.elim i i'
    exacts [absurd rfl hne, absurd rfl hsw, absurd rfl hsw, absurd rfl hne]

end FarTopology.Rank.Base

end
