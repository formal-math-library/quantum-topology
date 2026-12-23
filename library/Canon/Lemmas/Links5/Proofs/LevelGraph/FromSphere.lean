import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.Drawing
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree

/-!
# Good levels of knots in the three-sphere as good levels in closed manifolds

Surgery on a knot in the three-sphere that gives the three-sphere is a gluing of two closed
manifolds, and good levels of the two knots are good levels of the gluing. A level in the sphere
carries a function that vanishes on it, one in a closed manifold has the coordinate of its collar;
to first order the two are proportional on the level, so transversality and the signs of the
crossings agree. The drawings of the intersection agree as well, with the same labelled graphs.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Links5.LevelGraph

open Canon

/-- Surgery on a knot in the three-sphere that gives the three-sphere, as a gluing of closed
manifolds. -/
def toGluing (S : GordonLuecke.SurgeryPair) : SpherePair.Gluing where
  source := orientedSphereThree
  target := orientedSphereThree
  framing := S.framing
  framing_ne_zero := S.framing_ne_zero
  tube := S.tube
  dualTube := S.dualTube
  tube_isOpenEmbedding := S.seifert.1.isOpenEmbedding
  tube_isLocalDiffeomorph := S.seifert.1.isLocalDiffeomorph
  dualTube_isOpenEmbedding := S.dual_seifert.1.isOpenEmbedding
  dualTube_isLocalDiffeomorph := S.dual_seifert.1.isLocalDiffeomorph
  map := S.map
  isLocalDiffeomorphAt_map _ hp := S.isReciprocalGluing.isLocalDiffeomorphAt hp
  injOn_map := S.injOn_map
  image_map := S.image_map
  map_tube := S.map_tube

section Level

variable {f : Circle × ℂ → SphereThree} (hf : Continuous f) (L : GordonLuecke.SphereLevel f)

/-- A level in the three-sphere as one in a closed manifold, with the same collar. -/
def toLevel : SpherePair.SphereLevel f where
  collar := L.collar
  collar_isOpenEmbedding := L.collar_isOpenEmbedding
  collar_isLocalDiffeomorph := L.collar_isLocalDiffeomorph
  points := L.points
  one_lt_card_points := L.one_lt_card_points hf
  tube_mem_middle_iff z w hw := (L.side_eq_zero_iff _).symm.trans (L.tube_mem_iff z w hw)

/-- The height and the function of a level vanish at the same points. -/
theorem side_toLevel_eq_zero_iff (x : SphereThree) : (toLevel hf L).side x = 0 ↔ L.side x = 0 :=
  ((toLevel hf L).side_eq_zero_iff x).trans (L.side_eq_zero_iff x).symm

/-- In the collar the height and the function of a level have the same sign. -/
theorem side_toLevel_pos_iff {x : SphereThree} (hx : x ∈ range L.collar) :
    0 < (toLevel hf L).side x ↔ 0 < L.side x := by
  obtain ⟨⟨y, t⟩, rfl⟩ := hx
  rw [L.side_collar_pos]
  exact (congrArg (0 < ·) ((toLevel hf L).side_collar (y, t))).to_iff

/-- The signs with which the core crosses a level agree. -/
theorem crossingSign_toLevel (hfd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    {z : Circle} (hz : z ∈ L.points) : (toLevel hf L).crossingSign z = L.crossingSign z := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  obtain ⟨y, hy⟩ := (L.side_eq_zero_iff _).1 ((L.tube_mem_iff _ 0 (by simp)).2 hz)
  have hmem : ∀ᶠ t in 𝓝 a, f (Circle.exp t, 0) ∈ range L.collar :=
    (hf.comp (by fun_prop : Continuous fun t : ℝ => (Circle.exp t, (0 : ℂ)))).continuousAt
      |>.eventually_mem (L.collar_isOpenEmbedding.isOpen_range.mem_nhds ⟨(y, 0), hy⟩)
  -- compare the signs just after the point
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((toLevel hf L).eventually_pos_iff hfd hz rfl).and
    (L.eventually_pos_iff hf hz rfl)).and hmem).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi a)) |>.exists
  have key := (h1 0 (by simp)).symm.trans ((side_toLevel_pos_iff hf L h3).trans (h2 0 (by simp)))
  rw [mul_pos_iff_of_pos_right (sub_pos.2 h4), mul_pos_iff_of_pos_right (sub_pos.2 h4)] at key
  rcases Int.units_eq_one_or ((toLevel hf L).crossingSign (Circle.exp a)) with h | h <;>
    rcases Int.units_eq_one_or (L.crossingSign (Circle.exp a)) with h' | h' <;>
    revert key <;> norm_num [h, h']

/-- On the sphere the function of a level is proportional to the height, to first order. -/
theorem exists_hasMFDerivAt_side {x : SphereThree} (hx : L.side x = 0) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (c : ℝ),
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (toLevel hf L).side x A ∧
        HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) L.side x (c • A) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨y, rfl⟩ := (L.side_eq_zero_iff _).1 hx
  have he := L.collar_isLocalDiffeomorph (y, 0)
  have hh := ((toLevel hf L).contMDiffAt_side (x := L.collar (y, 0)) ⟨_, rfl⟩).mdifferentiableAt hn
  have hs := L.contMDiff_side.mdifferentiableAt (x := L.collar (y, 0)) hn
  have hg : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q => L.side (L.collar q)) (y, 0) :=
    hs.comp _ (he.mdifferentiableAt hn)
  set c := deriv (fun t => L.side (L.collar (y, t))) 0
  refine ⟨_, c, hh.hasMFDerivAt, ?_⟩
  have key : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L.side (L.collar (y, 0)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
      c • (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (toLevel hf L).side (L.collar (y, 0)) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (he.mfderivToContinuousLinearEquiv hn).surjective w
    have h1 := mfderiv_comp_apply (y, (0 : ℝ)) hh (he.mdifferentiableAt hn) v
    rw [show (toLevel hf L).side ∘ L.collar = Prod.snd from funext (toLevel hf L).side_collar,
      mfderiv_snd] at h1
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z => L.side (L.collar (z, 0))) y v.1 = (0 : ℝ) := by
      rw [show (fun z => L.side (L.collar (z, 0))) = fun _ => 0 from
        funext fun z => (L.side_eq_zero_iff _).2 ⟨z, rfl⟩, mfderiv_const]
      rfl
    have h3 (s : ℝ) : fderiv ℝ (fun t => L.side (L.collar (y, t))) 0 s = c * s :=
      (fderiv_eq_smul_deriv s).trans (mul_comm _ _)
    exact (mfderiv_comp_apply (y, (0 : ℝ)) hs (he.mdifferentiableAt hn) v).symm.trans <|
      (mfderiv_prod_eq_add_apply hg).trans <|
      (congrArg₂ (· + ·) h2 ((DFunLike.congr_fun mfderiv_eq_fderiv v.2).trans (h3 v.2))).trans <|
      (zero_add _).trans (congrArg _ h1)
  exact key ▸ hs.hasMFDerivAt

/-- Where the functions of two levels are transverse, so are the heights. -/
theorem surjective_mfderiv_toLevel {g : Circle × ℂ → SphereThree} (hg : Continuous g)
    (Q : GordonLuecke.SphereLevel g) {m : SphereThree → SphereThree} {x : SphereThree}
    (hm : MDifferentiableAt (𝓡 3) (𝓡 3) m x) (hL : L.side x = 0) (hQ : Q.side (m x) = 0)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, Q.side (m y))) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((toLevel hf L).side y, (toLevel hg Q).side (m y))) x) := by
  obtain ⟨A, a, hA, hA'⟩ := exists_hasMFDerivAt_side hf L hL
  obtain ⟨B, b, hB, hB'⟩ := exists_hasMFDerivAt_side hg Q hQ
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) m x
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, Q.side (m y))) x
      ((a • A).prod ((b • B).comp D)) :=
    ⟨hA'.1.prodMk (hB'.comp x hm.hasMFDerivAt).1, hA'.2.prodMk (hB'.comp x hm.hasMFDerivAt).2⟩
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((toLevel hf L).side y, (toLevel hg Q).side (m y))) x (A.prod (B.comp D)) :=
    ⟨hA.1.prodMk (hB.comp x hm.hasMFDerivAt).1, hA.2.prodMk (hB.comp x hm.hasMFDerivAt).2⟩
  rw [h1.mfderiv] at h
  rw [h2.mfderiv]
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := h (1, 0)
    exact zero_ne_one ((zero_mul (A v)).symm.trans (congrArg Prod.fst hv))
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := h (0, 1)
    exact zero_ne_one ((zero_mul (B (D v))).symm.trans (congrArg Prod.snd hv))
  rintro ⟨s, t⟩
  obtain ⟨v, hv⟩ := h (a * s, b * t)
  exact ⟨v, Prod.ext (mul_left_cancel₀ ha (congrArg Prod.fst hv))
    (mul_left_cancel₀ hb (congrArg Prod.snd hv))⟩

/-- An arc that is trivial on a level in a closed manifold is trivial on the one in the
three-sphere. -/
theorem isTrivialArc_of_toLevel {A B : Set SphereThree} {D : ℂ → Sphere2}
    (h : (toLevel hf L).IsTrivialArc A D) (hAB : A ⊆ B) :
    L.IsTrivialArc B fun w => L.collar (D w, 0) where
  continuousOn := L.collar_isOpenEmbedding.continuous.comp_continuousOn
    (h.continuousOn.prodMk continuousOn_const)
  injOn _ hw _ hw' e := h.injOn hw hw' (congrArg Prod.fst (L.collar_isOpenEmbedding.injective e))
  side_eq_zero w _ := (L.side_eq_zero_iff _).2 ⟨D w, rfl⟩
  mem_tube_iff := h.mem_tube_iff
  upper w hw hw' := hAB (h.upper w hw hw')

end Level

variable {S : GordonLuecke.SurgeryPair} (L : S.GoodLevels)

/-- Good levels of two knots in the three-sphere as good levels in closed manifolds. -/
def toGoodLevels : (toGluing S).GoodLevels where
  level := toLevel S.seifert.1.isOpenEmbedding.continuous L.level
  dualLevel := toLevel S.dual_seifert.1.isOpenEmbedding.continuous L.dualLevel
  transverse x hx h h' :=
    have h0 := (side_toLevel_eq_zero_iff _ L.level x).1 h
    have h1 := (side_toLevel_eq_zero_iff _ L.dualLevel (S.map x)).1 h'
    surjective_mfderiv_toLevel _ L.level _ L.dualLevel
      ((S.isReciprocalGluing.isLocalDiffeomorphAt hx).mdifferentiableAt (by simp)) h0 h1
      (L.transverse x hx h0 h1)
  no_trivialArc _ hD := L.no_trivialArc _ <| isTrivialArc_of_toLevel _ L.level hD fun x hx =>
    ⟨hx.1, (side_toLevel_eq_zero_iff _ L.dualLevel (S.map x)).1 hx.2⟩
  no_dual_trivialArc _ hD := L.no_dual_trivialArc _ <| isTrivialArc_of_toLevel _ L.dualLevel hD <|
    image_mono fun x hx => ⟨hx.1, (side_toLevel_eq_zero_iff _ L.level x).1 hx.2⟩

/-- The traces of the dual level on the level of the knot agree. -/
theorem knotZeros_toGoodLevels : (toGoodLevels L).knotZeros = L.knotZeros :=
  Set.ext fun _ => and_congr_right fun _ =>
    side_toLevel_eq_zero_iff S.dual_seifert.1.isOpenEmbedding.continuous L.dualLevel _

/-- The traces of the level of the knot on the dual level agree. -/
theorem dualZeros_toGoodLevels : (toGoodLevels L).dualZeros = L.dualZeros :=
  Set.ext fun _ => exists_congr fun x => and_congr_right fun _ => and_congr_left fun _ =>
    side_toLevel_eq_zero_iff S.seifert.1.isOpenEmbedding.continuous L.level x

variable {L} (D : L.Drawing)

/-- Drawings of the intersection of good levels in the three-sphere are drawings of that of the
good levels in closed manifolds. -/
def toDrawing : (toGoodLevels L).Drawing where
  knotAngle := D.knotAngle
  knot_lift := D.knot_lift
  dualAngle := D.dualAngle
  dual_lift := D.dual_lift
  knotSide := D.knotSide
  dualSide := D.dualSide
  knotSide_eq_iff l l' := by
    have h (j : ℤ) := crossingSign_toLevel S.seifert.1.isOpenEmbedding.continuous L.level
      S.seifert.1.isLocalDiffeomorph (D.knot_lift.mem j)
    exact (D.knotSide_eq_iff l l').trans (by rw [← h, ← h]; rfl)
  dualSide_eq_iff i i' := by
    have h (j : ℤ) := crossingSign_toLevel S.dual_seifert.1.isOpenEmbedding.continuous L.dualLevel
      S.dual_seifert.1.isLocalDiffeomorph (D.dual_lift.mem j)
    exact (D.dualSide_eq_iff i i').trans (by rw [← h, ← h]; rfl)
  knotDraw := D.knotDraw
  dualDraw := D.dualDraw
  collar_knotDraw := D.collar_knotDraw
  collar_dualDraw := D.collar_dualDraw
  base_knotDraw := D.base_knotDraw
  base_dualDraw := D.base_dualDraw
  point_knotDraw := D.point_knotDraw
  point_dualDraw := D.point_dualDraw
  rotation_knotDraw := D.rotation_knotDraw
  rotation_dualDraw := D.rotation_dualDraw
  flip_pairing := D.flip_pairing
  parity := D.parity
  arc_notMem := D.arc_notMem
  map_arc := D.map_arc
  isClosed_knotCircles := by
    rw [knotZeros_toGoodLevels]
    exact D.isClosed_knotCircles
  isClosed_dualCircles := by
    rw [dualZeros_toGoodLevels]
    exact D.isClosed_dualCircles

/-- The labelled graphs on the dual level agree. -/
theorem dualMap_toDrawing : (toDrawing D).dualMap = D.dualMap := rfl

/-- The labelled graphs on the level of the knot agree. -/
theorem knotMap_toDrawing : (toDrawing D).knotMap = D.knotMap := rfl

end Links5.LevelGraph

end
