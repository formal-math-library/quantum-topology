/-
An arc of the annulus that winds three times round, with its five crossings.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.Homeomorph
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.SnakeGraph.Crossing
import Canon.MarkedSurface.TaggedArc.Witnesses.Annulus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# A winding arc of the annulus

In the annulus cut by its two arcs into two triangles, the twist by three turns carries the arc
`1` to an arc whose lift to the strip is the segment from `(0, 0)` to `(3, 1)`. It meets the
lifts of the two arcs five times, alternately, so it crosses each of them more than once.

* `MarkedSurface.WindingArc.follows`: the arc runs through the six triangles.
* `MarkedSurface.WindingArc.five_le`: no representative has fewer crossings, since a lift through
  at most five triangles climbs by less than three turns.
* `MarkedSurface.WindingArc.isCrossingSequence`: so the five crossings are a crossing sequence.
* `MarkedSurface.WindingArc.label_eq`: any five crossings are on the arcs `0` and `1` in turn.
-/

open Set Manifold Surface Surface.CutExamples Skein.AnnulusTriangles
open scoped Manifold Real

noncomputable section

namespace MarkedSurface.WindingArc

open AnnulusModel

/-! ### The arc -/

/-- The angle of a point of the annulus. -/
def angle (p : Annulus) : Circle :=
  ((ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm p).1

/-- The angle is continuous. -/
theorem continuous_angle : Continuous angle :=
  continuous_fst.comp (ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).symm.continuous

/-- The angle of the point under `q`. -/
theorem angle_point (q : EuclideanSpace ℝ (Fin 2)) :
    angle (point q) = Circle.exp (2 * π * q 0) := by
  simp [angle, point]

/-- The covering map of the strip is continuous on the plane. -/
theorem continuous_point : Continuous point :=
  (ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).continuous.comp
    ((Circle.exp.continuous.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop)))

/-- Three turns, growing with the height. -/
def turn (t : Icc (0 : ℝ) 1) : Circle :=
  Circle.exp (2 * π * (3 * (t : ℝ)))

/-- The twist of the product by three turns. -/
def productTwist : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 where
  toFun p := (p.1 * turn p.2, p.2)
  invFun p := (p.1 * (turn p.2)⁻¹, p.2)
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  continuous_toFun := by unfold turn; fun_prop
  continuous_invFun := by unfold turn; fun_prop

/-- The twist of the annulus by three turns. -/
def twist : Annulus ≃ₜ Annulus :=
  ((ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).symm.trans productTwist).trans
    (ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _)

/-- The twist shears the strip. -/
theorem twist_point {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) :
    twist (point q) = point !₂[q 0 + 3 * q 1, q 1] := by
  have e : (ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).symm (point q) =
      (Circle.exp (2 * π * q 0), projIcc 0 1 zero_le_one (q 1)) :=
    (ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm_apply_apply _
  simp only [twist, Homeomorph.trans_apply, e]
  refine congrArg (ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _) (Prod.ext ?_ ?_)
  · simp [productTwist, turn, projIcc_of_mem zero_le_one hq, ← Circle.exp_add, mul_add]
  · simp [productTwist]

/-- A whole number of turns changes no point. -/
theorem point_add_intCast (u v : ℝ) (m : ℤ) : point !₂[u + m, v] = point !₂[u, v] := by
  simp only [point]
  refine congrArg _ (Prod.ext (Circle.exp_eq_exp.2 ⟨m, ?_⟩) (by simp))
  simp
  ring

/-- The twist fixes the two marks. -/
theorem twist_marks : twist lowMark = lowMark ∧ twist highMark = highMark := by
  constructor
  · rw [lowMark, twist_point (by simp [strip])]
    simp
  · rw [highMark, twist_point (by simp [strip])]
    simpa using point_add_intCast 0 1 3

/-- The twist maps the marks onto themselves. -/
theorem image_twist_marked : twist '' (marked : Set Annulus) = marked := by
  rw [coe_marked, image_pair, twist_marks.1, twist_marks.2]

/-- The arc winding three times round from the lower mark to the upper one. -/
def arc : Arc (𝓡∂ 2) marked :=
  Arc.mk (twist '' chord 1) (IsSimpleArcCurve.image image_twist_marked (isSimpleArcCurve_chord 1))

/-- The segment from `(0, 0)` to `(3, 1)` in the strip, pushed to the annulus. -/
def curve (s : ℝ) : Annulus :=
  point !₂[3 * s, s]

/-- The segment is continuous. -/
theorem continuous_curve : Continuous curve := by
  refine continuous_point.comp ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
    (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

/-- The twisted arc is the image of the segment. -/
theorem twist_path (t : unitInterval) : twist (AnnulusModel.path 1 t) = curve t := by
  rw [AnnulusModel.path, twist_point (armPoint_mem 1 t)]
  simp [armPoint, curve]

/-- The segment represents the arc. -/
theorem image_curve : curve '' Icc 0 1 = twist '' chord 1 := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨⟨s, hs⟩, rfl⟩, twist_path _⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, t.2, (twist_path t).symm⟩

/-- The segment has no double point. -/
theorem injOn_curve : InjOn curve (Icc 0 1) := by
  intro a ha b hb h
  have h' := congrArg annulusHeight h
  rwa [curve, curve, annulusHeight_point (by simpa [strip] using ha),
    annulusHeight_point (by simpa [strip] using hb)] at h'

/-! ### The five crossings -/

/-- The six triangles, alternately the lower and the upper one, and the five crossings,
alternately of the arcs `0` and `1`. -/
def path : CrossingPath realisation.triangulation.side 5 where
  exists_triangulation := realisation.triangulation.exists_side_eq
  face := (![0, 1, 0, 1, 0, 1] : Fin 6 → Fin 2)
  exit := ![1, 0, 1, 0, 1]
  entry := ![2, 2, 2, 2, 2]
  label := ![0, 1, 0, 1, 0]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' _ := by fin_cases j <;> fin_cases j' <;> decide

/-- The times of the crossings. -/
def times : Fin 7 → ℝ :=
  ![0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1]

/-- The six pieces of the segment in barycentric coordinates. -/
def lift : Fin 6 → ℝ → Fin 3 → ℝ :=
  ![fun s => ![1 - 4 * s, 3 * s, s], fun s => ![1 - s, 4 * s - 1, 1 - 3 * s],
    fun s => ![2 - 4 * s, 3 * s - 1, s], fun s => ![1 - s, 4 * s - 2, 2 - 3 * s],
    fun s => ![3 - 4 * s, 3 * s - 2, s], fun s => ![1 - s, 4 * s - 3, 3 - 3 * s]]

/-- The winding arc runs along the path. -/
theorem follows : path.Follows arc := by
  refine ⟨curve, times, lift, ⟨continuous_curve.continuousOn, ?_, rfl, rfl, fun j => ?_,
    fun j s hs => ?_, fun j => ?_⟩, ?_, injOn_curve.mono Ico_subset_Icc_self,
    injOn_curve.mono Ioc_subset_Icc_self, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [times, Matrix.cons_val_two]
  · refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases j <;> fin_cases i <;> simp [lift] <;> fun_prop
  · obtain ⟨hs0, hs1⟩ : times j.castSucc < s ∧ s < times j.succ := hs
    have hpos : ∀ i, 0 < lift j s i := fun i => by
      fin_cases j <;> fin_cases i <;> norm_num [times, Matrix.cons_val_two] at hs0 hs1 <;> simp [lift] <;> linarith
    have hx : lift j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, by fin_cases j <;> simp [lift] <;> ring, fun i h => by
        have h0 := hpos 0
        have h1 := hpos 1
        have h2 := hpos 2
        have hsum : lift j s 0 + lift j s 1 + lift j s 2 = 1 := by
          fin_cases j <;> simp [lift] <;> ring
        fin_cases i <;> simp at h <;> linarith⟩
    refine ⟨hx, hpos, ?_⟩
    show point (squarePoint ((![0, 1, 0, 1, 0, 1] : Fin 6 → Fin 2) j) (lift j s)) = _
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        3 * s = squarePoint ((![0, 1, 0, 1, 0, 1] : Fin 6 → Fin 2) j) (lift j s) 0 + m := by
      refine ⟨(![0, 0, 1, 1, 2, 2] : Fin 6 → ℤ) j, ?_⟩
      fin_cases j <;> simp [squarePoint, lift] <;> ring
    rw [curve, hm, point_add_intCast]
    congr 1
    ext i
    fin_cases j <;> fin_cases i <;> simp [squarePoint, lift] <;> ring
  · fin_cases j <;> simp [CrossingPath.OnSide, path, lift, times,
      show (2 + 2 : Fin 3) = 1 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
      show (1 + 2 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl] <;> norm_num
  · rw [image_curve]
    exact ⟨IsSimpleArcCurve.image image_twist_marked (isSimpleArcCurve_chord 1), rfl⟩
  · rw [← Finset.mem_coe, coe_marked]
    exact Or.inl (by simp [curve, lowMark])
  · rw [← Finset.mem_coe, coe_marked]
    exact Or.inr (by simpa [curve, highMark] using point_add_intCast 0 1 3)

/-! ### Every representative turns three times -/

/-- The curve `C` joins the lower mark to the upper one, turning three times. -/
def TurnsThrice (C : Set Annulus) : Prop :=
  ∃ w : C(unitInterval, Annulus), Function.Injective w ∧ range w = C ∧ w 0 = lowMark ∧
    w 1 = highMark ∧ ∃ θ : C(unitInterval, ℝ),
      (∀ s, Circle.exp (θ s) = angle (w s)) ∧ θ 1 - θ 0 = 2 * π * 3

/-- Paths homotopic relative to their ends turn alike. -/
theorem exists_lift_of_homotopicRel {w w' : C(unitInterval, Annulus)}
    (h : w.HomotopicRel w' {0, 1}) (θ : C(unitInterval, ℝ))
    (hθ : ∀ s, Circle.exp (θ s) = angle (w s)) :
    ∃ θ' : C(unitInterval, ℝ),
      (∀ s, Circle.exp (θ' s) = angle (w' s)) ∧ θ' 1 - θ' 0 = θ 1 - θ 0 := by
  let a : C(Annulus, Circle) := ⟨angle, continuous_angle⟩
  have h' : (a.comp w).HomotopicRel (a.comp w') {0, 1} := h.map fun F => F.compContinuousMap a
  have h0 : (a.comp w) 0 = Circle.exp (θ 0) := (hθ 0).symm
  have h0' : (a.comp w') 0 = Circle.exp (θ 0) := by
    rw [← h0]
    exact (h'.some.fst_eq_snd (by simp)).symm
  have e : θ = Circle.isCoveringMap_exp.liftPath (a.comp w) (θ 0) h0 :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' h0).2 ⟨funext hθ, rfl⟩
  refine ⟨Circle.isCoveringMap_exp.liftPath (a.comp w') (θ 0) h0',
    fun s => congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ h0') s, ?_⟩
  rw [Circle.isCoveringMap_exp.liftPath_zero _ _ h0',
    ← Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h' _ h0 h0', ← e]

/-- An isotopy fixing the marks does not change the turns. -/
theorem turnsThrice_iff_of_isotopic {C C' : Set Annulus}
    (h : AmbientIsotopic (↑marked) C C') : TurnsThrice C ↔ TurnsThrice C' := by
  obtain ⟨f, hf, hf0, hfix, rfl⟩ := h
  have hlow : lowMark ∈ (marked : Set Annulus) := by simp [coe_marked]
  have hhigh : highMark ∈ (marked : Set Annulus) := by simp [coe_marked]
  have hends : ∀ (w : C(unitInterval, Annulus)) (t : unitInterval), w 0 = lowMark →
      w 1 = highMark → ∀ x ∈ ({0, 1} : Set unitInterval), f t (w x) = w x := by
    rintro w t w0 w1 x (rfl | rfl)
    · rw [w0]; exact hfix t _ hlow
    · rw [w1]; exact hfix t _ hhigh
  have step : ∀ (w : C(unitInterval, Annulus)), w 0 = lowMark → w 1 = highMark →
      w.HomotopicRel ⟨fun s => f 1 (w s), (f 1).continuous.comp w.continuous⟩ {0, 1} :=
    fun w w0 w1 => ⟨{
      toFun := fun p => f p.1 (w p.2)
      continuous_toFun := hf.comp (continuous_fst.prodMk (w.continuous.comp continuous_snd))
      map_zero_left := fun s => by simp [hf0]
      map_one_left := fun s => rfl
      prop' := fun t x hx => hends w t w0 w1 x hx }⟩
  constructor
  · rintro ⟨w, hw, rfl, w0, w1, θ, hθ, hd⟩
    obtain ⟨θ', hθ', hd'⟩ := exists_lift_of_homotopicRel (step w w0 w1) θ hθ
    exact ⟨⟨fun s => f 1 (w s), (f 1).continuous.comp w.continuous⟩,
      (f 1).injective.comp hw, (range_comp (f 1) w), (hends w 1 w0 w1 0 (by simp)).trans w0,
      (hends w 1 w0 w1 1 (by simp)).trans w1, θ', hθ', hd'.trans hd⟩
  · rintro ⟨w, hw, hr, w0, w1, θ, hθ, hd⟩
    have hsymm : ∀ x ∈ (marked : Set Annulus), (f 1).symm x = x := fun x hx =>
      (f 1).injective (by rw [Homeomorph.apply_symm_apply, hfix 1 x hx])
    let v : C(unitInterval, Annulus) :=
      ⟨fun s => (f 1).symm (w s), (f 1).symm.continuous.comp w.continuous⟩
    have v0 : v 0 = lowMark := by simp only [v, ContinuousMap.coe_mk, w0, hsymm _ hlow]
    have v1 : v 1 = highMark := by simp only [v, ContinuousMap.coe_mk, w1, hsymm _ hhigh]
    have hv := step v v0 v1
    have e : (⟨fun s => f 1 (v s), (f 1).continuous.comp v.continuous⟩ :
        C(unitInterval, Annulus)) = w := by ext1 s; simp [v]
    rw [e] at hv
    obtain ⟨θ', hθ', hd'⟩ := exists_lift_of_homotopicRel hv.symm θ hθ
    refine ⟨v, (f 1).symm.injective.comp hw, ?_, v0, v1, θ', hθ', hd'.trans hd⟩
    show range ((f 1).symm ∘ w) = C
    rw [range_comp, hr, ← image_comp, Homeomorph.symm_comp_self, image_id]

/-- Every representative of the winding arc turns three times. -/
theorem turnsThrice {C : Set Annulus} (h : arc.IsRepresentative C) : TurnsThrice C := by
  obtain ⟨hC, he⟩ := h
  have key : ∀ K K' : {K : Set Annulus // IsSimpleArcCurve (𝓡∂ 2) marked K},
      Relation.EqvGen (fun K K' => AmbientIsotopic (↑marked) K.1 K'.1) K K' →
        (TurnsThrice K.1 ↔ TurnsThrice K'.1) := by
    intro K K' hK
    induction hK with
    | rel _ _ h => exact turnsThrice_iff_of_isotopic h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine (key ⟨C, hC⟩ ⟨_, IsSimpleArcCurve.image image_twist_marked (isSimpleArcCurve_chord 1)⟩
    (Quot.eqvGen_exact he)).2 ?_
  refine ⟨⟨fun t => curve t, continuous_curve.comp continuous_subtype_val⟩,
    fun a b hab => Subtype.ext (injOn_curve a.2 b.2 hab), ?_, ?_, ?_,
    ⟨fun t => 2 * π * (3 * t), by fun_prop⟩, fun t => ?_, by simp⟩
  · show range (curve ∘ Subtype.val) = twist '' chord 1
    rw [range_comp, Subtype.range_val, image_curve]
  · simp [curve, lowMark]
  · simpa [curve, highMark] using point_add_intCast 0 1 3
  · simp [curve, angle_point]

/-! ### At most five triangles climb less than three turns -/

/-- The point of the strip over a point of a triangle depends continuously on it. -/
theorem continuous_squarePoint (f : Fin 2) : Continuous (squarePoint f) := by
  fin_cases f <;>
    exact (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)

/-- Around a crossing the lifted triangles, counted from the left as `2 m + f`, change by one, and
the crossed arc is `f` for the triangle `f` on its left. -/
theorem crossing_step {f f' : Fin 2} {i i' : Fin 3} {l : Fin 2} {x x' : Fin 3 → ℝ} {m m' : ℤ}
    (hs : AnnulusModel.side f i = Sum.inl l) (hs' : AnnulusModel.side f' i' = Sum.inl l)
    (hne : (f, i) ≠ (f', i')) (hx : x ∈ stdSimplex ℝ (Fin 3)) (hx' : x' ∈ stdSimplex ℝ (Fin 3))
    (ho : CrossingPath.OnSide i x) (ho' : CrossingPath.OnSide i' x')
    (he : (m : ℝ) + squarePoint f x 0 = m' + squarePoint f' x' 0) :
    2 * m' + (f' : ℕ) = 2 * m + (f : ℕ) + 1 ∧ l = f ∨
      2 * m' + (f' : ℕ) + 1 = 2 * m + (f : ℕ) ∧ l = f' := by
  have key : ∀ (f f' : Fin 2) (i i' : Fin 3) (l : Fin 2), AnnulusModel.side f i = Sum.inl l →
      AnnulusModel.side f' i' = Sum.inl l → (f, i) ≠ (f', i') →
        (f = 0 ∧ i = 1 ∧ f' = 1 ∧ i' = 2) ∨ (f = 1 ∧ i = 2 ∧ f' = 0 ∧ i' = 1) ∨
          (f = 0 ∧ i = 2 ∧ f' = 1 ∧ i' = 0) ∨ (f = 1 ∧ i = 0 ∧ f' = 0 ∧ i' = 2) := by decide
  obtain ⟨x0, x1, x2, xs⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 :=
    stdSimplex_coords ⟨x, hx⟩
  obtain ⟨y0, y1, y2, ys⟩ : 0 ≤ x' 0 ∧ 0 ≤ x' 1 ∧ 0 ≤ x' 2 ∧ x' 0 + x' 1 + x' 2 = 1 :=
    stdSimplex_coords ⟨x', hx'⟩
  obtain ⟨a, a', a''⟩ := ho
  obtain ⟨b, b', b''⟩ := ho'
  rcases key _ _ _ _ _ hs hs' hne with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp [squarePoint, show (1 + 2 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl,
      show (2 + 2 : Fin 3) = 1 from rfl, show (2 + 1 : Fin 3) = 0 from rfl] at a a' a'' b b' b'' he
  · have : (m - m' : ℤ) < 1 := by exact_mod_cast (show ((m - m' : ℤ) : ℝ) < 1 by push_cast; linarith)
    have : (-1 : ℤ) < m - m' := by
      exact_mod_cast (show (-1 : ℝ) < ((m - m' : ℤ) : ℝ) by push_cast; linarith)
    exact Or.inl ⟨by simp; omega, (Sum.inl.inj hs).symm⟩
  · have : (m - m' : ℤ) < 1 := by exact_mod_cast (show ((m - m' : ℤ) : ℝ) < 1 by push_cast; linarith)
    have : (-1 : ℤ) < m - m' := by
      exact_mod_cast (show (-1 : ℝ) < ((m - m' : ℤ) : ℝ) by push_cast; linarith)
    exact Or.inr ⟨by simp; omega, (Sum.inl.inj hs).symm⟩
  · have : m = m' + 1 := by exact_mod_cast (show (m : ℝ) = m' + 1 by linarith)
    exact Or.inr ⟨by simp; omega, (Sum.inl.inj hs).symm⟩
  · have : m' = m + 1 := by exact_mod_cast (show (m' : ℝ) = m + 1 by linarith)
    exact Or.inl ⟨by simp; omega, (Sum.inl.inj hs).symm⟩

/-- So their number changes by at most one. -/
theorem natAbs_sub_le_one {f f' : Fin 2} {i i' : Fin 3} {l : Fin 2} {x x' : Fin 3 → ℝ} {m m' : ℤ}
    (hs : AnnulusModel.side f i = Sum.inl l) (hs' : AnnulusModel.side f' i' = Sum.inl l)
    (hne : (f, i) ≠ (f', i')) (hx : x ∈ stdSimplex ℝ (Fin 3)) (hx' : x' ∈ stdSimplex ℝ (Fin 3))
    (ho : CrossingPath.OnSide i x) (ho' : CrossingPath.OnSide i' x')
    (he : (m : ℝ) + squarePoint f x 0 = m' + squarePoint f' x' 0) :
    (2 * m' + (f' : ℕ) - (2 * m + (f : ℕ)) : ℤ).natAbs ≤ 1 := by
  rcases crossing_step hs hs' hne hx hx' ho ho' he with h | h <;> omega

/-- A lift of the lower mark in the triangle `2 m + f` is at least half that number to the right,
one of the upper mark at most half a turn more. -/
theorem mark_bounds {f : Fin 2} {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) (m : ℤ) :
    (annulusHeight (point (squarePoint f x)) = 0 →
      ((2 * m + (f : ℕ) : ℤ) : ℝ) / 2 ≤ m + squarePoint f x 0) ∧
    (annulusHeight (point (squarePoint f x)) = 1 →
      m + squarePoint f x 0 ≤ ((2 * m + (f : ℕ) : ℤ) : ℝ) / 2 + 1 / 2) := by
  obtain ⟨x0, x1, x2, xs⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 :=
    stdSimplex_coords ⟨x, hx⟩
  rw [annulusHeight_point (squarePoint_mem hx).2]
  fin_cases f <;> simp [squarePoint] <;> constructor <;> intro h <;> linarith

/-- On each piece of a curve through triangles the lifted angle is a lift of the triangle moved
by a whole number of turns. -/
theorem exists_turns {d : ℕ} {c : CrossingPath realisation.triangulation.side d} {g : ℝ → Annulus}
    {t : Fin (d + 2) → ℝ} {h : Fin (d + 1) → ℝ → Fin 3 → ℝ} (hP : c.PassesThrough g t h)
    {X : ℝ → ℝ} (hX : Continuous X)
    (hang : ∀ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * X s) = angle (g s)) (j : Fin (d + 1)) :
    ∃ m : ℤ, ∀ s ∈ Icc (t j.castSucc) (t j.succ), h j s ∈ stdSimplex ℝ (Fin 3) ∧
      g s = point (squarePoint (c.face j) (h j s)) ∧
      X s = m + squarePoint (c.face j) (h j s) 0 := by
  obtain ⟨hg, ht, ht0, ht1, hh, hface, -⟩ := hP
  set a := t j.castSucc
  set b := t j.succ
  have hab : a < b := ht Fin.castSucc_lt_succ
  have h01 : Icc a b ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (ht0 ▸ ht.monotone (Fin.zero_le _)) (ht1 ▸ ht.monotone (Fin.le_last _))
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hmem : MapsTo (h j) (Icc a b) (stdSimplex ℝ (Fin 3)) := by
    have hm : MapsTo (h j) (Ioo a b) (stdSimplex ℝ (Fin 3)) := fun s hs =>
      (hface j s hs).choose.1
    have := hm.closure_of_continuousOn (hcl ▸ hh j)
    rwa [hcl, (isClosed_stdSimplex ℝ (Fin 3)).closure_eq] at this
  have hsq : ContinuousOn (fun s => squarePoint (c.face j : Fin 2) (h j s)) (Icc a b) :=
    (continuous_squarePoint _).comp_continuousOn (hh j)
  have heq : EqOn g (fun s => point (squarePoint (c.face j : Fin 2) (h j s))) (Icc a b) :=
    EqOn.of_subset_closure (s := Ioo a b) (fun s hs => (hface j s hs).choose_spec.2.symm)
      (hg.mono h01) (continuous_point.comp_continuousOn hsq) Ioo_subset_Icc_self hcl.ge
  let L : ℝ → ℝ := fun s => squarePoint (c.face j : Fin 2) (h j s) 0
  have hL : ContinuousOn L (Icc a b) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp_continuousOn hsq)
  have hexp : ∀ s ∈ Icc a b, Circle.exp (2 * π * X s) = Circle.exp (2 * π * L s) := fun s hs => by
    rw [hang s (h01 hs), heq hs, angle_point]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hexp a (left_mem_Icc.2 hab.le))
  refine ⟨m, fun s hs => ⟨hmem hs, heq hs, ?_⟩⟩
  have e := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
    (g₁ := fun s => 2 * π * X s) (g₂ := fun s => 2 * π * L s + m * (2 * π))
    (by fun_prop) ((continuousOn_const.mul hL).add continuousOn_const)
    (fun s hs => (hexp s hs).trans (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩))
    (left_mem_Icc.2 hab.le) hm hs
  exact mul_left_cancel₀ (Real.two_pi_pos.ne') (e.trans (by ring))

/-- The lifted triangles of a representative, counted from the left: each crossing leads to a
neighbour, and from the lower mark to the upper one the curve climbs by three turns. -/
theorem exists_lifted_triangles {d : ℕ} {c : CrossingPath realisation.triangulation.side d}
    (hc : c.Follows arc) : ∃ n : Fin (d + 1) → ℤ,
      (∀ j : Fin d, n j.succ = n j.castSucc + 1 ∧ ((c.label j : ℕ) : ℤ) = n j.castSucc % 2 ∨
        n j.succ + 1 = n j.castSucc ∧ ((c.label j : ℕ) : ℤ) = n j.succ % 2) ∧
      ∃ k : ℤ, n 0 ≤ 2 * k ∧ 2 * k + 5 ≤ n (Fin.last d) ∨
        2 * k ≤ n 0 + 1 ∧ n (Fin.last d) + 6 ≤ 2 * k := by
  obtain ⟨g, t, h, hP, hrep, hinj, -, hg0, hg1⟩ := hc
  obtain ⟨w, hw, hwr, w0, w1, θ, hθ, hd⟩ := turnsThrice hrep
  -- the position on `w` of the point `g s`
  let σ : ℝ → unitInterval := fun s => Function.invFun w (g (projIcc 0 1 zero_le_one s))
  have hσw : ∀ s, w (σ s) = g (projIcc 0 1 zero_le_one s) := fun s =>
    Function.invFun_eq (hwr.symm ▸ mem_image_of_mem g (projIcc 0 1 zero_le_one s).2 :
      g (projIcc 0 1 zero_le_one s) ∈ range w)
  have hσ : Continuous σ := by
    rw [(w.continuous.isClosedEmbedding hw).isEmbedding.continuous_iff,
      show w ∘ σ = fun s => g (projIcc 0 1 zero_le_one s) from funext hσw]
    exact hP.1.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s =>
      (projIcc 0 1 zero_le_one s).2
  have hσg : ∀ s ∈ Icc (0 : ℝ) 1, w (σ s) = g s := fun s hs => by
    rw [hσw, projIcc_of_mem zero_le_one hs]
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ marked → σ s = 0 ∨ σ s = 1 := by
    intro s hs hm
    rw [← Finset.mem_coe, coe_marked, ← hσg s hs] at hm
    rcases hm with e | e
    · exact Or.inl (hw (e.trans w0.symm))
    · exact Or.inr (hw (e.trans w1.symm))
  have hne : σ 0 ≠ σ 1 := by
    intro heq
    obtain ⟨e, he, he'⟩ : ∃ e, e ≠ σ 0 ∧ (e = 0 ∨ e = 1) := by
      rcases hend 0 (by simp) hg0 with h0 | h0 <;> rw [h0]
      exacts [⟨1, one_ne_zero, Or.inr rfl⟩, ⟨0, zero_ne_one, Or.inl rfl⟩]
    obtain ⟨s₁, hs₁, hgs₁⟩ : w e ∈ g '' Icc 0 1 := hwr ▸ mem_range_self e
    have hσ₁ : σ s₁ = e := hw (by rw [hσg s₁ hs₁, hgs₁])
    let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hu : u ≠ 0 ∧ u ≠ 1 := by
      constructor <;> intro e <;> have := congrArg Subtype.val e <;> norm_num [u] at this
    obtain ⟨hu0, hu1, hbetween⟩ : u ≠ σ 0 ∧ u ≠ σ s₁ ∧ u ∈ uIcc (σ 0) (σ s₁) := by
      rw [hσ₁]
      rcases hend 0 (by simp) hg0 with h0 | h0 <;> rcases he' with rfl | rfl <;>
        first | exact absurd h0.symm he | (rw [h0])
      · exact ⟨hu.1, hu.2, by rw [uIcc_of_le (unitInterval.nonneg' (t := 1))]; exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩⟩
      · exact ⟨hu.2, hu.1, by rw [uIcc_comm, uIcc_of_le (unitInterval.nonneg' (t := 1))]; exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩⟩
    obtain ⟨x, hx, hxu⟩ := intermediate_value_uIcc (hσ.continuousOn (s := uIcc 0 s₁)) hbetween
    obtain ⟨y, hy, hyu⟩ := intermediate_value_uIcc (hσ.continuousOn (s := uIcc s₁ 1))
      (show u ∈ uIcc (σ s₁) (σ 1) by rwa [← heq, uIcc_comm])
    rw [uIcc_of_le hs₁.1] at hx
    rw [uIcc_of_le hs₁.2] at hy
    have hx' : x ∈ Ico (0 : ℝ) 1 :=
      ⟨hx.1, lt_of_le_of_ne (hx.2.trans hs₁.2) fun e => hu0 (by rw [← hxu, e, heq])⟩
    have hy' : y ∈ Ico (0 : ℝ) 1 :=
      ⟨hs₁.1.trans hy.1, lt_of_le_of_ne hy.2 fun e => hu0 (by rw [← hyu, e, heq])⟩
    have exy : x = y := hinj hx' hy' (by
      rw [← hσg x ⟨hx'.1, hx'.2.le⟩, ← hσg y ⟨hy'.1, hy'.2.le⟩, hxu, hyu])
    exact hu1 (by rw [← hxu, show x = s₁ by linarith [hx.2, hy.1]])
  -- the lifted angle along `g`, counted in turns
  let X : ℝ → ℝ := fun s => θ (σ s) / (2 * π)
  have hX : Continuous X := (θ.continuous.comp hσ).div_const _
  have hang : ∀ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * X s) = angle (g s) := fun s hs => by
    rw [show 2 * π * X s = θ (σ s) by simp only [X]; field_simp, hθ, hσg s hs]
  choose m hm using exists_turns hP hX hang
  obtain ⟨-, ht, ht0, ht1, -, -, hon⟩ := hP
  let n : Fin (d + 1) → ℤ := fun j => 2 * m j + ((c.face j : Fin 2) : ℕ)
  have hstep : ∀ j : Fin d, n j.succ = n j.castSucc + 1 ∧ c.label j = (c.face j.castSucc : Fin 2) ∨
      n j.succ + 1 = n j.castSucc ∧ c.label j = (c.face j.succ : Fin 2) := fun j => by
    have e : j.succ.castSucc = j.castSucc.succ := Fin.ext (by simp)
    obtain ⟨h1, -, h3⟩ := hm j.castSucc (t j.castSucc.succ)
      ⟨(ht Fin.castSucc_lt_succ).le, le_rfl⟩
    obtain ⟨h1', -, h3'⟩ := hm j.succ (t j.succ.castSucc) ⟨le_rfl, (ht Fin.castSucc_lt_succ).le⟩
    exact crossing_step (c.side_exit j) (c.side_entry j) (c.exit_ne_entry j) h1 h1'
      (hon j).1 (hon j).2 (by rw [← h3, ← h3', e])
  have hmod : ∀ j, (((c.face j : Fin 2) : ℕ) : ℤ) = n j % 2 := fun j => by
    have : ((c.face j : Fin 2) : ℕ) < 2 := (c.face j : Fin 2).isLt
    simp only [n]
    omega
  refine ⟨n, fun j => (hstep j).imp (And.imp_right fun e => ?_) (And.imp_right fun e => ?_), ?_⟩
  · rw [e, hmod]
  · rw [e, hmod]
  have h00 : (0 : ℝ) ∈ Icc (t (0 : Fin (d + 1)).castSucc) (t (0 : Fin (d + 1)).succ) := by
    rw [Fin.castSucc_zero, ht0]
    exact left_mem_Icc.2 (ht0 ▸ ht.monotone (Fin.zero_le _))
  have h11 : (1 : ℝ) ∈ Icc (t (Fin.last d).castSucc) (t (Fin.last d).succ) := by
    rw [Fin.succ_last, ht1]
    exact right_mem_Icc.2 (ht1 ▸ ht.monotone (Fin.le_last _))
  obtain ⟨p1, p2, p3⟩ := hm 0 0 h00
  obtain ⟨q1, q2, q3⟩ := hm (Fin.last d) 1 h11
  obtain ⟨low0, high0⟩ := mark_bounds (f := (c.face 0 : Fin 2)) p1 (m 0)
  obtain ⟨low1, high1⟩ := mark_bounds (f := (c.face (Fin.last d) : Fin 2)) q1 (m (Fin.last d))
  rw [← p2, ← p3] at low0 high0
  rw [← q2, ← q3] at low1 high1
  have hπ : θ 1 / (2 * π) - θ 0 / (2 * π) = 3 := by
    rw [← sub_div, hd]
    field_simp
  obtain ⟨mlow, mhigh⟩ := annulusHeight_marks
  -- the curve begins at a whole number of turns
  obtain ⟨k, hk⟩ : ∃ k : ℤ, X 0 = k := by
    have e : angle (g 0) = Circle.exp 0 := by
      rw [← Finset.mem_coe, coe_marked] at hg0
      rcases hg0 with e | e <;> rw [e] <;> simp [lowMark, highMark, angle_point]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hang 0 (by simp)).trans e)
    exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (hk.trans (by ring))⟩
  refine ⟨k, ?_⟩
  rcases hend 0 (by simp) hg0 with e0 | e0 <;> rcases hend 1 (by simp) hg1 with e1 | e1
  · exact absurd (e0.trans e1.symm) hne
  · have a := low0 (by rw [← hσg 0 (by simp), e0, w0, mlow])
    have b := high1 (by rw [← hσg 1 (by simp), e1, w1, mhigh])
    have h3 : X 1 = k + 3 := by simp only [X, e0, e1] at hk ⊢; linarith
    rw [hk] at a
    rw [h3] at b
    refine Or.inl ⟨?_, ?_⟩
    · exact_mod_cast (show ((n 0 : ℤ) : ℝ) ≤ 2 * k by simp only [n]; linarith)
    · exact_mod_cast (show 2 * (k : ℝ) + 5 ≤ ((n (Fin.last d) : ℤ) : ℝ) by simp only [n]; linarith)
  · have a := high0 (by rw [← hσg 0 (by simp), e0, w1, mhigh])
    have b := low1 (by rw [← hσg 1 (by simp), e1, w0, mlow])
    have h3 : X 1 = k - 3 := by simp only [X, e0, e1] at hk ⊢; linarith
    rw [hk] at a
    rw [h3] at b
    refine Or.inr ⟨?_, ?_⟩
    · exact_mod_cast (show 2 * (k : ℝ) ≤ ((n 0 : ℤ) : ℝ) + 1 by simp only [n]; linarith)
    · exact_mod_cast (show ((n (Fin.last d) : ℤ) : ℝ) + 6 ≤ 2 * k by simp only [n]; linarith)
  · exact absurd (e0.trans e1.symm) hne

/-- A representative with fewer than five crossings would climb by less than three turns. -/
theorem five_le {d : ℕ} {c : CrossingPath realisation.triangulation.side d} (hc : c.Follows arc) :
    5 ≤ d := by
  obtain ⟨n, hstep, k, hk⟩ := exists_lifted_triangles hc
  have hn : ∀ j : Fin (d + 1), (n j - n 0).natAbs ≤ j := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => have := hstep j; simp at ih ⊢; omega
  have := hn (Fin.last d)
  rw [Fin.val_last] at this
  omega

/-- Five crossings all lead in one direction, so they are on the arcs `0` and `1` in turn. -/
theorem label_eq {c : CrossingPath realisation.triangulation.side 5} (hc : c.Follows arc) :
    c.label = ![0, 1, 0, 1, 0] := by
  obtain ⟨n, hstep, k, hk⟩ := exists_lifted_triangles hc
  have hup : ∀ j : Fin 5, n j.succ ≤ n j.castSucc + 1 ∧ n j.castSucc ≤ n j.succ + 1 := fun j => by
    have := hstep j
    omega
  obtain ⟨a0, b0⟩ : n 1 ≤ n 0 + 1 ∧ n 0 ≤ n 1 + 1 := hup 0
  obtain ⟨a1, b1⟩ : n 2 ≤ n 1 + 1 ∧ n 1 ≤ n 2 + 1 := hup 1
  obtain ⟨a2, b2⟩ : n 3 ≤ n 2 + 1 ∧ n 2 ≤ n 3 + 1 := hup 2
  obtain ⟨a3, b3⟩ : n 4 ≤ n 3 + 1 ∧ n 3 ≤ n 4 + 1 := hup 3
  obtain ⟨a4, b4⟩ : n 5 ≤ n 4 + 1 ∧ n 4 ≤ n 5 + 1 := hup 4
  rw [show (Fin.last 5 : Fin 6) = 5 from rfl] at hk
  have hn : (∀ i : Fin 6, n i = 2 * k + (i : ℕ)) ∨ ∀ i : Fin 6, n i = 2 * k - 1 - (i : ℕ) := by
    rcases hk with hk | hk
    · exact Or.inl fun i => by fin_cases i <;> simp <;> omega
    · exact Or.inr fun i => by fin_cases i <;> simp <;> omega
  have hl : ∀ j : Fin 5, ((c.label j : Fin 2) : ℕ) = j % 2 := fun j => by
    have hj := hstep j
    rcases hn with hn | hn <;> rw [hn, hn, Fin.val_succ, Fin.val_castSucc] at hj <;> omega
  funext j
  exact Fin.ext ((hl j).trans (by fin_cases j <;> rfl))

/-- The five crossings are a crossing sequence of the winding arc. -/
theorem isCrossingSequence : path.IsCrossingSequence arc :=
  ⟨follows, fun _ _ h => five_le h⟩

end MarkedSurface.WindingArc

end
