import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Polygon
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Shadow
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Knot.Diagram.Unknotted

/-!
# The lattice polygon of a layout is drawn by its code

The rounded polygon at `u = 1` over the plane curve of a valid layout of a knot code has that code
as its diagram. Hence a knot that has the code as a diagram is, up to reversal, of the type of the
lattice polygon, and every knot of this type has the code as a diagram.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.represents_of_type_eq`,
  `Canon.UnorientedDiagram.Layout.IsValid.exists_knot_type_eq`.
* `Canon.UnorientedDiagram.Represents.isIsotopicUnoriented`: a knot code represents one knot.
-/

noncomputable section

namespace Canon.UnorientedDiagram

/-- Knots with one code as a diagram are isotopic as unoriented links. -/
theorem Represents.isIsotopicUnoriented {D : UnorientedDiagram} {L L' : Link}
    (h : D.Represents L) (h' : D.Represents L') (hL : L.IsKnot) : L.IsIsotopicUnoriented L' := by
  obtain ⟨E, hE, r, hr⟩ := h'
  refine Link.IsIsotopicUnoriented.trans ?_
    (Link.IsIsotopicUnoriented.symm (L := L') ⟨r, Link.isIsotopic_refl _⟩)
  rcases Represents.represents_or_represents_reverse h hL hE with h₁ | h₁
  · exact (h₁.isIsotopic hr).isIsotopicUnoriented
  · exact (Link.isIsotopicUnoriented_reverse L).trans (h₁.isIsotopic hr).isIsotopicUnoriented

namespace Layout

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} {x₀ : Fin D.numCrossings × Fin 4}

/-- The cross product of unit vectors a quarter turn apart. -/
private theorem axisVector_cross (j : Fin 4) :
    (axisVector j).1 * (axisVector (j + 1)).2 - (axisVector j).2 * (axisVector (j + 1)).1 = 1 ∧
    (axisVector j).1 * (axisVector (j + 3)).2 - (axisVector j).2 * (axisVector (j + 3)).1 = -1 := by
  fin_cases j <;> decide

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The height of the rounded polygon over a crossing. -/
private theorem curve_crossTime_height (hk : D.IsKnotDiagram) {i : ℕ}
    (hi : i < 2 * D.numCrossings) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k < 16 * D.numCrossings, 2 * δ < P.liftTime x₀ (k + 1) - P.liftTime x₀ k) :
    Polygon.curve (16 * D.numCrossings) (P.liftVertex x₀ 1) (P.liftTime x₀)
      (Polygon.smoothedMax δ) (P.crossTime x₀ i) 2 = height (visit x₀ i) := by
  have hg := P.crossingSide_le (visit x₀ i)
  have hlt : 8 * i + P.crossingSide (visit x₀ i) + 2 < 16 * D.numCrossings := by omega
  obtain ⟨-, e2, e3, e4⟩ := hP.crossTime_eq (x₀ := x₀) i
  have := hgap _ hlt
  set k := 8 * i + P.crossingSide (visit x₀ i) + 2
  rw [(hP.isTimed_liftVertex hk).curve_smoothedMax_eq hδ hlt (by linarith) (by linarith),
    Polygon.velocity_of_lt hlt, (hP.lift_succ k).1, liftVertex]
  simp [spacePoint, e3, e4]

/-- **The rounded polygon at `u = 1` has the code as its diagram**, and so has every knot of its
type. -/
theorem represents_of_type_eq_liftVertex (hk : D.IsKnotDiagram) {K : Knot}
    (hK : K.type = Polygon.type (P.liftVertex x₀ 1)
      (hP.isEmbedded_liftVertex hk (u := 1) (by simp))) : D.Represents K.1 := by
  classical
  obtain ⟨a, ha, HA⟩ := Polygon.exists_knot_type
    (hP.isEmbedded_liftVertex (x₀ := x₀) hk (u := 1) (by simp)) (hP.isTimed_liftVertex hk)
  obtain ⟨b, hb, HB⟩ := hP.exists_smoothed_shadow (x₀ := x₀) hk
  have hpos : 0 < min a b := lt_min ha hb
  set δ := min a b / 2
  obtain ⟨K₁, hK₁, hK₁t⟩ :=
    HA δ ⟨half_pos hpos, (half_lt_self hpos).trans_le (min_le_left _ _)⟩
  obtain ⟨hgap, himm, hmeet, hder⟩ :=
    HB δ ⟨half_pos hpos, (half_lt_self hpos).trans_le (min_le_right _ _)⟩
  set γ := Polygon.curve (16 * D.numCrossings) (fun k => flatten (P.liftVertex x₀ 1 k))
    (P.liftTime x₀) (Polygon.smoothedMax δ) with hγdef
  set T := P.crossTime x₀
  obtain ⟨hmono, hper, hT⟩ := hP.crossTime_spec (x₀ := x₀) hk
  have hn : 0 < D.numCrossings := (Nat.zero_le _).trans_lt x₀.1.isLt
  have hTIco : ∀ i < 2 * D.numCrossings, T i ∈ Set.Ico (0 : ℝ) 1 := fun i hi =>
    Set.Ioo_subset_Ico_self (hT i hi)
  have hγ : ∀ t, γ t = flatten (K₁.curve t) := fun t => by rw [hγdef, flatten_curve, hK₁]
  let L : Link := K₁.1
  let i₀ : Fin L.numComponents := ⟨0, Nat.one_pos.trans_eq (K₁.2 : L.numComponents = 1).symm⟩
  have hsub : Subsingleton (Fin L.numComponents) := by
    rw [show L.numComponents = 1 from K₁.2]
    infer_instance
  have hcomp : ∀ i j : Fin L.numComponents, i = j := fun i j => Subsingleton.elim i j
  have hsh : ∀ i t, L.shadow i t = (γ t 0, γ t 1) := fun i t => by
    simp only [Link.shadow, hγ, (flatten_apply _).1, (flatten_apply _).2.1]
    rw [show L.curve i = K₁.curve from K₁.curve_apply i]
  have hsame : ∀ i j s t, L.shadow i s = L.shadow j t ↔ γ s = γ t := fun i j s t => by
    rw [hsh, hsh, Prod.mk.injEq]
    refine ⟨fun ⟨h0, h1⟩ => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    ext l
    fin_cases l
    · exact h0
    · exact h1
    · simp [hγ, (flatten_apply _).2.2]
  have hfract : ∀ t, γ (Int.fract t) = γ t := fun t => by
    simp [hγdef, Polygon.curve, Int.fract_fract]
  have hderiv : ∀ i t v, HasDerivAt γ v t → HasDerivAt (L.shadow i) (v 0, v 1) t := fun i t v h => by
    rw [funext (hsh i)]
    exact ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h).prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h)
  choose c hc0 hc using hder
  have hcross : ∀ (i j : Fin L.numComponents) {s t : ℕ} (hs : s < 2 * D.numCrossings)
      (ht : t < 2 * D.numCrossings),
      Link.planeCross (deriv (L.shadow i) (T s)) (deriv (L.shadow j) (T t)) =
        c s hs * c t ht * (((P.direction (visit x₀ s)).1 * (P.direction (visit x₀ t)).2 -
          (P.direction (visit x₀ s)).2 * (P.direction (visit x₀ t)).1 : ℤ) : ℝ) := by
    intro i j s t hs ht
    rw [(hderiv i _ _ (hc s hs)).deriv, (hderiv j _ _ (hc t ht)).deriv]
    simp [Link.planeCross, spacePoint, toPlane]
    ring
  have hturn : ∀ (i j : Fin L.numComponents) {s t : ℕ}, s < 2 * D.numCrossings →
      t < 2 * D.numCrossings → (visit x₀ t).1 = (visit x₀ s).1 →
      ((visit x₀ t).2 = (visit x₀ s).2 + 1 →
        0 < Link.planeCross (deriv (L.shadow i) (T s)) (deriv (L.shadow j) (T t))) ∧
      ((visit x₀ t).2 = (visit x₀ s).2 + 3 →
        Link.planeCross (deriv (L.shadow i) (T s)) (deriv (L.shadow j) (T t)) < 0) := by
    intro i j s t hs ht hst
    have hpos := mul_pos (hc0 s hs) (hc0 t ht)
    constructor <;> intro e <;>
      rw [hcross _ _ hs ht, (hP.crossing_spec _).1, (hP.crossing_spec _).1, hst, e,
        show ∀ a b w : Fin 4, a + w - b = a - b + w from fun a b w => by omega]
    · rw [(axisVector_cross _).1]
      simpa using hpos
    · rw [(axisVector_cross _).2]
      simpa using hpos
  -- the double points
  have hdouble : ∀ i u, L.IsDoublePoint (i, u) →
      ∃ l < 2 * D.numCrossings, ∃ z : ℤ, u = T l + z := by
    intro i u ⟨q, hq, hne, e⟩
    have e' : γ q.2 = γ (Int.fract u) := ((hsame _ _ _ _).1 e).trans (hfract u).symm
    rcases (hmeet _ hq _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).1 e' with
      h | ⟨-, -, l, hl, -, -, -, h⟩
    · refine absurd ⟨hcomp _ _, ⌊u⌋, ?_⟩ hne
      rw [h]
      exact (Int.fract_add_floor u).symm
    · exact ⟨l, hl, ⌊u⌋, by rw [← h]; exact (Int.fract_add_floor u).symm⟩
  have hdoubleT : ∀ i, ∀ l < 2 * D.numCrossings, L.IsDoublePoint (i, T l) := by
    intro i l hl
    obtain ⟨⟨j, ⟨hj, hjl, hjc⟩, -⟩, -⟩ := existsUnique_visit (x₀ := x₀) hk hl
    refine ⟨(i, T j), hTIco j hj, fun ⟨_, z, hz⟩ => hjl ?_, (hsame _ _ _ _).2 <|
      (hmeet _ (hTIco j hj) _ (hTIco l hl)).2 (.inr ⟨j, hj, l, hl, hjl, hjc, rfl, rfl⟩)⟩
    have h1 := hT l hl
    have h2 := hT j hj
    have hz0 : z = 0 := by
      have h3 : (-1 : ℤ) < z := by
        exact_mod_cast (show ((-1 : ℤ) : ℝ) < z by push_cast; simp only at hz; linarith [h1.1, h2.2])
      have h4 : z < (1 : ℤ) := by
        exact_mod_cast (show (z : ℝ) < ((1 : ℤ) : ℝ) by push_cast; simp only at hz; linarith [h1.2, h2.1])
      omega
    simp only [hz0, Int.cast_zero, add_zero] at hz
    exact (hmono.injective hz).symm
  -- general position
  have hgen : L.IsGeneric := by
    refine ⟨fun i t => ?_, fun p q r hp hq hr h1 h2 => ?_, fun p q hp hq hne h => ?_⟩
    · have h : HasDerivAt γ (flatten (deriv K₁.curve t)) t := by
        rw [funext hγ]
        exact flatten.hasFDerivAt.comp_hasDerivAt t
          (K₁.contDiff_curve.differentiable (by simp) t).hasDerivAt
      rw [(hderiv i t _ h).deriv]
      intro h0
      refine himm t (h.deriv.trans ?_)
      ext l
      fin_cases l
      · exact congrArg Prod.fst h0
      · exact congrArg Prod.snd h0
      · simp [(flatten_apply _).2.2]
    · rcases (hmeet _ hp _ hq).1 ((hsame _ _ _ _).1 h1) with e | ⟨i, hi, j, hj, hij, hcj, ei, ej⟩
      · exact .inl (Prod.ext (hcomp _ _) e)
      rcases (hmeet _ hp _ hr).1 ((hsame _ _ _ _).1 h2) with e | ⟨i', hi', l, hl, hil, hcl, ei', el⟩
      · exact .inr (.inl (Prod.ext (hcomp _ _) e))
      obtain rfl : i = i' := hmono.injective (ei.symm.trans ei')
      obtain ⟨⟨w, -, huniq⟩, -⟩ := existsUnique_visit (x₀ := x₀) hk hi
      have := (huniq j ⟨hj, hij.symm, hcj.symm⟩).trans (huniq l ⟨hl, hil.symm, hcl.symm⟩).symm
      exact .inr (.inr (Prod.ext (hcomp _ _) (by rw [ej, el, this])))
    · rcases (hmeet _ hp _ hq).1 ((hsame _ _ _ _).1 h) with e | ⟨i, hi, j, hj, hij, hcj, ei, ej⟩
      · exact absurd (Prod.ext (hcomp _ _) e) hne
      rw [ei, ej]
      rcases (existsUnique_visit (x₀ := x₀) hk hi).2 j hj hij.symm hcj.symm with e | e
      · exact ((hturn _ _ hi hj hcj.symm).1 e).ne'
      · exact ((hturn _ _ hi hj hcj.symm).2 e).ne
  -- the strands
  choose idx hidx hvis using fun (p : Fin D.numCrossings × Bool) =>
    (isEntry_inSlot (x₀ := x₀) hk p.1 p.2).exists_lt hk
  have hidx_eq : ∀ p i, i < 2 * D.numCrossings →
      visit x₀ i = (p.1, (orientedFrom x₀ hk).inSlot p.1 p.2 + entryTurn x₀ p.1) → idx p = i :=
    fun p i hi e => hk.visit_inj (hidx p) hi ((hvis p).trans e.symm)
  have hidx_inj : ∀ p q, idx p = idx q → p = q := fun p q e => by
    have h := (hvis p).symm.trans ((congrArg (visit x₀) e).trans (hvis q))
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ h
    refine Prod.ext h1 (Bool.eq_iff_iff.2 ?_)
    rw [← inSlot_odd_iff (x₀ := x₀) hk p.1 p.2, ← inSlot_odd_iff (x₀ := x₀) hk q.1 q.2, h2]
  let strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ := fun p => (i₀, T (idx p))
  have hsurj : ∀ i < 2 * D.numCrossings, ∃ b, idx ((visit x₀ i).1, b) = i := fun i hi => by
    obtain ⟨b, hb⟩ := IsEntry.exists_inSlot (x₀ := x₀) hk (z := visit x₀ i) ⟨i, rfl⟩
    exact ⟨b, hidx_eq _ i hi hb⟩
  have hvia : (orientedFrom x₀ hk).IsProjectionVia L strand := by
    refine ⟨fun p q e => hidx_inj p q (hmono.injective (congrArg Prod.snd e :)), fun p => ⟨?_, ?_⟩,
      fun (c : Fin D.numCrossings) => ⟨?_, ?_, ?_⟩, fun (c : Fin D.numCrossings) b => ?_, ?_⟩
    · rintro ⟨q, rfl⟩
      exact ⟨hTIco _ (hidx q), hdoubleT _ _ (hidx q)⟩
    · intro ⟨hp, hdp⟩
      obtain ⟨l, hl, z, hz⟩ := hdouble p.1 p.2 hdp
      obtain ⟨b, hb⟩ := hsurj l hl
      refine ⟨((visit x₀ l).1, b), Prod.ext (hcomp _ _) ?_⟩
      have h1 := hT l hl
      have hz0 : z = 0 := by
        have h3 : (-1 : ℤ) < z := by
          exact_mod_cast (show ((-1 : ℤ) : ℝ) < z by push_cast; linarith [h1.2, hp.1])
        have h4 : z < (1 : ℤ) := by
          exact_mod_cast (show (z : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [h1.1, hp.2])
        omega
      exact (congrArg T hb).trans (by simp [hz, hz0])
    · refine (hsame _ _ _ _).2 <| (hmeet _ (hTIco _ (hidx _)) _ (hTIco _ (hidx _))).2 (.inr
        ⟨_, hidx (c, true), _, hidx (c, false), fun e => ?_, by rw [hvis, hvis], rfl, rfl⟩)
      exact absurd (congrArg Prod.snd (hidx_inj _ _ e)) (by simp)
    · have key : ∀ b, L.curve (strand (c, b)).1 (strand (c, b)).2 2 =
          (height (visit x₀ (idx (c, b))) : ℝ) := fun b => by
        rw [show L.curve (strand (c, b)).1 = K₁.curve from K₁.curve_apply _, hK₁]
        exact hP.curve_crossTime_height hk (hidx _) (half_pos hpos) hgap
      refine lt_of_eq_of_lt (key false) (lt_of_lt_of_eq (Int.cast_lt.2 ?_) (key true).symm)
      rw [hvis, hvis, height, height,
        if_pos ((inSlot_odd_iff hk c true).2 rfl),
        if_neg fun h => Bool.false_ne_true ((inSlot_odd_iff hk c false).1 h)]
      norm_num
    · have hcf : (visit x₀ (idx (c, false))).1 = (visit x₀ (idx (c, true))).1 :=
        (congrArg Prod.fst (hvis (c, false))).trans (congrArg Prod.fst (hvis (c, true))).symm
      have e := ((congrArg Prod.snd (hvis (c, false))).trans (inSlot_turn hk c)).trans
        (congrArg (· + _) (congrArg Prod.snd (hvis (c, true))).symm)
      have key := hturn i₀ i₀ (hidx (c, true)) (hidx (c, false)) hcf
      refine ⟨fun hp => key.1 (e.trans ?_), fun h => ?_⟩
      · exact congrArg _ (if_pos hp)
      · by_contra hp
        exact lt_asymm h (key.2 (e.trans (congrArg _ (if_neg hp))))
    · set i := idx (c, b) with hi
      obtain ⟨l, hl, z, hl', hTz⟩ : ∃ l < 2 * D.numCrossings, ∃ z : ℤ,
          visit x₀ l = visit x₀ (i + 1) ∧ T (i + 1) = T l + z := by
        rcases Nat.lt_or_ge (i + 1) (2 * D.numCrossings) with h | h
        · exact ⟨i + 1, h, 0, rfl, by simp⟩
        · have h' : i + 1 = 2 * D.numCrossings := by have := hidx (c, b); omega
          refine ⟨0, by omega, 1, by rw [h', hk.visit_two_mul]; rfl, ?_⟩
          have := hper 0
          rw [Nat.zero_add, ← h'] at this
          simpa using this
      obtain ⟨b', hb'⟩ := hsurj l hl
      have hslot := (congrArg (visit x₀) hb').symm.trans (hvis _)
      refine ⟨(visit x₀ l).1, b', ?_, hcomp _ _, T (i + 1) - T i, ?_, ?_, ⟨z, ?_⟩, fun u hu hd => ?_⟩
      · refine (edge_outSlot hk (hvis (c, b))).trans ?_
        rw [← hi, ← hl', hslot, add_sub_cancel_right]
        rfl
      · exact sub_pos.2 (hmono i.lt_succ_self)
      · have := hmono.monotone (show i + 1 ≤ i + 2 * D.numCrossings by omega)
        linarith [hper i]
      · show T i + _ = _
        rw [add_sub_cancel, hTz]
        exact congrArg (T · + (z : ℝ)) hb'.symm
      · obtain ⟨l', hl'', w, hw⟩ := hdouble _ u hd
        have hu' : T i < u ∧ u < T (i + 1) := ⟨hu.1, by
          have : u < T i + (T (i + 1) - T i) := hu.2
          linarith⟩
        have h1 := hT i (hidx _)
        have h2 := hT l' hl''
        have h3 : T (i + 1) ≤ T 0 + 1 := by
          rw [← hper 0, Nat.zero_add]
          exact hmono.monotone (by have := hidx (c, b); omega)
        have h4 := hT 0 (by omega)
        have hw' : w = 0 ∨ w = 1 := by
          have : (-1 : ℤ) < w := by
            exact_mod_cast (show ((-1 : ℤ) : ℝ) < w by push_cast; linarith [h1.1, h2.2])
          have : w < (2 : ℤ) := by
            exact_mod_cast (show (w : ℝ) < ((2 : ℤ) : ℝ) by push_cast; linarith [h2.1, h4.2])
          omega
        have key : ∀ l'', u = T l'' → False := fun l'' e => by
          have e1 : i < l'' := hmono.lt_iff_lt.1 (lt_of_lt_of_eq hu'.1 e)
          have e2 : l'' < i + 1 := hmono.lt_iff_lt.1 (lt_of_eq_of_lt e.symm hu'.2)
          omega
        rcases hw' with rfl | rfl
        · exact key l' (by simpa using hw)
        · exact key (l' + 2 * D.numCrossings) ((by simpa using hw : u = T l' + 1).trans (hper l').symm)
    · exact (hk.connected x₀).1.trans
        (Nat.card_eq_zero.2 (.inl ⟨fun i => i.2 (⟨0, hn⟩, true) (hcomp _ _)⟩)).symm
  refine ⟨orientedFrom x₀ hk, orientedFrom_isIso hk, fun _ => false, L, ?_, hgen, strand, hvia⟩
  rw [Link.reverseComponents_false]
  exact Knot.type_eq_iff.1 (hK.trans hK₁t.symm)

/-- **Every knot of the type of the lattice polygon has the code as a diagram.** -/
theorem represents_of_type_eq (hk : D.IsKnotDiagram) (hn : 0 < D.numCrossings)
    (hp : Polygon.IsEmbedded P.latticePolygon.length fun k =>
      GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point P.latticePolygon k)))
    {K : Knot} (hK : K.type = Polygon.type _ hp) : D.Represents K.1 := by
  obtain ⟨_, ht⟩ := hP.exists_isEmbedded_latticePolygon hk hn
  exact hP.represents_of_type_eq_liftVertex (x₀ := (⟨0, hn⟩, 0)) hk (hK.trans ht)

/-- **The code is unknotted exactly when its lattice polygon is**: some knot of the type of the
polygon has the code as a diagram, and the code is unknotted if and only if that knot is. -/
theorem exists_knot_type_eq (hk : D.IsKnotDiagram) (hn : 0 < D.numCrossings)
    (hp : Polygon.IsEmbedded P.latticePolygon.length fun k =>
      GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point P.latticePolygon k))) :
    ∃ K : Knot, K.type = Polygon.type _ hp ∧ D.Represents K.1 ∧
      (D.IsUnknotted ↔ K.1.IsUnknot) := by
  obtain ⟨a, ha, H⟩ := Polygon.exists_knot_type hp (Polygon.isTimed_uniformTime hp.pos hp.closed)
  obtain ⟨K, -, hK⟩ := H (a / 2) ⟨half_pos ha, half_lt_self ha⟩
  have hrep := hP.represents_of_type_eq hk hn hp hK
  refine ⟨K, hK, hrep, fun ⟨_, L, hL, hu⟩ => ?_, fun h => ⟨hk, K.1, hrep, h⟩⟩
  exact (hrep.isIsotopicUnoriented hL K.2).trans hu

end IsValid

end Layout

end Canon.UnorientedDiagram
