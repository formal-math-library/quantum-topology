import Canon.Other.Proofs.Lemmas.Knot.AlternatingDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PlaneRealisation
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# Diagrams of links are planar

The shadow of a link in general position draws its code in the plane, so the code satisfies
Euler's formula.
-/

noncomputable section

open Set Complex

namespace Canon

open UnorientedDiagram

namespace Link

variable (L : Link)

/-- The shadow of a component, in `ℂ`. -/
def complexShadow (i : Fin L.numComponents) (t : ℝ) : ℂ := equivRealProdCLM.symm (L.shadow i t)

lemma contDiff_shadow (i : Fin L.numComponents) : ContDiff ℝ 1 (L.shadow i) :=
  ((contDiff_euclidean.1 ((L.smooth i).of_le (by simp)) 0).prodMk
    (contDiff_euclidean.1 ((L.smooth i).of_le (by simp)) 1))

lemma contDiff_complexShadow (i : Fin L.numComponents) : ContDiff ℝ 1 (L.complexShadow i) :=
  equivRealProdCLM.symm.contDiff.comp (L.contDiff_shadow i)

lemma deriv_complexShadow (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.complexShadow i) t = equivRealProdCLM.symm (deriv (L.shadow i) t) :=
  (equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
    ((L.contDiff_shadow i).differentiable (by simp) t).hasDerivAt).deriv

lemma complexDet_deriv (i j : Fin L.numComponents) (s t : ℝ) :
    complexDet (deriv (L.complexShadow i) s) (deriv (L.complexShadow j) t) =
      planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) := by
  simp [deriv_complexShadow, complexDet, planeCross, equivRealProdCLM_symm_apply]

lemma complexShadow_eq_iff {i j : Fin L.numComponents} {s t : ℝ} :
    L.complexShadow i s = L.complexShadow j t ↔ L.shadow i s = L.shadow j t :=
  equivRealProdCLM.symm.injective.eq_iff

/-- A point of the shadow that another parameter shares is a double point, whatever the range of
that parameter. -/
lemma isDoublePoint_of_eq {p q : Fin L.numComponents × ℝ}
    (h : L.shadow q.1 q.2 = L.shadow p.1 p.2) (hne : ¬(q.1 = p.1 ∧ ∃ k : ℤ, p.2 = q.2 + k)) :
    L.IsDoublePoint p := by
  refine ⟨(q.1, Int.fract q.2), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun ⟨hi, k, hk⟩ => ?_, ?_⟩
  · refine hne ⟨hi, k - ⌊q.2⌋, ?_⟩
    have := Int.fract_add_floor q.2
    push_cast
    linarith
  · rw [← h, ← L.shadow_add_int q.1 (Int.fract q.2) ⌊q.2⌋, Int.fract_add_floor]

end Link

namespace LinkDiagram

variable {D : LinkDiagram}

lemma eq_inSlot_of_edge {c : Fin D.numCrossings} {b : Bool} {x : Fin D.numCrossings × Fin 4}
    {c' : Fin D.numCrossings} {b' : Bool} (he : D.edge (c, D.outSlot c b) = (c', D.inSlot c' b'))
    (hx : D.edge x = (c, D.outSlot c b)) : c' = x.1 ∧ b' = isUpper x := by
  rw [← hx, D.edge_edge] at he
  subst he
  exact ⟨rfl, (isUpper_inSlot c' b').symm⟩

namespace IsProjectionOf

variable {L : Link}

/-- The shadow of a link draws its diagram in the plane, the arc that leaves by a slot running
along the shadow of its strand from the time of the visit, forwards when the slot is outgoing. -/
theorem _root_.Canon.LinkDiagram.IsProjectionVia.exists_planeRealisation (hgen : L.IsGeneric)
    {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hD : D.IsProjectionVia L strand) :
    ∃ R : D.toUnorientedDiagram.PlaneRealisation, ∀ x : Fin D.numCrossings × Fin 4, ∃ μ : ℝ,
      (if D.isOutgoing x then 0 < μ else μ < 0) ∧ ∀ t, R.arc x t =
        L.complexShadow (strand (x.1, isUpper x)).1 ((strand (x.1, isUpper x)).2 + μ * t) := by
  classical
  obtain ⟨hinj, hrange, hcross, hedge, -⟩ := hD
  choose c' b' he hc δ hδ _ hkk hgap using hedge
  choose k hk using hkk
  let γ : Fin D.numCrossings × Bool → ℝ → ℂ := fun y t =>
    L.complexShadow (strand y).1 ((strand y).2 + δ y.1 y.2 * t)
  let V : Fin D.numCrossings × Bool → ℂ := fun y =>
    deriv (L.complexShadow (strand y).1) (strand y).2
  let start : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Bool := fun x =>
    (x.1, isUpper x)
  let arc : Fin D.numCrossings × Fin 4 → ℝ → ℂ := fun x t =>
    if D.isOutgoing x then γ (start x) t else γ (start (D.edge x)) (1 - t)
  have hγd : ∀ y t, HasDerivAt (γ y) (δ y.1 y.2 •
      deriv (L.complexShadow (strand y).1) ((strand y).2 + δ y.1 y.2 * t)) t := fun y t => by
    have h : HasDerivAt (fun t => (strand y).2 + δ y.1 y.2 * t) (δ y.1 y.2) t := by
      simpa using ((hasDerivAt_id t).const_mul (δ y.1 y.2)).const_add (strand y).2
    exact ((L.contDiff_complexShadow _).differentiable (by simp) _).hasDerivAt.scomp t h
  have hendpoint : ∀ x, D.isOutgoing x = false →
      (strand (start (D.edge x))).1 = (strand (start x)).1 ∧ ∃ m : ℤ,
        (strand (start (D.edge x))).2 + δ (D.edge x).1 (isUpper (D.edge x)) =
          (strand (start x)).2 + m := fun x hx => by
    have hout : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, hx]; rfl
    obtain ⟨h1, h2⟩ := eq_inSlot_of_edge (he _ _) (eq_outSlot_of_isOutgoing hout)
    have hC := hc (D.edge x).1 (isUpper (D.edge x))
    have hK := hk (D.edge x).1 (isUpper (D.edge x))
    rw [h1, h2] at hC hK
    exact ⟨hC.symm, _, hK⟩
  have hd0 : ∀ x, ∃ μ : ℝ, deriv (arc x) 0 = μ • V (start x) ∧
      if D.isOutgoing x then 0 < μ else μ < 0 := by
    intro x
    cases hx : D.isOutgoing x
    · obtain ⟨h1, m, h2⟩ := hendpoint x hx
      refine ⟨-δ (D.edge x).1 (isUpper (D.edge x)), ?_, by simpa using hδ _ _⟩
      rw [show arc x = fun t => γ (start (D.edge x)) (1 - t) from
        funext fun t => by simp [arc, hx], deriv_comp_const_sub, (hγd _ _).deriv, neg_smul]
      simp only [V, sub_zero, mul_one, start] at h1 h2 ⊢
      rw [h2, h1, L.deriv_complexShadow, L.deriv_complexShadow, L.deriv_shadow_add_int]
    · refine ⟨δ x.1 (isUpper x), ?_, by simpa using hδ _ _⟩
      rw [show arc x = γ (start x) from funext fun t => by simp [arc, hx], (hγd _ _).deriv]
      simp [V, start]
  choose μ hμ hμsign using hd0
  have hstrand : ∀ y, (strand y).2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint (strand y) := fun y =>
    (hrange _).1 ⟨y, rfl⟩
  have hdet : ∀ c, (D.isPositive c = true → 0 < complexDet (V (c, true)) (V (c, false))) ∧
      (D.isPositive c = false → complexDet (V (c, true)) (V (c, false)) < 0) := fun c => by
    simp only [V, L.complexDet_deriv]
    obtain ⟨heq, -, hpos⟩ := hcross c
    refine ⟨hpos.1, fun h => lt_of_le_of_ne (not_lt.1 fun h' => ?_) ?_⟩
    · simp [hpos.2 h'] at h
    · exact hgen.transverse _ _ (hstrand _).1 (hstrand _).1
        (hinj.ne fun h => by simpa using congrArg Prod.snd h) heq
  let point : Fin D.numCrossings → ℂ := fun c =>
    L.complexShadow (strand (c, true)).1 (strand (c, true)).2
  have hpt : ∀ y, point y.1 = L.complexShadow (strand y).1 (strand y).2 := by
    rintro ⟨c, b⟩
    cases b
    · exact L.complexShadow_eq_iff.2 (hcross c).1
    · rfl
  have hzero : ∀ x, arc x 0 = point x.1 := fun x => by
    cases hx : D.isOutgoing x
    · obtain ⟨h1, m, h2⟩ := hendpoint x hx
      simp only [arc, hx, Bool.false_eq_true, if_false, γ, sub_zero, mul_one]
      rw [show δ (start (D.edge x)).1 (start (D.edge x)).2 = δ (D.edge x).1 (isUpper (D.edge x))
        from rfl, h2, h1, show x.1 = (start x).1 from rfl, hpt]
      exact L.complexShadow_eq_iff.2 (L.shadow_add_int _ _ _)
    · simp only [arc, hx, if_true, γ, mul_zero, add_zero]
      rw [show x.1 = (start x).1 from rfl, hpt]
  have hrev : ∀ x t, arc (D.edge x) t = arc x (1 - t) := fun x t => by
    cases hx : D.isOutgoing x <;> simp [arc, isOutgoing_edge, hx, D.edge_edge]
  -- two arcs share an interior point only if they are one arc
  have hout : ∀ x y t u, D.isOutgoing x = true → D.isOutgoing y = true → t ∈ Ioo (0 : ℝ) 1 →
      u ∈ Icc (0 : ℝ) 1 → arc x t = arc y u → y = x ∧ u = t := by
    intro x y t u hx hy ht hu hxy
    simp only [arc, hx, hy, if_true, γ, L.complexShadow_eq_iff] at hxy
    set a := (strand (start x)).2
    set e := δ (start x).1 (start x).2
    set a' := (strand (start y)).2
    set e' := δ (start y).1 (start y).2
    have hep : 0 < e := hδ _ _
    have hep' : 0 < e' := hδ _ _
    have hp : a + e * t ∈ Ioo a (a + e) :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hnd : ¬ L.IsDoublePoint ((strand (start x)).1, a + e * t) := hgap _ _ _ hp
    obtain ⟨hi, m, hm⟩ : (strand (start y)).1 = (strand (start x)).1 ∧
        ∃ m : ℤ, a + e * t = a' + e' * u + m := by
      by_contra h
      exact hnd (L.isDoublePoint_of_eq (p := ((strand (start x)).1, a + e * t))
        (q := ((strand (start y)).1, a' + e' * u)) hxy.symm h)
    have hdouble : ∀ {i v} (n : ℤ), L.IsDoublePoint (i, v) → L.IsDoublePoint (i, v + n) :=
      fun n h => (L.isDoublePoint_iff_of_eq_add_int _ _ n).2 h
    have hu0 : 0 < u := by
      rcases hu.1.eq_or_lt with rfl | h
      · refine absurd ?_ hnd
        rw [← hi, hm, mul_zero, add_zero]
        exact hdouble m (hstrand _).2
      · exact h
    have hu1 : u < 1 := by
      rcases hu.2.eq_or_lt with rfl | h
      · refine absurd ?_ hnd
        have hk' := hk (start y).1 (start y).2
        rw [← hi, hm, mul_one, hk', ← hc (start y).1 (start y).2]
        exact hdouble m (hdouble _ (hstrand _).2)
      · exact h
    -- the two gaps overlap and end at double points, so they begin together
    have ha' : a' + m = a := by
      rcases lt_trichotomy (a' + (m : ℝ)) a with h | h | h
      · refine absurd ?_ (hgap (start y).1 (start y).2 (a - m)
          ⟨by linarith, by nlinarith [hp.1]⟩)
        show L.IsDoublePoint ((strand (start y)).1, a - m)
        rw [hi, sub_eq_add_neg, ← Int.cast_neg]
        exact hdouble _ (hstrand _).2
      · exact h
      · refine absurd ?_ (hgap (start x).1 (start x).2 (a' + m) ⟨h, by nlinarith [hp.2]⟩)
        show L.IsDoublePoint ((strand (start x)).1, a' + m)
        rw [← hi]
        exact hdouble _ (hstrand _).2
    have hm0 : m = 0 := by
      have h1 := (hstrand (start x)).1
      have h2 := (hstrand (start y)).1
      have : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [h1.1, h2.2]
      have : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.2, h2.1]
      rw [Int.cast_lt] at *
      omega
    subst hm0
    simp only [Int.cast_zero, add_zero] at ha' hm
    have hyx : start y = start x := hinj (Prod.ext hi ha')
    have hex : ∀ z, D.isOutgoing z = true → z = (z.1, D.outSlot z.1 (start z).2) := fun z hz =>
      eq_outSlot_of_isOutgoing hz
    refine ⟨(hex y hy).trans ((congrArg (fun w => (w.1, D.outSlot w.1 w.2)) hyx).trans
      (hex x hx).symm), ?_⟩
    have hee : e' = e := by simp only [e, e', hyx]
    rw [ha', hee] at hm
    exact mul_left_cancel₀ hep.ne' (by linarith)
  have hcases : ∀ x, D.isOutgoing x = true ∨ D.isOutgoing (D.edge x) = true := fun x => by
    rw [isOutgoing_edge]; cases D.isOutgoing x <;> simp
  have hline : ∀ x, ∃ μ : ℝ, (if D.isOutgoing x then 0 < μ else μ < 0) ∧ ∀ t, arc x t =
      L.complexShadow (strand (x.1, isUpper x)).1 ((strand (x.1, isUpper x)).2 + μ * t) := by
    intro x
    cases hx : D.isOutgoing x
    · obtain ⟨h1, m, h2⟩ := hendpoint x hx
      refine ⟨-δ (D.edge x).1 (isUpper (D.edge x)), by simpa using hδ _ _, fun t => ?_⟩
      simp only [arc, hx, Bool.false_eq_true, if_false, γ, start] at h1 h2 ⊢
      rw [h1]
      refine L.complexShadow_eq_iff.2 ((L.shadow_add_int _ _ (-m)).symm.trans (congrArg _ ?_))
      push_cast
      linarith
    · exact ⟨δ x.1 (isUpper x), by simpa using hδ _ _, fun t => by simp [arc, hx, γ, start]⟩
  refine ⟨{
    point := point
    arc := arc
    contDiff := fun x => ?_
    deriv_ne_zero := fun x t => ?_
    arc_zero := hzero
    arc_edge := hrev
    det_pos := fun c s => ?_
    opposite := fun c s => ?_
    point_injective := fun c d hcd => ?_
    meet := fun x y t u ht hu hxy => ?_ }, hline⟩
  · have hγ : ∀ y, ContDiff ℝ 1 (γ y) := fun y =>
      (L.contDiff_complexShadow _).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    cases hx : D.isOutgoing x <;> simp only [arc, hx, Bool.false_eq_true, if_false, if_true]
    · exact (hγ _).comp (contDiff_const.sub contDiff_id)
    · exact hγ _
  · have hne : ∀ y t, δ y.1 y.2 • deriv (L.complexShadow (strand y).1) t ≠ 0 := fun y t => by
      rw [smul_ne_zero_iff, L.deriv_complexShadow]
      exact ⟨(hδ _ _).ne', (map_ne_zero_iff _ equivRealProdCLM.symm.injective).2
        (hgen.immersed _ _)⟩
    cases hx : D.isOutgoing x
    · rw [show arc x = fun t => γ (start (D.edge x)) (1 - t) from
        funext fun t => by simp [arc, hx], deriv_comp_const_sub, (hγd _ _).deriv, neg_ne_zero]
      exact hne _ _
    · rw [show arc x = γ (start x) from funext fun t => by simp [arc, hx], (hγd _ _).deriv]
      exact hne _ _
  · rw [hμ, hμ]
    have hsmul : ∀ (a b : ℝ) (u v : ℂ), complexDet (a • u) (b • v) = a * b * complexDet u v :=
      fun a b u v => by simp [complexDet]; ring
    have hswap : ∀ u v, complexDet v u = -complexDet u v := fun u v => by
      simp [complexDet]; ring
    rw [hsmul]
    have key : ∀ a b d : ℝ, (0 < a ∧ 0 < b ∧ 0 < d ∨ a < 0 ∧ b < 0 ∧ 0 < d ∨
        0 < a ∧ b < 0 ∧ d < 0 ∨ a < 0 ∧ 0 < b ∧ d < 0) → 0 < a * b * d := by
      rintro a b d (⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩)
      · exact mul_pos (mul_pos ha hb) hd
      · exact mul_pos (mul_pos_of_neg_of_neg ha hb) hd
      · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hb) hd
      · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha hb) hd
    refine key _ _ _ ?_
    have h1 := hμsign (c, s)
    have h2 := hμsign (c, s + 1)
    obtain ⟨hp, hn⟩ := hdet c
    cases hb : D.isPositive c <;> simp only [hb, forall_const, reduceCtorEq, IsEmpty.forall_iff]
      at hp hn <;> fin_cases s <;> simp [isOutgoing, hb] at h1 h2 <;>
      simp [start, isUpper, hswap (V (c, true)) (V (c, false)), h1, h2, hp, hn]
  · refine ⟨-(μ (c, s + 2)) / μ (c, s), ?_, ?_⟩
    · have h1 := hμsign (c, s)
      have h2 := hμsign (c, s + 2)
      rw [show ((c, s + 2) : Fin D.numCrossings × Fin 4) = D.opposite (c, s) from rfl,
        D.isOutgoing_opposite] at h2
      change _ at h2
      have heq : μ (D.opposite (c, s)) = μ (c, s + 2) := rfl
      cases hx : D.isOutgoing (c, s) <;> simp [hx, heq] at h1 h2
      · exact div_pos_of_neg_of_neg (by linarith) h1
      · exact div_pos (by linarith) h1
    · rw [hμ, hμ, show start (c, s + 2) = start (c, s) from
        Prod.ext rfl (isUpper_opposite (c, s)), smul_smul, div_mul_cancel₀, neg_smul, neg_neg]
      intro h0
      have h1 := hμsign (c, s)
      cases hx : D.isOutgoing (c, s) <;> simp [hx, h0] at h1
  · by_contra hne
    have h1 := (hcross c).1
    have h2 : L.shadow (strand (c, true)).1 (strand (c, true)).2 =
        L.shadow (strand (d, true)).1 (strand (d, true)).2 := L.complexShadow_eq_iff.1 hcd
    rcases hgen.double _ _ _ (hstrand _).1 (hstrand _).1 (hstrand _).1 h1 h2 with h | h | h <;>
      simp [hinj.eq_iff, hne] at h
  · rcases hcases x with hx | hx <;> rcases hcases y with hy | hy
    · exact Or.inl (hout x y t u hx hy ht hu hxy)
    · obtain ⟨h1, h2⟩ := hout x (D.edge y) t (1 - u) hx hy ht
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by rw [hrev, sub_sub_cancel]; exact hxy)
      exact Or.inr ⟨by rw [← h1, D.edge_edge], by linarith⟩
    · obtain ⟨h1, h2⟩ := hout (D.edge x) y (1 - t) u hx hy
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ hu (by rw [hrev, sub_sub_cancel]; exact hxy)
      exact Or.inr ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hout (D.edge x) (D.edge y) (1 - t) (1 - u) hx hy
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩
        (by rw [hrev, hrev, sub_sub_cancel, sub_sub_cancel]; exact hxy)
      exact Or.inl ⟨D.edge.injective h1, by linarith⟩

/-- The shadow of a link draws its diagram in the plane. -/
theorem nonempty_planeRealisation (hD : D.IsProjectionOf L) :
    Nonempty D.toUnorientedDiagram.PlaneRealisation :=
  let ⟨hgen, _, h⟩ := hD
  let ⟨R, _⟩ := h.exists_planeRealisation hgen
  ⟨R⟩

/-- The code of a projected link is planar. -/
theorem isPlanar (hD : D.IsProjectionOf L) : D.IsPlanar :=
  hD.nonempty_planeRealisation.elim fun R => R.isPlanar

end IsProjectionOf

/-- A diagram that represents a link is planar. -/
theorem Represents.isPlanar {L : Link} (hD : D.Represents L) : D.IsPlanar :=
  let ⟨_, _, hM⟩ := hD
  hM.isPlanar

end LinkDiagram

/-- An unoriented diagram that represents a link is planar. -/
theorem UnorientedDiagram.Represents.isPlanar {D : UnorientedDiagram} {L : Link}
    (hD : D.Represents L) : D.IsPlanar :=
  let ⟨_, hiso, _, h⟩ := hD
  hiso.isPlanar_iff.1 h.isPlanar

/-- An unoriented diagram of a knot is connected. -/
theorem UnorientedDiagram.Represents.isConnected {D : UnorientedDiagram} {L : Link}
    (hD : D.Represents L) (hL : L.IsKnot) : D.IsConnected :=
  let ⟨_, hiso, _, h⟩ := hD
  (hiso.isKnotDiagram_iff.1 (h.isKnotDiagram_iff.2 hL)).isConnected

end Canon
