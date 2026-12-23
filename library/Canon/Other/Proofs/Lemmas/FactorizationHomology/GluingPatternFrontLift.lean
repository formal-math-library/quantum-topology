import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontImages

/-!
# Small round discs along the loop round a handle

The loop of the standard pair round a handle is represented by discs that shrink, follow the
canonical path down to the bottom of the band, cross it and come back, round in the developed
coordinate with one small radius. The shadow of such discs is, up to the lengths of the framings,
the family of their centres.

## Main definitions

* `Canon.GluingPattern.centreFamily`: the centres of discs, with framings `1`.
* `Canon.GluingPattern.scaleHom`: from the shadow to the centres.
* `Canon.GluingPattern.frontApproach`: the canonical path from either end of the crossing.
* `Canon.GluingPattern.FrontLift`: the round representatives.

## Main results

* `Canon.GluingPattern.pathHom_map_shadow_comp_scaleHom`
* `Canon.GluingPattern.nonempty_frontLift`
-/

open CategoryTheory Set Topology Complex Metric Filter
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ModuleCocone (standard)

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The centres of embedded discs, with framings `1`. -/
def centreFamily (r : ℕ) : C(DiscEmbeddings P.orientation r, P.PointFamily r) where
  toFun e := ⟨fun i => (e.centres i, 1), e.injective_centres, fun _ => one_ne_zero⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    (((P.continuous_eval_embedding i).comp (continuous_id.prodMk continuous_const)).prodMk
      continuous_const)) _

@[simp]
theorem point_centreFamily (e : DiscEmbeddings P.orientation r) (i : Fin r) :
    (P.centreFamily r e).point i = e.centres i :=
  rfl

@[simp]
theorem framing_centreFamily (e : DiscEmbeddings P.orientation r) (i : Fin r) :
    (P.centreFamily r e).framing i = 1 :=
  rfl

theorem order_centreFamily (e : DiscEmbeddings P.orientation r) :
    P.order (P.centreFamily r e) = P.order (P.shadow r e) :=
  P.order_eq_order fun _ _ h => h

/-- The discs are framed by positive reals in their shadow. -/
def HasPositiveFramings (e : DiscEmbeddings P.orientation r) : Prop :=
  ∀ i, ∃ u : ℝ, 0 < u ∧ (P.shadow r e).framing i = u

variable {P} in
/-- Smaller discs with positive factors inside round discs with positive factors. -/
theorem IsRound.hasPositiveFramings_precomp {s : ℕ} {e : DiscEmbeddings P.orientation r}
    {b : Fin r → ℝ} (h : P.IsRound e fun i => b i) (hb : ∀ i, 0 < b i)
    (c : DiscConfiguration s r) (hc : ∀ j, ∃ u : ℝ, 0 < u ∧ c.scale j = u) :
    P.HasPositiveFramings (c.precomp e) := fun j => by
  obtain ⟨t, ht, e'⟩ := (h.precomp c).exists_shadow_framing j
  obtain ⟨u, hu, hs⟩ := hc j
  exact ⟨t * (b (c.target j) * u), mul_pos ht (mul_pos (hb _) hu), by rw [e', hs]; push_cast; ring⟩

/-- The straight class from the shadow to the centres. -/
def scaleHom (e : DiscEmbeddings P.orientation r) :
    (FundamentalGroupoid.mk (P.shadow r e) : FundamentalGroupoid (P.PointFamily r)) ⟶
      ⟨P.centreFamily r e⟩ :=
  P.straightHom _ _ (P.order_centreFamily e).symm

theorem scaleHom_comp_canonicalHom (e : DiscEmbeddings P.orientation r)
    {ν : Equiv.Perm (Fin r)} (h : P.order (P.centreFamily r e) = ν) :
    P.scaleHom e ≫ P.canonicalHom _ h =
      P.canonicalHom _ ((P.order_centreFamily e).symm.trans h) := by
  rw [scaleHom, straightHom_eq ((P.order_centreFamily e).symm.trans h) h, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

variable {P} in
/-- The shadow of moving discs moves as their centres. -/
theorem pathHom_map_shadow_comp_scaleHom {e e' : DiscEmbeddings P.orientation r} (E : Path e e')
    (hE : ∀ t, P.HasPositiveFramings (E t)) :
    pathHom (E.map (P.shadow r).continuous) ≫ P.scaleHom e' =
      P.scaleHom e ≫ pathHom (E.map (P.centreFamily r).continuous) := by
  let f : C(I, P.PointFamily r) := (P.shadow r).comp ⟨E, E.continuous⟩
  let g : C(I, P.PointFamily r) := (P.centreFamily r).comp ⟨E, E.continuous⟩
  have hfr (t : I) (i : Fin r) : ∃ u : ℝ, 0 < u ∧ (g t).framing i = u * (f t).framing i := by
    obtain ⟨u, hu, h⟩ := hE t i
    refine ⟨u⁻¹, inv_pos.2 hu, ?_⟩
    show (1 : ℂ) = _ * (P.shadow r (E t)).framing i
    rw [h, ← ofReal_mul, inv_mul_cancel₀ hu.ne', ofReal_one]
  let K := PointFamily.scaleHomotopy P f g (fun _ _ => rfl) hfr
  have hK (t : I) : pathHom (K.evalAt t) = P.scaleHom (E t) := by
    refine P.pathHom_eq_straightHom (K.evalAt t) (fun i => ?_) (fun u i => ?_) fun u => ?_
    · exact continuous_const (y := P.position ((E t).centres i))
    · obtain ⟨v, hv, h⟩ := hE t i
      show ((1 - (u : ℝ) : ℝ) : ℂ) * (P.shadow r (E t)).framing i + ((u : ℝ) : ℂ) * 1 ∈ slitPlane
      rw [h, mul_one, ← ofReal_mul, ← ofReal_add, ofReal_mem_slitPlane]
      rcases u.2.1.eq_or_lt with e₀ | e₀
      · simpa [← e₀] using hv
      · nlinarith [mul_nonneg (sub_nonneg.2 u.2.2) hv.le]
    · exact P.order_eq_order fun _ _ h => h
  let Z : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have key := pathHom_eq (Path.Homotopic.map_trans_evalAt K Z)
  rw [pathHom_trans, pathHom_trans, hK, hK] at key
  have conv : ∀ (φ : C(DiscEmbeddings P.orientation r, P.PointFamily r))
      (h₀ : φ e = φ (E 0)) (h₁ : φ e' = φ (E 1)),
      pathHom (E.map φ.continuous) =
        pathHom ((Z.map ((φ.comp ⟨E, E.continuous⟩).continuous)).cast h₀ h₁) := fun φ h₀ h₁ =>
    congrArg pathHom (Path.ext rfl)
  rw [conv _ (by rw [E.source]) (by rw [E.target]), conv _ (by rw [E.source]) (by rw [E.target]),
    pathHom_cast, pathHom_cast]
  have move : ∀ {x y : DiscEmbeddings P.orientation r} (h : x = y),
      eqToHom (congrArg FundamentalGroupoid.mk (congrArg (P.shadow r) h)) ≫ P.scaleHom y =
        P.scaleHom x ≫ eqToHom (congrArg FundamentalGroupoid.mk (congrArg (P.centreFamily r) h)) :=
    fun {x y} h => by subst h; simp
  rw [Category.assoc, Category.assoc]
  erw [move E.target, reassoc_of% key, reassoc_of% move E.source.symm]

/-- Composing a path with a map whose values vary continuously on both halves. -/
theorem continuous_comp_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    {x y z : X} (p : Path x y) (q : Path y z) (hp : Continuous fun t => f (p t))
    (hq : Continuous fun t => f (q t)) : Continuous fun t => f (p.trans q t) := by
  let a : Path (f x) (f y) := ⟨⟨_, hp⟩, congrArg f p.source, congrArg f p.target⟩
  let b : Path (f y) (f z) := ⟨⟨_, hq⟩, congrArg f q.source, congrArg f q.target⟩
  refine (a.trans b).continuous.congr fun t => ?_
  simp only [Path.trans_apply]
  split_ifs <;> rfl

/-- Positions move continuously along canonical paths. -/
theorem continuous_position_canonicalPath (c : P.PointFamily r) (i : Fin r) :
    Continuous fun t => P.position ((P.canonicalPath c t).point i) := by
  refine continuous_comp_trans (fun d : P.PointFamily r => P.position (d.point i)) _ _ ?_ ?_
  · show Continuous fun t => P.position ((P.raise c t).point i)
    simp only [position_raise]
    fun_prop
  · refine Continuous.congr ?_ fun t => (P.position_unfold_of_im_pos (im_lineMapPoint_pos
      (P.inHalfPlane_raise c i) (P.inHalfPlane_standardFamily _ i) t)).symm
    simp only [lineMapPoint]
    fun_prop

/-- The canonical path from an end of the crossing of the first point of two. -/
def frontApproach (a : Fin n) (s : I) :
    Path (P.crossingFamily a (isBystander_frontBystanders n 1) s) (P.standardFamily 1) :=
  (P.canonicalPath _).cast rfl
    (congrArg P.standardFamily (P.order_crossingFamily_front a s).symm)

/-- The position of either point on the canonical path from an end of the crossing: raised on the
first half, then straight to its place. -/
theorem position_frontApproach (a : Fin n) (s t : I) (i : Fin 2) :
    P.position ((P.frontApproach a s t).point i) =
      if (t : ℝ) ≤ 1 / 2 then
        P.position ((P.crossingFamily a (isBystander_frontBystanders n 1) s).point i) +
          ((6 * (t : ℝ) : ℝ) : ℂ) * Complex.I
      else ((2 - 2 * (t : ℝ) : ℝ) : ℂ) *
          (P.position ((P.crossingFamily a (isBystander_frontBystanders n 1) s).point i) +
            3 * Complex.I) +
        ((2 * (t : ℝ) - 1 : ℝ) : ℂ) * (((i : ℕ) : ℂ) + Complex.I) := by
  simp only [frontApproach, Path.cast_coe, canonicalPath, Path.trans_apply]
  split_ifs
  · show P.position ((P.raise _ _).point i) = _
    rw [position_raise]
    push_cast
    ring
  · show P.position (P.unfold (lineMapPoint _ _ _)) = _
    rw [P.position_unfold_of_im_pos (im_lineMapPoint_pos
      (P.inHalfPlane_raise _ i) (P.inHalfPlane_standardFamily _ i) _), position_standardFamily,
      P.order_crossingFamily_front, lineMapPoint, position_raise]
    simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, Set.Icc.coe_one]
    push_cast
    ring

/-- The second point stands at height at least `1` and to the right of the first by at least
`1`. -/
def IsFrontClear (c : P.PointFamily 2) : Prop :=
  1 ≤ (P.position (c.point 1)).im ∧
    (P.position (c.point 0)).re + 1 ≤ (P.position (c.point 1)).re

theorem isFrontClear_crossingFamily (a : Fin n) (s : I) :
    P.IsFrontClear (P.crossingFamily a (isBystander_frontBystanders n 1) s) := by
  have h := P.re_position_bandMiddle_lt a s
  rw [IsFrontClear, point_crossingFamily_self,
    P.position_crossingFamily_of_ne a _ s (by decide : (1 : Fin 2) ≠ 0)]
  simp [frontBystanders, -position_bandMap]
  linarith

theorem isFrontClear_frontApproach (a : Fin n) (s t : I) :
    P.IsFrontClear (P.frontApproach a s t) := by
  obtain ⟨h₁, h₂⟩ := P.isFrontClear_crossingFamily a s
  have := t.2.1
  have := t.2.2
  simp only [IsFrontClear, position_frontApproach]
  split_ifs with ht
  · simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    constructor <;> linarith
  · simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_re, zero_im, one_re, one_im]
    constructor <;> nlinarith

variable {P} in
/-- Round discs of radius `ε` move over a path of families. -/
def IsRoundLift (ε : ℝ) {e e' : DiscEmbeddings P.orientation r} (E : Path e e')
    {c c' : P.PointFamily r} (γ : Path c c') : Prop :=
  ∀ t, P.IsRound (E t) (fun _ => ε) ∧ ∀ i, (E t).centres i = (γ t).point i

/-- Discs of one small radius representing the loop of the standard pair round a handle. -/
structure FrontLift (a : Fin n) where
  /-- The radius. -/
  ε : ℝ
  pos : 0 < ε
  /-- The discs over the standard family. -/
  base : DiscEmbeddings P.orientation 2
  /-- The discs at the start of the crossing. -/
  start : DiscEmbeddings P.orientation 2
  /-- The discs at the end of the crossing. -/
  stop : DiscEmbeddings P.orientation 2
  /-- The shrinking of the standard pair. -/
  shrink : Path (standard P.frontDisc 2).as base
  /-- The discs over the approach to the start. -/
  lower : Path start base
  /-- The discs over the crossing. -/
  cross : Path start stop
  /-- The discs over the approach to the end. -/
  upper : Path stop base
  isHalfPlaneRound_shrink : ∀ t, (∃ u ∈ Ioc (0 : ℝ) (1 / 2),
    P.IsHalfPlaneRound (shrink t) fun _ => u) ∧
      ∀ i, P.position ((shrink t).centres i) = ((i : ℕ) : ℂ) + Complex.I
  isRoundLift_lower : IsRoundLift ε lower (P.frontApproach a 0)
  isRoundLift_cross : IsRoundLift ε cross
    (P.crossingPath a (isBystander_frontBystanders n 1))
  isRoundLift_upper : IsRoundLift ε upper (P.frontApproach a 1)
  eq_discFrontLoop : P.discFrontLoop a =
    pathHom shrink ≫ inv (pathHom lower) ≫ pathHom cross ≫ pathHom upper ≫ inv (pathHom shrink)

/-- Squares over the five pieces of such a loop give one over the loop. -/
theorem comp_eq_comp_of_squares {C : Type*} [Category C] {x y y₀ y₁ z z₁ : C} {f : x ⟶ y}
    {g₀ : y₀ ⟶ y} {m : y₀ ⟶ y₁} {g₁ : y₁ ⟶ y} [IsIso f] [IsIso g₀] {k : x ⟶ z} {k' : y ⟶ z}
    {k₀ : y₀ ⟶ z} {k₁ : y₁ ⟶ z₁} {X : z ⟶ z₁} {Y : z₁ ⟶ z} (hf : f ≫ k' = k)
    (h₀ : g₀ ≫ k' = k₀) (hm : m ≫ k₁ = k₀ ≫ X) (h₁ : g₁ ≫ k' = k₁ ≫ Y) :
    (f ≫ inv g₀ ≫ m ≫ g₁ ≫ inv f) ≫ k = k ≫ X ≫ Y := by
  have e₁ : inv f ≫ k = k' := by rw [← hf, IsIso.inv_hom_id_assoc]
  have e₀ : inv g₀ ≫ k₀ = k' := by rw [← h₀, IsIso.inv_hom_id_assoc]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, e₁, h₁, reassoc_of% hm,
    reassoc_of% e₀, ← reassoc_of% hf]

variable {P} in
/-- A square between canonical classes depends on the values of the path alone. -/
theorem pathHom_comp_canonicalHom_congr {c c' d d' : P.PointFamily r} {p : Path c c'}
    {q : Path d d'} (hpq : ∀ t, p t = q t) {ν ν' : Equiv.Perm (Fin r)} {h : P.order c = ν}
    {h' : P.order c' = ν'} {g : P.order d = ν} {g' : P.order d' = ν'}
    {X : (FundamentalGroupoid.mk (P.standardFamily ν) : FundamentalGroupoid (P.PointFamily r)) ⟶
      ⟨P.standardFamily ν'⟩}
    (hq : pathHom q ≫ P.canonicalHom d' g' = P.canonicalHom d g ≫ X) :
    pathHom p ≫ P.canonicalHom c' h' = P.canonicalHom c h ≫ X := by
  obtain rfl : c = d := by rw [← p.source, hpq, q.source]
  obtain rfl : c' = d' := by rw [← p.target, hpq, q.target]
  obtain rfl : p = q := Path.ext (funext hpq)
  exact hq

variable {P} in
/-- A square over the centres of moving discs gives one over their shadow. -/
theorem pathHom_map_shadow_comp_canonicalHom {e e' : DiscEmbeddings P.orientation r}
    {E : Path e e'} (hE : ∀ t, P.HasPositiveFramings (E t)) {ν ν' : Equiv.Perm (Fin r)}
    (h : P.order (P.centreFamily r e) = ν) (h' : P.order (P.centreFamily r e') = ν')
    {X : (FundamentalGroupoid.mk (P.standardFamily ν) : FundamentalGroupoid (P.PointFamily r)) ⟶
      ⟨P.standardFamily ν'⟩}
    (hG : pathHom (E.map (P.centreFamily r).continuous) ≫ P.canonicalHom _ h' =
      P.canonicalHom _ h ≫ X) :
    pathHom (E.map (P.shadow r).continuous) ≫
        P.canonicalHom _ ((P.order_centreFamily e').symm.trans h') =
      P.canonicalHom _ ((P.order_centreFamily e).symm.trans h) ≫ X := by
  rw [← P.scaleHom_comp_canonicalHom e h, ← P.scaleHom_comp_canonicalHom e' h',
    reassoc_of% pathHom_map_shadow_comp_scaleHom E hE, hG, Category.assoc]

variable {P} in
/-- Moving discs whose centres have continuous positions and one order are absorbed. -/
theorem pathHom_map_shadow_absorbed {e e' : DiscEmbeddings P.orientation r} (E : Path e e')
    (hE : ∀ t, P.HasPositiveFramings (E t))
    (hpos : ∀ i, Continuous fun t => P.position ((E t).centres i)) {ν : Equiv.Perm (Fin r)}
    (hord : ∀ t, P.order (P.centreFamily r (E t)) = ν) (h : P.order (P.shadow r e) = ν)
    (h' : P.order (P.shadow r e') = ν) :
    pathHom (E.map (P.shadow r).continuous) ≫ P.canonicalHom _ h' = P.canonicalHom _ h := by
  have := pathHom_map_shadow_comp_canonicalHom hE (ν := ν) (ν' := ν) (X := 𝟙 _)
    ((P.order_centreFamily e).trans h) ((P.order_centreFamily e').trans h') (by
      rw [Category.comp_id]
      exact P.pathHom_comp_canonicalHom (E.map (P.centreFamily r).continuous) hpos
        (fun _ _ => one_mem_slitPlane) hord _ _)
  rwa [Category.comp_id] at this

/-- The image of a loop made of five pieces. -/
theorem map_pieces {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x b b₀ b₁ : X} (S : Path x b) (A₀ : Path b₀ b) (M : Path b₀ b₁) (A₁ : Path b₁ b) :
    (FundamentalGroupoid.map f).map
        (pathHom S ≫ inv (pathHom A₀) ≫ pathHom M ≫ pathHom A₁ ≫ inv (pathHom S)) =
      pathHom (S.map f.continuous) ≫ inv (pathHom (A₀.map f.continuous)) ≫
        pathHom (M.map f.continuous) ≫ pathHom (A₁.map f.continuous) ≫
        inv (pathHom (S.map f.continuous)) := by
  simp only [Functor.map_comp, Functor.map_inv, map_pathHom]
  rfl

/-- The shadow of the image of a loop made of five pieces. -/
theorem map_map_pieces (Φ : C(DiscEmbeddings P.orientation 2, DiscEmbeddings P.orientation r))
    {x b b₀ b₁ : DiscEmbeddings P.orientation 2} (S : Path x b) (A₀ : Path b₀ b) (M : Path b₀ b₁)
    (A₁ : Path b₁ b) :
    (FundamentalGroupoid.map (P.shadow r)).map ((FundamentalGroupoid.map Φ).map
        (pathHom S ≫ inv (pathHom A₀) ≫ pathHom M ≫ pathHom A₁ ≫ inv (pathHom S))) =
      pathHom ((S.map Φ.continuous).map (P.shadow r).continuous) ≫
        inv (pathHom ((A₀.map Φ.continuous).map (P.shadow r).continuous)) ≫
        pathHom ((M.map Φ.continuous).map (P.shadow r).continuous) ≫
        pathHom ((A₁.map Φ.continuous).map (P.shadow r).continuous) ≫
        inv (pathHom ((S.map Φ.continuous).map (P.shadow r).continuous)) :=
  (congrArg _ (map_pieces Φ S A₀ M A₁)).trans (map_pieces (P.shadow r) _ _ _ _)

theorem exists_isRoundLift {c c' : P.PointFamily r} (γ : Path c c') :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (e e' : DiscEmbeddings P.orientation r) (E : Path e e'),
      IsRoundLift ε E γ :=
  (P.eventually_exists_roundLift γ).mono fun _ ⟨E, hE⟩ =>
    ⟨E 0, E 1, ⟨E, rfl, rfl⟩, hE⟩

variable {P} in
theorem IsRoundLift.cast {ε : ℝ} {e e' f f' : DiscEmbeddings P.orientation r} {E : Path e e'}
    {c c' : P.PointFamily r} {γ : Path c c'} (h : IsRoundLift ε E γ) (hf : f = e) (hf' : f' = e') :
    IsRoundLift ε (E.cast hf hf') γ :=
  h

/-- The representatives exist, of every small radius. -/
theorem nonempty_frontLift (a : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : P.FrontLift a, L.ε < δ := by
  let hw := isBystander_frontBystanders n 1
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, (0 < x ∧ x < δ) ∧ x < 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
    exact ⟨⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, hx.2.trans_le (min_le_right _ _)⟩
  obtain ⟨ε, ⟨⟨⟨e₀, f₀, E₀, h₀⟩, e, f, E, h⟩, e₁, f₁, E₁, h₁⟩, ⟨hε, hεδ⟩, hε2⟩ :=
    ((((P.exists_isRoundLift (P.frontApproach a 0)).and
      (P.exists_isRoundLift (P.crossingPath a hw))).and
      (P.exists_isRoundLift (P.frontApproach a 1))).and hsmall).exists
  have hg {e e' : DiscEmbeddings P.orientation 2} (h : P.IsRound e fun _ => (ε : ℂ))
      (h' : P.IsRound e' fun _ => (ε : ℂ)) (hc : ∀ i, e.centres i = e'.centres i) : e = e' :=
    h.ext h' hc
  have d₀ : e = e₀ := hg (E.source ▸ (h 0).1) (E₀.source ▸ (h₀ 0).1) fun i => by
    have a₁ := (h 0).2 i; have a₂ := (h₀ 0).2 i
    rw [E.source, Path.source] at a₁; rw [E₀.source, Path.source] at a₂
    exact a₁.trans a₂.symm
  have d₁ : f = e₁ := hg (E.target ▸ (h 1).1) (E₁.source ▸ (h₁ 0).1) fun i => by
    have a₁ := (h 1).2 i; have a₂ := (h₁ 0).2 i
    rw [E.target, Path.target] at a₁; rw [E₁.source, Path.source] at a₂
    exact a₁.trans a₂.symm
  have d : f₁ = f₀ := hg (E₁.target ▸ (h₁ 1).1) (E₀.target ▸ (h₀ 1).1) fun i => by
    have a₁ := (h₁ 1).2 i; have a₂ := (h₀ 1).2 i
    rw [E₁.target, Path.target] at a₁; rw [E₀.target, Path.target] at a₂
    exact a₁.trans a₂.symm
  obtain ⟨sh, hsh⟩ := DiscEmbeddings.exists_shrink
    (ContinuousMap.const I (standard P.frontDisc 2).as)
    (s := fun t : I => 1 - (1 - 2 * ε) * t) (by fun_prop) fun t => by
      constructor <;> nlinarith [t.2.1, t.2.2, mul_le_mul_of_nonneg_left t.2.2
        (show (0 : ℝ) ≤ 1 - 2 * ε by linarith)]
  have hu (t : I) : 1 - (1 - 2 * ε) * (t : ℝ) ∈ Ioc 0 1 := by
    constructor <;> nlinarith [t.2.1, t.2.2, mul_le_mul_of_nonneg_left t.2.2
      (show (0 : ℝ) ≤ 1 - 2 * ε by linarith)]
  have hval (t : I) (i : Fin 2) (z : PlaneDisc) : P.position ((sh t).1 (i, z)) =
      ((i : ℕ) : ℂ) + Complex.I + (((1 - (1 - 2 * ε) * (t : ℝ)) / 2 : ℝ) : ℂ) * z := by
    have hz : ((1 - (1 - 2 * ε) * (t : ℝ) : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (hu t).1.le]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hu t).2 (norm_nonneg _)
        (mem_ball_zero_iff.1 z.2)
    rw [hsh t i z]
    show P.position ((standard P.frontDisc 2).as.discMap i _) = _
    rw [DiscEmbeddings.discMap_coe _ i ⟨_, hz⟩,
      P.isHalfPlaneRound_standard_two.position_apply i ⟨_, hz⟩, P.position_centres_standard_two]
    push_cast
    ring
  have hcen (t : I) (i : Fin 2) : P.position ((sh t).centres i) = ((i : ℕ) : ℂ) + Complex.I := by
    refine (hval t i planeDiscCentre).trans ?_
    simp [planeDiscCentre]
  have hround (t : I) : P.IsHalfPlaneRound (sh t) fun _ => (1 - (1 - 2 * ε) * (t : ℝ)) / 2 := by
    refine ⟨fun i z => ?_, fun _ => by linarith [(hu t).1], fun i => ?_, fun i j hij => ?_⟩
    · have hpos : 0 < (P.position ((sh t).1 (i, z))).im := by
        have h₁ := (abs_im_le_norm (z : ℂ)).trans_lt (mem_ball_zero_iff.1 z.2)
        rw [abs_lt] at h₁
        rw [hval]
        simp only [add_im, natCast_im, I_im, im_ofReal_mul]
        nlinarith [(hu t).1, (hu t).2]
      rw [P.develop_eq_position hpos, P.develop_eq_position (by rw [hcen]; simp), hval, hcen]
    · rw [hcen]
      simp
      linarith [(hu t).2]
    · rw [hcen, hcen]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith [(hu t).2]
  have hsh₀ : sh 0 = (standard P.frontDisc 2).as := DiscEmbeddings.ext fun i z => by
    refine P.injective_position ?_
    rw [hval, P.isHalfPlaneRound_standard_two.position_apply, P.position_centres_standard_two]
    norm_num
  have hsh₁ : sh 1 = f₀ := by
    refine hg ?_ (E₀.target ▸ (h₀ 1).1) fun i => P.injective_position ?_
    · convert (hround 1).isRound using 2
      push_cast [Set.Icc.coe_one]
      ring
    · have a₂ := (h₀ 1).2 i
      rw [E₀.target, Path.target] at a₂
      rw [hcen, a₂, position_standardFamily]
      rfl
  let S : Path (standard P.frontDisc 2).as f₀ := ⟨⟨sh, sh.continuous⟩, hsh₀, hsh₁⟩
  let C : Path e₀ e₁ := E.cast d₀.symm d₁.symm
  let U : Path e₁ f₀ := E₁.cast rfl d.symm
  refine ⟨⟨ε, hε, f₀, e₀, e₁, S, E₀, C, U, fun t => ⟨⟨_, ⟨?_, ?_⟩, hround t⟩, hcen t⟩, h₀,
    h.cast _ _, h₁.cast _ _, ?_⟩, hεδ⟩
  · nlinarith [t.2.1, t.2.2, mul_le_mul_of_nonneg_left t.2.2
      (show (0 : ℝ) ≤ 1 - 2 * ε by linarith)]
  · nlinarith [t.2.1, t.2.2, mul_le_mul_of_nonneg_left t.2.2
      (show (0 : ℝ) ≤ 1 - 2 * ε by linarith)]
  -- the class of the pieces has the shadow of the loop
  refine (FundamentalGroupoid.map (P.shadow 2)).map_injective ?_
  refine (cancel_mono (P.canonicalHom _ (P.order_shadow_standard 2))).1
    ((P.map_shadow_discFrontLoop a).trans (Eq.symm ?_))
  refine (congrArg (· ≫ _) (map_pieces (P.shadow 2) S E₀ C U)).trans ?_
  have hfr {x : DiscEmbeddings P.orientation 2} (hx : P.IsRound x fun _ => (ε : ℂ)) :
      P.HasPositiveFramings x := fun i => by
    obtain ⟨u, hu, e'⟩ := hx.exists_shadow_framing i
    exact ⟨u * ε, mul_pos hu hε, by rw [e', ofReal_mul]⟩
  have hord₀ (t : I) : P.order (P.centreFamily 2 (E₀ t)) = 1 := by
    refine P.order_eq_iff.2 fun i j hij => ?_
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp only [Equiv.Perm.coe_one, Function.comp_apply, id, key, point_centreFamily, (h₀ t).2]
    exact lexKey_lt_lexKey.2 (.inl (by linarith [(P.isFrontClear_frontApproach a 0 t).2]))
  have hord₁ (t : I) : P.order (P.centreFamily 2 (E₁ t)) = 1 := by
    refine P.order_eq_iff.2 fun i j hij => ?_
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp only [Equiv.Perm.coe_one, Function.comp_apply, id, key, point_centreFamily, (h₁ t).2]
    exact lexKey_lt_lexKey.2 (.inl (by linarith [(P.isFrontClear_frontApproach a 1 t).2]))
  have o₀ (x : DiscEmbeddings P.orientation 2) (hx : P.order (P.centreFamily 2 x) = 1) :
      P.order (P.shadow 2 x) = 1 := (P.order_centreFamily x).symm.trans hx
  have ob : P.order (P.shadow 2 f₀) = 1 := o₀ _ (E₀.target ▸ hord₀ 1)
  have k₀ : P.order (P.shadow 2 e₀) = 1 := o₀ _ (E₀.source ▸ hord₀ 0)
  have k₁ : P.order (P.shadow 2 e₁) = 1 := o₀ _ (E₁.source ▸ hord₁ 0)
  have key := comp_eq_comp_of_squares (k := P.canonicalHom _ (P.order_shadow_standard 2))
    (k' := P.canonicalHom _ ob) (k₀ := P.canonicalHom _ k₀) (k₁ := P.canonicalHom _ k₁)
    (X := pathHom (P.frontLoop a 1)) (Y := 𝟙 _)
    (f := pathHom (S.map (P.shadow 2).continuous)) (g₀ := pathHom (E₀.map (P.shadow 2).continuous))
    (m := pathHom (C.map (P.shadow 2).continuous)) (g₁ := pathHom (U.map (P.shadow 2).continuous))
    ?_ ?_ ?_ ?_
  · rw [Category.comp_id] at key
    exact key
  · refine pathHom_map_shadow_absorbed S (fun t i => ?_) (fun i => ?_) (fun t => ?_) _ _
    · obtain ⟨u, hu, e'⟩ := (hround t).isRound.exists_shadow_framing i
      refine ⟨_, mul_pos hu ?_, e'.trans (ofReal_mul _ _).symm⟩
      nlinarith [t.2.1, t.2.2, mul_le_mul_of_nonneg_left t.2.2
        (show (0 : ℝ) ≤ 1 - 2 * ε by linarith)]
    · exact (continuous_const (y := ((i : ℕ) : ℂ) + Complex.I)).congr fun t => (hcen t i).symm
    · refine P.order_eq_iff.2 fun i j hij => lexKey_lt_lexKey.2 (.inl ?_)
      show (P.position ((sh t).centres i)).re < (P.position ((sh t).centres j)).re
      rw [hcen, hcen]
      simpa using hij
  · refine pathHom_map_shadow_absorbed E₀ (fun t => hfr (h₀ t).1) (fun i => ?_) hord₀ _ _
    exact (P.continuous_position_canonicalPath _ i).congr fun t => by rw [(h₀ t).2]; rfl
  · refine pathHom_map_shadow_comp_canonicalHom (fun t => hfr (h.cast _ _ t).1)
      ((P.order_centreFamily _).trans k₀) ((P.order_centreFamily _).trans k₁)
      (pathHom_comp_canonicalHom_congr (fun t => ?_) (P.crossingPath_comp_canonicalHom a 1))
    exact Subtype.ext (funext fun i => Prod.ext ((h t).2 i) rfl)
  · rw [Category.comp_id]
    refine pathHom_map_shadow_absorbed U (fun t => hfr (h₁ t).1) (fun i => ?_) hord₁ _ _
    exact (P.continuous_position_canonicalPath _ i).congr fun t => by
      show _ = P.position ((E₁ t).centres i)
      rw [(h₁ t).2]
      rfl

end Canon.GluingPattern

end
