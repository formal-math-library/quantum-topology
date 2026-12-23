import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightRoute
import Canon.Other.Proofs.Lemmas.FactorizationHomology.ShadowEquivalence
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternMove
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath
import Canon.Other.Proofs.Lemmas.Topology.GroupoidGeneration

/-!
# Transport of the value at upright pairs to two halves of round discs

Given functors on families with and without a pair and isomorphisms of their values at upright
pairs, the halves of the first of round discs over a family get an isomorphism to the value at the
family through the route to the upright pair. Its naturality along a path in sheets about a family
follows from that of the coordinates of pairs at the ends.

## Main definitions

* `Canon.GluingPattern.halvesValue`: the functor of the values at halves of round discs.
* `Canon.GluingPattern.routeIso`: the isomorphism through the route.
* `Canon.GluingPattern.fuseAppIso`: the isomorphism at the chosen discs over a family.
* `Canon.GluingPattern.IsFuseNatural`: naturality of these isomorphisms along a path class.

## Main results

* `Canon.GluingPattern.isFuseNatural_of_coords`: naturality from coordinates of pairs.
-/

open CategoryTheory Set Topology Filter Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

universe v u

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- Squares over two morphisms make one over their conjugate of a morphism. -/
theorem map_conj_square {D E : Type*} [Groupoid D] [Category E] (F : D ⥤ E) {x x' z z' : D}
    {w w' : E} {T : x ⟶ z} {T' : x' ⟶ z'} {p : z ⟶ z'} {t : F.obj z ⟶ w} {t' : F.obj z' ⟶ w'}
    {b : F.obj x ⟶ w} {b' : F.obj x' ⟶ w'} {q : w ⟶ w'} (hT : F.map T ≫ t = b)
    (hT' : F.map T' ≫ t' = b') (hp : F.map p ≫ t' = t ≫ q) :
    F.map (T ≫ p ≫ inv T') ≫ b' = b ≫ q := by
  rw [← hT, ← hT', Functor.map_comp, Functor.map_comp, Functor.map_inv, Category.assoc,
    Category.assoc, IsIso.inv_hom_id_assoc, hp, Category.assoc]

/-- The isomorphism given by the class of a path. -/
abbrev pathIso {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    (FundamentalGroupoid.mk a : FundamentalGroupoid X) ≅ ⟨b⟩ :=
  (Groupoid.isoEquivHom _ _).symm (pathHom p)

variable {P}

/-- A factor of given length and the argument of an exponential. -/
theorem exp_add_im_mul_I (κ : ℝ) (z : ℂ) :
    exp ((κ : ℂ) + (z.im : ℂ) * Complex.I) = ((Real.exp (κ - z.re) : ℝ) : ℂ) * exp z := by
  rw [ofReal_exp, ← exp_add]
  congr 1
  apply Complex.ext <;> simp

/-- Round discs of given factor length over a family stand over it up to lengths of framings. -/
theorem exists_framing_shadow_coordDiscs {c y : P.PointFamily (r + 1)} {ε : ℝ}
    (h : P.IsUprightIn c y ε) {κ : ℝ} (hκ : κ < Real.log (P.room c / 8)) {Λ : Fin (r + 1) → ℂ}
    (hΛ : P.IsFramingLog y Λ) (i : Fin (r + 1)) :
    ∃ t : ℝ, 0 < t ∧ y.framing i =
      t * (P.shadow (r + 1) (P.coordDiscs c (P.uprightDiscCoords h hκ Λ))).framing i := by
  obtain ⟨t, ht, e⟩ := (P.isRound_coordDiscs (P.uprightDiscCoords h hκ Λ)).exists_shadow_framing i
  refine ⟨(t * Real.exp (κ - (Λ i).re))⁻¹, inv_pos.2 (mul_pos ht (Real.exp_pos _)), ?_⟩
  rw [e, ← hΛ i]
  have := exp_add_im_mul_I κ (Λ i)
  show exp (Λ i) = _ * ((t : ℂ) * exp ((κ : ℂ) + ((Λ i).im : ℂ) * Complex.I))
  rw [this]
  push_cast
  field_simp [Complex.exp_ne_zero, ofReal_ne_zero.2 ht.ne']

theorem point_shadow_coordDiscs {c y : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightIn c y ε)
    {κ : ℝ} (hκ : κ < Real.log (P.room c / 8)) (Λ : Fin (r + 1) → ℂ) (i : Fin (r + 1)) :
    y.point i = (P.shadow (r + 1) (P.coordDiscs c (P.uprightDiscCoords h hκ Λ))).point i :=
  ((P.centres_coordDiscs _ i).trans (h.developChart_symm i)).symm

/-- The straight move of the shadow of round discs over a family to it. -/
def discScale {c y : P.PointFamily (r + 1)} {ε : ℝ}
    (h : P.IsUprightIn c y ε) {κ : ℝ} (hκ : κ < Real.log (P.room c / 8)) {Λ : Fin (r + 1) → ℂ}
    (hΛ : P.IsFramingLog y Λ) :
    Path (P.shadow (r + 1) (P.coordDiscs c (P.uprightDiscCoords h hκ Λ))) y :=
  PointFamily.scalePath P _ _ (point_shadow_coordDiscs h hκ Λ)
    (exists_framing_shadow_coordDiscs h hκ hΛ)

/-- Discs which stay over a path of families up to lengths of framings move as the path. -/
theorem shadow_scale_square {e e' : DiscEmbeddings P.orientation r} {y y' : P.PointFamily r}
    (p : Path e e') (q : Path y y') (hp : ∀ t i, (q t).point i = (P.shadow r (p t)).point i)
    (hf : ∀ t i, ∃ l : ℝ, 0 < l ∧ (q t).framing i = l * (P.shadow r (p t)).framing i)
    (u₀ : Path (P.shadow r e) y) (u₁ : Path (P.shadow r e') y')
    (hu₀ : ∀ (s : I) i, (u₀ s).1 i = ((P.shadow r e).point i,
      ((1 - (s : ℝ) : ℝ) : ℂ) * (P.shadow r e).framing i + ((s : ℝ) : ℂ) * y.framing i))
    (hu₁ : ∀ (s : I) i, (u₁ s).1 i = ((P.shadow r e').point i,
      ((1 - (s : ℝ) : ℝ) : ℂ) * (P.shadow r e').framing i + ((s : ℝ) : ℂ) * y'.framing i)) :
    pathHom (p.map (P.shadow r).continuous) ≫ pathHom u₁ = pathHom u₀ ≫ pathHom q := by
  let F : C(I, P.PointFamily r) :=
    ⟨fun t => P.shadow r (p t), (P.shadow r).continuous.comp p.continuous⟩
  let H := PointFamily.scaleHomotopy P F ⟨q, q.continuous⟩ hp hf
  refine pathHom_eq (trans_homotopic_trans_of_square ⟨fun z : I × I => H (z.2, z.1),
    H.continuous.comp continuous_swap⟩ _ _ _ _ (fun t => ?_) (fun t => ?_) (fun s => ?_)
    fun s => ?_)
  · exact (H.apply_zero t).symm
  · exact (H.apply_one t).symm
  · refine Subtype.ext (funext fun i => ?_)
    rw [hu₀]
    show _ = ((P.shadow r (p 0)).point i,
      _ * (P.shadow r (p 0)).framing i + _ * (q 0).framing i)
    rw [p.source, q.source]
  · refine Subtype.ext (funext fun i => ?_)
    rw [hu₁]
    show _ = ((P.shadow r (p 1)).point i,
      _ * (P.shadow r (p 1)).framing i + _ * (q 1).framing i)
    rw [p.target, q.target]

/-- The coordinates of round discs along a path in sheets about a family. -/
def uprightDiscPath {c y y' : P.PointFamily (r + 1)} {ε ε' : ℝ} (q : Path y y')
    (hm : ∀ t i, (q t).point i ∈ (P.developChart (c.point i)).source ∧
      dist (P.develop ((q t).point i)) (P.develop (c.point i)) < P.room c / 2)
    (h₀ : P.IsUprightIn c y ε) (h₁ : P.IsUprightIn c y' ε') {κ₀ κ₁ : ℝ}
    (hκ₀ : κ₀ < Real.log (P.room c / 8)) (hκ₁ : κ₁ < Real.log (P.room c / 8))
    {Λ₀ Λ₁ : Fin (r + 1) → ℂ} (Λ : Path Λ₀ Λ₁) :
    Path (P.uprightDiscCoords h₀ hκ₀ Λ₀) (P.uprightDiscCoords h₁ hκ₁ Λ₁) where
  toFun t := ⟨(fun i => P.develop ((q t).point i), fun i =>
      (((1 - (t : ℝ)) * κ₀ + (t : ℝ) * κ₁ : ℝ) : ℂ) + ((Λ t i).im : ℂ) * Complex.I), fun i =>
    ⟨mem_ball.2 (hm t i).2, by
      have := convex_Iio (Real.log (P.room c / 8)) hκ₀ hκ₁ (sub_nonneg.2 t.2.2) t.2.1
        (sub_add_cancel _ _)
      simpa using this⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
      (continuous_pi fun i => ?_)) _
    · exact P.develop.continuous.comp ((PointFamily.continuous_point i).comp q.continuous)
    · have := (continuous_apply i).comp Λ.continuous
      fun_prop
  source' := Subtype.ext (by simp [uprightDiscCoords])
  target' := Subtype.ext (by simp [uprightDiscCoords])

theorem coordDiscs_uprightDiscPath_over {c y y' : P.PointFamily (r + 1)} {ε ε' : ℝ} (q : Path y y')
    (hm : ∀ t i, (q t).point i ∈ (P.developChart (c.point i)).source ∧
      dist (P.develop ((q t).point i)) (P.develop (c.point i)) < P.room c / 2)
    (h₀ : P.IsUprightIn c y ε) (h₁ : P.IsUprightIn c y' ε') {κ₀ κ₁ : ℝ}
    (hκ₀ : κ₀ < Real.log (P.room c / 8)) (hκ₁ : κ₁ < Real.log (P.room c / 8))
    {Λ₀ Λ₁ : Fin (r + 1) → ℂ} (Λ : Path Λ₀ Λ₁) (hΛ : ∀ t, P.IsFramingLog (q t) (Λ t))
    (hΛ₀ : P.IsFramingLog y Λ₀) (hΛ₁ : P.IsFramingLog y' Λ₁) :
    pathHom (((uprightDiscPath q hm h₀ h₁ hκ₀ hκ₁ Λ).map (P.coordDiscs c).continuous).map
        (P.shadow (r + 1)).continuous) ≫ pathHom (discScale h₁ hκ₁ hΛ₁) =
      pathHom (discScale h₀ hκ₀ hΛ₀) ≫ pathHom q := by
  refine shadow_scale_square _ q (fun t i => ?_) (fun t i => ?_) _ _
    (fun s i => PointFamily.scalePath_apply P _ _ _ _ s i)
    fun s i => PointFamily.scalePath_apply P _ _ _ _ s i
  · refine ((P.centres_coordDiscs _ i).trans ?_).symm
    show (P.developChart (c.point i)).symm (P.develop ((q t).point i)) = _
    rw [P.coe_developChart (c.point i)]
    exact (P.developChart _).left_inv (hm t i).1
  · obtain ⟨l, hl, e⟩ :=
      (P.isRound_coordDiscs (uprightDiscPath q hm h₀ h₁ hκ₀ hκ₁ Λ t)).exists_shadow_framing i
    set κ := (1 - (t : ℝ)) * κ₀ + (t : ℝ) * κ₁
    refine ⟨(l * Real.exp (κ - (Λ t i).re))⁻¹, inv_pos.2 (mul_pos hl (Real.exp_pos _)), ?_⟩
    show _ = _ * (P.shadow (r + 1)
      (P.coordDiscs c (uprightDiscPath q hm h₀ h₁ hκ₀ hκ₁ Λ t))).framing i
    rw [e, ← hΛ t i]
    have := exp_add_im_mul_I κ (Λ t i)
    show exp (Λ t i) = _ * ((l : ℂ) * exp ((κ : ℂ) + ((Λ t i).im : ℂ) * Complex.I))
    rw [this]
    push_cast
    field_simp [Complex.exp_ne_zero, ofReal_ne_zero.2 hl.ne']

/-- Near a family in sheets with a continuous position of the first point, short upright pairs are
in the sheets. -/
theorem eventually_isUprightIn {Z : Type*} [TopologicalSpace Z] {f : Z → P.PointFamily (r + 1)}
    {z₀ : Z} (hf : ContinuousAt f z₀)
    (hp : ContinuousAt (fun z => P.position ((f z).point 0)) z₀) {c : P.PointFamily (r + 1)}
    (hm : ∀ i, (f z₀).point i ∈ (P.developChart (c.point i)).source)
    (hd : ∀ i, dist (P.develop ((f z₀).point i)) (P.develop (c.point i)) < P.room c / 2) :
    ∀ᶠ x in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ), P.IsUprightIn c (f x.1) x.2 := by
  classical
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (∀ i o, i ≠ 0 → P.CanLand (f z₀) i o →
      3 * δ < dist (P.landing (f z₀) i o) (P.position ((f z₀).point 0))) ∧ 0 < δ := by
    refine ((eventually_all.2 fun i => eventually_all.2 fun o => ?_).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    by_cases h : i ≠ 0 ∧ P.CanLand (f z₀) i o
    · have hne : P.landing (f z₀) i o ≠ P.position ((f z₀).point 0) := fun e => by
        refine h.1 (P.injective_landing (c := f z₀) (o := Function.update (fun _ => none) i o)
          (fun j => ?_) ?_)
        · rcases eq_or_ne j i with rfl | hj
          · simpa using h.2
          · simp [Function.update_of_ne hj, CanLand]
        · simpa [Function.update_of_ne h.1.symm, landing] using e
      have ht : Tendsto (fun δ : ℝ => 3 * δ) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const_mul (3 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
      exact (ht.eventually_lt_const (dist_pos.2 hne)).mono fun _ h' _ _ => h'
    · exact Eventually.of_forall fun _ h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  have hi : ∀ i, ContinuousAt (fun z => (f z).point i) z₀ := fun i =>
    (PointFamily.continuous_point i).continuousAt.comp hf
  have hmem : ∀ᶠ x in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ), 0 < x.2 :=
    tendsto_snd.eventually eventually_mem_nhdsWithin
  have hlift : Tendsto (fun x : Z × ℝ => P.liftPoint ((f x.1).point 0) x.2)
      (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 ((f z₀).point 0)) := by
    have := (P.continuousOn_unfold _ (mem_range_self ((f z₀).point 0))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (hp.tendsto.comp tendsto_fst).add
          (((continuous_ofReal.tendsto 0).comp
            ((tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_snd)).mul_const Complex.I),
        hmem.mono fun x hx => P.add_mul_I_mem_range_position ((f x.1).point 0) (le_of_lt hx)⟩)
    rwa [P.unfold_position] at this
  have h₁ : ∀ᶠ x in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ i, ∃ o, P.CanLand (f z₀) i o ∧
      dist (P.position ((f x.1).point i)) (P.landing (f z₀) i o) < δ :=
    tendsto_fst.eventually (eventually_all.2 fun i =>
      (hf.tendsto.eventually (P.eventually_dist_landing (f z₀) i hδ0)))
  have h₂ : ∀ᶠ x in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ),
      dist (P.position ((f x.1).point 0)) (P.position ((f z₀).point 0)) < δ :=
    (hp.tendsto.comp tendsto_fst).eventually (Metric.ball_mem_nhds _ hδ0)
  have h₃ : ∀ᶠ x in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ i,
      (f x.1).point i ∈ (P.developChart (c.point i)).source ∧
        dist (P.develop ((f x.1).point i)) (P.develop (c.point i)) < P.room c / 2 :=
    tendsto_fst.eventually (eventually_all.2 fun i =>
    ((hi i).eventually_mem ((P.developChart (c.point i)).open_source.mem_nhds (hm i))).and
      (((P.develop.continuous.continuousAt.comp (hi i)).dist continuousAt_const).eventually_lt
        continuousAt_const (hd i)))
  have h₄ := hlift.eventually ((P.developChart (c.point 0)).open_source.mem_nhds (hm 0))
  have hR : (0 : ℝ) < P.room c / 4 := by linarith [(P.isRoom_room c).pos]
  have h₅ : ∀ᶠ x in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ),
      dist (P.develop (P.liftPoint ((f x.1).point 0) x.2)) (P.develop ((f x.1).point 0)) <
        P.room c / 4 := by
    have := ((P.develop.continuous.tendsto _).comp hlift).dist
      ((P.develop.continuous.continuousAt.comp (hi 0)).tendsto.comp
        (tendsto_fst (g := 𝓝[>] (0 : ℝ))))
    simp only [Function.comp_def, dist_self] at this
    exact this.eventually_lt_const hR
  have h₆ : ∀ᶠ x in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ), x.2 < min δ 1 :=
    tendsto_snd.eventually (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (lt_min hδ0 one_pos)))
  filter_upwards [hmem, h₁, h₂, h₃, h₄, h₅, h₆] with x hx h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨⟨⟨hx, h₆.trans_le (min_le_right _ _)⟩, fun i hre him => ?_⟩,
    fun i => (h₃ i).1, fun i => (h₃ i).2, h₄, h₅⟩
  obtain ⟨o, ho, hd'⟩ := h₁ i
  have h' := hδ i o (fun e => by simp [e] at him) ho
  have : δ < dist (P.position ((f x.1).point i)) (P.position ((f x.1).point 0)) := by
    have := dist_triangle4 (P.landing (f z₀) i o) (P.position ((f x.1).point i))
      (P.position ((f x.1).point 0)) (P.position ((f z₀).point 0))
    rw [dist_comm] at hd'
    linarith
  rw [Complex.dist_of_re_eq hre, Real.dist_eq, abs_of_pos (sub_pos.2 him)] at this
  linarith [min_le_left δ 1]

/-- Two systems of sheets agree near the points which they share. -/
theorem exists_sheets_agree {c c' y : P.PointFamily r}
    (h : ∀ i, y.point i ∈ (P.developChart (c.point i)).source)
    (h' : ∀ i, y.point i ∈ (P.developChart (c'.point i)).source) :
    ∃ δ, 0 < δ ∧ ∀ i, ∀ z ∈ ball (P.develop (y.point i)) δ,
      (P.developChart (c.point i)).symm z = (P.developChart (c'.point i)).symm z := by
  have key : ∀ i, ∀ᶠ z in 𝓝 (P.develop (y.point i)),
      (P.developChart (c.point i)).symm z = (P.developChart (c'.point i)).symm z := fun i => by
    set e := P.developChart (c.point i)
    set e' := P.developChart (c'.point i)
    have ht : P.develop (y.point i) ∈ e.target := by
      rw [P.coe_developChart (c.point i)]
      exact e.map_source (h i)
    have hv : e.symm (P.develop (y.point i)) = y.point i := by
      rw [P.coe_developChart (c.point i)]
      exact e.left_inv (h i)
    have hc := (e.continuousAt_symm ht).preimage_mem_nhds
      (t := e'.source) (e'.open_source.mem_nhds (by rw [hv]; exact h' i))
    filter_upwards [hc, e.open_target.mem_nhds ht] with z hz hz'
    conv_rhs => rw [← P.develop_developChart_symm (c.point i) hz', P.coe_developChart (c'.point i)]
    exact (e'.left_inv hz).symm
  obtain ⟨δ, hδ, hpos⟩ := ((eventually_all.2 fun i => (Metric.mem_nhds_iff.1 (key i)).elim
    fun d hd => (eventually_le_nhds hd.1).mono fun δ (hδ : δ ≤ d) =>
      (ball_subset_ball hδ).trans hd.2).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  exact ⟨δ, hpos, fun i z hz => hδ i hz⟩

/-- The straight moves to a family from the shadows of equal discs agree. -/
theorem eqToHom_discScale {c c' y : P.PointFamily (r + 1)} {ε ε' : ℝ} (h : P.IsUprightIn c y ε)
    (h' : P.IsUprightIn c' y ε') {κ : ℝ} (hκ : κ < Real.log (P.room c / 8))
    (hκ' : κ < Real.log (P.room c' / 8)) {Λ Λ' : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ)
    (hΛ' : P.IsFramingLog y Λ') :
    (FundamentalGroupoid.map (P.shadow (r + 1))).map (eqToHom (congrArg FundamentalGroupoid.mk
        (P.coordDiscs_uprightDiscCoords h h' hκ hκ' hΛ hΛ'))) ≫ pathHom (discScale h hκ hΛ) =
      pathHom (discScale h' hκ' hΛ') := by
  have : ∀ {d d' : DiscEmbeddings P.orientation (r + 1)} (e : d' = d) (hp hf hp' hf'),
      (FundamentalGroupoid.map (P.shadow (r + 1))).map
          (eqToHom (congrArg FundamentalGroupoid.mk e)) ≫
          pathHom (PointFamily.scalePath P (P.shadow (r + 1) d) y hp hf) =
        pathHom (PointFamily.scalePath P (P.shadow (r + 1) d') y hp' hf') := by
    rintro d d' rfl hp hf hp' hf'
    exact (congrArg (· ≫ _) ((FundamentalGroupoid.map (P.shadow (r + 1))).map_id _)).trans
      (Category.id_comp _)
  exact this (P.coordDiscs_uprightDiscCoords h h' hκ hκ' hΛ hΛ') _ _ _ _

variable {C : Type u} [Category.{v} C] (V₂ : FundamentalGroupoid (P.PointFamily (r + 2)) ⥤ C)
  (V₁ : FundamentalGroupoid (P.PointFamily (r + 1)) ⥤ C)
  (B : ∀ (c : P.PointFamily (r + 1)) (ε : ℝ) (h : P.IsUprightLength c ε),
    V₂.obj ⟨P.upright c ε h⟩ ≅ V₁.obj ⟨c⟩)

/-- The values at the halves of the first of round discs, as a functor of the discs. -/
def halvesValue : FundamentalGroupoid (DiscEmbeddings P.orientation (r + 1)) ⥤ C :=
  FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙
    FundamentalGroupoid.map (P.shadow (r + 2)) ⋙ V₂

/-- The value at the halves of round discs over a family is that at the family, through the route
to the upright pair. -/
def routeIso {c y : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightIn c y ε) {κ : ℝ}
    (hκ : κ < Real.log (P.room c / 8)) {Λ : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ) :
    (halvesValue V₂).obj ⟨P.coordDiscs c (P.uprightDiscCoords h hκ Λ)⟩ ≅ V₁.obj ⟨y⟩ :=
  V₂.mapIso (pathIso (P.uprightRoute h hκ hΛ)) ≪≫ B y ε h.length

theorem routeIso_hom {c y : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightIn c y ε) {κ : ℝ}
    (hκ : κ < Real.log (P.room c / 8)) {Λ : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ) :
    (routeIso V₂ V₁ B h hκ hΛ).hom =
      V₂.map (pathHom (P.uprightRoute h hκ hΛ)) ≫ (B y ε h.length).hom :=
  rfl

variable {V₂ V₁ B}

/-- If pairs with given coordinates at the ends move to the moved value at the merged point, the
isomorphisms through the routes commute with the motion of the round discs. -/
theorem routeIso_natural {c y y' : P.PointFamily (r + 1)} {ε ε' : ℝ} (q : Path y y')
    (h₀ : P.IsUprightIn c y ε) (h₁ : P.IsUprightIn c y' ε') {κ₀ κ₁ : ℝ}
    (hκ₀ : κ₀ < Real.log (P.room c / 8)) (hκ₁ : κ₁ < Real.log (P.room c / 8))
    {Λ₀ Λ₁ : Fin (r + 1) → ℂ} (hΛ₀ : P.IsFramingLog y Λ₀) (hΛ₁ : P.IsFramingLog y' Λ₁)
    (p : Path (P.uprightDiscCoords h₀ hκ₀ Λ₀) (P.uprightDiscCoords h₁ hκ₁ Λ₁))
    (w : Path (P.uprightCoords h₀ hΛ₀) (P.uprightCoords h₁ hΛ₁))
    (hw : V₂.map (pathHom ((w.map (P.pairFamily c).continuous).cast
        (P.pairFamily_uprightCoords h₀ hΛ₀).symm (P.pairFamily_uprightCoords h₁ hΛ₁).symm)) ≫
          (B y' ε' h₁.length).hom =
        (B y ε h₀.length).hom ≫ V₁.map (pathHom q)) :
    (halvesValue V₂).map (pathHom (p.map (P.coordDiscs c).continuous)) ≫
        (routeIso V₂ V₁ B h₁ hκ₁ hΛ₁).hom =
      (routeIso V₂ V₁ B h₀ hκ₀ hΛ₀).hom ≫ V₁.map (pathHom q) := by
  have e := congrArg (fun f => V₂.map f)
    (pathHom_eq (P.uprightRoute_natural h₀ h₁ hκ₀ hκ₁ hΛ₀ hΛ₁ p w))
  simp only [pathHom_trans, Functor.map_comp] at e
  show V₂.map (pathHom (p.map (P.shadowPair c).continuous)) ≫
      V₂.map (pathHom (P.uprightRoute h₁ hκ₁ hΛ₁)) ≫ (B y' ε' h₁.length).hom =
    (V₂.map (pathHom (P.uprightRoute h₀ hκ₀ hΛ₀)) ≫ (B y ε h₀.length).hom) ≫ V₁.map (pathHom q)
  rw [Category.assoc, ← hw, ← Category.assoc, e, Category.assoc]

/-- The isomorphisms through the routes in two systems of sheets which agree near the points. -/
theorem routeIso_centre {c c' y : P.PointFamily (r + 1)} {ε δ : ℝ}
    (h : P.IsUprightIn c y ε) (h' : P.IsUprightIn c' y ε) (hδ : 0 < δ)
    (hs : ∀ i, ∀ z ∈ ball (P.develop (y.point i)) δ,
      (P.developChart (c.point i)).symm z = (P.developChart (c'.point i)).symm z)
    (hε : dist (P.develop (P.liftPoint (y.point 0) ε)) (P.develop (y.point 0)) < δ / 2)
    {κ : ℝ} (hκδ : κ < Real.log (δ / 2)) (hκ : κ < Real.log (P.room c / 8))
    (hκ' : κ < Real.log (P.room c' / 8)) {Λ Λ' : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ)
    (hΛ' : P.IsFramingLog y Λ') :
    (routeIso V₂ V₁ B h' hκ' hΛ').hom =
      eqToHom (congrArg (fun e => (halvesValue V₂).obj ⟨e⟩)
        (P.coordDiscs_uprightDiscCoords h h' hκ hκ' hΛ hΛ')) ≫
      (routeIso V₂ V₁ B h hκ hΛ).hom := by
  obtain ⟨e, he⟩ := P.uprightRoute_centre h h' hδ hs hε hκδ hκ hκ' hΛ hΛ'
  have : P.uprightRoute h' hκ' hΛ' = (P.uprightRoute h hκ hΛ).cast e rfl :=
    Path.ext (funext fun t => (he t).symm)
  rw [routeIso_hom, routeIso_hom, this, pathHom_cast, eqToHom_refl, Category.comp_id,
    Functor.map_comp, eqToHom_map, Category.assoc]
  rfl

variable (P) in
/-- A family has short upright pairs in the sheets about it. -/
theorem exists_upright_bound (c : P.PointFamily (r + 1)) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, P.IsUprightIn c c ε := by
  have h := eventually_isUprightIn (f := fun _ : Unit => c) (z₀ := ()) continuousAt_const
    continuousAt_const (c := c) (fun i => P.mem_developChart_source _) fun i => by
      simpa using (P.isRoom_room c).pos
  rw [nhds_discrete, pure_prod] at h
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (Filter.eventually_map.1 h)
  exact ⟨u, hu, fun ε hε => hu' hε⟩

variable (P) in
/-- The chosen bound on the upright pairs in the sheets about a family. -/
def uprightBound (c : P.PointFamily (r + 1)) : ℝ := (P.exists_upright_bound c).choose

theorem isUprightIn_of_mem_Ioc {c : P.PointFamily (r + 1)} {ε : ℝ}
    (h : ε ∈ Ioc 0 (P.uprightBound c)) : P.IsUprightIn c c ε :=
  (P.exists_upright_bound c).choose_spec.2 ε h

theorem isUprightIn_uprightBound (c : P.PointFamily (r + 1)) :
    P.IsUprightIn c c (P.uprightBound c) :=
  isUprightIn_of_mem_Ioc (right_mem_Ioc.2 (P.exists_upright_bound c).choose_spec.1)

theorem log_room_div_lt (c : P.PointFamily (r + 1)) :
    Real.log (P.room c / 16) < Real.log (P.room c / 8) :=
  Real.log_lt_log (by linarith [(P.isRoom_room c).pos]) (by linarith [(P.isRoom_room c).pos])

variable (V₂ V₁ B)

/-- The isomorphism at the chosen discs over a family. -/
def fuseAppIso (c : P.PointFamily (r + 1)) :
    (P.discLift ⋙ halvesValue V₂).obj ⟨c⟩ ≅ V₁.obj ⟨c⟩ :=
  routeIso V₂ V₁ B (isUprightIn_uprightBound c) (log_room_div_lt c) (P.isFramingLog_log c)

/-- The isomorphisms at the chosen discs commute with a class of paths. -/
def IsFuseNatural : MorphismProperty (FundamentalGroupoid (P.PointFamily (r + 1))) :=
  fun x y f => (P.discLift ⋙ halvesValue V₂).map f ≫ (fuseAppIso V₂ V₁ B y.as).hom =
    (fuseAppIso V₂ V₁ B x.as).hom ≫ V₁.map f

instance isMultiplicative_isFuseNatural : (IsFuseNatural V₂ V₁ B).IsMultiplicative where
  id_mem x := by simp [IsFuseNatural]
  comp_mem {x y z} f g hf hg := by
    show _ = _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf,
      Category.assoc]

variable {V₂ V₁ B}

theorem isFuseNatural_inv {x y : FundamentalGroupoid (P.PointFamily (r + 1))} (f : x ⟶ y)
    (h : IsFuseNatural V₂ V₁ B f) : IsFuseNatural V₂ V₁ B (Groupoid.inv f) := by
  rw [Groupoid.inv_eq_inv]
  show _ = _
  rw [Functor.map_inv, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
  exact h.symm

/-- Along a constant family the coordinates of the upright pairs shorten as the upright pairs. -/
def shortenCoords {c : P.PointFamily (r + 1)} {ε ε' : ℝ} (hε : ε' ∈ Ioc 0 (P.uprightBound c))
    (hε₀ : ε ∈ Ioc 0 (P.uprightBound c)) {Λ : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog c Λ) :
    Path (P.uprightCoords (isUprightIn_of_mem_Ioc hε₀) hΛ)
      (P.uprightCoords (isUprightIn_of_mem_Ioc hε) hΛ) where
  toFun s := P.uprightCoords (isUprightIn_of_mem_Ioc (c := c)
    (show (1 - (s : ℝ)) * ε + (s : ℝ) * ε' ∈ _ from
      convex_Ioc _ _ hε₀ hε (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _))) hΛ
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_const.prodMk (Continuous.prodMk ?_ continuous_const)) _
    refine Continuous.add (Continuous.clog ?_ fun s => P.uprightChord_mem_slitPlane
      (isUprightIn_of_mem_Ioc (convex_Ioc _ _ hε₀ hε (sub_nonneg.2 s.2.2) s.2.1
        (sub_add_cancel _ _))).length) continuous_const
    exact (P.develop.continuous.comp (P.continuous_liftPoint (f := fun _ : I => c.point 0)
      continuous_const (by fun_prop) fun s =>
        (convex_Ioc _ _ hε₀ hε (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)).1.le)).sub
      continuous_const
  source' := Subtype.ext (by simp [uprightCoords])
  target' := Subtype.ext (by simp [uprightCoords])

variable (V₂ V₁ B) in
/-- The isomorphisms at upright pairs commute with paths on which the position and the principal
logarithm of the framing of the first point are continuous. -/
def IsUprightNatural : Prop :=
  ∀ ⦃c c' : P.PointFamily (r + 1)⦄ ⦃ε ε' : ℝ⦄ (q : Path c c')
    (hp : Continuous fun t => P.position ((q t).point 0))
    (_ : Continuous fun t => log ((q t).framing 0)) (g : Path ε ε')
    (hg : ∀ t, P.IsUprightLength (q t) (g t)) (h : P.IsUprightLength c ε)
    (h' : P.IsUprightLength c' ε'),
    V₂.map (pathHom (P.uprightPath q hp g hg h h')) ≫ (B c' ε' h').hom =
      (B c ε h).hom ≫ V₁.map (pathHom q)

/-- For short upright pairs and small discs the chosen isomorphism is the one through the route in
any sheets, after a class of discs over the constant family. -/
theorem exists_shrink (hB : IsUprightNatural V₂ V₁ B) {c y : P.PointFamily (r + 1)}
    (hm : ∀ i, y.point i ∈ (P.developChart (c.point i)).source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (h : P.IsUprightIn c y ε) {Λ : Fin (r + 1) → ℂ}
      (hΛ : P.IsFramingLog y Λ), ∀ᶠ κ in atBot, ∀ hκ : κ < Real.log (P.room c / 8),
        ∃ T : (FundamentalGroupoid.mk (P.baseDiscs y) : FundamentalGroupoid _) ⟶
          ⟨P.coordDiscs c (P.uprightDiscCoords h hκ Λ)⟩,
        (FundamentalGroupoid.map (P.shadow (r + 1))).map T ≫ pathHom (discScale h hκ hΛ) =
            (P.baseScaleIso y).hom ∧
          (halvesValue V₂).map T ≫ (routeIso V₂ V₁ B h hκ hΛ).hom =
            (fuseAppIso V₂ V₁ B y).hom := by
  obtain ⟨δ, hδ, hs⟩ := exists_sheets_agree hm fun i => P.mem_developChart_source (y.point i)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (P.uprightBound y) ∧
      dist (P.develop (P.liftPoint (y.point 0) ε)) (P.develop (y.point 0)) < δ / 2 := by
    refine Eventually.and (Ioc_mem_nhdsGT (isUprightIn_uprightBound y).length.1.1) ?_
    have hl : Continuous fun ε : ℝ => P.develop (P.liftPoint (y.point 0) (max ε 0)) :=
      P.develop.continuous.comp (P.continuous_liftPoint (f := fun _ : ℝ => y.point 0)
        continuous_const (continuous_id.max continuous_const) fun _ => le_max_right _ _)
    have := (((hl.dist (continuous_const (y := P.develop (y.point 0)))).tendsto' (0 : ℝ) 0
      (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually_lt_const
        (half_pos hδ)
    filter_upwards [this, eventually_mem_nhdsWithin] with ε h hε
    rwa [max_eq_left hε.le] at h
  filter_upwards [hsmall] with ε ⟨hε, hεδ⟩ h Λ hΛ
  filter_upwards [eventually_lt_atBot (Real.log (δ / 2)),
    eventually_lt_atBot (Real.log (P.room y / 8))] with κ hκδ hκ' hκ
  let h₀ := isUprightIn_uprightBound y
  let h₁ := isUprightIn_of_mem_Ioc hε
  let q := Path.refl y
  have hsheet : ∀ (t : I) i, (q t).point i ∈ (P.developChart (y.point i)).source ∧
      dist (P.develop ((q t).point i)) (P.develop (y.point i)) < P.room y / 2 := fun t i =>
    ⟨P.mem_developChart_source _, by simpa [q] using (P.isRoom_room y).pos⟩
  let hl := P.isFramingLog_log y
  let p := uprightDiscPath q hsheet h₀ h₁ (log_room_div_lt y) hκ'
    (Path.refl fun i => log (y.framing i))
  let T : (FundamentalGroupoid.mk (P.baseDiscs y) : FundamentalGroupoid _) ⟶
      ⟨P.coordDiscs c (P.uprightDiscCoords h hκ Λ)⟩ :=
    pathHom (p.map (P.coordDiscs y).continuous) ≫ eqToHom (congrArg FundamentalGroupoid.mk
      (P.coordDiscs_uprightDiscCoords h h₁ hκ hκ' hΛ hl))
  have over : pathHom ((p.map (P.coordDiscs y).continuous).map (P.shadow (r + 1)).continuous) ≫
      pathHom (discScale h₁ hκ' hl) = pathHom (discScale h₀ (log_room_div_lt y) hl) :=
    (coordDiscs_uprightDiscPath_over q hsheet h₀ h₁ (log_room_div_lt y) hκ'
      (Path.refl fun i => log (y.framing i)) (fun _ => hl) hl hl).trans (Category.comp_id _)
  have hends : ∀ s : I, (1 - (s : ℝ)) * P.uprightBound y + (s : ℝ) * ε ∈
      Ioc 0 (P.uprightBound y) := fun s =>
    convex_Ioc _ _ (right_mem_Ioc.2 h₀.length.1.1) hε (sub_nonneg.2 s.2.2) s.2.1
      (sub_add_cancel _ _)
  let g : Path (P.uprightBound y) ε :=
    { toFun := fun s => (1 - (s : ℝ)) * P.uprightBound y + (s : ℝ) * ε
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let w := shortenCoords hε (right_mem_Ioc.2 h₀.length.1.1) hl
  have hw : (w.map (P.pairFamily y).continuous).cast
      (P.pairFamily_uprightCoords h₀ hl).symm (P.pairFamily_uprightCoords h₁ hl).symm =
      P.uprightPath q (continuous_const (y := P.position (y.point 0))) g
          (fun s => (isUprightIn_of_mem_Ioc (hends s)).length)
        h₀.length h₁.length :=
    Path.ext (funext fun s => P.pairFamily_uprightCoords (isUprightIn_of_mem_Ioc (hends s)) hl)
  have hroute := routeIso_natural (V₂ := V₂) (V₁ := V₁) (B := B) q h₀ h₁ (log_room_div_lt y) hκ'
    hl hl p w (by
      rw [hw]
      exact hB q (continuous_const (y := P.position (y.point 0)))
        (continuous_const (y := log (y.framing 0))) g _ _ _)
  refine ⟨T, ?_, ?_⟩
  · exact ((congrArg (· ≫ pathHom (discScale h hκ hΛ)) (Functor.map_comp _ _ _)).trans
      (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·)
        (eqToHom_discScale h h₁ hκ hκ' hΛ hl)).trans over)
  · refine ((congrArg (· ≫ (routeIso V₂ V₁ B h hκ hΛ).hom) (Functor.map_comp _ _ _)).trans
      (Category.assoc _ _ _)).trans (Eq.trans ?_ (hroute.trans ?_))
    · rw [routeIso_centre h h₁ hδ hs hεδ hκδ hκ hκ' hΛ hl, eqToHom_map]
      rfl
    · exact (congrArg (_ ≫ ·) (V₁.map_id _)).trans (Category.comp_id _)

/-- Paths in sheets about a family are natural when pairs with coordinates at the ends move to
the moved values. -/
theorem isFuseNatural_of_coords (hB : IsUprightNatural V₂ V₁ B) {c y y' : P.PointFamily (r + 1)}
    (q : Path y y') (hm : ∀ t i, (q t).point i ∈ (P.developChart (c.point i)).source ∧
      dist (P.develop ((q t).point i)) (P.develop (c.point i)) < P.room c / 2)
    {Λ₀ Λ₁ : Fin (r + 1) → ℂ} (Λ : Path Λ₀ Λ₁) (hΛ : ∀ t, P.IsFramingLog (q t) (Λ t))
    (hw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (h : P.IsUprightIn c y ε) (h' : P.IsUprightIn c y' ε)
      (hΛ₀ : P.IsFramingLog y Λ₀) (hΛ₁ : P.IsFramingLog y' Λ₁)
      (w : Path (P.uprightCoords h hΛ₀) (P.uprightCoords h' hΛ₁)),
      V₂.map (pathHom ((w.map (P.pairFamily c).continuous).cast
          (P.pairFamily_uprightCoords h hΛ₀).symm (P.pairFamily_uprightCoords h' hΛ₁).symm)) ≫
            (B y' ε h'.length).hom =
          (B y ε h.length).hom ≫ V₁.map (pathHom q)) :
    HoldsAlong (IsFuseNatural V₂ V₁ B) q := by
  have hm₀ : ∀ i, y.point i ∈ (P.developChart (c.point i)).source := fun i => by
    simpa using (hm 0 i).1
  have hm₁ : ∀ i, y'.point i ∈ (P.developChart (c.point i)).source := fun i => by
    simpa using (hm 1 i).1
  obtain ⟨ε, ⟨h, h', hΛ₀, hΛ₁, w, hw⟩, hs, hs'⟩ :=
    (hw.and ((exists_shrink hB hm₀).and (exists_shrink hB hm₁))).exists
  obtain ⟨κ₀, hκ₀, hsκ⟩ :=
    ((eventually_lt_atBot (Real.log (P.room c / 8))).and (hs h hΛ₀)).exists
  obtain ⟨κ₁, hκ₁, hsκ'⟩ :=
    ((eventually_lt_atBot (Real.log (P.room c / 8))).and (hs' h' hΛ₁)).exists
  obtain ⟨T, hT, hTv⟩ := hsκ hκ₀
  obtain ⟨T', hT', hTv'⟩ := hsκ' hκ₁
  let p := uprightDiscPath q hm h h' hκ₀ hκ₁ Λ
  have over := coordDiscs_uprightDiscPath_over q hm h h' hκ₀ hκ₁ Λ hΛ hΛ₀ hΛ₁
  have hlift : P.discLift.map (pathHom q) =
      T ≫ pathHom (p.map (P.coordDiscs c).continuous) ≫ inv T' := by
    exact P.discLift_map _ _
      (map_conj_square (FundamentalGroupoid.map (P.shadow (r + 1))) hT hT' over)
  show (halvesValue V₂).map (P.discLift.map (pathHom q)) ≫ _ =
    (fuseAppIso V₂ V₁ B y).hom ≫ V₁.map (pathHom q)
  exact (congrArg (fun f => (halvesValue V₂).map f ≫ (fuseAppIso V₂ V₁ B y').hom) hlift).trans
    (map_conj_square (halvesValue V₂) hTv hTv' (routeIso_natural q h h' hκ₀ hκ₁ hΛ₀ hΛ₁ p w hw))

end Canon.GluingPattern

end
