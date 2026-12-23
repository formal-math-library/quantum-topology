import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Halves
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TracedSlices
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Turn

/-!
# Tracks of isotopies that miss the pole

An isotopy off the pole between links in space is an isotopy in space, so it has a track. Tracks
of isotopies that are isotopic off the pole are isotopic, so such an isotopy gives a morphism of
links, and this respects rests and composites.

## Main definitions

* `SphereIsotopy.spaceCurve`: the moving curves in space;
* `SphereIsotopy.trackHom`: the morphism of links of an isotopy off the pole.

## Main results

* `SphereIsotopy.trackHom_eq_of_isIsotopicOff`, `SphereIsotopy.trackHom_refl`,
  `SphereIsotopy.trackHom_trans`.
-/

noncomputable section

open scoped ContDiff
open Function Set Filter CategoryTheory
open Real (smoothTransition)

namespace Canon

namespace SphereTurn

theorem pole_eq_northPole : pole = SphereThree.northPole.1 := by
  ext i
  fin_cases i <;> simp [pole, SphereThree.northPole, SphereThree.mk']

theorem apply_three_ne_one {x : EuclideanSpace ℝ (Fin 4)} (hn : ‖x‖ = 1) (h : x ≠ pole) :
    x 3 ≠ 1 := fun h3 =>
  h (pole_eq_northPole ▸ congrArg Subtype.val
    ((SphereThree.eq_northPole_iff ⟨x, mem_sphere_zero_iff_norm.2 hn⟩).2 h3))

theorem toSphereThree_stereographicExtension {x : EuclideanSpace ℝ (Fin 4)} (hn : ‖x‖ = 1)
    (h : x ≠ pole) : (toSphereThree (stereographicExtension x)).1 = x :=
  congrArg Subtype.val (toSphereThree_ofSphereThree (q := ⟨x, mem_sphere_zero_iff_norm.2 hn⟩)
    fun e => h (pole_eq_northPole ▸ congrArg Subtype.val e))

theorem toSphereThree_ne_pole (p : EuclideanSpace ℝ (Fin 3)) : (toSphereThree p).1 ≠ pole :=
  fun h => toSphereThree_ne_northPole p (Subtype.ext (h.trans pole_eq_northPole))

end SphereTurn

open SphereTurn

theorem Link.avoidsPole_toSphereLink (A : Link) : A.toSphereLink.AvoidsPole :=
  fun i t => toSphereThree_ne_pole (A.curve i t)

namespace SphereIsotopy

/-- The moving curves in space of an isotopy off the pole. -/
def spaceCurve {L₀ L₁ : SphereLink} (f : SphereIsotopy L₀ L₁) (i : Fin L₀.numComponents)
    (τ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  stereographicExtension (f.curve i τ t)

variable {L₀ L₁ : SphereLink} {f : SphereIsotopy L₀ L₁}

theorem AvoidsPole.toSphereThree_spaceCurve (hf : f.AvoidsPole) (i τ t) :
    (toSphereThree (f.spaceCurve i τ t)).1 = f.curve i τ t :=
  toSphereThree_stereographicExtension (f.norm_curve i τ t) (hf i τ t)

theorem AvoidsPole.contDiff_spaceCurve (hf : f.AvoidsPole) (i : Fin L₀.numComponents) :
    ContDiff ℝ ∞ (uncurry (f.spaceCurve i)) :=
  contDiff_iff_contDiffAt.2 fun p =>
    (contDiffAt_stereographicExtension
      (apply_three_ne_one (f.norm_curve i p.1 p.2) (hf i p.1 p.2))).comp p (f.smooth i).contDiffAt

theorem periodic_spaceCurve (i τ) : Periodic (f.spaceCurve i τ) 1 :=
  (f.periodic i τ).comp stereographicExtension

theorem AvoidsPole.spaceCurve_eq_imp (hf : f.AvoidsPole) (i j : Fin L₀.numComponents) (τ t t' : ℝ)
    (h : f.spaceCurve i τ t = f.spaceCurve j τ t') : i = j ∧ ∃ k : ℤ, t' = t + k :=
  f.eq_imp i j τ t t' (by rw [← hf.toSphereThree_spaceCurve, h, hf.toSphereThree_spaceCurve])

theorem AvoidsPole.deriv_spaceCurve_ne_zero (hf : f.AvoidsPole) (i : Fin L₀.numComponents)
    (τ t : ℝ) : deriv (f.spaceCurve i τ) t ≠ 0 := fun h => by
  have hd := ((contDiff_coe_toSphereThree.differentiable (by simp))
    (f.spaceCurve i τ t)).hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt (f.spaceCurve i τ) (deriv (f.spaceCurve i τ) t) t from
        (((hf.contDiff_spaceCurve i).comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) t : DifferentiableAt ℝ (f.spaceCurve i τ) t).hasDerivAt)
  rw [h, map_zero, show ((fun p => (toSphereThree p).1) ∘ f.spaceCurve i τ) = f.curve i τ from
    funext fun t => hf.toSphereThree_spaceCurve i τ t] at hd
  exact f.deriv_ne_zero i τ t hd.deriv

/-- The stage of an isotopy off the pole as a link in space. -/
def spaceStage (hf : f.AvoidsPole) (τ : ℝ) : Link where
  numComponents := L₀.numComponents
  curve i := f.spaceCurve i τ
  smooth i := (hf.contDiff_spaceCurve i).comp (contDiff_const.prodMk contDiff_id)
  periodic i := periodic_spaceCurve i τ
  deriv_ne_zero i := hf.deriv_spaceCurve_ne_zero i τ
  eq_imp i j s t h := hf.spaceCurve_eq_imp i j τ s t h

variable {A B C : Link} {f g : SphereIsotopy A.toSphereLink B.toSphereLink}

theorem spaceCurve_of_nonpos (f : SphereIsotopy A.toSphereLink B.toSphereLink)
    (i : Fin A.numComponents) {τ : ℝ} (hτ : τ ≤ 0) : f.spaceCurve i τ = A.curve i :=
  funext fun t => by
    show stereographicExtension (f.curve i τ t) = _
    rw [f.start_eq i τ hτ]
    exact ofSphereThree_toSphereThree _

theorem spaceCurve_of_one_le (f : SphereIsotopy A.toSphereLink B.toSphereLink)
    (i : Fin A.numComponents) (t : ℝ) {τ : ℝ} (hτ : 1 ≤ τ) :
    f.spaceCurve i τ t = B.curve (f.component i) ((f.reparam i).toFun t) := by
  show stereographicExtension (f.curve i τ t) = _
  rw [f.final_eq i τ t hτ]
  exact ofSphereThree_toSphereThree _

theorem isTrackOf_iff_isTracedBy {T : LinkCobordism A B} (hf : f.AvoidsPole) :
    T.IsTrackOf f ↔ T.IsTracedBy f.spaceCurve := by
  refine ⟨fun h τ hτ => ?_, fun h τ hτ => ⟨spaceStage hf τ, Equiv.refl _, h τ hτ,
    fun i t => (hf.toSphereThree_spaceCurve i τ t).symm⟩⟩
  obtain ⟨L, e, hL, hc⟩ := h τ hτ
  refine LinkCobordism.isTracedSlice_reparam hL.isTracedSlice e (fun _ => .id)
    (fun i => (L.smooth i).differentiable (by simp)) fun i t => ?_
  show stereographicExtension (f.curve i τ t) = _
  rw [hc i t]
  exact ofSphereThree_toSphereThree _

theorem avoidsPole_of_isTrackOf {T : LinkCobordism A B} (h : T.IsTrackOf f) : f.AvoidsPole := by
  intro i s t
  rcases le_total s 0 with hs | hs
  · rw [f.start_eq i s hs]
    exact toSphereThree_ne_pole _
  rcases le_total s 1 with hs' | hs'
  · obtain ⟨L, e, -, hc⟩ := h s ⟨hs, hs'⟩
    rw [hc i t]
    exact toSphereThree_ne_pole _
  · rw [f.final_eq i s t hs']
    exact toSphereThree_ne_pole _

/-- The isotopy is at rest near the ends of the unit interval. -/
def RestsNearEnds (f : SphereIsotopy L₀ L₁) : Prop :=
  ∃ ε > 0, ∀ i, (∀ τ ≤ ε, f.curve i τ = L₀.curve i) ∧ ∀ τ, 1 - ε ≤ τ → f.curve i τ = f.curve i 1

theorem restsNearEnds_middle (f : SphereIsotopy L₀ L₁) : f.middle.RestsNearEnds := by
  refine ⟨1 / 3, by norm_num, fun i => ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩⟩
  · show f.curve i (middleStep τ) = _
    rw [middleStep_of_le hτ, f.start_eq i 0 le_rfl]
  · show f.curve i (middleStep τ) = f.curve i (middleStep 1)
    rw [middleStep_of_ge (by linarith), middleStep_of_ge (by norm_num)]

theorem AvoidsPole.middle (hf : f.AvoidsPole) : f.middle.AvoidsPole :=
  fun i s t => hf i (middleStep s) t

/-- An isotopy off the pole at rest near the ends has a collared track. -/
theorem exists_isTrackOf (hf : f.AvoidsPole) (hrest : f.RestsNearEnds) :
    ∃ S : CollaredCobordism A B, S.toLinkCobordism.IsTrackOf f := by
  obtain ⟨S, hS⟩ := LinkCobordism.exists_isTracedBy (c := f.spaceCurve)
    hf.contDiff_spaceCurve (fun i τ => periodic_spaceCurve (f := f) i τ)
    hf.deriv_spaceCurve_ne_zero hf.spaceCurve_eq_imp
    (fun i => spaceCurve_of_nonpos f i le_rfl) f.component f.reparam
    fun i t => spaceCurve_of_one_le f i t le_rfl
  obtain ⟨ε, hε, hε'⟩ := hrest
  have h1 : (⋃ i, range (f.spaceCurve i 1)) = B.image :=
    (hS 1 ⟨zero_le_one, le_rfl⟩).1.symm.trans S.slice_one.1
  refine ⟨⟨S, min ε 1, lt_min hε one_pos, fun x τ => ⟨fun hτ => ?_, fun hτ => ?_⟩⟩,
    (isTrackOf_iff_isTracedBy hf).2 hS⟩
  · have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    refine (Set.ext_iff.1 (hS τ hτI).1 x).trans (Iff.of_eq ?_)
    refine congrArg (x ∈ ·) (iUnion_congr fun i => congrArg range ?_)
    rw [← spaceCurve_of_nonpos f i le_rfl]
    funext t
    show stereographicExtension _ = stereographicExtension _
    rw [(hε' i).1 τ (hτ.2.trans (min_le_left _ _)), (hε' i).1 0 hε.le]
  · have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1, min_le_right ε 1], hτ.2⟩
    refine (Set.ext_iff.1 (hS τ hτI).1 x).trans (Iff.of_eq (congrArg (x ∈ ·) ?_))
    rw [← h1]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    show stereographicExtension _ = stereographicExtension _
    rw [(hε' i).2 τ (by linarith [hτ.1, min_le_left ε 1])]

/-- A track of an isotopy is isotopic relative to the boundary to any track of a retiming. -/
theorem isIsotopicRelBoundary_middle {T T' : LinkCobordism A B} (h : T.IsTrackOf f)
    (h' : T'.IsTrackOf f.middle) : T.IsIsotopicRelBoundary T' := by
  have hf := avoidsPole_of_isTrackOf h
  let H : Fin A.toSphereLink.numComponents → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun i z =>
    f.spaceCurve i ((1 - z.1.1) * z.1.2 + z.1.1 * middleStep z.1.2) z.2
  refine LinkCobordism.IsTracedBy.isIsotopicRelBoundary (H := H)
    (fun i => (hf.contDiff_spaceCurve i).comp ((((contDiff_const.sub
      (contDiff_fst.comp contDiff_fst)).mul (contDiff_snd.comp contDiff_fst)).add
        ((contDiff_fst.comp contDiff_fst).mul (contDiff_middleStep.comp
          (contDiff_snd.comp contDiff_fst)))).prodMk contDiff_snd))
    (fun i p => periodic_spaceCurve (f := f) i ((1 - p.1) * p.2 + p.1 * middleStep p.2))
    (fun i p t => hf.deriv_spaceCurve_ne_zero i ((1 - p.1) * p.2 + p.1 * middleStep p.2) t)
    (fun i j p t t' => hf.spaceCurve_eq_imp i j _ t t') ?_ ?_ fun i t u => ⟨?_, ?_⟩
  · simpa [H] using (isTrackOf_iff_isTracedBy hf).1 h
  · have e : (fun i τ t => H i ((1, τ), t)) = f.middle.spaceCurve := by
      funext i τ t
      simp [H, spaceCurve, middle, retime]
    exact e ▸ (isTrackOf_iff_isTracedBy hf.middle).1 h'
  · simp [H, middleStep_of_le]
  · simp only [H, middleStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
    ring_nf

/-- Collared tracks of an isotopy at rest near the ends and of its middle retiming are isotopic. -/
theorem equiv_middle {S S' : CollaredCobordism A B} (h : S.toLinkCobordism.IsTrackOf f)
    (hrest : f.RestsNearEnds) (h' : S'.toLinkCobordism.IsTrackOf f.middle) : S ≈ S' := by
  have hf := avoidsPole_of_isTrackOf h
  obtain ⟨ε, hε, hε'⟩ := hrest
  let H : Fin A.toSphereLink.numComponents → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun i z =>
    f.spaceCurve i ((1 - z.1.1) * z.1.2 + z.1.1 * middleStep z.1.2) z.2
  have hH1 : (fun i τ t => H i ((1, τ), t)) = f.middle.spaceCurve := by
    funext i τ t
    simp [H, spaceCurve, middle, retime]
  refine LinkCobordism.IsTracedBy.isIsotopicRelCollars (H := H)
    (fun i => (hf.contDiff_spaceCurve i).comp ((((contDiff_const.sub
      (contDiff_fst.comp contDiff_fst)).mul (contDiff_snd.comp contDiff_fst)).add
        ((contDiff_fst.comp contDiff_fst).mul (contDiff_middleStep.comp
          (contDiff_snd.comp contDiff_fst)))).prodMk contDiff_snd))
    (fun i p => periodic_spaceCurve (f := f) i ((1 - p.1) * p.2 + p.1 * middleStep p.2))
    (fun i p t => hf.deriv_spaceCurve_ne_zero i ((1 - p.1) * p.2 + p.1 * middleStep p.2) t)
    (fun i j p t t' => hf.spaceCurve_eq_imp i j _ t t') (by
      rw [show (fun i τ t => H i ((0, τ), t)) = f.spaceCurve by funext i τ t; simp [H]]
      exact (isTrackOf_iff_isTracedBy hf).1 h)
    (hH1 ▸ (isTrackOf_iff_isTracedBy hf.middle).1 h') (ε := min ε (1 / 3))
    (lt_min hε (by norm_num)) fun τ _ hm u hu => ⟨Equiv.refl _, fun _ => .id, fun i t => ?_⟩
  show stereographicExtension _ = stereographicExtension _
  congr 1
  simp only [mem_Icc, not_and_or, not_le] at hm
  rcases hm with hm | hm
  · rw [middleStep_of_le (hm.le.trans (min_le_right _ _)),
      (hε' i).1 _ (by nlinarith [hu.1, hu.2, min_le_left ε (1 / 3)]),
      (hε' _).1 _ (by nlinarith [hu.1, hu.2, min_le_left ε (1 / 3)])]
    rfl
  · rw [middleStep_of_ge (by linarith [min_le_right ε (1 / 3)]),
      (hε' i).2 _ (by nlinarith [hu.1, hu.2, min_le_left ε (1 / 3), min_le_right ε (1 / 3)]),
      (hε' _).2 _ (by nlinarith [hu.1, hu.2, min_le_left ε (1 / 3), min_le_right ε (1 / 3)])]
    simp only [CircleReparam.id, Equiv.refl_apply, mul_one]
    rw [(hε' i).2 ((1 - u) * τ + u)
      (by nlinarith [hu.1, hu.2, min_le_left ε (1 / 3), min_le_right ε (1 / 3)])]

/-- Collared tracks of the middle retimings of isotopies that are isotopic off the pole are
isotopic. -/
theorem equiv_of_isIsotopicOff {S S' : CollaredCobordism A B}
    (h : S.toLinkCobordism.IsTrackOf f.middle) (h' : S'.toLinkCobordism.IsTrackOf g.middle)
    (hfg : f.IsIsotopicOff g) : S ≈ S' := by
  obtain ⟨F, h0, h1, hc, hs, hoff⟩ := hfg
  have hF : ∀ u, (F u).AvoidsPole := hoff
  let H : Fin A.toSphereLink.numComponents → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun i z =>
    (F z.1.1).spaceCurve i (middleStep z.1.2) z.2
  refine LinkCobordism.IsTracedBy.isIsotopicRelCollars (H := H)
    (fun i => contDiff_iff_contDiffAt.2 fun z =>
      (contDiffAt_stereographicExtension (apply_three_ne_one ((F z.1.1).norm_curve i _ _)
        (hF z.1.1 i _ _))).comp z ((hs i).comp ((contDiff_fst.comp contDiff_fst).prodMk
          ((contDiff_middleStep.comp (contDiff_snd.comp contDiff_fst)).prodMk
            contDiff_snd))).contDiffAt)
    (fun i p => periodic_spaceCurve (f := F p.1) i (middleStep p.2))
    (fun i p t => (hF p.1).deriv_spaceCurve_ne_zero i (middleStep p.2) t)
    (fun i j p t t' => (hF p.1).spaceCurve_eq_imp i j _ t t') ?_ ?_ (ε := 1 / 3) (by norm_num)
    fun τ _ hm u _ => ?_
  · have := (isTrackOf_iff_isTracedBy (hF 0).middle).1 (h0.symm ▸ h)
    rw [show (fun i τ t => H i ((0, τ), t)) = (F 0).middle.spaceCurve from rfl]
    exact this
  · have := (isTrackOf_iff_isTracedBy (hF 1).middle).1 (h1.symm ▸ h')
    rw [show (fun i τ t => H i ((1, τ), t)) = (F 1).middle.spaceCurve from rfl]
    exact this
  simp only [mem_Icc, not_and_or, not_le] at hm
  rcases hm with hm | hm
  · exact ⟨Equiv.refl _, fun _ => .id, fun i t => by
      show (F 1).spaceCurve i (middleStep τ) t = (F u).spaceCurve i (middleStep τ) t
      rw [middleStep_of_le hm.le, spaceCurve_of_nonpos (F 1) i le_rfl,
        spaceCurve_of_nonpos (F u) i le_rfl]⟩
  · refine ⟨Equiv.refl _, fun i => ((F 1).reparam i).trans ((F u).reparam i).symm, fun i t => ?_⟩
    show (F 1).spaceCurve i (middleStep τ) t = (F u).spaceCurve i (middleStep τ) _
    rw [middleStep_of_ge (show 2 / 3 ≤ τ by linarith), spaceCurve_of_one_le (F 1) i _ le_rfl,
      spaceCurve_of_one_le (F u) i _ le_rfl, hc, hc]
    simp [CircleReparam.trans, CircleReparam.symm, CircleReparam.toFun_symm]

/-- The morphism of links given by an isotopy off the pole: the class of a collared track of its
middle retiming. -/
def trackHom (f : SphereIsotopy A.toSphereLink B.toSphereLink) (hf : f.AvoidsPole) : A ⟶ B :=
  (exists_isTrackOf hf.middle (restsNearEnds_middle f)).choose.toHom

/-- A collared track of an isotopy at rest near the ends gives the morphism of every isotopy
isotopic to it off the pole. -/
theorem toHom_eq_trackHom {S : CollaredCobordism A B} (h : S.toLinkCobordism.IsTrackOf g)
    (hrest : g.RestsNearEnds) (hf : f.AvoidsPole) (hgf : g.IsIsotopicOff f) :
    S.toHom = f.trackHom hf := by
  obtain ⟨S', hS'⟩ :=
    exists_isTrackOf (avoidsPole_of_isTrackOf h).middle (restsNearEnds_middle g)
  refine (Quotient.sound (equiv_middle h hrest hS')).trans (Quotient.sound ?_)
  exact equiv_of_isIsotopicOff hS'
    (exists_isTrackOf hf.middle (restsNearEnds_middle f)).choose_spec hgf

theorem trackHom_eq_of_isIsotopicOff (hf : f.AvoidsPole) (hg : g.AvoidsPole)
    (h : f.IsIsotopicOff g) : f.trackHom hf = g.trackHom hg :=
  Quotient.sound (equiv_of_isIsotopicOff
    (exists_isTrackOf hf.middle (restsNearEnds_middle f)).choose_spec
    (exists_isTrackOf hg.middle (restsNearEnds_middle g)).choose_spec h)

/-- The isotopy at rest gives the identity. -/
theorem trackHom_refl (A : Link) (hf : (SphereIsotopy.refl A.toSphereLink).AvoidsPole) :
    (SphereIsotopy.refl A.toSphereLink).trackHom hf = 𝟙 A :=
  ((toHom_eq_trackHom (S := CollaredCobordism.product A)
    (g := SphereIsotopy.refl A.toSphereLink)
    (fun _ hτ => ⟨A, Equiv.refl _, LinkCobordism.isSliceAt_product A hτ, fun _ _ => rfl⟩)
    ⟨1, one_pos, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩ hf
    (IsIsotopicOff.of_curve_eq rfl hf))).symm

/-- A stack of tracks is a track of the composite. -/
theorem isTrackOf_stack {S : CollaredCobordism A B} {S' : CollaredCobordism B C}
    {g : SphereIsotopy B.toSphereLink C.toSphereLink} (h : S.toLinkCobordism.IsTrackOf f)
    (h' : S'.toLinkCobordism.IsTrackOf g) :
    (S.stack S').toLinkCobordism.IsTrackOf (f.trans g) := by
  have hf := avoidsPole_of_isTrackOf h
  have hg := avoidsPole_of_isTrackOf h'
  rw [isTrackOf_iff_isTracedBy hf] at h
  rw [isTrackOf_iff_isTracedBy hg] at h'
  rw [isTrackOf_iff_isTracedBy (hf.trans hg)]
  obtain ⟨hcar, hlow, hup⟩ := LinkCobordism.hasHalves_stack S.isCollared S'.isCollared
  intro τ hτ
  by_cases hs : τ ≤ 1 / 2
  · have e : (fun i => (f.trans g).spaceCurve i τ) = fun i => f.spaceCurve i (2 * τ) := by
      funext i t
      simp only [spaceCurve, SphereIsotopy.trans, if_pos hs]
    rw [e]
    obtain ⟨himg, hpos⟩ := h (2 * τ) ⟨by linarith [hτ.1], by linarith⟩
    refine ⟨?_, fun i t => ?_⟩
    · ext x
      simp only [CollaredCobordism.stack, mem_ofPred_eq, hcar, mem_union, mem_image]
      constructor
      · rintro (⟨⟨y, σ⟩, hy, hyx⟩ | ⟨⟨y, σ⟩, hy, hyx⟩) <;>
          obtain ⟨rfl, hσ⟩ := Prod.ext_iff.1 hyx <;> simp only at hσ
        · exact (Set.ext_iff.1 himg _).1 (show (_, 2 * τ) ∈ _ by
            rwa [show 2 * τ = σ by linarith])
        · have hσ0 := (S'.toLinkCobordism.mem_slab _ hy).1
          obtain rfl : σ = 0 := by simp only at hσ0; linarith
          obtain rfl : τ = 1 / 2 := by linarith
          refine (Set.ext_iff.1 himg _).1 ?_
          show (_, (2 : ℝ) * (1 / 2)) ∈ S.carrier
          rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
          exact (Set.ext_iff.1 S.slice_one.1 _).2 ((Set.ext_iff.1 S'.slice_zero.1 _).1 hy)
      · exact fun hx => .inl ⟨(x, 2 * τ), (Set.ext_iff.1 himg x).2 hx, Prod.ext rfl (by simp)⟩
    · obtain ⟨w, hw, hwp⟩ := hpos i t
      have := hlow _ _ _ hwp
      simp only [mul_div_cancel_left₀ τ (two_ne_zero' ℝ), zero_div] at this
      exact ⟨(w.1, w.2 / 2), by simpa using hw, this⟩
  · have h' : IsTracedSlice S'.carrier S'.IsPositiveFrame (2 * τ - 1)
        fun i t => g.spaceCurve (f.component i) (2 * τ - 1) ((f.reparam i).toFun t) :=
      LinkCobordism.isTracedSlice_reparam (h' (2 * τ - 1) ⟨by linarith, by linarith [hτ.2]⟩)
        f.component f.reparam (fun i => ((hg.contDiff_spaceCurve i).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) fun _ _ => rfl
    have e : (fun i => (f.trans g).spaceCurve i τ) =
        fun i t => g.spaceCurve (f.component i) (2 * τ - 1) ((f.reparam i).toFun t) := by
      funext i t
      simp only [spaceCurve, SphereIsotopy.trans, if_neg hs]
    rw [e]
    obtain ⟨himg, hpos⟩ := h'
    refine ⟨?_, fun i t => ?_⟩
    · ext x
      simp only [CollaredCobordism.stack, mem_ofPred_eq, hcar, mem_union, mem_image]
      constructor
      · rintro (⟨⟨y, σ⟩, hy, hyx⟩ | ⟨⟨y, σ⟩, hy, hyx⟩) <;>
          obtain ⟨rfl, hσ⟩ := Prod.ext_iff.1 hyx <;> simp only at hσ
        · exact absurd (S.toLinkCobordism.mem_slab _ hy).2 (by simp only; linarith)
        · exact (Set.ext_iff.1 himg _).1 (show (_, 2 * τ - 1) ∈ _ by
            rwa [show 2 * τ - 1 = σ by linarith])
      · exact fun hx => .inr ⟨(x, 2 * τ - 1), (Set.ext_iff.1 himg x).2 hx,
          Prod.ext rfl (by simp)⟩
    · obtain ⟨w, hw, hwp⟩ := hpos i t
      have := hup _ _ _ hwp
      simp only [show (1 + (2 * τ - 1)) / 2 = τ by ring, zero_div] at this
      exact ⟨(w.1, w.2 / 2), by simpa using hw, this⟩

/-- The morphism of a composite is the composite of the morphisms. -/
theorem trackHom_trans {g : SphereIsotopy B.toSphereLink C.toSphereLink} (hf : f.AvoidsPole)
    (hg : g.AvoidsPole) :
    (f.trans g).trackHom (hf.trans hg) = f.trackHom hf ≫ g.trackHom hg := by
  have hS := (exists_isTrackOf hf.middle (restsNearEnds_middle f)).choose_spec
  have hS' := (exists_isTrackOf hg.middle (restsNearEnds_middle g)).choose_spec
  refine (toHom_eq_trackHom (isTrackOf_stack hS hS') ?_ (hf.trans hg) ?_).symm.trans rfl
  · refine ⟨1 / 6, by norm_num, fun i => ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩⟩
    · funext t
      show (if τ ≤ 1 / 2 then _ else _) = _
      rw [if_pos (by linarith)]
      show f.curve i (middleStep (2 * τ)) t = _
      rw [middleStep_of_le (by linarith), f.start_eq i 0 le_rfl]
    · funext t
      show (if τ ≤ 1 / 2 then _ else _) = if (1 : ℝ) ≤ 1 / 2 then _ else _
      rw [if_neg (by linarith), if_neg (by norm_num)]
      show g.curve _ (middleStep (2 * τ - 1)) _ = g.curve _ (middleStep (2 * 1 - 1)) _
      rw [middleStep_of_ge (by linarith), middleStep_of_ge (by norm_num)]
  · exact (IsIsotopicIn.congr_right (U := {pole}ᶜ) hg.middle
      (isIsotopicIn_middle (U := {pole}ᶜ) hf).symm).trans
        ((isIsotopicIn_middle (U := {pole}ᶜ) hg).symm.congr_left hf)

end SphereIsotopy

namespace SphereLink.AvoidsPole

/-- A link off the pole is a link in space. -/
theorem exists_toSphereLink_eq {L : SphereLink} (hL : L.AvoidsPole) :
    ∃ A : Link, A.toSphereLink = L := by
  refine ⟨SphereIsotopy.spaceStage (f := SphereIsotopy.refl L) (fun i _ t => hL i t) 0, ?_⟩
  obtain ⟨n, c, hn, hs, hp, hd, he⟩ := L
  simp only [Link.toSphereLink, SphereIsotopy.spaceStage, SphereLink.mk.injEq, true_and]
  exact heq_of_eq (funext fun i => funext fun t =>
    SphereTurn.toSphereThree_stereographicExtension (hn i t) (hL i t))

end SphereLink.AvoidsPole

end Canon

end
