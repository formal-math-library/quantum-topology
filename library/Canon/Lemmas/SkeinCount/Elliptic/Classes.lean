/-
The class of the curves about an elliptic crossing.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.SkeinCount.Elliptic.Magnet
import Canon.Lemmas.SkeinCount.RingPiece

/-!
# The class of the curves about an elliptic crossing

The discs and the annuli are homotopic to one map of the disc which is real outside a ring, and to
its restriction to an annulus.  So they have one class.

## Main results

* `SkeinsOnBranes.Elliptic.isCurveAt_curve`: the curves are stable maps of one class.
-/

open Set Metric Filter Topology AlgebraicTopology CategoryTheory
open Canon.Models.CayleyDisc Canon.Models.Annulus
open BorderedRiemannSurface.Ring
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SkeinsOnBranes.Elliptic

/-! ### The common map -/

/-- The factor of the common map: `0` for `5/32 ≤ x ≤ 1/4`, and `1` for `x ≤ 1/8` and for
`31/32 ≤ x`. -/
def cap (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (32 * (x - 1 / 8)) * Real.smoothTransition (2 * (31 / 32 - x))

theorem cap_eq_one {x : ℝ} (h : x ≤ 1 / 8 ∨ 31 / 32 ≤ x) : cap x = 1 := by
  rcases h with h | h
  · rw [cap, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]
  · rw [cap, mul_comm, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]

theorem cap_eq_zero {x : ℝ} (h : x ∈ Icc (5 / 32 : ℝ) (1 / 4)) : cap x = 0 := by
  rw [cap, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h.2]), mul_one, sub_self]

/-- The map of the disc which is real outside a ring. -/
def capMap (v : ℂ) : Fin 3 → ℂ :=
  graph (cap (Complex.normSq v)) 0 v

theorem capMap_mem_real {v : ℂ} (h : Complex.normSq v ≤ 1 / 8 ∨ 31 / 32 ≤ Complex.normSq v) :
    capMap v ∈ range Flat.real := by
  rw [capMap, cap_eq_one h, Complex.ofReal_one]
  exact graph_mem_real v

theorem continuous_graph {Y : Type*} [TopologicalSpace Y] {n v : Y → ℂ} {s : Y → ℝ}
    (hn : Continuous n) (hs : Continuous s) (hv : Continuous v) :
    Continuous fun y => graph (n y) (s y) (v y) := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact hv.add (hn.mul (Complex.continuous_conj.comp hv))
  · exact continuous_const.mul (hv.sub (hn.mul (Complex.continuous_conj.comp hv)))
  · exact continuous_const.mul (Complex.continuous_ofReal.comp hs)

theorem continuous_capMap : Continuous capMap := by
  have h : Continuous cap := continuous_const.sub ((Real.smoothTransition.continuous.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (Real.smoothTransition.continuous.comp
        (continuous_const.mul (continuous_const.sub continuous_id))))
  exact continuous_graph (Complex.continuous_ofReal.comp (h.comp Complex.continuous_normSq))
    continuous_const continuous_id

/-- Between a graph and another one over the same point. -/
theorem graph_add_graph (a b : ℝ) (n n' : ℂ) (s s' : ℝ) (v : ℂ) (hab : a + b = 1) :
    a • graph n s v + b • graph n' s' v = graph (a * n + b * n') (a * s + b * s') v := by
  have h : (a : ℂ) + b = 1 := by exact_mod_cast hab
  funext k
  fin_cases k
  · simp [graph]
    linear_combination v * h
  · simp [graph]
    linear_combination -Complex.I * v * h
  · simp [graph]
    ring

/-- On the way from a graph to the common map the hole is not met. -/
theorem mix_mem_space {τ : ℝ} (hτ : τ ≤ 1) {n v : ℂ} (s : ℝ)
    (h : v ∈ magnet.hole → ∃ a ≤ 0, n = ((a : ℝ) : ℂ)) :
    (1 - τ) • graph n s v + τ • capMap v ∈ magnet.space := by
  rw [capMap, graph_add_graph _ _ _ _ _ _ _ (by ring)]
  refine graph_mem_space _ fun hv => ?_
  obtain ⟨a, ha, rfl⟩ := h hv
  refine ⟨(1 - τ) * a, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hτ) ha, ?_⟩
  rw [cap_eq_zero (mem_of_mem_hole hv).2]
  push_cast
  ring

theorem capMap_mem_space (v : ℂ) : capMap v ∈ magnet.space :=
  graph_mem_space _ fun hv => ⟨0, le_rfl, by rw [cap_eq_zero (mem_of_mem_hole hv).2]⟩

/-- The common map, to the track of the brane. -/
def capTrack : C(ℂ, magnet.space × ℝ) :=
  ⟨fun v => (⟨capMap v, capMap_mem_space v⟩, 0),
    (continuous_capMap.subtype_mk _).prodMk continuous_const⟩

theorem capTrack_mem {v : ℂ} (h : Complex.normSq v ≤ 1 / 8 ∨ 31 / 32 ≤ Complex.normSq v) :
    capTrack v ∈ track magnet.brane.map :=
  MagneticTerm.mem_track (capMap_mem_real h)

/-- The common map on the disc. -/
def capDisc : C(Surface, magnet.space × ℝ) :=
  capTrack.comp ⟨val, continuous_val⟩

theorem mapsTo_capDisc : MapsTo capDisc Disc.coreᶜ (track magnet.brane.map) := fun _ hp =>
  capTrack_mem ((not_and_or.1 hp).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le)

/-- The class of the curves. -/
def curveClass : magnet.brane.RelativeClass :=
  (relativeHomology.map ℤ capDisc (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    mapsTo_capDisc 2).hom ((relativeHomology.map ℤ (ContinuousMap.id Surface) (subset_univ _)
      (subset_univ Disc.coreᶜ) (mapsTo_univ _ _) Disc.mapsTo_boundary_core 2).hom
        Disc.fundamentalClass)

/-! ### The homotopies -/

variable {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} {f : u.carrier → ℂ} {N : ℝ → ℂ} {H : ℝ → ℝ}

/-- A graph is homotopic to the common map. -/
theorem IsGraph.map_eq (h : IsGraph u f N H)
    (hu : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ range Flat.real)
    (hf : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, capMap (f p) ∈ range Flat.real)
    (h1 : MapsTo (⟨fun p => ((magnet.lift u h.mem_space).toFun p, (0 : ℝ)),
      (magnet.lift u h.mem_space).contMDiff_toFun.continuous.prodMk continuous_const⟩ :
        C(u.carrier, magnet.space × ℝ)) ((𝓡∂ 2).boundary u.carrier) (track magnet.brane.map))
    (h2 : MapsTo (capTrack.comp ⟨f, h.contMDiff.continuous⟩) ((𝓡∂ 2).boundary u.carrier)
      (track magnet.brane.map)) :
    relativeHomology.map ℤ (⟨fun p => ((magnet.lift u h.mem_space).toFun p, (0 : ℝ)),
      (magnet.lift u h.mem_space).contMDiff_toFun.continuous.prodMk continuous_const⟩ :
        C(u.carrier, magnet.space × ℝ)) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) h1 2 =
      relativeHomology.map ℤ (capTrack.comp ⟨f, h.contMDiff.continuous⟩) (subset_univ _)
        (subset_univ _) (mapsTo_univ _ _) h2 2 := by
  have hmem (p : u.carrier) (τ : I) :
      (1 - (τ : ℝ)) • u.toFun p + (τ : ℝ) • capMap (f p) ∈ magnet.space := by
    rw [h.toFun_eq]
    exact mix_mem_space τ.2.2 _ fun hv => h.nonpos _ (mem_of_mem_hole hv).2
  refine relativeHomology.map_eq_of_homotopy ℤ h1 h2
    ⟨fun q => (⟨(1 - (q.2 : ℝ)) • u.toFun q.1 + (q.2 : ℝ) • capMap (f q.1), hmem q.1 q.2⟩, 0), ?_⟩
    (fun p => ?_) (fun p => ?_) (fun p hp τ => ?_) 2
  · have h3 : Continuous fun q : u.carrier × I => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (((continuous_const.sub h3).smul (u.contMDiff_toFun.continuous.comp continuous_fst)).add
      (h3.smul (continuous_capMap.comp (h.contMDiff.continuous.comp continuous_fst)))).subtype_mk _
        |>.prodMk continuous_const
  · refine Prod.ext (Subtype.ext ?_) rfl
    show (1 - (0 : ℝ)) • u.toFun p + (0 : ℝ) • capMap (f p) = u.toFun p
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · refine Prod.ext (Subtype.ext ?_) rfl
    show (1 - (1 : ℝ)) • u.toFun p + (1 : ℝ) • capMap (f p) = capMap (f p)
    rw [sub_self, one_smul, zero_smul, zero_add]
  · obtain ⟨a, ha⟩ := hu p hp
    obtain ⟨b, hb⟩ := hf p hp
    refine MagneticTerm.mem_track ⟨(1 - (τ : ℝ)) • a + (τ : ℝ) • b, ?_⟩
    show _ = (1 - (τ : ℝ)) • u.toFun p + (τ : ℝ) • capMap (f p)
    rw [map_add, map_smul, map_smul, ha, hb]

theorem isGraph_disc (t : ℝ) {M : Finset (Sym2 Surface)}
    (hM : IsNodeSet (fun p => discMap t (val p)) M) :
    IsGraph (disc t M hM) val factor fun x => t * cutoff x where
  toFun_eq _ := rfl
  contMDiff := Disc.contMDiff_val
  nonpos _ hx := ⟨0, le_rfl, (factor_eq_zero hx.2).trans Complex.ofReal_zero.symm⟩

theorem isGraph_annulus (r : ℝ) : IsGraph (annulus r) (toPlane (width r)) (ringFactor r) 0 where
  toFun_eq _ := rfl
  contMDiff := contMDiff_toPlane _
  nonpos x hx := by
    refine ⟨_, ?_, (congrArg _ (factor_eq_zero hx.2)).trans (add_zero _)⟩
    have h := hx.1
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (by linarith)) (by linarith)) (cutoff_mem x).1

theorem annulus_boundary {r : ℝ} (hr : 0 < r) {p : Ann} (hp : p ∈ (𝓡∂ 2).boundary Ann) :
    (annulus r).toFun p ∈ range Flat.real := by
  obtain ⟨m, hm⟩ := (isTransverse_annulus hr 0).1 hp
  exact ⟨m, hm⟩

/-- The ends of the ring are where the common map is real. -/
theorem capMap_toPlane {l : ℝ} (hl : 0 < l) (hl' : Real.exp (-l) ^ 2 ≤ 1 / 8) {p : Ann}
    (hp : p ∈ (𝓡∂ 2).boundary Ann) : capMap (toPlane l p) ∈ range Flat.real := by
  refine capMap_mem_real ?_
  rw [← Complex.sq_norm]
  rcases (mem_boundary_iff hl p).1 hp with h | h <;> rw [h]
  · exact .inl hl'
  · norm_num

/-- **The discs have the class.** -/
theorem hasClass_disc (t : ℝ) {M : Finset (Sym2 Surface)}
    (hM : IsNodeSet (fun p => discMap t (val p)) M) :
    (magnet.lift (disc t M hM) (isGraph_disc t hM).mem_space).HasClass magnet.brane 0
      curveClass := by
  have h1 (p : Surface) (hp : p ∈ (𝓡∂ 2).boundary Surface) :
      discMap t (val p) ∈ range Flat.real := by
    rw [discMap_boundary t hp]
    exact graph_mem_real _
  have h2 (p : Surface) (hp : p ∈ (𝓡∂ 2).boundary Surface) : capMap (val p) ∈ range Flat.real :=
    capMap_mem_real (.inr (by rw [normSq_boundary hp]; norm_num))
  refine ⟨Disc.fundamentalClass, fun p hp => MagneticTerm.mem_track (h1 p hp),
    Disc.fundamentalClass_restrict, ?_⟩
  have e1 := (isGraph_disc t hM).map_eq h1 h2 (fun p hp => MagneticTerm.mem_track (h1 p hp))
    fun p hp => MagneticTerm.mem_track (h2 p hp)
  have e2 := relativeHomology.map_comp ℤ (ContinuousMap.id Surface) capDisc (subset_univ _)
    (subset_univ _) (subset_univ _) (mapsTo_univ _ _) Disc.mapsTo_boundary_core (mapsTo_univ _ _)
    mapsTo_capDisc 2
  exact (congrArg (fun g => g.hom Disc.fundamentalClass) e1).trans
    (congrArg (fun g => g.hom Disc.fundamentalClass) e2)

theorem continuous_toPlane_uncurry : Continuous fun q : ℝ × Ann => toPlane q.1 q.2 := by
  refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_fst.mul
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).sub
      continuous_const)))).mul ?_
  exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
    (continuous_fst.comp continuous_snd).neg)

/-- The size of the ring does not matter. -/
theorem map_toPlane_eq {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (he : Real.exp (-l) ^ 2 ≤ 1 / 8)
    (he' : Real.exp (-l') ^ 2 ≤ 1 / 8)
    (h1 : MapsTo (capTrack.comp ⟨toPlane l, continuous_toPlane l⟩) ((𝓡∂ 2).boundary Ann)
      (track magnet.brane.map))
    (h2 : MapsTo (capTrack.comp ⟨toPlane l', continuous_toPlane l'⟩) ((𝓡∂ 2).boundary Ann)
      (track magnet.brane.map)) :
    relativeHomology.map ℤ (capTrack.comp ⟨toPlane l, continuous_toPlane l⟩) (subset_univ _)
        (subset_univ _) (mapsTo_univ _ _) h1 2 =
      relativeHomology.map ℤ (capTrack.comp ⟨toPlane l', continuous_toPlane l'⟩) (subset_univ _)
        (subset_univ _) (mapsTo_univ _ _) h2 2 := by
  refine relativeHomology.map_eq_of_homotopy ℤ h1 h2
    ⟨fun q => capTrack (toPlane ((1 - (q.2 : ℝ)) * l + q.2 * l') q.1), ?_⟩
    (fun p => ?_) (fun p => ?_) (fun p hp τ => ?_) 2
  · have h3 : Continuous fun q : Ann × I => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact capTrack.continuous.comp (continuous_toPlane_uncurry.comp
      ((((continuous_const.sub h3).mul continuous_const).add (h3.mul continuous_const)).prodMk
        continuous_fst))
  · show capTrack (toPlane ((1 - (0 : ℝ)) * l + 0 * l') p) = capTrack (toPlane l p)
    rw [sub_zero, one_mul, zero_mul, add_zero]
  · show capTrack (toPlane ((1 - (1 : ℝ)) * l + 1 * l') p) = capTrack (toPlane l' p)
    rw [sub_self, one_mul, zero_mul, zero_add]
  · have h3 := τ.2
    have h4 : min l l' ≤ (1 - (τ : ℝ)) * l + τ * l' := by
      nlinarith [min_le_left l l', min_le_right l l', h3.1, h3.2]
    have h5 : Real.exp (-min l l') ^ 2 ≤ 1 / 8 := by
      rcases min_choice l l' with h | h <;> rw [h]
      exacts [he, he']
    exact MagneticTerm.mem_track (capMap_toPlane ((lt_min hl hl').trans_le h4) ((pow_le_pow_left₀
      (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg h4)) 2).trans h5) hp)

/-- **The annuli have the class.** -/
theorem hasClass_annulus {r : ℝ} (hr : 0 < r) :
    (magnet.lift (annulus r) (isGraph_annulus r).mem_space).HasClass magnet.brane 0 curveClass := by
  obtain ⟨z, hz, -⟩ := FurtherNotions.SkeinCountTests.existsUnique_isLocallyDisc (S := Ann)
  have hl := width_pos hr
  have he : Real.exp (-width r) ^ 2 ≤ 1 / 8 := by
    rw [exp_neg_width hr, radius_sq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg r]
  have he' : Real.exp (-(2 * Real.pi)) ^ 2 ≤ 1 / 8 := by
    nlinarith [Disc.exp_neg_two_pi_lt, Real.exp_pos (-(2 * Real.pi))]
  have h1 (p : Ann) (hp : p ∈ (𝓡∂ 2).boundary Ann) := annulus_boundary hr hp
  have h2 {l : ℝ} (hl : 0 < l) (he : Real.exp (-l) ^ 2 ≤ 1 / 8) :
      MapsTo (capTrack.comp ⟨toPlane l, continuous_toPlane l⟩) ((𝓡∂ 2).boundary Ann)
        (track magnet.brane.map) := fun p hp => MagneticTerm.mem_track (capMap_toPlane hl he hp)
  refine ⟨z, fun p hp => MagneticTerm.mem_track (h1 p hp), hz, ?_⟩
  have e1 := (isGraph_annulus r).map_eq h1 (fun p hp => capMap_toPlane hl he hp)
    (fun p hp => MagneticTerm.mem_track (h1 p hp)) (h2 hl he)
  have e2 := map_toPlane_eq hl Real.two_pi_pos he he' (h2 hl he) (h2 Real.two_pi_pos he')
  have e3 : capTrack.comp ⟨toPlane (2 * Real.pi), continuous_toPlane _⟩ =
      capDisc.comp Disc.ringPiece :=
    ContinuousMap.ext fun p => congrArg capTrack (Disc.val_ringPiece p).symm
  have e4 := relativeHomology.map_congr ℤ e3 (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    (h2 Real.two_pi_pos he') (mapsTo_univ _ _) (mapsTo_capDisc.comp Disc.mapsTo_ringPiece_core) 2
  have e5 := relativeHomology.map_comp ℤ Disc.ringPiece capDisc (subset_univ _)
    (subset_univ _) (subset_univ _) (mapsTo_univ _ _) Disc.mapsTo_ringPiece_core (mapsTo_univ _ _)
    mapsTo_capDisc 2
  refine (congrArg (fun g => g.hom z) (e1.trans (e2.trans (e4.trans e5)))).trans ?_
  exact congrArg _ (Disc.map_ringPiece hz)

/-! ### Stability -/

instance : ConnectedSpace Ann := inferInstanceAs (ConnectedSpace (AddCircle (1 : ℝ) × I))

/-- **The discs are stable maps of the class.** -/
theorem isCurveAt_disc (t : ℝ) {M : Finset (Sym2 Surface)}
    (hM : IsNodeSet (fun p => discMap t (val p)) M)
    (hM' : ∀ p, s(p, p) ∈ M → discMap t (val p) ∈ range Flat.real) :
    (magnet.lift (disc t M hM) (isGraph_disc t hM).mem_space).IsCurveAt magnet.brane.toBraneFamily
    curveClass
      0 := by
  have h1 (p : Surface) (hp : p ∈ (𝓡∂ 2).boundary Surface) :
      discMap t (val p) ∈ range Flat.real := by
    rw [discMap_boundary t hp]
    exact graph_mem_real _
  refine (isGraph_disc t hM).isCurveAt h1 hM' (fun p => ?_) ?_ (hasClass_disc t hM)
  · rw [Disc.mfderiv_val, Disc.mfderiv_val, Disc.planeEquiv_single_one, Disc.planeEquiv_single_zero]
    have h := Complex.normSq_pos.2 (Disc.scale_ne_zero p)
    rw [Complex.normSq_apply] at h
    simpa using h
  · refine ⟨Disc.retract (7 / 16), ?_⟩
    rw [Disc.val_retract, max_eq_left (by norm_num), inv_one, one_smul]

/-- **The annuli are stable maps of the class.** -/
theorem isCurveAt_annulus {r : ℝ} (hr : 0 < r) :
    (magnet.lift (annulus r) (isGraph_annulus r).mem_space).IsCurveAt magnet.brane.toBraneFamily
    curveClass
      0 := by
  have hl := width_pos hr
  refine (isGraph_annulus r).isCurveAt (fun _ hp => annulus_boundary hr hp)
    (fun _ hp => absurd hp (Finset.notMem_empty _)) (fun p => ?_) ?_ (hasClass_annulus hr)
  · obtain ⟨ε, hε, h⟩ := mfderiv_toPlane (width r) p
    rw [h, h]
    have h1 := mul_pos (mul_pos Real.two_pi_pos hl)
      (Complex.normSq_pos.2 (toPlane_ne_zero (width r) p))
    rw [Complex.normSq_apply] at h1
    refine h1.trans_eq ?_
    simp
    linear_combination (-(2 * Real.pi * width r * ((toPlane (width r) p).re *
      (toPlane (width r) p).re + (toPlane (width r) p).im * (toPlane (width r) p).im))) * hε
  · refine ⟨ofPlane (width r) (7 / 16), toPlane_ofPlane hl ⟨?_, by norm_num⟩⟩
    rw [exp_neg_width hr, ← sq_le_sq₀ (radius_pos hr).le (norm_nonneg _), radius_sq,
      div_le_iff₀ (by positivity)]
    norm_num
    nlinarith [sq_nonneg r]

/-- The curves miss the hole. -/
theorem curve_mem_space (c : ℝ ⊕ Ici (0 : ℝ)) (p : (curve c).carrier) :
    (curve c).toFun p ∈ magnet.space := by
  rcases c with t | g
  · exact (isGraph_disc t _).mem_space p
  · revert p
    show ∀ p, (smoothed g).toFun p ∈ magnet.space
    by_cases h : (g : ℝ) = 0
    · rw [smoothed, if_pos h]
      exact (isGraph_disc 0 _).mem_space
    · rw [smoothed, if_neg h]
      exact (isGraph_annulus _).mem_space

/-- The curves in the space without the hole. -/
def placed (c : ℝ ⊕ Ici (0 : ℝ)) : NodalMap (Fin 3 → ℂ) magnet.space :=
  magnet.lift (curve c) (curve_mem_space c)

/-- **The curves are stable maps of one class.** -/
theorem isCurveAt_placed (c : ℝ ⊕ Ici (0 : ℝ)) :
    (placed c).IsCurveAt magnet.brane.toBraneFamily curveClass 0 := by
  rcases c with t | g
  · exact isCurveAt_disc t (isNodeSet_empty _) fun _ h => absurd h (Finset.notMem_empty _)
  · have key (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) (hu : smoothed g = u)
        (h : ∀ p, u.toFun p ∈ magnet.space)
        (h' : (magnet.lift u h).IsCurveAt magnet.brane.toBraneFamily curveClass 0) :
        (placed (Sum.inr g)).IsCurveAt magnet.brane.toBraneFamily curveClass 0 := by
      subst hu
      exact h'
    rcases (mem_Ici.1 g.2).eq_or_lt with hg | hg
    · refine key _ ((congrArg smoothed hg.symm).trans smoothed_zero) _
        (isCurveAt_disc 0 isNodeSet_middle fun p hp => ?_)
      have h1 : p = Disc.middle := by
        rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 hp) with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
      rw [h1, discMap_zero_middle]
      exact ⟨0, map_zero Flat.real⟩
    · exact key _ (smoothed_of_pos hg) _ (isCurveAt_annulus (Real.exp_pos _))

end SkeinsOnBranes.Elliptic
