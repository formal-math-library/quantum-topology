import Canon.Topology.Knot.Clasper.Basic
import Canon.Topology.Knot.Clasper.BandKit

/-!
# A tetrahedral clasper

Four discs at the heights `0, 1, 2, 3` of `ℂ × ℝ` joined by six bands, one for each pair, with
the output end of each disc named for the case that it is a box.
-/

noncomputable section

open Set unitInterval Complex
open scoped Manifold

namespace TetrahedralClasper

/-- The angle of the band `e` at `t`: six disjoint arcs of length `1/4` in `[-5/3, 23/12]`. -/
def angle (e : Fin 6) (t : ℝ) : ℝ := 2 / 3 * ((e : ℕ) : ℝ) - 5 / 3 + t / 4

/-- The point of the unit circle at the angle `θ`. -/
def arc (θ : ℝ) : ℂ := exp (θ * Complex.I)

/-- The radius of the disc at the level `k`: `4, 1, 1, 4`. -/
def rad (k : Fin 4) : ℝ := if (k : ℕ) = 0 ∨ (k : ℕ) = 3 then 4 else 1

/-- The lower level of the band `e`: the pairs `01, 02, 03, 12, 13, 23`. -/
def lo (e : Fin 6) : Fin 4 := ![0, 0, 0, 1, 1, 2] e

/-- The upper level of the band `e`. -/
def hi (e : Fin 6) : Fin 4 := ![1, 2, 3, 2, 3, 3] e

/-- The radius of the band `e` at `s`. -/
def rho (e : Fin 6) (s : ℝ) : ℝ := rad (lo e) + (rad (hi e) - rad (lo e)) * s

/-- The height of the band `e` at `s`. -/
def ht (e : Fin 6) (s : ℝ) : ℝ := ((lo e : ℕ) : ℝ) + (((hi e : ℕ) : ℝ) - ((lo e : ℕ) : ℝ)) * s

theorem norm_arc (θ : ℝ) : ‖arc θ‖ = 1 := norm_exp_ofReal_mul_I θ

theorem angle_mem (e : Fin 6) (t : I) : angle e t ∈ Ioc (-Real.pi) Real.pi := by
  have h1 := Real.two_le_pi
  have ht0 := t.2.1
  have ht1 := t.2.2
  fin_cases e <;> norm_num [angle] <;> constructor <;> linarith

theorem arg_arc {θ : ℝ} (h : θ ∈ Ioc (-Real.pi) Real.pi) : arg (arc θ) = θ := by
  rw [arc, exp_mul_I, arg_cos_add_sin_mul_I h]

theorem angle_inj {e e' : Fin 6} {t t' : I} (h : angle e t = angle e' t') : e = e' ∧ t = t' := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  have ht0' := t'.2.1
  have ht1' := t'.2.2
  fin_cases e <;> fin_cases e' <;> norm_num [angle] at h ⊢ <;>
    first | exact Subtype.ext (by linarith) | linarith

theorem one_le_rad (k : Fin 4) : 1 ≤ rad k := by
  fin_cases k <;> norm_num [rad]

theorem one_le_rho (e : Fin 6) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 1 ≤ rho e s := by
  fin_cases e <;> norm_num [rho, rad, lo, hi] <;> linarith

theorem lo_lt_hi (e : Fin 6) : ((lo e : ℕ) : ℝ) < ((hi e : ℕ) : ℝ) := by
  fin_cases e <;> norm_num [lo, hi]

/-- A band meets the disc of the level `c` only at an end: where its height is `c` and its
radius at most `r_c`. -/
theorem meets_cases (e : Fin 6) (c : Fin 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hh : ht e s = ((c : ℕ) : ℝ)) (hr : rho e s ≤ rad c) :
    (s = 0 ∧ lo e = c) ∨ (s = 1 ∧ hi e = c) := by
  fin_cases e <;> fin_cases c <;>
    first
    | exact Or.inl ⟨by norm_num [ht, lo, hi] at hh; linarith, rfl⟩
    | exact Or.inr ⟨by norm_num [ht, lo, hi] at hh; linarith, rfl⟩
    | (exfalso; norm_num [ht, lo, hi] at hh; norm_num [rho, rad, lo, hi] at hr <;> linarith)

theorem norm_le_one_of_mem_model {κ : Clasper.ConstituentKind} {z : ℂ} (h : z ∈ κ.model) :
    ‖z‖ ≤ 1 := by
  cases κ
  · exact h.2
  all_goals exact mem_closedBall_zero_iff.1 h

theorem arc_mem_model (κ : Clasper.ConstituentKind) (θ : ℝ) : arc θ ∈ κ.model := by
  cases κ
  · exact ⟨by rw [norm_arc]; norm_num, (norm_arc θ).le⟩
  all_goals exact mem_closedBall_zero_iff.2 (norm_arc θ).le

/-- The pattern of the model: no circles and no arcs in `ℂ × ℝ`. -/
def emptyPattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Empty
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

instance isEmpty_source : IsEmpty emptyPattern.Source :=
  ⟨fun x => by rcases x with ⟨c, _⟩ | ⟨a, _⟩ <;> [exact Empty.elim c; exact Empty.elim a]⟩

/-- The empty link in `ℂ × ℝ`. -/
def γ₀ : emptyPattern.Link where
  toFun := ⟨isEmptyElim, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior x _ := isEmptyElim x
  tame := ⟨⟨fun x => isEmptyElim x.1, continuous_iff_continuousAt.2 fun x => isEmptyElim x.1⟩,
    fun x => isEmptyElim x.1, fun x => isEmptyElim x, fun e => e.1.elim⟩

/-- The disc of the level `k`: `z ↦ (rₖ z, k)`. -/
def piece (κ : Clasper.ConstituentKind) (k : Fin 4) : C(κ.model, ℂ × ℝ) :=
  ⟨fun z => (((rad k : ℝ) : ℂ) * (z : ℂ), ((k : ℕ) : ℝ)), by fun_prop⟩

/-- The thickening of the disc of the level `k`: `(z, u) ↦ (rₖ z, k + u - ½)`. -/
def pieceThick (κ : Clasper.ConstituentKind) (k : Fin 4) (q : κ.model × I) : ℂ × ℝ :=
  (((rad k : ℝ) : ℂ) * (q.1 : ℂ), ((k : ℕ) : ℝ) + ((q.2 : ℝ) - 1 / 2))

/-- The band `e`: `(s, t) ↦ (ρ(s) exp (θₑ(t) i), a + (b - a) s)`. -/
def bandFun (e : Fin 6) (p : I × I) : ℂ × ℝ :=
  (((rho e p.1 : ℝ) : ℂ) * arc (angle e p.2), ht e p.1)

/-- The thickening of the band `e`: radius `ρ(s) (1 + (u - ½)/4)` in place of `ρ(s)`. -/
def thick (e : Fin 6) (q : I × I × I) : ℂ × ℝ :=
  (((rho e q.1 * (1 + ((q.2.2 : ℝ) - 1 / 2) / 4) : ℝ) : ℂ) * arc (angle e q.2.1), ht e q.1)

theorem continuous_bandFun (e : Fin 6) : Continuous (bandFun e) := by
  unfold bandFun arc angle rho ht
  fun_prop

theorem continuous_thick (e : Fin 6) : Continuous (thick e) := by
  unfold thick arc angle rho ht
  fun_prop

theorem ht_inj (e : Fin 6) {s s' : ℝ} (h : ht e s = ht e s') : s = s' := by
  have := lo_lt_hi e
  unfold ht at h
  have h' : (((hi e : ℕ) : ℝ) - ((lo e : ℕ) : ℝ)) * (s - s') = 0 := by linarith
  rcases mul_eq_zero.1 h' with h'' | h''
  · linarith
  · linarith

theorem thick_injective (e : Fin 6) : Function.Injective (thick e) := by
  rintro ⟨s, t, u⟩ ⟨s', t', u'⟩ h
  simp only [thick, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hs : (s : ℝ) = s' := ht_inj e h2
  have hρ := one_le_rho e s.2.1 s.2.2
  have hu0 := u.2.1
  have hu1 := u.2.2
  have hu0' := u'.2.1
  have hu1' := u'.2.2
  have hp : 0 < rho e s * (1 + ((u : ℝ) - 1 / 2) / 4) := by nlinarith
  have hp' : 0 < rho e s' * (1 + ((u' : ℝ) - 1 / 2) / 4) := by rw [← hs]; nlinarith
  have ha := congrArg arg h1
  rw [arg_real_mul _ hp, arg_real_mul _ hp', arg_arc (angle_mem _ _),
    arg_arc (angle_mem _ _)] at ha
  have htt := (angle_inj ha).2
  rw [htt] at h1
  have hne : arc (angle e t') ≠ 0 := by
    intro h0
    have := norm_arc (angle e t')
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hr := ofReal_injective (mul_right_cancel₀ hne h1)
  rw [hs] at hr
  have hu : (u : ℝ) = u' := by
    have hρ' := one_le_rho e s'.2.1 s'.2.2
    have h3 : rho e s' * (((u : ℝ) - u') / 4) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  exact Prod.ext (Subtype.ext hs) (Prod.ext htt (Subtype.ext hu))

/-- The map of the plane whose restriction to the unit square is the band `e`:
`(s, t) ↦ (ρ(s) exp (θₑ(t) i), a + (b - a) s)` for all real `s, t`. -/
def bandPlane (e : Fin 6) (q : ℝ × ℝ) : ℂ × ℝ :=
  (((rho e q.1 : ℝ) : ℂ) * arc (angle e q.2), ht e q.1)

open scoped ContDiff in
/-- The plane map of the band `e` is smooth. -/
theorem contDiff_bandPlane (e : Fin 6) : ContDiff ℝ ∞ (bandPlane e) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((rho e q.1 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ fun q : ℝ × ℝ => rho e q.1 by
      unfold rho; fun_prop)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((angle e q.2 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ fun q : ℝ × ℝ => angle e q.2 by
      unfold angle; fun_prop)
  exact (h1.mul (Complex.contDiff_exp.comp (h2.mul contDiff_const))).prodMk
    (by unfold ht; fun_prop)

/-- The plane map of the band `e` has injective derivative at the points of the square: its
height moves with `s` alone at the rate `b - a ≠ 0`, and its first coordinate moves with `t` at
the rate `ρ(s) exp (θₑ(t) i) i/4 ≠ 0`. -/
theorem fderiv_bandPlane_injective (e : Fin 6) (p : I × I) :
    Function.Injective (fderiv ℝ (bandPlane e) (SmoothBandKit.squareIncl p)) := by
  obtain ⟨x, y⟩ := p
  set D := fderiv ℝ (bandPlane e) (SmoothBandKit.squareIncl (x, y))
  have hD : HasFDerivAt (bandPlane e) D (SmoothBandKit.squareIncl (x, y)) :=
    ((contDiff_bandPlane e).differentiable (by simp) _).hasFDerivAt
  have hc : ((hi e : ℕ) : ℝ) - ((lo e : ℕ) : ℝ) ≠ 0 := (sub_pos.2 (lo_lt_hi e)).ne'
  have hP : HasFDerivAt (fun q => (bandPlane e q).2) ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp D)
      (SmoothBandKit.squareIncl (x, y)) :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp _ hD
  have hL : HasFDerivAt (fun q : ℝ × ℝ => (bandPlane e q).2)
      ((((hi e : ℕ) : ℝ) - ((lo e : ℕ) : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (SmoothBandKit.squareIncl (x, y)) :=
    (hasFDerivAt_fst.const_mul (((hi e : ℕ) : ℝ) - ((lo e : ℕ) : ℝ))).const_add
      ((lo e : ℕ) : ℝ)
  have k3 : ∀ v, (D v).2 = (((hi e : ℕ) : ℝ) - ((lo e : ℕ) : ℝ)) * v.1 := fun v => by
    have := DFunLike.congr_fun (hP.unique hL) v
    simpa using this
  have hl : HasDerivAt (fun t : ℝ => ((x : ℝ), t)) ((0 : ℝ), (1 : ℝ)) (y : ℝ) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hQ : HasDerivAt (fun t => (bandPlane e ((x : ℝ), t)).1) (D ((0 : ℝ), (1 : ℝ))).1 (y : ℝ) :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt _ (hD.comp_hasDerivAt _ hl)
  have hθ : HasDerivAt (fun t : ℝ => angle e t) (1 / 4) (y : ℝ) :=
    ((hasDerivAt_id (y : ℝ)).div_const 4).const_add (2 / 3 * ((e : ℕ) : ℝ) - 5 / 3)
  have hX : HasDerivAt (fun t => (bandPlane e ((x : ℝ), t)).1)
      (((rho e x : ℝ) : ℂ) * (Complex.exp (((angle e y : ℝ) : ℂ) * Complex.I) *
        ((((1 / 4 : ℝ)) : ℂ) * Complex.I))) (y : ℝ) :=
    ((hθ.ofReal_comp.mul_const Complex.I).cexp).const_mul ((rho e x : ℝ) : ℂ)
  have k1 := hQ.unique hX
  have ha : ((rho e x : ℝ) : ℂ) * (Complex.exp (((angle e y : ℝ) : ℂ) * Complex.I) *
      ((((1 / 4 : ℝ)) : ℂ) * Complex.I)) ≠ 0 := by
    have hρ : (0 : ℝ) < rho e x := by linarith [one_le_rho e x.2.1 x.2.2]
    exact mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (ofReal_ne_zero.2 (by norm_num)) I_ne_zero))
  intro v v' hv
  have e1 : v.1 = v'.1 := by
    have := congrArg Prod.snd hv
    rw [k3, k3] at this
    exact mul_left_cancel₀ hc this
  have hsplit : v - v' = (v.2 - v'.2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [e1]
  have h0 : D (v - v') = 0 := by rw [map_sub, hv, sub_self]
  rw [hsplit, map_smul] at h0
  have h01 := congrArg Prod.fst h0
  rw [Prod.smul_fst, k1, Prod.fst_zero, smul_eq_zero] at h01
  exact Prod.ext e1 (sub_eq_zero.1 (h01.resolve_right ha))

/-- The band `e` as an embedded band. -/
def band (e : Fin 6) : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  toFun := ⟨bandFun e, continuous_bandFun e⟩
  contMDiff_toFun := SmoothBandKit.contMDiff_of _ (bandPlane e) rfl
    (fun _ => (contDiff_bandPlane e).contDiffAt)
  mfderiv_injective := SmoothBandKit.mfderiv_injective_of _ (bandPlane e) rfl
    (fun _ => (contDiff_bandPlane e).differentiable (by simp) _) (fderiv_bandPlane_injective e)
  isEmbedding := SmoothBandKit.isEmbedding_of _ fun p p' h => by
    have key : ∀ q : I × I,
        thick e (q.1, q.2, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = bandFun e q := fun q => by
      simp only [thick, bandFun]
      norm_num
    have h' : bandFun e p = bandFun e p' := h
    have hq := thick_injective e ((key p).trans (h'.trans (key p').symm))
    simp only [Prod.mk.injEq] at hq
    exact Prod.ext hq.1 hq.2.1

/-- The box of the level `k` has its output at an end of the band `01`, `01`, `02` or `03`. -/
def outEnd (k : Fin 4) : Fin 6 × Bool := ![(0, false), (0, true), (1, true), (2, true)] k

/-- The clasper: four discs of kind `κ` and six bands, the tetrahedron. -/
def clasper (κ : Clasper.ConstituentKind) (hκ : κ.ends = 3) : Clasper γ₀ where
  Constituent := Fin 4
  kind _ := κ
  Edge := Fin 6
  target x := if x.2 then hi x.1 else lo x.1
  piece := piece κ
  piece_tame k := ⟨⟨pieceThick κ k, by unfold pieceThick; fun_prop⟩, by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    simp only [ContinuousMap.coe_mk, pieceThick, Prod.mk.injEq, add_right_inj] at h
    have hr : ((rad k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [one_le_rad k])
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ hr h.1)) (Subtype.ext (by linarith [h.2])),
    fun z => Prod.ext rfl (show ((k : ℕ) : ℝ) + ((1 / 2 : ℝ) - 1 / 2) = ((k : ℕ) : ℝ) by ring)⟩
  band := band
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    simp only [piece, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl : c = c' := Fin.ext (by exact_mod_cast h2)
    have hr : ((rad c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [one_le_rad c])
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (mul_left_cancel₀ hr h1)))
  band_injective := by
    rintro ⟨e, s, t⟩ ⟨e', s', t'⟩ h
    simp only [band, bandFun, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hp : 0 < rho e s := by linarith [one_le_rho e s.2.1 s.2.2]
    have hp' : 0 < rho e' s' := by linarith [one_le_rho e' s'.2.1 s'.2.2]
    have ha := congrArg arg h1
    rw [arg_real_mul _ hp, arg_real_mul _ hp', arg_arc (angle_mem _ _),
      arg_arc (angle_mem _ _)] at ha
    obtain ⟨rfl, rfl⟩ := angle_inj ha
    exact Prod.ext rfl (Prod.ext (Subtype.ext (ht_inj e h2)) rfl)
  end_mem e b t := by
    refine ⟨⟨arc (angle e t), arc_mem_model κ _⟩, norm_arc _, ?_⟩
    cases b <;> simp only [piece, band, bandFun, ContinuousMap.coe_mk, rho, ht] <;> norm_num
  band_meets e p c z h := by
    simp only [band, bandFun, piece, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hn := congrArg norm h1
    rw [norm_mul, norm_mul, norm_arc, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by linarith [one_le_rho e p.1.2.1 p.1.2.2]),
      abs_of_pos (by linarith [one_le_rad c])] at hn
    have hr : rho e p.1 ≤ rad c := by
      rw [hn]
      nlinarith [norm_le_one_of_mem_model z.2, one_le_rad c, norm_nonneg (z : ℂ)]
    rcases meets_cases e c p.1.2.1 p.1.2.2 h2 hr with ⟨hs, hc⟩ | ⟨hs, hc⟩
    · exact Or.inl ⟨Subtype.ext hs, hc⟩
    · exact Or.inr ⟨Subtype.ext hs, hc⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets _ _ := ⟨(Set.finite_empty).subset fun _ ⟨x, _⟩ => isEmptyElim x,
    fun _ x => isEmptyElim x⟩
  card_ends c := by
    rw [hκ, Nat.card_eq_fintype_card]
    fin_cases c <;> rfl
  output c := outEnd c.1
  target_output c := by
    obtain ⟨k, _⟩ := c
    fin_cases k <;> rfl

/-- Every component of the clasper holds a whole disc: the point that defines it lies on a disc,
or on a band whose first end lies on a disc. -/
theorem exists_range_piece_subset (κ : Clasper.ConstituentKind) (hκ : κ.ends = 3)
    (K : (clasper κ hκ).Component) : ∃ c, range ((clasper κ hκ).piece c) ⊆ K.carrier := by
  have hm : κ.model = Metric.closedBall 0 1 := by
    cases κ
    · exact absurd hκ (by decide)
    all_goals rfl
  have hpc : ∀ c, IsPreconnected (range ((clasper κ hκ).piece c)) := fun c => by
    have : PreconnectedSpace ((clasper κ hκ).kind c).model := by
      show PreconnectedSpace κ.model
      rw [hm]
      exact Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    exact isPreconnected_range (ContinuousMap.continuous _)
  have hsub : ∀ c, range ((clasper κ hκ).piece c) ⊆ (clasper κ hκ).surface := fun c =>
    (subset_iUnion (fun c => range ((clasper κ hκ).piece c)) c).trans subset_union_left
  have hbsub : ∀ e, range ((clasper κ hκ).band e).toFun ⊆ (clasper κ hκ).surface := fun e =>
    (subset_iUnion (fun e => range ((clasper κ hκ).band e).toFun) e).trans subset_union_right
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  rw [hK]
  rcases hx with hx | hx
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
    exact ⟨c, (hpc c).subset_connectedComponentIn hc (hsub c)⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx
    obtain ⟨z, -, hz⟩ := (clasper κ hκ).end_mem e false 0
    have hU := IsPreconnected.union _ (mem_range_self z) (by rw [hz]; exact mem_range_self _)
      (hpc ((clasper κ hκ).target (e, false)))
      (isPreconnected_range ((clasper κ hκ).band e).toFun.continuous)
    exact ⟨_, subset_union_left.trans (hU.subset_connectedComponentIn (Or.inr he)
      (union_subset (hsub _) (hbsub e)))⟩

end TetrahedralClasper
