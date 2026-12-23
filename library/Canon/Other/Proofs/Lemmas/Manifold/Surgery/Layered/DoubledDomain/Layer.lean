import Canon.Other.Proofs.Lemmas.Knot.Framing.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.SurfaceFraming
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Switches
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Systems
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Isotopy

/-!
# Every framed link is a layered link

A link in general position is lifted to the double of a disc with holes, with switches chosen so
that a band about each component, turned once, has the given framing. Each component crosses the
rim of one of its holes once, so it separates nothing, and the components are pushed apart to
levels.

## Main results

* `exists_isGoodWord_isIsotopicUnoriented`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open HoledDisc (planar spacePoint)

namespace LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A component of the layered link of a word given by a family of bands. -/
theorem layeredLink_ofFn_curve (c : LayerCollar F) {n : ℕ} (b : Fin n → SignedBand F) (i : Fin n) :
    (c.layeredLink (List.ofFn b)).curve (finCongr List.length_ofFn.symm i) =
      fun t => c.thickBand (b i) (i : ℕ) ((t, 0), 0) := by
  simp [layeredLink]

/-- Its framing. -/
theorem layeredLink_ofFn_framing (c : LayerCollar F) {n : ℕ} (b : Fin n → SignedBand F)
    (i : Fin n) : (c.layeredLink (List.ofFn b)).framing (finCongr List.length_ofFn.symm i) =
      fun t => fderiv ℝ (c.thickBand (b i) (i : ℕ)) ((t, 0), 0) (turn (b i).sign t) := by
  simp [layeredLink]

end LayerCollar

namespace Link.DoubledPosition

variable {L : Link} {p : Fin L.numComponents → ℕ} {side : ∀ i, Fin (2 * p i) → Bool}
  (X : L.DoubledPosition p side)

/-- The heights keep the order at the double points. -/
theorem separatesDoublePoints : L.SeparatesDoublePoints X.height :=
  separatesDoublePoints_of_lt fun x y _ _ h hlt => X.height_lt x.1 y.1 x.2 y.2 h hlt

/-- The link at the heights of the position. -/
def lift (hL : L.IsGeneric) : Link :=
  L.withHeight hL X.height X.contDiff_height X.periodic_height X.separatesDoublePoints

variable (hL : L.IsGeneric)

/-- A point of the lift. -/
theorem lift_curve (i : Fin L.numComponents) (t : ℝ) :
    (X.lift hL).curve i t = spacePoint (planar (L.curve i t)) (X.height i t) := by
  ext j
  fin_cases j <;> simp [lift, Link.withHeight, spacePoint]

/-- The lift is on the double. -/
theorem height_lift (i : Fin L.numComponents) (t : ℝ) :
    X.domain.regularFunction.toFun ((X.lift hL).curve i t) = 0 := by
  rw [X.lift_curve]
  exact X.mem_surface i t

/-- A component on the double. -/
def curveOn (i : Fin L.numComponents) : SimpleClosedCurve (𝓡 2) X.domain.Surface :=
  X.domain.regularFunction.curveOfSpace ((X.lift hL).curve i) ((X.lift hL).smooth i)
    ((X.lift hL).periodic i) (fun s t h => ((X.lift hL).eq_imp i i s t h).2)
    ((X.lift hL).deriv_ne_zero i) (X.height_lift hL i)

/-- The components are apart. -/
theorem disjoint_curveOn {i k : Fin L.numComponents} (h : i ≠ k) :
    Disjoint (X.curveOn hL i).range (X.curveOn hL k).range :=
  disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ =>
    h ((X.lift hL).eq_imp i k s t (congrArg Subtype.val (hs.trans ht.symm))).1

/-- The velocity of the height has period one. -/
theorem deriv_height_add_int (i : Fin L.numComponents) (t : ℝ) (m : ℤ) :
    deriv (X.height i) (t + m) = deriv (X.height i) t := by
  rw [← deriv_comp_add_const]
  refine congrArg (deriv · t) (funext fun u => ?_)
  simpa using (X.periodic_height i).int_mul m u

/-- A component crosses the rim of the hole of each of its switches once, so does not separate. -/
theorem isPreconnected_compl_range_curveOn (o : ManifoldOrientation (𝓡 2) X.domain.Surface)
    (hp : ∀ i, 1 ≤ p i) (i : Fin L.numComponents) :
    IsPreconnected (X.curveOn hL i).rangeᶜ := by
  set γ := X.curveOn hL i
  set j₀ : Fin (2 * p i) := ⟨0, by have := hp i; omega⟩
  set κ := X.hole ⟨i, j₀⟩
  have hpl : ∀ t, planar (RegularFunction.incl (γ t)) = planar (L.curve i t) := fun t => by
    show planar ((X.lift hL).curve i t) = _
    rw [X.lift_curve, HoledDisc.planar_spacePoint]
  have hz2 : ∀ t, RegularFunction.incl (γ t) 2 = X.height i t := fun t => by
    show (X.lift hL).curve i t 2 = _
    rw [X.lift_curve, HoledDisc.spacePoint_two]
  have hhit : ∀ t, γ t ∈ (X.domain.high κ).range → ∃ m : ℤ, t = X.switch i j₀ + m := by
    intro t ht
    have hΦ : X.height i t = 0 := by
      obtain ⟨u, hu⟩ := ht
      have h := congrArg (fun x => RegularFunction.incl x 2) hu
      rw [hz2] at h
      rw [← h]
      exact HoledDisc.spacePoint_two _ _
    obtain ⟨j, m, rfl⟩ := (X.height_eq_zero_iff i t).1 hΦ
    rw [X.domain.mem_range_high_iff, hpl, L.curve_add_int] at ht
    refine ⟨m, ?_⟩
    by_contra hne
    have hjk : X.hole ⟨i, j⟩ ≠ κ := fun e => hne (by
      rw [show j = j₀ from eq_of_heq (Sigma.mk.inj_iff.1 (X.hole.injective e)).2])
    have h := norm_sub_le_norm_sub_add_norm_sub (X.domain.centre (X.hole ⟨i, j⟩))
      (planar (L.curve i (X.switch i j))) (X.domain.centre κ)
    rw [norm_sub_rev (X.domain.centre (X.hole ⟨i, j⟩)) (planar _), X.norm_sub_centre, ht] at h
    linarith [X.domain.holeRadius_add_lt_norm hjk]
  have hmem : γ (X.switch i j₀) ∈ (X.domain.high κ).range := by
    rw [X.domain.mem_range_high_iff, hpl]
    exact X.norm_sub_centre i j₀
  have hγper : ∀ (m : ℤ) t, γ (t + m) = γ t := fun m t => by
    simpa using γ.periodic.int_mul m t
  have ht : γ.IsTransverse (X.domain.high κ) := by
    intro s t hst
    obtain ⟨m, rfl⟩ := hhit s ⟨t, hst.symm⟩
    refine RegularFunction.span_velocity_eq_top hst ?_
    set u := deriv (fun r => RegularFunction.incl (γ r)) (X.switch i j₀ + m) with hu
    have hu2 : u 2 ≠ 0 := by
      have h0 : HasDerivAt (fun r => RegularFunction.incl (γ r) 2) (u 2) (X.switch i j₀ + m) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).comp_hasDerivAt _
          (((X.lift hL).smooth i).differentiable (by simp) _).hasDerivAt
      rw [funext hz2] at h0
      rw [← h0.deriv, X.deriv_height_add_int]
      exact X.deriv_height_ne_zero i j₀
    rw [linearIndependent_fin2]
    refine ⟨RegularFunction.deriv_incl_ne_zero (X.domain.high κ) t, fun a ha => hu2 ?_⟩
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) ha
    simpa [X.domain.deriv_incl_high_two κ t] using this.symm
  have hone : (γ.range ∩ (X.domain.high κ).range).ncard = 1 := by
    refine ncard_eq_one.2 ⟨γ (X.switch i j₀),
      Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, rfl⟩, hmem⟩)⟩
    rintro _ ⟨⟨t, rfl⟩, ht'⟩
    obtain ⟨m, rfl⟩ := hhit t ht'
    exact hγper m _
  simpa [compl_eq_univ_sdiff] using isPreconnected_diff_of_odd o isOpen_univ isPreconnected_univ
    (subset_univ _) (subset_univ _) ht (by rw [hone]; exact odd_one)

/-- The projected velocity of the lift. -/
theorem planar_deriv_lift (i : Fin L.numComponents) (t : ℝ) :
    planar (deriv ((X.lift hL).curve i) t) = deriv (fun u => planar (L.curve i u)) t := by
  have h : (fun u => planar (L.curve i u)) = fun u => planar ((X.lift hL).curve i u) :=
    funext fun u => by rw [X.lift_curve, HoledDisc.planar_spacePoint]
  rw [h]
  exact ((planar.hasFDerivAt).comp_hasDerivAt t
    (((X.lift hL).smooth i).differentiable (by simp) t).hasDerivAt).deriv.symm

/-- At a switch the change of the potential along the blackboard field has the sign of the
side. -/
theorem side_normalSlope (i : Fin L.numComponents) (j : Fin (2 * p i)) (m : ℤ) :
    0 < (if side i j then (1 : ℝ) else -1) *
      X.domain.normalSlope ((X.lift hL).curve i) (X.switch i j + m) := by
  have hper : X.domain.normalSlope ((X.lift hL).curve i) (X.switch i j + m) =
      X.domain.normalSlope ((X.lift hL).curve i) (X.switch i j) := by
    simpa using (X.domain.periodic_normalSlope (Link.isShadowImmersed (L := X.lift hL)
      Link.isGeneric_withHeight.immersed i)).int_mul m (X.switch i j)
  rw [hper, HoledDisc.normalSlope, HoledDisc.planar_blackboardField, X.planar_deriv_lift,
    X.lift_curve, HoledDisc.planar_spacePoint]
  exact X.side_sign i j

/-- The lift has a height or a change of the potential along the blackboard field. -/
theorem height_or_normalSlope_ne_zero (i : Fin L.numComponents) (t : ℝ) :
    (X.lift hL).curve i t 2 ≠ 0 ∨ X.domain.normalSlope ((X.lift hL).curve i) t ≠ 0 := by
  rw [X.lift_curve, HoledDisc.spacePoint_two]
  refine (eq_or_ne (X.height i t) 0).symm.imp_right fun h => ?_
  obtain ⟨j, m, rfl⟩ := (X.height_eq_zero_iff i t).1 h
  intro h0
  have := X.side_normalSlope hL i j m
  rw [h0, mul_zero] at this
  exact lt_irrefl 0 this

/-- The turns of the height and the change of the potential, from the sides of the holes. -/
theorem four_mul_turns (i : Fin L.numComponents) (hp : 1 ≤ p i) {σ : ℕ → ℤ}
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hσp : σ (2 * p i) = σ 0)
    (hside : ∀ j : Fin (2 * p i), side i j = decide (σ j = 1)) {l : ℝ → ℂ} {k : ℤ}
    (hl : Continuous l)
    (hexp : ∀ t, Complex.exp (l t) = ((X.lift hL).curve i t 2 : ℂ) +
      (X.domain.normalSlope ((X.lift hL).curve i) t : ℂ) * Complex.I)
    (hlk : ∀ t, l (t + 1) = l t + k * (2 * Real.pi * Complex.I)) :
    4 * k = ∑ j ∈ Finset.range (2 * p i), (-1) ^ j * (σ (j + 1) - σ j) := by
  set j₀ : Fin (2 * p i) := ⟨0, by omega⟩
  set T : ℕ → ℝ := fun j => if h : j < 2 * p i then X.switch i ⟨j, h⟩ else X.switch i j₀ + 1
    with hT
  have hTlt : ∀ j (h : j < 2 * p i), T j = X.switch i ⟨j, h⟩ := fun j h => dif_pos h
  have hTN : T (2 * p i) = X.switch i j₀ + ((1 : ℤ) : ℝ) :=
    (dif_neg (lt_irrefl _)).trans (by norm_num)
  have hz : ∀ t, (X.lift hL).curve i t 2 = X.height i t := fun t => by
    rw [X.lift_curve, HoledDisc.spacePoint_two]
  have hcases : ∀ j ≤ 2 * p i, ∃ (j' : Fin (2 * p i)) (m : ℤ),
      T j = X.switch i j' + m ∧ σ j = σ j' := fun j hj => by
    rcases hj.lt_or_eq with h | h
    · exact ⟨⟨j, h⟩, 0, by simp [hTlt j h], rfl⟩
    · exact ⟨j₀, 1, h ▸ hTN, by simp [h, hσp, j₀]⟩
  refine four_mul_turns_eq hl hexp hlk (T := T) (fun j hj => ?_) ?_ (fun j hj t ht => ?_)
    (fun j hj => ?_) (fun j hj => ?_) fun j _ => hσ j
  · rw [hTlt j hj]
    rcases (show j + 1 ≤ 2 * p i from hj).lt_or_eq with h | h
    · rw [hTlt _ h]
      exact X.strictMono_switch i (Fin.mk_lt_mk.2 j.lt_succ_self)
    · rw [h, hTN, Int.cast_one]
      exact X.switch_lt_add_one i _ _
  · rw [hTN, hTlt 0 (by omega), Int.cast_one]
  · rw [hz]
    rw [hTlt j hj] at ht
    rcases (show j + 1 ≤ 2 * p i from hj).lt_or_eq with h | h
    · rw [hTlt _ h] at ht
      exact X.height_sign i t ⟨j, hj⟩ ⟨j + 1, h⟩ rfl ht.1 ht.2
    · rw [h, hTN, Int.cast_one] at ht
      have hneg := X.height_neg i t ⟨j, hj⟩ j₀ h rfl ht.1 ht.2
      rw [(show Odd j from ⟨p i - 1, by omega⟩).neg_one_pow, neg_one_mul]
      exact neg_pos.2 hneg
  · obtain ⟨j', m, hTj, -⟩ := hcases j hj
    rw [hz, hTj]
    exact (X.height_eq_zero_iff i _).2 ⟨j', m, rfl⟩
  · obtain ⟨j', m, hTj, hσj⟩ := hcases j hj
    rw [hTj, hσj]
    have h := X.side_normalSlope hL i j' m
    rw [hside j'] at h
    rcases hσ j' with e | e <;> simpa [e] using h

end Link.DoubledPosition

/-- Every framed link is isotopic to the layered link of a word of positive bands with
non-separating cores in some setting. -/
theorem exists_isGoodWord_isIsotopicUnoriented (L : SpatialFramedLink) :
    ∃ (g : ℕ) (s : LayeredSetting g) (w : List (SignedBand s.surface.carrier)),
      s.IsGoodWord w ∧ L.IsIsotopicUnoriented (s.collar.layeredLink w) := by
  obtain ⟨L₀, hiso, hgen⟩ := L.toLink.exists_isIsotopic_isGeneric
  obtain ⟨G, hG, hLG⟩ := L.exists_isIsotopic_toLink_eq hiso
  have hg : G.toLink.IsGeneric := hG ▸ hgen
  have hsh : ∀ i, IsShadowImmersed (G.curve i) := Link.isShadowImmersed hg.immersed
  choose k hk using fun i => (hsh i).exists_areFramingsHomotopic_turnedField (G.isFraming i)
  obtain ⟨P, hP1, hP⟩ := hg.exists_doubledPosition
  set p : Fin G.numComponents → ℕ := fun i => max (P i) (k i + 1).natAbs with hp
  have hKp : ∀ i, |k i + 1| ≤ (p i : ℤ) := fun i => by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.2 (le_max_right _ _)
  choose σ hσ hσp hσsum using fun i => exists_switchSigns (hKp i)
  obtain ⟨X⟩ := hP p (fun i => le_max_left _ _) fun i j => decide (σ i j = 1)
  set D := X.domain
  obtain ⟨C⟩ := D.regularFunction.nonempty_levelCollar D.isBounded_zeroSet
  obtain ⟨o, ho⟩ := C.exists_orientation
  have hp1 : ∀ i, 1 ≤ p i := fun i => (hP1 i).trans (le_max_left _ _)
  set L₂ := X.lift hg with hL₂
  have hsh₂ : ∀ i, IsShadowImmersed (L₂.curve i) :=
    Link.isShadowImmersed (L := L₂) Link.isGeneric_withHeight.immersed
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  choose e he hcore hpos using fun i => (X.curveOn hg i).exists_band o
    (prodOrientation realOrientation realOrientation)
  have hthick : ∀ i ε t, C.layerCollar.thickBand ⟨e i, he i, ε⟩ 0 ((t, 0), 0) = L₂.curve i t :=
    fun i ε t => by
      show C.toFun (e i (t, 0), 0 + 0) = _
      rw [add_zero, hcore, C.apply_zero]
      rfl
  -- the turns of each component
  have hlog : ∀ i, ∃ l : ℝ → ℂ, ContDiff ℝ ∞ l ∧
      (∀ t, Complex.exp (l t) = (L₂.curve i t 2 : ℂ) +
        (D.normalSlope (L₂.curve i) t : ℂ) * Complex.I) ∧
      ∀ t, l (t + 1) = l t + (k i + 1 : ℤ) * (2 * Real.pi * Complex.I) := fun i => by
    obtain ⟨l, n, hl, hexp, hln⟩ := IsShadowImmersed.exists_log
      (z := fun t => (L₂.curve i t 2 : ℂ) + (D.normalSlope (L₂.curve i) t : ℂ) * Complex.I)
      ((Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 (L₂.smooth i) 2)).add
        ((Complex.ofRealCLM.contDiff.comp (D.contDiff_normalSlope (hsh₂ i))).mul contDiff_const))
      (fun t => by simp [L₂.periodic i t, D.periodic_normalSlope (hsh₂ i) t]) fun t h => by
        have h' : L₂.curve i t 2 = 0 ∧ D.normalSlope (L₂.curve i) t = 0 := by
          simpa [Complex.ext_iff] using h
        exact (X.height_or_normalSlope_ne_zero hg i t).elim (fun a => a h'.1) fun a => a h'.2
    have hn := X.four_mul_turns hg i (hp1 i) (hσ i) (hσp i) (fun j => rfl) hl.continuous hexp hln
    rw [hσsum i] at hn
    exact ⟨l, hl, hexp, fun t => by rw [hln t, show n = k i + 1 by omega]⟩
  choose l hl hexp hlk using hlog
  choose sgn hsgn using fun i => D.exists_turn_homotopic C ⟨e i, he i, 1⟩ (hthick i 1) (hsh₂ i)
    (X.height_or_normalSlope_ne_zero hg i) (hl i) (hexp i) (hlk i)
  set θ : Fin G.numComponents → ℝ → ℝ := fun i t => k i * (2 * Real.pi) * t with hθdef
  have hθ : ∀ i, ContDiff ℝ ∞ (θ i) := fun i => contDiff_const.mul contDiff_id
  have hθk : ∀ i t, θ i (t + 1) = θ i t + k i * (2 * Real.pi) := fun i t => by
    simp [hθdef]
    ring
  set b : Fin G.numComponents → SignedBand D.Surface := fun i => ⟨e i, he i, sgn i⟩ with hb
  -- the lift framed by the turned bands
  let G₁ : SpatialFramedLink :=
    { toLink := L₂
      framing := fun i => turnedField (L₂.curve i) (θ i)
      isFraming := fun i => (hsh₂ i).isFraming_turnedField (hθ i) (hθk i) }
  let G₂ : SpatialFramedLink :=
    { toLink := L₂
      framing := fun i t =>
        fderiv ℝ (C.layerCollar.thickBand (b i) 0) ((t, 0), 0) (LayerCollar.turn (b i).sign t)
      isFraming := fun i => funext (hthick i (sgn i)) ▸ C.layerCollar.isFraming_turn (b i) 0 }
  have h1 : G.IsIsotopic G₁ := G.isIsotopic_withHeight_turned hg X.contDiff_height
    X.periodic_height X.height_lt hθ hθk (fun i => hk i (θ i) (hθ i) (hθk i)) G₁ (Equiv.refl _)
    (fun i t => rfl) fun i => rfl
  have h2 : G₂.IsIsotopic G₁ :=
    ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl, fun i => by
      have hone : ((sgn i : ℤ)) * (sgn i : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have h := hsgn i (sgn i) (θ i) (hθ i) fun t => by
        rw [hone, add_sub_cancel_right]
        exact hθk i t
      simp [AmbientIsotopy.refl, CircleReparam.id, G₁, G₂, b]
      exact h⟩
  -- pushed to levels
  let w : List (SignedBand D.Surface) := List.ofFn b
  refine ⟨X.numHoles, D.layeredSetting C o ho, w, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    refine ⟨hpos i, ?_⟩
    have hr : (b i).core.range = (X.curveOn hg i).range := congrArg range (funext (hcore i))
    exact (congrArg (fun S => IsPreconnected Sᶜ) hr).mpr
      (X.isPreconnected_compl_range_curveOn hg o hp1 i)
  refine SpatialFramedLink.IsIsotopic.isIsotopicUnoriented
    (hLG.trans (h1.trans (h2.symm.trans ⟨finCongr List.length_ofFn.symm, ?_⟩)))
  refine C.layerCollar.isIsotopicVia_of_bands (finCongr List.length_ofFn.symm)
    (fun i _ => b i) (fun i u => u * ((i : ℕ) : ℝ))
    (fun i => (b i).isAnnularBand.contMDiff.comp contMDiff_snd) (fun _ _ => rfl)
    (fun i => contDiff_id.mul contDiff_const) (fun u i j s t hij _ he' => ?_) (fun i => ?_)
    (fun i => ?_) (fun i => ?_) fun i => ?_
  · exact disjoint_left.1 (X.disjoint_curveOn hg hij) ⟨s, (hcore i s).symm⟩
      ⟨t, (hcore j t).symm.trans he'.symm⟩
  · funext t
    simp only [zero_mul]
    exact (hthick i (sgn i) t).symm
  · funext t
    simp [G₂]
  · simp only [one_mul]
    exact C.layerCollar.layeredLink_ofFn_curve b i
  · simp only [one_mul]
    exact C.layerCollar.layeredLink_ofFn_framing b i

end Canon
