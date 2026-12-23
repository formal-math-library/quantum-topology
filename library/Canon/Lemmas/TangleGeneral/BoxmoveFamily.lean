import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Tangle.Higher.AffineFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Moving a family of bordisms along the box coordinates

An increasing diffeomorphism of the line in every box direction, depending smoothly on the
parameter, pulls a family of bordisms back to a family of bordisms: the intervals are pulled back
too, and a projection to the later box coordinates stays submersive because the move acts on each
coordinate separately.  With this one zooms at a moving point of a family.

## Main definitions

* `TangleGeneral.Generation.BoxMove d l`: the smooth families of products of increasing
  diffeomorphisms of the `d` box coordinates.
* `TangleGeneral.Generation.BoxMove.zoom`: the affine moves centred at a moving point.
* `TangleGeneral.Generation.BoxMove.intervals`: the intervals pulled back.
* `TangleGeneral.Generation.BoxMove.moveFamily`: the family of bordisms pulled back.
-/

open scoped ContDiff

namespace TangleGeneral.Generation

open HigherBord

/-- A family over the extended simplex of products of increasing diffeomorphisms of the `d`
coordinates of the box: for each direction and parameter a surjection of the line with positive
derivative, smooth in the coordinate and the parameter together. -/
@[ext]
structure BoxMove (d l : ℕ) where
  /-- The diffeomorphism of each direction at each parameter. -/
  toFun : Fin d → ExtSimplex l → ℝ → ℝ
  /-- Smoothness in parameter and coordinate together. -/
  smooth : ∀ i, ∃ G : (Fin (l + 1) → ℝ) × ℝ → ℝ,
    ContDiff ℝ ∞ G ∧ ∀ (s : ExtSimplex l) (t : ℝ), G (s.1, t) = toFun i s t
  /-- The derivative in the coordinate is positive. -/
  deriv_pos : ∀ i s t, 0 < deriv (toFun i s) t
  /-- Every value is taken. -/
  surjective : ∀ i s, Function.Surjective (toFun i s)

namespace BoxMove

variable {r n d l m : ℕ} {k k' : Fin d → ℕ} (φ : BoxMove d l)

/-- A move is strictly increasing in each coordinate. -/
theorem strictMono (i : Fin d) (s : ExtSimplex l) : StrictMono (φ.toFun i s) :=
  strictMono_of_deriv_pos (φ.deriv_pos i s)

/-- A move has its derivative in each coordinate. -/
theorem hasDerivAt (i : Fin d) (s : ExtSimplex l) (t : ℝ) :
    HasDerivAt (φ.toFun i s) (deriv (φ.toFun i s) t) t :=
  (differentiableAt_of_deriv_ne_zero (φ.deriv_pos i s t).ne').hasDerivAt

/-- A move extends to the whole space of simplex coordinates without taking other values. -/
theorem exists_extension (i : Fin d) :
    ∃ G : (Fin (l + 1) → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ G ∧
      (∀ (s : ExtSimplex l) (t : ℝ), G (s.1, t) = φ.toFun i s t) ∧
      ∀ y, ∃ s : ExtSimplex l, ∀ t, G (y, t) = φ.toFun i s t := by
  obtain ⟨G, hG, hGφ⟩ := φ.smooth i
  have hid : ExtSimplex.IsSmooth (fun s : ExtSimplex l => s.1) := ⟨id, contDiff_id, fun _ => rfl⟩
  obtain ⟨π, hπ, hπs, hπr⟩ := hid.exists_extension_mem_range
  refine ⟨fun p => G (π p.1, p.2), hG.comp ((hπ.comp contDiff_fst).prodMk contDiff_snd),
    fun s t => ?_, fun y => ?_⟩
  · change G (π s.1, t) = _
    rw [hπs, hGφ]
  · obtain ⟨s, hs⟩ := hπr y
    refine ⟨s, fun t => ?_⟩
    change G (π y, t) = _
    rw [hs, hGφ]

/-- The inverse of a move depends smoothly on the parameter and the coordinate. -/
theorem exists_inverse (i : Fin d) :
    ∃ H : (Fin (l + 1) → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ H ∧
      ∀ (s : ExtSimplex l) (t : ℝ), H (s.1, φ.toFun i s t) = t := by
  obtain ⟨G, hG, hGφ, hGr⟩ := φ.exists_extension i
  let T : (Fin (l + 1) → ℝ) × ℝ → (Fin (l + 1) → ℝ) × ℝ := fun p => (p.1, G p)
  have hT : ContDiff ℝ ∞ T := contDiff_fst.prodMk hG
  have hbij : Function.Bijective T := by
    constructor
    · intro p q hpq
      have h1 : p.1 = q.1 := (congrArg Prod.fst hpq :)
      have h2 : G p = G q := (congrArg Prod.snd hpq :)
      obtain ⟨s, hs⟩ := hGr p.1
      refine Prod.ext h1 ((φ.strictMono i s).injective ?_)
      rw [← hs, ← hs]
      conv_rhs => rw [h1]
      exact h2
    · intro p
      obtain ⟨s, hs⟩ := hGr p.1
      obtain ⟨t, ht⟩ := φ.surjective i s p.2
      exact ⟨(p.1, t), Prod.ext rfl ((hs t).trans ht)⟩
  have hd : ∀ p, HasFDerivAt T
      ((ContinuousLinearMap.fst ℝ (Fin (l + 1) → ℝ) ℝ).prod (fderiv ℝ G p)) p := fun p =>
    hasFDerivAt_fst.prodMk (hG.differentiable (by simp) p).hasFDerivAt
  have hinj : ∀ p, Function.Injective
      ((ContinuousLinearMap.fst ℝ (Fin (l + 1) → ℝ) ℝ).prod (fderiv ℝ G p)) := by
    intro p
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : fderiv ℝ G p v = 0 := congrArg Prod.snd hv
    obtain ⟨s, hs⟩ := hGr p.1
    have hline : HasDerivAt (fun t => G (p.1, t)) (fderiv ℝ G p (0, 1)) p.2 :=
      ((hG.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) :)
    rw [funext hs] at hline
    have hpos : 0 < fderiv ℝ G p (0, 1) := hline.deriv ▸ φ.deriv_pos i s p.2
    have hv' : v = v.2 • ((0, 1) : (Fin (l + 1) → ℝ) × ℝ) := by
      ext <;> simp [hv1]
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at hv2
    rw [hv', hv2.resolve_right hpos.ne', zero_smul]
  let L : ∀ p, ((Fin (l + 1) → ℝ) × ℝ) ≃L[ℝ] ((Fin (l + 1) → ℝ) × ℝ) := fun p =>
    (LinearEquiv.ofBijective
      (((ContinuousLinearMap.fst ℝ (Fin (l + 1) → ℝ) ℝ).prod (fderiv ℝ G p)) :
        ((Fin (l + 1) → ℝ) × ℝ) →ₗ[ℝ] ((Fin (l + 1) → ℝ) × ℝ))
      ⟨hinj p, LinearMap.injective_iff_surjective.1 (hinj p)⟩).toContinuousLinearEquiv
  have hL : ∀ p, HasFDerivAt T (L p : _ →L[ℝ] _) p := fun p => hd p
  have hopen : IsOpenMap T := isOpenMap_iff_nhds_le.2 fun p =>
    ((hT.contDiffAt.hasStrictFDerivAt' (hL p) (by simp)).map_nhds_eq_of_equiv).ge
  let Φ : ((Fin (l + 1) → ℝ) × ℝ) ≃ₜ ((Fin (l + 1) → ℝ) × ℝ) :=
    (Equiv.ofBijective T hbij).toHomeomorphOfContinuousOpen hT.continuous hopen
  refine ⟨fun p => (Φ.symm p).2, contDiff_snd.comp (Φ.contDiff_symm (fun p => hL p) hT),
    fun s t => ?_⟩
  have h : Φ (s.1, t) = (s.1, φ.toFun i s t) := Prod.ext rfl (hGφ s t)
  change (Φ.symm (s.1, φ.toFun i s t)).2 = t
  rw [← h, Homeomorph.symm_apply_apply]

/-- The inverse diffeomorphism of each direction at each parameter. -/
noncomputable def inv (i : Fin d) (s : ExtSimplex l) : ℝ ≃o ℝ :=
  ((φ.strictMono i s).orderIsoOfSurjective _ (φ.surjective i s)).symm

/-- The move undoes its inverse. -/
@[simp]
theorem toFun_inv (i : Fin d) (s : ExtSimplex l) (u : ℝ) :
    φ.toFun i s (φ.inv i s u) = u :=
  ((φ.strictMono i s).orderIsoOfSurjective _ (φ.surjective i s)).apply_symm_apply u

/-- The inverse of a move sends a smooth function of the parameter to a smooth one. -/
theorem isSmooth_inv (i : Fin d) {a : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a) :
    ExtSimplex.IsSmooth fun s => φ.inv i s (a s) := by
  obtain ⟨H, hH, hHφ⟩ := φ.exists_inverse i
  obtain ⟨A, hA, hAa⟩ := ha
  refine ⟨fun y => H (y, A y), hH.comp (contDiff_id.prodMk hA), fun s => ?_⟩
  change H (s.1, A s.1) = _
  rw [hAa]
  conv_lhs => rw [← φ.toFun_inv i s (a s)]
  rw [hHφ]

/-- A coordinate is above an inverse value exactly when its image is above the value. -/
theorem inv_lt_iff (i : Fin d) (s : ExtSimplex l) (u t : ℝ) :
    φ.inv i s u < t ↔ u < φ.toFun i s t := by
  conv_rhs => rw [← φ.toFun_inv i s u]
  exact (φ.strictMono i s).lt_iff_lt.symm

/-- A coordinate is below an inverse value exactly when its image is below the value. -/
theorem lt_inv_iff (i : Fin d) (s : ExtSimplex l) (u t : ℝ) :
    t < φ.inv i s u ↔ φ.toFun i s t < u := by
  conv_rhs => rw [← φ.toFun_inv i s u]
  exact (φ.strictMono i s).lt_iff_lt.symm

/-- Restriction of a move along a map of vertex sets. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) : BoxMove d m where
  toFun i s := φ.toFun i (ExtSimplex.map f s)
  smooth i := by
    obtain ⟨G, hG, hGφ⟩ := φ.smooth i
    exact ⟨fun p => G (ExtSimplex.pushforward f p.1, p.2),
      hG.comp (((ExtSimplex.pushforward f).contDiff.comp contDiff_fst).prodMk contDiff_snd),
      fun s t => hGφ (ExtSimplex.map f s) t⟩
  deriv_pos i s := φ.deriv_pos i _
  surjective i s := φ.surjective i _

/-- The move that leaves all coordinates. -/
protected def id (d l : ℕ) : BoxMove d l where
  toFun _ _ t := t
  smooth _ := ⟨Prod.snd, contDiff_snd, fun _ _ => rfl⟩
  deriv_pos _ _ t := by simp
  surjective _ _ t := ⟨t, rfl⟩

/-- The zoom centred at the moving point `p`, of moving sizes `c`: the coordinate `t` goes to
`p + c t`, so the point `p` of a family comes to the origin and the window `p ± c` to `[-1, 1]`. -/
def zoom (p c : Fin d → ExtSimplex l → ℝ) (hp : ∀ i, ExtSimplex.IsSmooth (p i))
    (hc : ∀ i, ExtSimplex.IsSmooth (c i)) (hpos : ∀ i s, 0 < c i s) : BoxMove d l where
  toFun i s t := p i s + c i s * t
  smooth i := by
    obtain ⟨P, hP, hPp⟩ := hp i
    obtain ⟨C, hC, hCc⟩ := hc i
    refine ⟨fun q => P q.1 + C q.1 * q.2,
      (hP.comp contDiff_fst).add ((hC.comp contDiff_fst).mul contDiff_snd), fun s t => ?_⟩
    change P s.1 + C s.1 * t = _
    rw [hPp, hCc]
  deriv_pos i s t := by simpa [mul_comm] using hpos i s
  surjective i s u := ⟨(u - p i s) / c i s, by field_simp [(hpos i s).ne']; ring⟩

/-- The intervals pulled back along a move. -/
noncomputable def intervals (I : ∀ i, IntSimplex (k i) l) (i : Fin d) : IntSimplex (k i) l where
  a j s := φ.inv i s ((I i).a j s)
  b j s := φ.inv i s ((I i).b j s)
  smooth_a j := φ.isSmooth_inv i ((I i).smooth_a j)
  smooth_b j := φ.isSmooth_inv i ((I i).smooth_b j)
  lt j s := (φ.inv i s).strictMono ((I i).lt j s)
  a_mono j j' h s := (φ.inv i s).monotone ((I i).a_mono j j' h s)
  b_mono j j' h s := (φ.inv i s).monotone ((I i).b_mono j j' h s)

/-- The map of total spaces along which a move pulls families back. -/
def pullback (x : Total r d l) : Total r d l :=
  (x.1, fun i => φ.toFun i x.2.2 (x.2.1 i), x.2.2)

/-- The pullback of the boxes is the boxes of the intervals pulled back. -/
theorem mem_boxFamily_intervals (I : ∀ i, IntSimplex (k i) l) (x : Total r d l) :
    x.2 ∈ boxFamily (φ.intervals I) ↔ (φ.pullback x).2 ∈ boxFamily I :=
  forall_congr' fun i => and_congr (φ.inv_lt_iff i _ _ _) (φ.lt_inv_iff i _ _ _)

/-- A move is continuous in parameter and coordinate together. -/
theorem continuous_toFun (i : Fin d) :
    Continuous fun p : ExtSimplex l × ℝ => φ.toFun i p.1 p.2 := by
  obtain ⟨G, hG, hGφ⟩ := φ.smooth i
  exact (hG.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).congr fun p => hGφ p.1 p.2

/-- The derivative of a move is continuous in parameter and coordinate together. -/
theorem continuous_deriv (i : Fin d) :
    Continuous fun p : ExtSimplex l × ℝ => deriv (φ.toFun i p.1) p.2 := by
  obtain ⟨G, hG, hGφ⟩ := φ.smooth i
  have h : Continuous fun p : ExtSimplex l × ℝ => fderiv ℝ G (p.1.1, p.2) (0, 1) :=
    ((hG.continuous_fderiv (by simp)).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).clm_apply continuous_const
  refine h.congr fun p => Eq.symm ?_
  have hline : HasDerivAt (fun t => G (p.1.1, t)) (fderiv ℝ G (p.1.1, p.2) (0, 1)) p.2 :=
    ((hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1.1).prodMk (hasDerivAt_id p.2)) :)
  rw [funext (hGφ p.1)] at hline
  exact hline.deriv

/-- The pullback is continuous. -/
theorem continuous_pullback : Continuous (φ.pullback (r := r)) :=
  continuous_fst.prodMk ((continuous_pi fun i => (φ.continuous_toFun i).comp
    ((continuous_snd.comp continuous_snd).prodMk
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).prodMk
    (continuous_snd.comp continuous_snd))

/-- The pullback extends to a smooth map of the ambient space, diagonal in the box coordinates up
to simplex directions. -/
theorem exists_ambient (r : ℕ) :
    ∃ Ψ : Ambient r d l → Ambient r d l, ContDiff ℝ ∞ Ψ ∧
      (∀ x : Total r d l, Ψ x.toAmbient = (φ.pullback x).toAmbient) ∧
      (∀ M : Set (Total r d l),
        Total.toAmbient '' (φ.pullback ⁻¹' M) = Ψ ⁻¹' (Total.toAmbient '' M)) ∧
      ∀ x : Total r d l, ∃ D : Fin d → (Fin (l + 1) → ℝ) →L[ℝ] ℝ, ∀ e : Ambient r d l,
        fderiv ℝ Ψ x.toAmbient e = (e.1,
          fun i => deriv (φ.toFun i x.2.2) (x.2.1 i) * e.2.1 i + D i e.2.2, e.2.2) := by
  choose G hG hGφ using φ.smooth
  let Ψ : Ambient r d l → Ambient r d l := fun e =>
    (e.1, fun i => G i (e.2.2, e.2.1 i), e.2.2)
  have hs : ContDiff ℝ ∞ fun e : Ambient r d l => e.2.2 := contDiff_snd.comp contDiff_snd
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk ((contDiff_pi.2 fun i => (hG i).comp
    (hs.prodMk (contDiff_pi.1 (contDiff_fst.comp contDiff_snd) i))).prodMk hs)
  have hΨ : ∀ x : Total r d l, Ψ x.toAmbient = (φ.pullback x).toAmbient := fun x =>
    Prod.ext rfl (Prod.ext (funext fun i => hGφ i x.2.2 (x.2.1 i)) rfl)
  refine ⟨Ψ, hΨs, hΨ, fun M => ?_, fun x => ?_⟩
  · ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨φ.pullback x, hx, (hΨ x).symm⟩
    · rintro ⟨y, hy, hye⟩
      have hs : y.2.2.1 = e.2.2 := congrArg (fun z : Ambient r d l => z.2.2) hye
      have hx : Total.toAmbient (e.1, e.2.1, y.2.2) = e := Prod.ext rfl (Prod.ext rfl hs)
      refine ⟨(e.1, e.2.1, y.2.2), ?_, hx⟩
      change φ.pullback (e.1, e.2.1, y.2.2) ∈ M
      convert hy using 1
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · exact (congrArg Prod.fst hye).symm
      · have h := congrArg (fun z : Ambient r d l => z.2.1) ((hΨ (e.1, e.2.1, y.2.2)).symm.trans
          ((congrArg Ψ hx).trans hye.symm))
        exact h
  · let p : Fin d → (Fin (l + 1) → ℝ) × ℝ := fun i => (x.2.2.1, x.2.1 i)
    let π : Ambient r d l →L[ℝ] (Fin (l + 1) → ℝ) :=
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
    let τ : Fin d → Ambient r d l →L[ℝ] ℝ := fun i =>
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
    refine ⟨fun i => (fderiv ℝ (G i) (p i)).comp (ContinuousLinearMap.inl ℝ _ ℝ), fun e => ?_⟩
    have hc : ∀ i, HasFDerivAt (fun z : Ambient r d l => G i (z.2.2, z.2.1 i))
        ((fderiv ℝ (G i) (p i)).comp (π.prod (τ i))) x.toAmbient := fun i =>
      ((hG i).differentiable (by simp) (p i)).hasFDerivAt.comp x.toAmbient
        (π.hasFDerivAt.prodMk (τ i).hasFDerivAt)
    have h : HasFDerivAt Ψ
        ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))).prod
          ((ContinuousLinearMap.pi fun i => (fderiv ℝ (G i) (p i)).comp (π.prod (τ i))).prod π))
        x.toAmbient :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_pi.2 hc).prodMk π.hasFDerivAt)
    rw [h.fderiv]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    have hline : HasDerivAt (fun t => G i (x.2.2.1, t)) (fderiv ℝ (G i) (p i) (0, 1)) (x.2.1 i) :=
      (((hG i).differentiable (by simp) (p i)).hasFDerivAt.comp_hasDerivAt (x.2.1 i)
        ((hasDerivAt_const (x.2.1 i) x.2.2.1).prodMk (hasDerivAt_id (x.2.1 i))) :)
    rw [funext (hGφ i x.2.2)] at hline
    change fderiv ℝ (G i) (p i) (e.2.2, e.2.1 i) =
      deriv (φ.toFun i x.2.2) (x.2.1 i) * e.2.1 i + fderiv ℝ (G i) (p i) (e.2.2, 0)
    rw [hline.deriv, mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp

/-- A family of bordisms pulled back along a move of the box coordinates, with the intervals
pulled back. -/
noncomputable def moveFamily (σ : PBordSimplex r n d k l) : PBordSimplex r n d k l where
  I := φ.intervals σ.I
  M := φ.pullback ⁻¹' σ.M
  subset_box x hx := (φ.mem_boxFamily_intervals σ.I x).2 (σ.subset_box _ hx)
  isBounded := σ.isBounded.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨φ.pullback x, hx, rfl⟩)
  isClosed x hx hb := σ.isClosed _ (φ.continuous_pullback.closure_preimage_subset σ.M hx)
    ((φ.mem_boxFamily_intervals σ.I x).1 hb)
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded
    (σ.isBounded.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨φ.pullback x, hx, rfl⟩))
    (fun x hx hb => σ.isClosed _ (φ.continuous_pullback.closure_preimage_subset σ.M hx)
      ((φ.mem_boxFamily_intervals σ.I x).1 hb)) hK hKc
  submersion x hx := by
    obtain ⟨Ψ, hΨs, hΨ, himg, hD⟩ := φ.exists_ambient r
    obtain ⟨D, hD⟩ := hD x
    have hw : ∀ i, deriv (φ.toFun i x.2.2) (x.2.1 i) ≠ 0 := fun i => (φ.deriv_pos i _ _).ne'
    rw [himg]
    refine IsSubmersiveOnAt.preimage_contDiff hΨs rfl
      (by rw [hΨ]; exact σ.submersion _ hx) (fun K _ y => ⟨(y.1, fun i =>
        (y.2.1 i - D i y.2.2) / deriv (φ.toFun i x.2.2) (x.2.1 i), y.2.2), 0, K.zero_mem, ?_⟩)
      (fun K hK w hw' => ?_) fun e he => by rw [hD] at he; exact he
    · rw [hD, add_zero]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      simp [mul_div_cancel₀ _ (hw i)]
    · obtain ⟨e, heK, he⟩ := hK w hw'
      refine ⟨(e.1, fun i =>
        (e.2.1 i - D i e.2.2) / deriv (φ.toFun i x.2.2) (x.2.1 i), e.2.2), ?_, he⟩
      rw [hD]
      convert heK using 1
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      simp [mul_div_cancel₀ _ (hw i)]
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨Ψ, hΨs, hΨ, himg, hD⟩ := φ.exists_ambient r
    obtain ⟨D, hD⟩ := hD x
    have hw : ∀ i, deriv (φ.toFun i x.2.2) (x.2.1 i) ≠ 0 := fun i => (φ.deriv_pos i _ _).ne'
    have h1' : (σ.I i).a j x.2.2 ≤ φ.toFun i x.2.2 (x.2.1 i) :=
      not_lt.1 fun h => absurd ((φ.lt_inv_iff i x.2.2 _ _).2 h) (not_lt.2 h1)
    have h2' : φ.toFun i x.2.2 (x.2.1 i) ≤ (σ.I i).b j x.2.2 :=
      not_lt.1 fun h => absurd ((φ.inv_lt_iff i x.2.2 _ _).2 h) (not_lt.2 h2)
    rw [himg]
    refine IsSubmersiveOnAt.preimage_contDiff hΨs rfl
      (by rw [hΨ]; exact σ.cut_submersive i j _ hx h1' h2') (fun K _ y => ⟨(y.1, fun i =>
        (y.2.1 i - D i y.2.2) / deriv (φ.toFun i x.2.2) (x.2.1 i), y.2.2), 0, K.zero_mem, ?_⟩)
      (fun K hK w hw' => ?_) fun e he => by rw [hD] at he; exact ⟨trivial, he.2⟩
    · rw [hD, add_zero]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      simp [mul_div_cancel₀ _ (hw i)]
    · obtain ⟨e, heK, he⟩ := hK (fun q => deriv (φ.toFun q.1 x.2.2) (x.2.1 q.1) * w.1 q +
        D q.1 w.2, w.2) ⟨Submodule.mem_top, hw'.2⟩
      have he2 : e.2.2 = w.2 := congrArg Prod.snd he
      refine ⟨(e.1, fun i =>
        (e.2.1 i - D i e.2.2) / deriv (φ.toFun i x.2.2) (x.2.1 i), e.2.2), ?_,
        Prod.ext (funext fun q => ?_) he2⟩
      · rw [hD]
        convert heK using 1
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        simp [mul_div_cancel₀ _ (hw i)]
      · have he1 : e.2.1 q.1 = deriv (φ.toFun q.1 x.2.2) (x.2.1 q.1) * w.1 q + D q.1 w.2 :=
          congrFun (congrArg Prod.fst he) q
        change (e.2.1 q.1 - D q.1 e.2.2) / deriv (φ.toFun q.1 x.2.2) (x.2.1 q.1) = w.1 q
        rw [he1, he2, add_sub_cancel_right, mul_div_cancel_left₀ _ (hw _)]

/-- Moves commute with the spatial structure maps. -/
theorem moveFamily_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : PBordSimplex r n d k l) :
    (φ.moveFamily σ).spatial f = (φ.spatial f).moveFamily (σ.spatial f) :=
  PBordSimplex.ext rfl rfl

/-- Moves commute with the selection of intervals. -/
theorem moveFamily_reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : PBordSimplex r n d k l) :
    (φ.moveFamily σ).reindex g = φ.moveFamily (σ.reindex g) :=
  PBordSimplex.ext rfl (Set.ext fun x => and_congr_right fun _ =>
    φ.mem_boxFamily_intervals (fun i => (σ.I i).reindex (g i)) x)

end BoxMove

end TangleGeneral.Generation
