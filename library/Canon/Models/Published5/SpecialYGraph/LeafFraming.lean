/-
Framed knots in the leaves of a graph clasper in Euclidean 3-space.
-/
import Canon.Knot.Framing.Sanity
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.PairOfPants
import Canon.Lemmas.Clasper.TwistedYLeaf
import Canon.Lemmas.Knot.LoopLinking
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Clasper.Graph

/-!
# Framed knots in the leaves of a clasper

Let a leaf of a graph clasper in Euclidean 3-space contain the band between a knot and a parallel.
If the knot winds `a` times around the leaf, then its linking number with the parallel is `a²`
times the linking number of the core of the leaf with a copy pushed off the leaf.  So a knot of
framing `1` or `-1` winds once around the leaf, and its framing is determined by the leaf.

* `Published5.SpecialLeaf.homotopic_of_degree_eq`: the loops in an annulus are classified by degree.
* `Published5.SpecialLeaf.chartCircle`: the core of a leaf and its copies, in a star chart.
* `Published5.SpecialLeaf.exists_linkingIntegral_eq`: the formula for the linking integrals.
* `Published5.SpecialLeaf.exists_degree_sq_eq_one`: the case of framing `1` or `-1`.
* `Published5.SpecialLeaf.linkingIntegral_eq_zero_of_isOfType`,
  `Published5.SpecialLeaf.linkingIntegral_eq_zero`: closed curves on and off a disc, and in a plane.
-/

open Set Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published5.SpecialLeaf

open Clasper

variable {X : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Knot.Tube K}

/-- A continuous function on the line and the unit interval which is periodic in the first variable
is a function on the circle and the unit interval. -/
theorem exists_circle_lift {Y : Type*} [TopologicalSpace Y] {g : ℝ × I → Y} (hg : Continuous g)
    (hp : ∀ s, Function.Periodic (fun t => g (t, s)) (2 * Real.pi)) :
    ∃ c : C(Circle × I, Y), ∀ t s, c (Circle.exp t, s) = g (t, s) := by
  have h1 : IsOpenQuotientMap (Prod.map Circle.exp (id : I → I)) :=
    IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isOpenMap⟩ .id
  have h2 : Function.FactorsThrough g (Prod.map Circle.exp (id : I → I)) := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ h
    obtain ⟨h2, rfl : s = s'⟩ := Prod.ext_iff.1 h
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h2
    exact (hp s).int_mul m t'
  exact ⟨h1.isQuotientMap.lift (f := ⟨_, h1.continuous⟩) ⟨g, hg⟩ h2, fun t s =>
    DFunLike.congr_fun (h1.isQuotientMap.lift_comp (f := ⟨_, h1.continuous⟩) ⟨g, hg⟩ h2) (t, s)⟩

/-- The band between a knot and a parallel inside the image of the standard annulus, read in the
standard annulus. -/
theorem exists_bandCoord (hX : ContinuousOn X leafDomain) (hi : InjOn X leafDomain)
    (h : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, T 0 (t, (s : ℂ)) ∈ X '' stdAnnulus) :
    ∃ c : C(Circle × I, stdAnnulus), ∀ (t : ℝ) (s : I),
      X (c (Circle.exp t, s)) = T 0 (t, ((s : ℝ) : ℂ)) := by
  have hA : stdAnnulus ⊆ leafDomain :=
    subset_union_left.trans stdAnnulus_union_stdBand_subset_leafDomain
  have hc : CompactSpace stdAnnulus := isCompact_iff_compactSpace.1 isCompact_stdAnnulus
  have hf : Continuous fun p : stdAnnulus => X p := (hX.mono hA).domRestrict
  have hemb := hf.isClosedEmbedding fun p q h => Subtype.ext (hi (hA p.2) (hA q.2) h)
  have hg : ∀ p : ℝ × I, T 0 (p.1, ((p.2 : ℝ) : ℂ)) ∈ range fun p : stdAnnulus => X p := fun p => by
    obtain ⟨q, hq, hqp⟩ := h p.1 p.2 p.2.2
    exact ⟨⟨q, hq⟩, hqp⟩
  obtain ⟨c, hc⟩ := exists_circle_lift (g := fun p => hemb.isEmbedding.toHomeomorph.symm ⟨_, hg p⟩)
    (hemb.isEmbedding.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
      ((T.contMDiff 0).continuous.comp (by fun_prop)) _))
    fun s t => congrArg _ (Subtype.ext (T.periodic 0 t _))
  refine ⟨c, fun t s => ?_⟩
  rw [hc]
  exact congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hg (t, s)⟩)

/-! ### Loops in the standard annulus -/

/-- A point of the standard annulus has distance at least `1/2` from the centre. -/
theorem ne_zero_of_mem_stdAnnulus {p : ℝ × ℂ} (h : p ∈ stdAnnulus) : p.2 ≠ 0 := fun h0 => by
  have := h.2
  rw [h0, norm_zero] at this
  norm_num at this

/-- The direction in which a point of the standard annulus is seen from the centre. -/
def annulusDir : C(stdAnnulus, Circle) where
  toFun p := ⟨planeDirection p.1.2,
    mem_sphere_zero_iff_norm.2 (norm_planeDirection (ne_zero_of_mem_stdAnnulus p.2))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : stdAnnulus => p.1.2 := continuous_snd.comp continuous_subtype_val
    exact h1.div₀ (Complex.continuous_ofReal.comp h1.norm) fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ne_zero_of_mem_stdAnnulus p.2))

/-- The direction as a complex number. -/
theorem coe_annulusDir (p : stdAnnulus) : (annulusDir p : ℂ) = planeDirection p.1.2 := rfl

/-- The points of the standard annulus have height `0`. -/
theorem eq_mk_of_stdAnnulus (p : stdAnnulus) : p.1 = (0, p.1.2) := Prod.ext p.2.1.1 rfl

/-- The distance of a point of the standard annulus from the centre. -/
theorem norm_mem_of_stdAnnulus (p : stdAnnulus) : ‖p.1.2‖ ∈ Icc (1 / 2 : ℝ) (29 / 10) :=
  ⟨p.2.2, p.2.1.2.1⟩

/-- The unit circle lies in the standard annulus. -/
theorem mk_coe_mem_stdAnnulus (z : Circle) : ((0 : ℝ), (z : ℂ)) ∈ stdAnnulus := by
  refine ⟨⟨rfl, ?_, fun k => (Complex.re_le_norm _).trans ?_⟩, ?_⟩
  · show ‖(z : ℂ)‖ ≤ 29 / 10
    norm_num [Circle.norm_coe]
  · show ‖(starRingEnd ℂ) (slotDir k) * (z : ℂ)‖ ≤ 2
    norm_num [norm_slotDir, Circle.norm_coe]
  · show 1 / 2 ≤ ‖(z : ℂ)‖
    norm_num [Circle.norm_coe]

/-- The unit circle in the standard annulus. -/
def annulusCore : C(Circle, stdAnnulus) := ⟨fun z => ⟨_, mk_coe_mem_stdAnnulus z⟩, by fun_prop⟩

/-- The standard annulus shrinks to the unit circle along the rays from the centre. -/
theorem homotopic_annulusCore :
    (ContinuousMap.id stdAnnulus).Homotopic (annulusCore.comp annulusDir) := by
  have hn : ∀ p : stdAnnulus, p.1.2 ≠ 0 := fun p => ne_zero_of_mem_stdAnnulus p.2
  let r : I × stdAnnulus → ℝ := fun p => 1 - p.1 + p.1 / ‖p.2.1.2‖
  have hmem : ∀ p : I × stdAnnulus, ((0 : ℝ), (r p : ℂ) * p.2.1.2) ∈ stdAnnulus := fun p => by
    obtain ⟨⟨-, h1, h2⟩, h3⟩ := p.2.2
    obtain ⟨h4, h5⟩ := p.1.2
    have hR : 0 < ‖p.2.1.2‖ := norm_pos_iff.2 (hn _)
    have hr : 0 ≤ r p := add_nonneg (by linarith) (div_nonneg h4 hR.le)
    have h6 : r p * ‖p.2.1.2‖ = (1 - p.1) * ‖p.2.1.2‖ + p.1 := by
      show (1 - (p.1 : ℝ) + p.1 / _) * _ = _
      field_simp
    have h7 : ‖(r p : ℂ) * p.2.1.2‖ = (1 - p.1) * ‖p.2.1.2‖ + p.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, h6]
    refine ⟨⟨rfl, ?_, fun k => ?_⟩, ?_⟩
    · rw [h7]
      nlinarith
    · show ((starRingEnd ℂ) (slotDir k) * ((r p : ℂ) * p.2.1.2)).re ≤ 2
      rw [mul_left_comm, Complex.re_ofReal_mul]
      have h8 := Complex.re_le_norm ((starRingEnd ℂ) (slotDir k) * p.2.1.2)
      rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul] at h8
      have h9 : p.1 / ‖p.2.1.2‖ * ((starRingEnd ℂ) (slotDir k) * p.2.1.2).re ≤ p.1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hR]
        exact mul_le_mul_of_nonneg_left h8 h4
      have h10 := mul_le_mul_of_nonneg_left (h2 k) (by linarith : 0 ≤ 1 - (p.1 : ℝ))
      show (1 - (p.1 : ℝ) + p.1 / _) * _ ≤ 2
      rw [add_mul]
      linarith
    · rw [h7]
      nlinarith
  have h1 : Continuous fun p : I × stdAnnulus => p.2.1.2 := by fun_prop
  have h2 : Continuous r := (by fun_prop : Continuous fun p : I × stdAnnulus => 1 - (p.1 : ℝ)).add
    ((by fun_prop : Continuous fun p : I × stdAnnulus => (p.1 : ℝ)).div₀ h1.norm fun p =>
      norm_ne_zero_iff.2 (hn p.2))
  refine ⟨⟨⟨fun p => ⟨_, hmem p⟩, by fun_prop⟩, fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩
  · rw [ContinuousMap.id_apply, eq_mk_of_stdAnnulus p]
    simp [r]
  · show _ = ((0 : ℝ), planeDirection p.1.2)
    simp [r, planeDirection, div_eq_inv_mul]

/-- Two loops in the standard annulus which wind around the centre equally often are homotopic. -/
theorem homotopic_of_degree_eq {c c' : C(Circle, stdAnnulus)}
    (h : Circle.degree (annulusDir.comp c) = Circle.degree (annulusDir.comp c')) :
    c.Homotopic c' :=
  (homotopic_annulusCore.comp (.refl c)).trans (((ContinuousMap.Homotopic.refl annulusCore).comp
    (Circle.homotopic_of_degree_eq h)).trans (homotopic_annulusCore.comp (.refl c')).symm)

/-! ### Loops in the chart of a leaf -/

section Loops

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
  (hp : Function.Periodic γ (2 * Real.pi))

/-- A loop in the chart of a leaf that misses a closed curve, as a loop in the complement. -/
theorem exists_chartLoop (hX : ContinuousOn X leafDomain) {f : Circle → ℝ × ℂ} (hf : Continuous f)
    (hd : ∀ z, f z ∈ leafDomain) (hoff : ∀ z t, γ t ≠ X (f z)) :
    ∃ a : C(Circle, ↥(range γ)ᶜ), ∀ z, (a z : EuclideanSpace ℝ (Fin 3)) = X (f z) :=
  ⟨⟨fun z => ⟨X (f z), fun ⟨t, ht⟩ => hoff z t ht⟩, (hX.comp_continuous hf hd).subtype_mk _⟩,
    fun _ => rfl⟩

include hγ hp in
/-- A homotopy in the chart of a leaf that misses a closed curve does not change the linking number
with this curve. -/
theorem loopLinking_eq_of_chart (hX : ContinuousOn X leafDomain) {G : Circle × I → ℝ × ℂ}
    (hG : Continuous G) (hGd : ∀ p, G p ∈ leafDomain) (hoff : ∀ p t, γ t ≠ X (G p))
    {a b : C(Circle, ↥(range γ)ᶜ)} (ha : ∀ z, (a z : EuclideanSpace ℝ (Fin 3)) = X (G (z, 0)))
    (hb : ∀ z, (b z : EuclideanSpace ℝ (Fin 3)) = X (G (z, 1))) :
    Knot.loopLinking hγ hp a = Knot.loopLinking hγ hp b := by
  refine Knot.loopLinking_eq_of_homotopic hγ hp ⟨⟨⟨fun p => ⟨X (G (p.2, p.1)), ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    exact hoff _ t ht
  · exact (hX.comp_continuous (hG.comp continuous_swap) fun p => hGd _).subtype_mk _
  · exact fun z => Subtype.ext (ha z).symm
  · exact fun z => Subtype.ext (hb z).symm

/-- The points of height less than `1` over the standard annulus lie in the chart domain. -/
theorem mk_mem_leafDomain {h : ℝ} (hh : |h| < 1) {ζ : ℂ} (hζ : ‖ζ‖ ∈ Icc (1 / 2 : ℝ) (29 / 10)) :
    (h, ζ) ∈ leafDomain :=
  ⟨Or.inl ⟨hh, by linarith [hζ.2]⟩, by linarith [hζ.1]⟩

/-- A loop in the copy of the standard annulus at height `h` winds around the centre a number of
times, and its linking number with a closed curve that misses this annulus is the same multiple of
that of the unit circle. -/
theorem loopLinking_eq_mul_degree (hX : ContinuousOn X leafDomain) {h : ℝ} (hh : |h| < 1)
    (hoff : ∀ p ∈ stdAnnulus, ∀ t, γ t ≠ X (h, p.2))
    {a e : C(Circle, ↥(range γ)ᶜ)} {c : C(Circle, stdAnnulus)}
    (ha : ∀ z, (a z : EuclideanSpace ℝ (Fin 3)) = X (h, (c z).1.2))
    (he : ∀ z : Circle, (e z : EuclideanSpace ℝ (Fin 3)) = X (h, z)) :
    Knot.loopLinking hγ hp a = Knot.loopLinking hγ hp e * Circle.degree (annulusDir.comp c) := by
  rw [← Knot.loopLinking_comp]
  obtain ⟨H⟩ := homotopic_annulusCore.comp (.refl c)
  refine loopLinking_eq_of_chart hγ hp hX (G := fun p => (h, (H (p.2, p.1)).1.2)) (by fun_prop)
    (fun p => mk_mem_leafDomain hh (norm_mem_of_stdAnnulus _)) (fun p => hoff _ (H _).2)
    (fun z => ?_) fun z => ?_
  · rw [ha, H.apply_zero]
    rfl
  · rw [ContinuousMap.comp_apply, he, H.apply_one]
    rfl

end Loops

/-- The circle of radius `1` at height `h` in the chart of a leaf. -/
def chartCircle (X : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (h t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  X (h, Complex.exp (t * Complex.I))

/-- The circles in the chart of a leaf are smooth. -/
theorem contDiff_chartCircle (hX : ContDiffOn ℝ ∞ X leafDomain) {h : ℝ} (hh : |h| < 1) :
    ContDiff ℝ 1 (chartCircle X h) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have h1 : (h, Complex.exp (t * Complex.I)) ∈ leafDomain :=
    mk_mem_leafDomain hh (by norm_num [Complex.norm_exp_ofReal_mul_I])
  exact (((hX _ h1).contDiffAt (isOpen_leafDomain.mem_nhds h1)).of_le (by simp)).comp t
    (contDiffAt_const.prodMk (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.contDiffAt)

/-- The circles in the chart of a leaf are closed curves of period `2π`. -/
theorem periodic_chartCircle (X : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    Function.Periodic (chartCircle X h) (2 * Real.pi) := fun t => by
  simp [chartCircle, add_mul, Complex.exp_add]

/-- A closed curve in a leaf winds around the leaf a number of times, and its linking integral with
a closed curve off the leaf is the same multiple of that of the core of the leaf. -/
theorem linkingIntegral_eq_degree_mul (hX : ContDiffOn ℝ ∞ X leafDomain)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (hoff : ∀ p ∈ stdAnnulus, ∀ t, γ t ≠ X p)
    {c : C(Circle, stdAnnulus)} {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : ContDiff ℝ 1 δ)
    (hc : ∀ t, δ t = X (c (Circle.exp t))) :
    Knot.linkingIntegral γ δ =
      Circle.degree (annulusDir.comp c) * Knot.linkingIntegral γ (chartCircle X 0) := by
  have hA : stdAnnulus ⊆ leafDomain :=
    subset_union_left.trans stdAnnulus_union_stdBand_subset_leafDomain
  obtain ⟨k, hk⟩ := exists_chartLoop (γ := γ) (f := fun z => c z) hX.continuousOn
    (by fun_prop) (fun z => hA (c z).2) fun z => hoff _ (c z).2
  obtain ⟨e, he⟩ := exists_chartLoop (γ := γ) (f := fun z => (0, (z : ℂ))) hX.continuousOn
    (by fun_prop) (fun z => hA (mk_coe_mem_stdAnnulus z)) fun z => hoff _ (mk_coe_mem_stdAnnulus z)
  have h1 := loopLinking_eq_mul_degree hγ hp hX.continuousOn (h := 0) (by norm_num)
    (fun p hp' => eq_mk_of_stdAnnulus ⟨p, hp'⟩ ▸ hoff p hp') (c := c)
    (fun z => by rw [hk, ← eq_mk_of_stdAnnulus]) he
  have h2 := Knot.loopLinking_mul_eq_linkingIntegral hγ hp hδ
    (fun u t h => hoff _ (c (Circle.exp t)).2 u (h.trans (hc t))) k fun s => by rw [hk, hc]
  have h3 := Knot.loopLinking_mul_eq_linkingIntegral hγ hp
    (contDiff_chartCircle hX (h := 0) (by norm_num))
    (fun u t => by
      rw [chartCircle, ← Circle.coe_exp]
      exact hoff _ (mk_coe_mem_stdAnnulus _) u) e fun s => by rw [he, chartCircle, Circle.coe_exp]
  rw [← h2, ← h3, h1]
  push_cast
  ring

/-- **The framing of a knot in a leaf.**  Let a leaf with the star chart `X` contain the band
between a knot and a parallel, and let the knot wind `a` times around the leaf.  Then the linking
integral of the knot and the parallel is `a ^ 2` times that of the core of the leaf with its copy
at height `1 / 2`. -/
theorem exists_linkingIntegral_eq (hX : ContDiffOn ℝ ∞ X leafDomain) (hi : InjOn X leafDomain)
    (h : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, T 0 (t, (s : ℂ)) ∈ X '' stdAnnulus) :
    ∃ c : C(Circle, stdAnnulus), (∀ t, K 0 t = X (c (Circle.exp t))) ∧
      Knot.linkingIntegral (K 0) (T.parallel 0 0) = Circle.degree (annulusDir.comp c) ^ 2 *
        Knot.linkingIntegral (chartCircle X (1 / 2)) (chartCircle X 0) := by
  obtain ⟨c, hc⟩ := exists_bandCoord hX.continuousOn hi h
  have hA : stdAnnulus ⊆ leafDomain :=
    subset_union_left.trans stdAnnulus_union_stdBand_subset_leafDomain
  have hK : ∀ t, K 0 t = X (c (Circle.exp t, 0)) := fun t => by
    rw [hc, ← T.core]
    simp
  have hP : ∀ t, T.parallel 0 0 t = X (c (Circle.exp t, 1)) := fun t => by
    rw [hc]
    simp [Knot.Tube.parallel]
  -- the knot lies at height `0`
  have hoff : ∀ {u : ℝ}, |u| < 1 → u ≠ 0 → ∀ ζ : ℂ, ‖ζ‖ ∈ Icc (1 / 2 : ℝ) (29 / 10) → ∀ t,
      K 0 t ≠ X (u, ζ) := fun hu hu0 ζ hζ t ht => by
    rw [hK] at ht
    have := hi (hA (c _).2) (mk_mem_leafDomain hu hζ) ht
    rw [eq_mk_of_stdAnnulus, Prod.mk.injEq] at this
    exact hu0 this.1.symm
  have hK1 : ContDiff ℝ 1 (K 0) := (K.contDiff 0).of_le ENat.LEInfty.out
  have hP1 : ContDiff ℝ 1 (T.parallel 0 0) := ((T.parallel 0).contDiff 0).of_le ENat.LEInfty.out
  have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hC1 := contDiff_chartCircle hX hhalf
  have hunit : ∀ z : ℂ, ‖z‖ = 1 → ‖z‖ ∈ Icc (1 / 2 : ℝ) (29 / 10) := fun z hz => by
    rw [hz]
    norm_num
  have hc1 : Continuous fun z : Circle => (c (z, 1)).1.2 := by fun_prop
  have hKP : ∀ (z : Circle) t, K 0 t ≠ X (c (z, 1)) := fun z t ht => by
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z
    rw [← hP] at ht
    exact T.apply_notMem_range 0 t' one_ne_zero ⟨t, ht⟩
  obtain ⟨P, hPz⟩ := exists_chartLoop (γ := K 0) (f := fun z => c (z, 1)) hX.continuousOn
    (by fun_prop) (fun z => hA (c _).2) hKP
  obtain ⟨P', hPz'⟩ := exists_chartLoop (γ := K 0) (f := fun z => (1 / 2, (c (z, 1)).1.2))
    hX.continuousOn (continuous_const.prodMk hc1)
    (fun z => mk_mem_leafDomain hhalf (norm_mem_of_stdAnnulus _))
    fun z t => hoff hhalf (by norm_num) _ (norm_mem_of_stdAnnulus _) t
  obtain ⟨E, hE⟩ := exists_chartLoop (γ := K 0) (f := fun z => (1 / 2, (z : ℂ)))
    hX.continuousOn (by fun_prop) (fun z => mk_mem_leafDomain hhalf (hunit _ z.norm_coe))
    fun z t => hoff hhalf (by norm_num) _ (hunit _ z.norm_coe) t
  let c' : I → C(Circle, stdAnnulus) := fun s => c.comp ⟨fun z => (z, s), by fun_prop⟩
  have hdeg : Circle.degree (annulusDir.comp (c' 0)) = Circle.degree (annulusDir.comp (c' 1)) :=
    Circle.degree_eq_of_homotopic
      ⟨⟨⟨fun p => annulusDir (c (p.2, p.1)), by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  -- lift the parallel to the height `1 / 2`, and push it onto the circle there
  have h1 : Knot.loopLinking hK1 (K.periodic 0) P = Knot.loopLinking hK1 (K.periodic 0) P' := by
    have hu : ∀ u : I, |(u / 2 : ℝ)| < 1 := fun u => by
      rw [abs_of_nonneg (by linarith [u.2.1])]
      linarith [u.2.2]
    refine loopLinking_eq_of_chart hK1 (K.periodic 0) hX.continuousOn
      (G := fun p => ((p.2 / 2 : ℝ), (c (p.1, 1)).1.2)) ?_
      (fun p => mk_mem_leafDomain (hu _) (norm_mem_of_stdAnnulus _)) (fun p t => ?_) (fun z => ?_)
      fun z => ?_
    · exact Continuous.prodMk (by fun_prop) (hc1.comp continuous_fst)
    · rcases eq_or_ne (p.2 / 2 : ℝ) 0 with h0 | h0
      · rw [h0, ← eq_mk_of_stdAnnulus]
        exact hKP _ t
      · exact hoff (hu _) h0 _ (norm_mem_of_stdAnnulus _) t
    · rw [hPz, eq_mk_of_stdAnnulus]
      simp
    · rw [hPz']
      simp
  have h2 := loopLinking_eq_mul_degree hK1 (K.periodic 0) hX.continuousOn hhalf
    (fun p hp => hoff hhalf (by norm_num) _ (norm_mem_of_stdAnnulus ⟨p, hp⟩)) (c := c' 1) hPz' hE
  have h4 : ∀ u t, K 0 u ≠ chartCircle X (1 / 2) t := fun u t =>
    hoff hhalf (by norm_num) _ (hunit _ (Complex.norm_exp_ofReal_mul_I t)) u
  have h5 := Knot.loopLinking_mul_eq_linkingIntegral hK1 (K.periodic 0) hP1
    (fun u t h => T.apply_notMem_range 0 t one_ne_zero ⟨u, h⟩) P fun s => by rw [hPz, ← hP]
  have h6 := Knot.loopLinking_mul_eq_linkingIntegral hK1 (K.periodic 0) hC1 h4 E fun s => by
    rw [hE, chartCircle, Circle.coe_exp]
  refine ⟨c' 0, hK, ?_⟩
  have h7 := linkingIntegral_eq_degree_mul hX hC1 (periodic_chartCircle X _) (fun p hp t ht => by
    have := hi (mk_mem_leafDomain hhalf (hunit _ (Complex.norm_exp_ofReal_mul_I t))) (hA hp) ht
    have h0 : (1 / 2 : ℝ) = 0 := (congrArg Prod.fst this).trans hp.1.1
    norm_num at h0) (c := c' 0) hK1 hK
  rw [← Knot.linkingIntegral_symm hK1 hC1 h4, ← h6] at h7
  rw [← h5, h1, h2, ← hdeg]
  push_cast
  linear_combination (Circle.degree (annulusDir.comp (c' 0)) : ℝ) * h7

/-- A tube of a knot of space that preserves orientation has a positive frame. -/
theorem coreFrameDet_pos (hT : T.PreservesOrientation (Manifold.Orientation.euclidean 3)) :
    0 < T.coreFrameDet 0 :=
  T.preservesOrientation_toSphere_iff.1 fun i p => (Knot.preserves_stereoInv _).comp (hT i p)
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((T.contMDiff_self i).mdifferentiableAt (by simp))

/-- A knot of framing `1` or `-1` in a leaf winds once around the leaf, and the framing is the
linking number of the core of the leaf with its copy at height `1 / 2`. -/
theorem exists_degree_sq_eq_one (hX : ContDiffOn ℝ ∞ X leafDomain) (hi : InjOn X leafDomain)
    (h : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, T 0 (t, (s : ℂ)) ∈ X '' stdAnnulus)
    (hTo : T.PreservesOrientation (Manifold.Orientation.euclidean 3)) {ε : ℤˣ}
    (hfr : T.HasFraming 0 ε) :
    ∃ c : C(Circle, stdAnnulus), (∀ t, K 0 t = X (c (Circle.exp t))) ∧
      Circle.degree (annulusDir.comp c) ^ 2 = 1 ∧
      Knot.linkingIntegral (chartCircle X (1 / 2)) (chartCircle X 0) =
        4 * Real.pi * (ε : ℤ) := by
  obtain ⟨c, hc, ha⟩ := exists_linkingIntegral_eq hX hi h
  set a := Circle.degree (annulusDir.comp c)
  rw [T.hasFraming_iff_linkingIntegral, Real.sign_of_pos (coreFrameDet_pos hTo), mul_one, ha] at hfr
  have hunit : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ ∈ Icc (1 / 2 : ℝ) (29 / 10) := fun t => by
    norm_num [Complex.norm_exp_ofReal_mul_I]
  obtain ⟨m, hm⟩ := Knot.exists_int_linkingIntegral (contDiff_chartCircle hX (by norm_num))
    (contDiff_chartCircle hX (by norm_num)) (periodic_chartCircle X (1 / 2))
    (periodic_chartCircle X 0) fun u t hut => by
      have := congrArg Prod.fst (hi (mk_mem_leafDomain (by norm_num) (hunit u))
        (mk_mem_leafDomain (by norm_num) (hunit t)) hut)
      norm_num at this
  rw [hm] at hfr ⊢
  have h1 : a ^ 2 * m = ε := by
    have : ((a ^ 2 * m : ℤ) : ℝ) = ((ε : ℤ) : ℝ) := by
      refine mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) ?_
      push_cast
      linear_combination hfr
    exact_mod_cast this
  have h2 : a ^ 2 = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left (h1 ▸ ε.isUnit)) with h4 | h4
    · exact h4
    · linarith [sq_nonneg a]
  rw [h2, one_mul] at h1
  exact ⟨c, hc, h2, by rw [h1]⟩

/-! ### Special leaves in Euclidean space -/

section Space

variable {G : GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3)))}
  {l : Fin G.numLeaves} {ε : ℤˣ}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
  {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The star chart of a leaf is injective. -/
theorem injOn_leafChart
    (h : IsAtlas (Manifold.Orientation.euclidean 3) ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (l : Fin G.numLeaves) : InjOn (χ (Sum.inl l)) leafDomain := by
  have key : ∀ x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3,
      endConstituent x = Sum.inl l → x = Sum.inl l := by
    rintro (k | x) hx
    · exact congrArg Sum.inl (Sum.inl_injective hx)
    · exact absurd hx (by simp [endConstituent])
  intro p hp q hq hpq
  obtain ⟨-, h1⟩ | ⟨x, y, hxy, -, hx, hy, -⟩ :=
    (h.2.2.2.2.2.2.1 (Sum.inl l) (Sum.inl l) p q hp hq).1 hpq
  · exact h1
  · exact absurd ((key x hx).trans (key y hy).symm) hxy

/-- A knot of framing `1` or `-1` in a leaf winds around the leaf, and the framing is the linking
number of the core of the leaf with its copy at height `1 / 2`. -/
theorem exists_winding
    (h : IsAtlas (Manifold.Orientation.euclidean 3) ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hband : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, T 0 (t, (s : ℂ)) ∈ G.leaf l)
    (hTo : T.PreservesOrientation (Manifold.Orientation.euclidean 3)) (hfr : T.HasFraming 0 ε) :
    ∃ a : ℤ, a ≠ 0 ∧ Knot.linkingIntegral (chartCircle (χ (Sum.inl l)) (1 / 2))
        (chartCircle (χ (Sum.inl l)) 0) = 4 * Real.pi * (ε : ℤ) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 γ → Function.Periodic γ (2 * Real.pi) →
        (∀ t, γ t ∉ G.leaf l) →
          Knot.linkingIntegral γ (K 0) =
            a * Knot.linkingIntegral γ (chartCircle (χ (Sum.inl l)) 0) := by
  have hX : ContDiffOn ℝ ∞ (χ (Sum.inl l)) leafDomain :=
    contMDiffOn_iff_contDiffOn.1 (h.1 (Sum.inl l))
  rw [h.2.2.1 l] at hband ⊢
  obtain ⟨c, hc, hdeg, ha⟩ := exists_degree_sq_eq_one hX (injOn_leafChart h l) hband hTo hfr
  exact ⟨_, fun h0 => by simp [h0] at hdeg, ha, fun γ hγ hp hoff =>
    linkingIntegral_eq_degree_mul hX hγ hp (fun p hp t ht => hoff t ⟨p, hp, ht.symm⟩)
      ((K.contDiff 0).of_le ENat.LEInfty.out) hc⟩

/-- A surface of genus `0` with one boundary circle is contractible. -/
theorem contractibleSpace_of_isOfType {S : Type*} [TopologicalSpace S]
    (hS : Surface.IsOfType S 0 1 0) : ContractibleSpace S := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_closedBall
  have h1 : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact e.contractibleSpace

/-- A closed curve on a disc has linking integral `0` with a closed curve off the disc. -/
theorem linkingIntegral_eq_zero_of_isOfType {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : Surface.IsOfType F 0 1 0) {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (hγF : ∀ t, γ t ∉ F) (hδ : ContDiff ℝ 1 δ)
    (hpδ : Function.Periodic δ (2 * Real.pi)) (hδF : ∀ t, δ t ∈ F) :
    Knot.linkingIntegral γ δ = 0 := by
  have h2 : ContractibleSpace F := contractibleSpace_of_isOfType hF
  obtain ⟨c, hc⟩ := exists_circle_lift (g := fun p : ℝ × I => (⟨δ p.1, hδF p.1⟩ : F))
    ((hδ.continuous.comp continuous_fst).subtype_mk _) fun _ t => Subtype.ext (hpδ t)
  let a : C(Circle, F) := c.comp ⟨fun z => (z, 0), by fun_prop⟩
  let i : C(F, ↥(range γ)ᶜ) :=
    ⟨fun x => ⟨x, fun ⟨t, ht⟩ => hγF t (ht ▸ x.2)⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨x, hx⟩ := id_nullhomotopic F
  have h3 : (i.comp a).Homotopic (i.comp (.const Circle x)) :=
    (ContinuousMap.Homotopic.refl i).comp (hx.comp (.refl a))
  have h4 : Knot.loopLinking hγ hp (i.comp a) = 0 := by
    rw [Knot.loopLinking_eq_of_homotopic hγ hp h3]
    exact Circle.degree_const (Knot.solidAngleCircle hγ hp (i x))
  rw [← Knot.loopLinking_mul_eq_linkingIntegral hγ hp hδ (fun u t h => hγF u (h ▸ hδF t))
    (i.comp a) fun s => congrArg Subtype.val (hc _ 0), h4, Int.cast_zero, zero_mul]

/-- Two curves in the same plane have linking integral `0`. -/
theorem linkingIntegral_eq_zero {c d : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c)
    (hd : Differentiable ℝ d) {v : ℝ} (hcv : ∀ t, c t 0 = v) (hdv : ∀ t, d t 0 = v) :
    Knot.linkingIntegral c d = 0 := by
  have key : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)}, Differentiable ℝ c → (∀ t, c t 0 = v) → ∀ t,
      (deriv (fun s => Knot.coords3 (c s)) t).1 = 0 := fun {c} hc hcv t => by
    have h1 := ((Knot.coords3.hasFDerivAt.comp_hasDerivAt t (hc t).hasDerivAt))
    have h2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun _ : ℝ => v) _ t := h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (hcv s).symm)
    rw [show (fun s => Knot.coords3 (c s)) = Knot.coords3 ∘ c from rfl, h1.deriv]
    exact h3.unique (hasDerivAt_const t v)
  have h : ∀ s t, GaussLinking.gaussIntegrand (deriv (fun s => Knot.coords3 (c s)) s)
      (deriv (fun t => Knot.coords3 (d t)) t) (Knot.coords3 (c s) - Knot.coords3 (d t)) = 0 := by
    intro s t
    have h1 : (Knot.coords3 (c s) - Knot.coords3 (d t)).1 = 0 := by
      simp [Knot.coords3_apply, hcv, hdv]
    rw [GaussLinking.gaussIntegrand, GaussLinking.det3, key hc hcv, key hd hdv, h1]
    ring
  simp [Knot.linkingIntegral, GaussLinking.gaussLinking, h]

end Space

end Published5.SpecialLeaf
