/-
Shears of the two solid tori of the Clifford torus: every skein of either solid torus comes from
its collar.
-/
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.WRT.CliffordUpperLongitude
import Canon.Lemmas.WRT.HeegaardAdjoint
import Canon.Lemmas.Skein.UnknotComplement.GeneralPosition

/-!
# Skeins of the two solid tori come from the collars

A point of the open solid torus `|z₂| < |z₁|` of the 3-sphere has the coordinates
`u = z₁ / |z₁|` on the circle and `v = z₂ / √(|z₁|² - |z₂|²)` in the plane.  The shears
`(u, v) ↦ (u, v + a u)` are diffeomorphisms of the solid torus, and for a large parameter they
carry a given compact set to large values of `v`, that is, into the collar of the boundary.  So
every framed link of the solid torus is isotopic to one in the collar; exchanging the coordinates
gives the same for the second solid torus.

Consequently, for a Heegaard splitting with the first solid torus and the collar of the Clifford
torus, the skein algebra of the torus carries the class of the empty link to every skein of the
first solid torus, and a vector of the space of the splitting is zero as soon as all its images
under the operators pair to zero with the empty link of the second solid torus.

## Main results

* `WRT.Clifford.surjective_map_lowerCollar`, `WRT.Clifford.surjective_map_upperCollar`.
* `WRT.Clifford.exists_collarAction_empty_eq`: the skein module of the first solid torus is
  cyclic over the skein algebra of the torus.
* `WRT.Clifford.upper_eq`: the first solid torus and the collar determine the second.
* `WRT.Clifford.mk_eq_zero_of_forall_collarAction`: the criterion for a vector to be zero.
-/

open scoped Manifold ContDiff
open Metric Module Set Function Skein

noncomputable section

namespace WRT

namespace Clifford

/-- The Euclidean space `EuclideanSpace ℝ (Fin 4)` has dimension `3 + 1` over `ℝ`. -/
local instance finrank_euclideanSpace_four_fact_shear :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### The coordinates of the first solid torus -/

/-- The circle coordinate `z₁ / |z₁|` of the first solid torus. -/
private def angleCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ := (√(normSq₁ x))⁻¹ • coord₁ x

/-- The plane coordinate `z₂ / √(|z₁|² - |z₂|²)` of the first solid torus. -/
private def discCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (√(normSq₁ x - normSq₂ x))⁻¹ • coord₂ x

/-- The point with the coordinates `u`, `v`. -/
private def pointOf (u v : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  let a : ℂ := (√(1 + ‖v‖ ^ 2) / √(1 + 2 * ‖v‖ ^ 2)) • u
  let b : ℂ := (√(1 + 2 * ‖v‖ ^ 2))⁻¹ • v
  !₂[a.re, a.im, b.re, b.im]

/-- The shear of parameter `a`. -/
private def shearVec (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  pointOf (angleCoord x) (discCoord x + a • angleCoord x)

private theorem coord₁_pointOf (u v : ℂ) :
    coord₁ (pointOf u v) = (√(1 + ‖v‖ ^ 2) / √(1 + 2 * ‖v‖ ^ 2)) • u := by
  apply Complex.ext <;> simp [coord₁, pointOf]

private theorem coord₂_pointOf (u v : ℂ) :
    coord₂ (pointOf u v) = (√(1 + 2 * ‖v‖ ^ 2))⁻¹ • v := by
  apply Complex.ext <;> simp [coord₂, pointOf]

private theorem normSq₁_pointOf {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) :
    normSq₁ (pointOf u v) = (1 + ‖v‖ ^ 2) / (1 + 2 * ‖v‖ ^ 2) := by
  rw [← norm_coord₁_sq, coord₁_pointOf, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

private theorem normSq₂_pointOf (u v : ℂ) :
    normSq₂ (pointOf u v) = ‖v‖ ^ 2 / (1 + 2 * ‖v‖ ^ 2) := by
  rw [← norm_coord₂_sq, coord₂_pointOf, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity)]
  ring

private theorem norm_pointOf {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) : ‖pointOf u v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  have h : normSq₁ (pointOf u v) + normSq₂ (pointOf u v) = 1 := by
    rw [normSq₁_pointOf hu, normSq₂_pointOf, ← add_div, div_eq_one_iff_eq (by positivity)]
    ring
  simp only [Real.norm_eq_abs, sq_abs]
  unfold normSq₁ normSq₂ at h
  linarith

private theorem sub_pointOf {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) :
    normSq₁ (pointOf u v) - normSq₂ (pointOf u v) = (1 + 2 * ‖v‖ ^ 2)⁻¹ := by
  rw [normSq₁_pointOf hu, normSq₂_pointOf, ← sub_div, inv_eq_one_div]
  congr 1
  ring

private theorem normSq₁_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : normSq₂ x < normSq₁ x) :
    0 < normSq₁ x := by
  have h : 0 ≤ normSq₂ x := by rw [← norm_coord₂_sq]; positivity
  linarith

private theorem angleCoord_pointOf {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) :
    angleCoord (pointOf u v) = u := by
  rw [angleCoord, coord₁_pointOf, normSq₁_pointOf hu, Real.sqrt_div (by positivity), smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

private theorem discCoord_pointOf {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) :
    discCoord (pointOf u v) = v := by
  rw [discCoord, coord₂_pointOf, sub_pointOf hu, Real.sqrt_inv, inv_inv, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

private theorem norm_angleCoord {x : EuclideanSpace ℝ (Fin 4)} (hx : normSq₂ x < normSq₁ x) :
    ‖angleCoord x‖ = 1 := by
  rw [angleCoord, norm_smul, norm_coord₁, norm_inv, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 (normSq₁_pos hx)),
    inv_mul_cancel₀ (Real.sqrt_pos.2 (normSq₁_pos hx)).ne']

private theorem norm_discCoord_sq {x : EuclideanSpace ℝ (Fin 4)} (hx : normSq₂ x < normSq₁ x) :
    ‖discCoord x‖ ^ 2 = normSq₂ x / (normSq₁ x - normSq₂ x) := by
  rw [discCoord, norm_smul, mul_pow, norm_coord₂_sq, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (sub_pos.2 hx).le]
  ring

private theorem pointOf_coords (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : x ∈ lower) :
    pointOf (angleCoord x) (discCoord x) = x := by
  have h' : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < normSq₁ (x : EuclideanSpace ℝ (Fin 4)) := hx
  set n₁ := normSq₁ (x : EuclideanSpace ℝ (Fin 4)) with hn₁
  set n₂ := normSq₂ (x : EuclideanSpace ℝ (Fin 4)) with hn₂
  have hd : 0 < n₁ - n₂ := sub_pos.2 h'
  have hp : 0 < n₁ := normSq₁_pos h'
  have hw := norm_discCoord_sq h'
  rw [← hn₁, ← hn₂] at hw
  have hs : n₁ + n₂ = 1 := normSq_add x
  have e1 : 1 + 2 * ‖discCoord x‖ ^ 2 = (n₁ - n₂)⁻¹ := by
    rw [hw]
    field_simp
    linarith
  have e2 : 1 + ‖discCoord x‖ ^ 2 = n₁ * (n₁ - n₂)⁻¹ := by
    rw [hw]
    field_simp
    ring
  have h1 : coord₁ (pointOf (angleCoord x) (discCoord x)) =
      coord₁ (x : EuclideanSpace ℝ (Fin 4)) := by
    rw [coord₁_pointOf, e1, e2, Real.sqrt_mul hp.le, angleCoord, ← hn₁, smul_smul,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (inv_pos.2 hd)).ne',
      mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne', one_smul]
  have h2 : coord₂ (pointOf (angleCoord x) (discCoord x)) =
      coord₂ (x : EuclideanSpace ℝ (Fin 4)) := by
    rw [coord₂_pointOf, e1, discCoord, ← hn₁, ← hn₂, Real.sqrt_inv, inv_inv, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 hd).ne', one_smul]
  ext i
  fin_cases i
  · exact congrArg Complex.re h1
  · exact congrArg Complex.im h1
  · exact congrArg Complex.re h2
  · exact congrArg Complex.im h2

/-! ### The shears -/

/-- The shear of parameter `a` of the first solid torus. -/
private def shearLower (a : ℝ) (x : lower) : lower :=
  ⟨⟨shearVec a ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
      mem_sphere_zero_iff_norm.2 (norm_pointOf (norm_angleCoord x.2) _)⟩, by
    show normSq₂ (shearVec a _) < normSq₁ (shearVec a _)
    rw [← sub_pos, shearVec, sub_pointOf (norm_angleCoord x.2)]
    positivity⟩

private theorem coe_shearLower (a : ℝ) (x : lower) :
    (((shearLower a x : lower) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
      shearVec a ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
  rfl

private theorem shearLower_neg_shearLower (a : ℝ) (x : lower) :
    shearLower (-a) (shearLower a x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_shearLower, coe_shearLower, shearVec, shearVec,
    angleCoord_pointOf (norm_angleCoord x.2), discCoord_pointOf (norm_angleCoord x.2), neg_smul,
    add_neg_cancel_right]
  exact pointOf_coords _ x.2

private theorem shearLower_zero (x : lower) : shearLower 0 x = x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_shearLower, shearVec, zero_smul, add_zero]
  exact pointOf_coords _ x.2

private theorem contMDiff_shearLower_mul (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × lower => shearLower (p.1 * c) p.2 := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => shearVec (p.1 * c) p.2)
      {p | normSq₂ p.2 < normSq₁ p.2} := by
    refine ContDiffOn.contMDiffOn fun p hp => ContDiffAt.contDiffWithinAt ?_
    have hn₁ : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => normSq₁ p.2) p :=
      (contDiff_normSq₁.comp contDiff_snd).contDiffAt
    have hn₂ : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => normSq₂ p.2) p :=
      (contDiff_normSq₂.comp contDiff_snd).contDiffAt
    have hp1 : 0 < normSq₁ p.2 := normSq₁_pos hp
    have hu : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => angleCoord p.2) p :=
      ((hn₁.sqrt hp1.ne').inv (Real.sqrt_pos.2 hp1).ne').smul
        (contDiff_coord₁.comp contDiff_snd).contDiffAt
    have hv : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
        discCoord p.2 + (p.1 * c) • angleCoord p.2) p :=
      ((((hn₁.sub hn₂).sqrt (sub_pos.2 hp).ne').inv (Real.sqrt_pos.2 (sub_pos.2 hp)).ne').smul
        (contDiff_coord₂.comp contDiff_snd).contDiffAt).add
        ((contDiffAt_fst.mul contDiffAt_const).smul hu)
    have hw : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
        ‖discCoord p.2 + (p.1 * c) • angleCoord p.2‖ ^ 2) p :=
      (contDiff_norm_sq ℝ).contDiffAt.comp p hv
    have hs1 := (contDiffAt_const (c := (1 : ℝ))).add hw |>.sqrt (x := p)
      (by positivity)
    have hs2 := ((contDiffAt_const (c := (1 : ℝ))).add
      ((contDiffAt_const (c := (2 : ℝ))).mul hw)).sqrt (x := p) (by positivity)
    exact contDiff_pair.contDiffAt.comp p
      (((hs1.div hs2 (by positivity)).smul hu).prodMk ((hs2.inv (by positivity)).smul hv))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      fun p : ℝ × lower =>
        (p.1, ((p.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (m := ∞)).comp (contMDiff_subtype_val.comp contMDiff_snd))
  have h3 := h1.comp_contMDiff h2 fun p => p.2.2
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (Set.codRestrict (fun p : ℝ × lower => shearVec (p.1 * c)
          ((p.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) fun p => (shearLower (p.1 * c) p.2).1.2) :=
    h3.codRestrict_sphere _
  exact (ContMDiff.subtypeVal_comp_iff (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓡 3) lower
    fun p : ℝ × lower => shearLower (p.1 * c) p.2).1 h4

private theorem contMDiff_shearLower (a : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (shearLower a) := by
  have h := (contMDiff_shearLower_mul a).comp
    (contMDiff_const.prodMk contMDiff_id :
      ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun x : lower => ((1 : ℝ), x))
  simpa [Function.comp_def] using h

/-- For a large parameter a compact set is sheared into the collar. -/
private theorem exists_forall_lt_normSq₂_shearLower {K : Set lower} (hK : IsCompact K)
    {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    ∃ c : ℝ, ∀ x ∈ K, w < normSq₂ (((shearLower c x : lower) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) := by
  have hval : Continuous fun x : lower =>
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hcont : Continuous fun x : lower => discCoord
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) := by
    refine Continuous.smul (Continuous.inv₀ ((Continuous.sub
      (contDiff_normSq₁.continuous.comp hval) (contDiff_normSq₂.continuous.comp hval)).sqrt)
      fun x => (Real.sqrt_pos.2 (sub_pos.2 x.2)).ne') (contDiff_coord₂.continuous.comp hval)
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  set r := √(w / (1 - 2 * w)) + 1
  have hr0 : 0 ≤ w / (1 - 2 * w) := div_nonneg hw0.le (by linarith)
  refine ⟨b + r, fun x hx => ?_⟩
  have hu := norm_angleCoord x.2
  rw [coe_shearLower, shearVec, normSq₂_pointOf]
  generalize hv : discCoord _ + _ = v
  have hbx := hb x hx
  have h1 : r ≤ ‖v‖ := by
    rw [← hv]
    have h2 := norm_sub_le_norm_add ((b + r) • angleCoord
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) (discCoord
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, add_comm (_ • _)] at h2
    linarith [le_abs_self (b + r)]
  have h3 : w / (1 - 2 * w) < ‖v‖ ^ 2 := by
    rw [← Real.sq_sqrt hr0]
    exact pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) (by norm_num)
  rw [div_lt_iff₀ (by linarith)] at h3
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-! ### The two collars -/

private theorem exists_lowerCollar_eq {t : ℝ} (h1 : -1 < t) (h2 : t < 0) :
    ∃ r, lowerCollar r = t := by
  have h3 : 0 < -1 / t - 1 := by
    rw [sub_pos, lt_div_iff_of_neg h2]
    linarith
  refine ⟨Real.log (-1 / t - 1), ?_⟩
  rw [lowerCollar, Real.exp_log h3, add_sub_cancel]
  field_simp

private theorem weight_neg (t : ℝ) : weight (-t) = 1 - weight t := by
  rw [weight, weight, neg_sq, neg_div]
  ring

/-- The point of the sphere with given weight at a height in the collar. -/
private theorem exists_bicollar_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a b : ℝ}
    (h1 : weight a < normSq₂ (x : EuclideanSpace ℝ (Fin 4)))
    (h2 : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < weight b) :
    ∃ (p : Circle × Circle) (t : ℝ), a < t ∧ t < b ∧ bicollar (p, t) = x := by
  have hs := normSq_add x
  have hr : x ∈ range bicollar := by
    rw [range_bicollar]
    exact ⟨(normSq₁_pos_iff _).1 (by linarith [weight_lt_one b]),
      (normSq₂_pos_iff _).1 ((weight_pos a).trans h1)⟩
  obtain ⟨⟨p, t⟩, rfl⟩ := hr
  rw [normSq₂_bicollar] at h1 h2
  exact ⟨p, t, strictMono_weight.lt_iff_lt.1 h1, strictMono_weight.lt_iff_lt.1 h2, rfl⟩

variable {oT : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
  {U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {o : Manifold.Orientation (𝓡 3) U} {j : (Circle × Circle) × ℝ → U}
  {R : Type*} [CommRing R]

/-- **Every skein of the first solid torus comes from its collar.** -/
theorem surjective_map_lowerCollar (hU : U = lower)
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : oT.Preserves o j)
    (hcoe : ∀ q, (j q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      bicollar (q.1, lowerCollar q.2))
    (A : Rˣ) : Surjective (SkeinModule.map oT o R A j) := by
  subst hU
  refine SkeinModule.surjective_map_of_forall_exists_family hj hinj ho (fun K hK => ?_) R A
  obtain ⟨c, hc⟩ := exists_forall_lt_normSq₂_shearLower hK (weight_pos (-1))
    ((weight_lt_half_iff _).2 (by norm_num))
  refine ⟨fun u => shearLower (u * c), fun u => shearLower (-(u * c)), contMDiff_shearLower_mul c,
    fun u _ => contMDiff_shearLower _, fun u _ x => shearLower_neg_shearLower _ x,
    fun u _ y => ?_, fun x => ?_, ?_⟩
  · simpa using shearLower_neg_shearLower (-(u * c)) y
  · simp [shearLower_zero]
  · rintro _ ⟨x, hx, rfl⟩
    have hlt := (mem_lower_iff _).1 (shearLower (1 * c) x).2
    obtain ⟨p, t, h1, h2, hp⟩ := exists_bicollar_eq (a := -1) (b := 0)
      (by rw [one_mul]; exact hc x hx)
      (hlt.trans_eq (by simp [weight]))
    obtain ⟨r, hr⟩ := exists_lowerCollar_eq h1 h2
    exact ⟨(p, r), Subtype.ext (by rw [hcoe, hr, hp])⟩

/-- The exchange of the coordinates, from the second solid torus to the first. -/
private def toLower (y : upper) : lower :=
  ⟨⟨exchange ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
      exchange_mem_sphere y.1.2⟩, by
    show normSq₂ (exchange _) < normSq₁ (exchange _)
    rw [normSq₁_exchange, normSq₂_exchange]
    exact y.2⟩

/-- The exchange of the coordinates, from the first solid torus to the second. -/
private def toUpper (x : lower) : upper :=
  ⟨⟨exchange ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
      exchange_mem_sphere x.1.2⟩, by
    show normSq₁ (exchange _) < normSq₂ (exchange _)
    rw [normSq₁_exchange, normSq₂_exchange]
    exact x.2⟩

private theorem toUpper_toLower (y : upper) : toUpper (toLower y) = y :=
  Subtype.ext (Subtype.ext (exchange_exchange _))

private theorem toLower_toUpper (x : lower) : toLower (toUpper x) = x :=
  Subtype.ext (Subtype.ext (exchange_exchange _))

private theorem contMDiff_toLower : ContMDiff (𝓡 3) (𝓡 3) ∞ toLower := by
  refine contMDiff_of_coe_eq (fun _ => rfl) ?_
  exact ContMDiff.codRestrict_sphere (contDiff_exchange.contMDiff.comp
    ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_subtype_val)) _

private theorem contMDiff_toUpper : ContMDiff (𝓡 3) (𝓡 3) ∞ toUpper := by
  refine contMDiff_of_coe_eq (fun _ => rfl) ?_
  exact ContMDiff.codRestrict_sphere (contDiff_exchange.contMDiff.comp
    ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_subtype_val)) _

/-- **Every skein of the second solid torus comes from its collar.** -/
theorem surjective_map_upperCollar (hU : U = upper)
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : oT.Preserves o j)
    (hcoe : ∀ q, (j q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      bicollar (q.1, upperCollar q.2))
    (A : Rˣ) : Surjective (SkeinModule.map oT o R A j) := by
  subst hU
  refine SkeinModule.surjective_map_of_forall_exists_family hj hinj ho (fun K hK => ?_) R A
  obtain ⟨c, hc⟩ := exists_forall_lt_normSq₂_shearLower (hK.image contMDiff_toLower.continuous)
    (weight_pos (-1)) ((weight_lt_half_iff _).2 (by norm_num))
  refine ⟨fun u y => toUpper (shearLower (u * c) (toLower y)),
    fun u y => toUpper (shearLower (-(u * c)) (toLower y)), ?_,
    fun u _ => contMDiff_toUpper.comp ((contMDiff_shearLower _).comp contMDiff_toLower),
    fun u _ x => by
      simp only [toLower_toUpper, shearLower_neg_shearLower, toUpper_toLower],
    fun u _ y => ?_, fun x => by simp [shearLower_zero, toUpper_toLower], ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : ℝ × upper => (q.1, toLower q.2)) :=
      contMDiff_fst.prodMk (contMDiff_toLower.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        ((fun q : ℝ × lower => shearLower (q.1 * c) q.2) ∘
          fun q : ℝ × upper => (q.1, toLower q.2)) :=
      (contMDiff_shearLower_mul c).comp h1
    exact contMDiff_toUpper.comp h2
  · have h := shearLower_neg_shearLower (-(u * c)) (toLower y)
    rw [neg_neg] at h
    simp only [toLower_toUpper, h, toUpper_toLower]
  · rintro _ ⟨y, hy, rfl⟩
    set x := shearLower (1 * c) (toLower y) with hx
    have hlt := hc _ (mem_image_of_mem toLower hy)
    rw [← one_mul c, ← hx] at hlt
    have hn : normSq₂ ((toUpper x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = 1 - normSq₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := by
      show normSq₂ (exchange _) = _
      rw [normSq₂_exchange]
      linarith [normSq_add (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    have hup : (1 : ℝ) / 2 < normSq₂ ((toUpper x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := (mem_upper_iff _).1 (toUpper x).2
    obtain ⟨p, t, h1, h2, hp⟩ := exists_bicollar_eq (a := 0) (b := 1)
      (lt_of_eq_of_lt (by simp [weight]) hup)
      (by rw [hn]; linarith [weight_neg 1])
    obtain ⟨r, hr⟩ := exists_upperCollar_eq h1 h2
    exact ⟨(p, r), Subtype.ext (by rw [hcoe, hr, hp])⟩

/-! ### Heegaard splittings along the Clifford torus -/

open BHMVSpace (collarAction hopfPairing)

variable (s : HeegaardSplitting Surface.torusOrientation 1)

/-- The collar of the second handlebody turns the pairing of a skein into that of an image. -/
private theorem exists_upper_adjoint {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
    {oF : Manifold.Orientation J F} {g : ℕ} (t : HeegaardSplitting oF g) (A : Rˣ) :
    ∃ j : F × ℝ → t.upper, ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
      (thickenedOrientation oF).Preserves t.upperOrientation j ∧
      (∀ q, (j q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        t.bicollar (q.1, upperCollar q.2)) ∧
      ∀ x u, hopfPairing t R A u
          (SkeinModule.map (thickenedOrientation oF) t.upperOrientation R A j x) =
        hopfPairing t R A (collarAction t R A x u)
          (SkeinModule.mk t.upperOrientation R A ∅) := by
  have := t.compactSpace
  obtain ⟨j, -, hj, -, hjs, hji, hjo, -, -, -, -⟩ :=
    t.isSplittingCollar.exists_upper t.preserves_upper
  have hjo' : (thickenedOrientation oF).Preserves t.upperOrientation j := hjo
  refine ⟨j, hjs, hji, hjo', hj, fun x u => ?_⟩
  refine LinearMap.congr_fun (SkeinModule.hom_ext _ R A
    (g := (hopfPairing t R A u).comp (SkeinModule.map _ t.upperOrientation R A j))
    (g' := ((hopfPairing t R A).flip (SkeinModule.mk t.upperOrientation R A ∅)).comp
      ((collarAction t R A).flip u)) fun L => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [SkeinModule.map_mk_of_coe_eq hjs hji hjo' (FramedLink.coe_map hjs hji hjo' L)]
  have hK : Subtype.val '' ((L.map j : FramedLink (𝓡 3) t.upper) : Set t.upper) =
      (fun q : F × ℝ => t.bicollar (q.1, upperCollar q.2)) '' (L : Set (F × ℝ)) := by
    rw [FramedLink.coe_map hjs hji hjo' L, image_image]
    simp only [hj]
  exact (t.isSplittingCollar.isCollarAction_adjoint_empty t.preserves_lower t.preserves_upper
    t.coe_collar (t.isCollarAction_collarAction R A) (t.isUnionPairing_hopfPairing R A) hK u).symm

/-- The first solid torus and the collar determine the second solid torus. -/
theorem upper_eq (hl : s.lower = lower) (hb : s.bicollar = bicollar) : s.upper = upper := by
  have h1 := s.image_zero
  rw [hl, hb, image_bicollar_zero, compl_inj_iff] at h1
  refine TopologicalSpace.Opens.ext (Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_)
  · refine (h1 ▸ Or.inr hx : x ∈ (lower : Set _) ∪ upper).resolve_left fun h => ?_
    rw [← hl] at h
    exact Set.disjoint_left.1 s.isSplittingCollar.disjoint h hx
  · refine (h1.symm ▸ Or.inr hx : x ∈ (lower : Set _) ∪ s.upper).resolve_left fun h => ?_
    exact Set.disjoint_left.1 disjoint_lower_upper h hx

/-- **The skein module of the first solid torus is cyclic** over the skein algebra of the
torus. -/
theorem exists_collarAction_empty_eq (hl : s.lower = lower) (hb : s.bicollar = bicollar)
    (A : Rˣ) (u : SkeinModule s.lowerOrientation R A) :
    ∃ x, collarAction s R A x (SkeinModule.mk s.lowerOrientation R A ∅) = u := by
  have := s.compactSpace
  have hj := s.isSplittingCollar.contMDiff_collar s.coe_collar
  have hi := s.isSplittingCollar.injective_collar s.coe_collar
  have ho : (thickenedOrientation Surface.torusOrientation).Preserves s.lowerOrientation
      s.collar := s.isSplittingCollar.preserves_collar s.preserves_lower s.coe_collar
  obtain ⟨x, hx⟩ := surjective_map_lowerCollar (R := R) hl hj hi ho
    (fun q => by rw [s.coe_collar, hb]) A u
  refine ⟨x, hx ▸ LinearMap.congr_fun (SkeinModule.hom_ext _ R A
    (g := (collarAction s R A).flip (SkeinModule.mk s.lowerOrientation R A ∅))
    (g' := SkeinModule.map _ s.lowerOrientation R A s.collar) fun L => ?_) x⟩
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower
    s.coe_collar L (L' := ∅) (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  rw [LinearMap.flip_apply, s.isCollarAction_collarAction R A L ∅ K
      (by rw [FramedLink.coe_empty]; exact disjoint_empty _) hK,
    SkeinModule.map_mk_of_coe_eq hj hi ho (by rw [hK, FramedLink.coe_empty, union_empty])]

/-- **A vector is zero when all its images pair to zero with the empty link.** -/
theorem mk_eq_zero_of_forall_collarAction (hl : s.lower = lower) (hb : s.bicollar = bicollar)
    (A : Rˣ) {u : SkeinModule s.lowerOrientation R A}
    (h : ∀ x, hopfPairing s R A (collarAction s R A x u)
      (SkeinModule.mk s.upperOrientation R A ∅) = 0) :
    BHMVSpace.mk s R A u = 0 := by
  have := s.compactSpace
  obtain ⟨j, hjs, hji, hjo, hj, hadj⟩ := exists_upper_adjoint (R := R) s A
  refine (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 (LinearMap.ext fun v => ?_))
  obtain ⟨x, rfl⟩ := surjective_map_upperCollar (R := R) (upper_eq s hl hb) hjs hji hjo
    (fun q => by rw [hj, hb]) A v
  rw [LinearMap.zero_apply, ← h x, hadj x u]

end Clifford

end WRT

end
