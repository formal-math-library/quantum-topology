import Canon.Models.Published5.ClusterScattering.FamilyCrossings
import Canon.Lemmas.Cluster.PathOrdered

open Filter Topology Cluster Finset

namespace Published5.Scattering

section Series

variable {k : Type*} [CommRing k]

/-- The product `wallFactor` is multiplicative in the wall function. -/
theorem wallFactor_mul (q : kˣ) (f g : PowerSeries k) (s : ℤ) :
    wallFactor q (f * g) s = wallFactor q f s * wallFactor q g s := by
  simp only [wallFactor, map_mul, Finset.prod_mul_distrib]

/-- The series of a wall crossing is multiplicative in the wall function. -/
theorem crossingSeries_mul (q : kˣ) {f g : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) (s : ℤ) (σ : SignType) :
    crossingSeries q (f * g) s σ = crossingSeries q f s σ * crossingSeries q g s σ := by
  have hc : ∀ {f : PowerSeries k}, PowerSeries.constantCoeff f = 1 →
      PowerSeries.constantCoeff (wallFactor q f s) = ((1 : kˣ) : k) := fun hf => by
    rw [constantCoeff_wallFactor q hf, Units.val_one]
  unfold crossingSeries
  split_ifs with h
  · have h1 := PowerSeries.mul_invOfUnit _ 1 (hc hf)
    have h2 := PowerSeries.mul_invOfUnit _ 1 (hc hg)
    have h3 := PowerSeries.invOfUnit_mul _ 1 (hc (f := f * g) (by rw [map_mul, hf, hg, one_mul]))
    rw [wallFactor_mul] at h3 ⊢
    refine left_inv_eq_right_inv h3 ?_
    rw [mul_mul_mul_comm, h1, h2, one_mul]
  · exact wallFactor_mul q f g s

end Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- Crossing two parallel walls is crossing a wall with the product of their functions. -/
theorem crossingComp_crossing_of_mul {W W₁ W₂ : Wall B k} (h₁ : W₁.normal = W.normal)
    (h₂ : W₂.normal = W.normal) (h : W.series = W₁.series * W₂.series) (q : kˣ) (σ : SignType) :
    crossingComp B (W₂.crossing q σ) (W₁.crossing q σ) = W.crossing q σ := by
  funext m
  ext ν
  rw [coeff_crossingComp]
  by_cases hν : ∃ c : ℕ, ν = c • W.normal
  · obtain ⟨c, rfl⟩ := hν
    have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 • W.normal, p.2 • W.normal) := by
      intro p p' h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (W.nsmul_normal_injective h.1) (W.nsmul_normal_injective h.2)
    have hsub : (antidiagonal c).image (fun p : ℕ × ℕ => (p.1 • W.normal, p.2 • W.normal)) ⊆
        antidiagonal (c • W.normal) := by
      intro _ hp
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
      rw [mem_antidiagonal] at hp' ⊢
      rw [← hp', add_smul]
    rw [← Finset.sum_subset hsub, Finset.sum_image fun x _ y _ h => hinj h]
    · have hterm : ∀ p ∈ antidiagonal c,
          MvPowerSeries.coeff (p.1 • W.normal) (W₁.crossing q σ m) *
            MvPowerSeries.coeff (p.2 • W.normal)
              (W₂.crossing q σ (m + wallExponent B (p.1 • W.normal))) =
          ((q ^ ((c : ℤ) * wallHeight W.normal m) : kˣ) : k) *
            (PowerSeries.coeff p.1 (crossingSeries q W₁.series (wallHeight W.normal m) σ) *
              PowerSeries.coeff p.2 (crossingSeries q W₂.series (wallHeight W.normal m) σ)) := by
        intro p hp
        rw [mem_antidiagonal] at hp
        have e₁ := W₁.coeff_crossing_nsmul q σ m p.1
        have e₂ := W₂.coeff_crossing_nsmul q σ (m + wallExponent B (p.1 • W.normal)) p.2
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [e₁, e₂, wallHeight_add_nsmul W.skew, ← hp]
        push_cast
        rw [add_mul, zpow_add, Units.val_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← PowerSeries.coeff_mul,
        ← crossingSeries_mul q W₁.series_constantCoeff W₂.series_constantCoeff, ← h,
        W.coeff_crossing_nsmul]
    · intro p hp hnot
      by_contra hne
      obtain ⟨h3, h4⟩ := ne_zero_and_ne_zero_of_mul hne
      obtain ⟨a, ha⟩ := W₁.exists_eq_nsmul_of_coeff_crossing_ne_zero q σ m h3
      obtain ⟨b, hb⟩ := W₂.exists_eq_nsmul_of_coeff_crossing_ne_zero q σ _ h4
      rw [h₁] at ha
      rw [h₂] at hb
      apply hnot
      rw [Finset.mem_image]
      refine ⟨(a, b), ?_, ?_⟩
      · rw [mem_antidiagonal] at hp ⊢
        rw [ha, hb, ← add_smul] at hp
        exact W.nsmul_normal_injective hp
      · exact Prod.ext ha.symm hb.symm
  · rw [W.coeff_crossing_eq_zero q σ m fun j hj => hν ⟨j, hj⟩]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hne
    obtain ⟨h3, h4⟩ := ne_zero_and_ne_zero_of_mul hne
    obtain ⟨a, ha⟩ := W₁.exists_eq_nsmul_of_coeff_crossing_ne_zero q σ m h3
    obtain ⟨b, hb⟩ := W₂.exists_eq_nsmul_of_coeff_crossing_ne_zero q σ _ h4
    rw [h₁] at ha
    rw [h₂] at hb
    rw [mem_antidiagonal, ha, hb, ← add_smul] at hp
    exact hν ⟨a + b, hp.symm⟩

/-- Up to the degree `N`, crossing a wall only depends on its normal and on the coefficients of its
function up to this degree. -/
theorem agreeTo_crossing {W W' : Wall B k} (hn : W.normal = W'.normal) {N : ℕ}
    (h : ∀ j, j * W.normal.degree ≤ N →
      PowerSeries.coeff j W.series = PowerSeries.coeff j W'.series)
    (q : kˣ) (σ : SignType) : AgreeTo N (W.crossing q σ) (W'.crossing q σ) := by
  have hu : W.series * PowerSeries.invOfUnit W.series 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [W.series_constantCoeff, Units.val_one])
  set g := PowerSeries.invOfUnit W.series 1 * W'.series with hg
  have hg1 : PowerSeries.constantCoeff g = 1 := by
    rw [hg, map_mul, PowerSeries.constantCoeff_invOfUnit, W'.series_constantCoeff]
    simp
  let V : Wall B k := hyperplaneWall W.skew W.injective W.normal W.normal_primitive g hg1
  have hV : ¬ V.NontrivialAt N := by
    rintro ⟨j, hj, hjN, hne⟩
    refine hne ?_
    have hdvd : PowerSeries.X ^ (j + 1) ∣ g - 1 := by
      have h1 : g - 1 = PowerSeries.invOfUnit W.series 1 * (W'.series - W.series) := by
        rw [mul_sub, ← hg, mul_comm _ W.series, hu]
      rw [h1]
      refine Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_) _
      rw [map_sub, sub_eq_zero]
      exact (h i ((Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 hi)).trans hjN)).symm
    have h2 := PowerSeries.X_pow_dvd_iff.1 hdvd j j.lt_succ_self
    rwa [map_sub, PowerSeries.coeff_one, if_neg hj.ne', sub_zero] at h2
  have h3 : crossingComp B (V.crossing q σ) (W.crossing q σ) = W'.crossing q σ := by
    refine crossingComp_crossing_of_mul (W₂ := V) hn hn ?_ q σ
    change _ = W.series * g
    rw [hg, ← mul_assoc, hu, one_mul]
  have h4 : AgreeTo N (V.crossing q σ) fun _ => 1 := fun m ν hν =>
    V.coeff_crossing_of_not_nontrivialAt q σ m hV hν
  rw [← h3]
  have h5 := (AgreeTo.crossingComp (B := B) h4 (AgreeTo.refl N (W.crossing q σ))).symm
  rwa [crossingComp_one_left] at h5

/-- Crossing parallel walls at the same time is crossing one wall with the product of their
functions. -/
theorem pathOrderedProduct_of_parallel (q : kˣ) (γ : ℝ → ι → ℝ) (t : ℝ) {W : Wall B k}
    (L : List (ℝ × Wall B k)) (h : ∀ a ∈ L, a.1 = t ∧ a.2.normal = W.normal)
    (hW : W.series = (L.map fun a => a.2.series).prod) :
    pathOrderedProduct q γ L =
      W.crossing q (SignType.sign (intPairing (wallNormal W.normal) (deriv γ t))) := by
  induction L generalizing W with
  | nil =>
    have htriv : ∀ N, ¬ W.NontrivialAt N := by
      rintro N ⟨j, hj, -, hne⟩
      rw [hW, List.map_nil, List.prod_nil, PowerSeries.coeff_one, if_neg hj.ne'] at hne
      exact hne rfl
    funext m
    ext ν
    exact (W.coeff_crossing_of_not_nontrivialAt q _ m (htriv _) le_rfl).symm
  | cons a L ih =>
    obtain ⟨ha, han⟩ := h a List.mem_cons_self
    have hc : PowerSeries.constantCoeff (L.map fun a => a.2.series).prod = 1 := by
      rw [map_list_prod]
      refine List.prod_eq_one fun c hc => ?_
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hc
      obtain ⟨b, -, rfl⟩ := hc
      exact b.2.series_constantCoeff
    let V : Wall B k := hyperplaneWall W.skew W.injective W.normal W.normal_primitive _ hc
    rw [pathOrderedProduct_cons, ih (W := V) (fun b hb => h b (List.mem_cons_of_mem a hb)) rfl, ha,
      han]
    exact crossingComp_crossing_of_mul (W₂ := V) han rfl
      (by rw [hW, List.map_cons, List.prod_cons]; rfl) q _

end Published5.Scattering
