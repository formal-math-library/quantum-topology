/-
Every lattice has strict certificates.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.MarginData
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.StrictCertificate

/-!
# Strict certificates of lattices

The margins of a group with a lattice of finite index give the finite lists of a certificate: the
elements and cosets below the radius, the covering balls and horoballs that reach the ball to be
covered, and a bound on short translations.  With these lists every inequality holds strictly.

## Main results

* `LowDimensionalTopology.exists_strictCertificate`: certificates at any centre, of radius as large and
  horoballs as small as wished.
-/

open Real Set Metric Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

variable {G J : Type*} [Group G] {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}
  {o : HalfSpaceModel 2} {R ε : ℝ} {n : J → ℝ × EuclideanSpace ℝ (Fin 3)} {P : J → Subgroup G}

namespace IsMarginData

/-- Margins give a strict certificate. -/
theorem exists_strict [Finite J] (h : IsMarginData ρ K o R ε n P) (hρ : Function.Injective ρ)
    {S : Set G} (hgen : Subgroup.closure S = ⊤) (hS : ∀ s ∈ S, dist (ρ s o) o < R) :
    ∃ (D : LatticeData G J) (m N : ℕ), D.center = o ∧ D.bigRadius = exp R ∧
      D.IsStrictCertificate ρ K m N ∧ ∀ j, -lorentzProd (D.fstVec j) (D.fstVec j) < ε := by
  classical
  choose p hp q hq b c hpK hb hc hgram hbε hpt hqt T hT hdec using h.translations
  have hR : 0 < R := one_pos.trans h.one_lt
  set Q := exp R with hQ
  set C₁ := (Finite.exists_le fun j => ((level o (n j))⁻¹ + level o (n j) * exp (1 / 4) +
    level o (n j) * (-lorentzProd (b j) (b j) + -lorentzProd (c j) (c j)) / 2) / 2).choose
  set C := max ((Q + Q⁻¹) / 2) C₁ + 1
  let near : Finset G := ((h.finite_dist (2 * R)).subset fun _ hg =>
    le_of_lt (show dist _ o < 2 * R from hg) : {g | dist (ρ g o) o < 2 * R}.Finite).toFinset
  let cover : Finset G := (h.finite_dist (C + R)).toFinset
  let cusp : J → Finset G := fun j => (h.finite_level j Q).toFinset.image Quotient.out
  let coverCusps : J → Finset G := fun j => (h.finite_level j (exp C)).toFinset.image Quotient.out
  have hnear : ∀ {g}, g ∈ near ↔ dist (ρ g o) o < 2 * R := fun {g} => Set.Finite.mem_toFinset _
  have hlevP : ∀ {j} {f g : G}, f⁻¹ * g ∈ P j →
      linearRep (ρ g) (n j) = linearRep (ρ f) (n j) := fun {j f g} hfg => by
    rw [show g = f * (f⁻¹ * g) from (mul_inv_cancel_left f g).symm, map_mul, map_mul,
      mul_apply_eq_comp, h.fix j _ hfg]
  have hout : ∀ (j) (g : G), g⁻¹ * ((g : G ⧸ P j).out : G) ∈ P j := fun j g =>
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have hcusp : ∀ {j} {g : G}, level o (linearRep (ρ g) (n j)) < Q →
      ∃ f ∈ cusp j, g⁻¹ * f ∈ P j := fun {j g} hg =>
    ⟨_, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 ⟨g, hg, rfl⟩), hout j g⟩
  set D₀ : LatticeData G J :=
    { center := o
      bigRadius := Q
      room := exp (1 / 4)
      coverCosh := C
      nearList := near
      coverList := cover
      cuspList := cusp
      coverCusps := coverCusps
      null := n
      fstVec := b
      sndVec := c
      fstGen := p
      sndGen := q
      stabList := T
      bound := fun _ => 0 }
  -- a bound on the exponents
  have hpos : ∀ j, 0 < -lorentzProd (b j) (b j) + -lorentzProd (c j) (c j) := fun j => by
    have h1 := lorentzProd_self_nonpos (h.isFutureNull j) (hb j)
    have h2 := lorentzProd_self_nonpos (h.isFutureNull j) (hc j)
    have hg := hgram j
    rw [gram] at hg
    rcases h1.lt_or_eq with h1 | h1
    · linarith
    · rw [h1, zero_mul] at hg
      linarith [sq_nonneg (lorentzProd (b j) (c j))]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, ∀ f ∈ cusp j, ∀ f' ∈ cusp j, ∀ t ∈ T j,
      Q ^ 2 * cosh (dist (ρ f⁻¹ o) (ρ (t * f'⁻¹) o)) <
        1 + level (ρ (t * f'⁻¹) o) (n j) ^ 2 * gram (b j) (c j) * ((N : ℝ) + 1) ^ 2 /
          (2 * (-lorentzProd (b j) (b j) + -lorentzProd (c j) (c j))) := by
    have := Fintype.ofFinite J
    refine Filter.Eventually.exists (f := Filter.atTop)
      (Filter.eventually_all.2 fun j => (Filter.eventually_all_finset _).2 fun f _ =>
        (Filter.eventually_all_finset _).2 fun f' _ => (Filter.eventually_all_finset _).2
          fun t _ => ?_)
    have hk : 0 < level (ρ (t * f'⁻¹) o) (n j) ^ 2 * gram (b j) (c j) /
        (2 * (-lorentzProd (b j) (b j) + -lorentzProd (c j) (c j))) :=
      div_pos (mul_pos (pow_pos ((h.isFutureNull j).level_pos _) 2) (hgram j))
        (mul_pos two_pos (hpos j))
    have ht : Filter.Tendsto (fun N : ℕ => 1 + (level (ρ (t * f'⁻¹) o) (n j) ^ 2 *
        gram (b j) (c j) / (2 * (-lorentzProd (b j) (b j) + -lorentzProd (c j) (c j)))) *
          ((N : ℝ) + 1) ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (((Filter.tendsto_pow_atTop two_ne_zero).comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop hk)
    refine (ht.eventually_gt_atTop _).mono fun N hN => hN.trans_eq ?_
    ring
  set D : LatticeData G J := { D₀ with bound := fun _ => N }
  have hstab : ∀ j, D.stab j = P j := fun j => by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) fun g hg => ?_
    · rintro x ((rfl | rfl) | hx)
      exacts [hp j, hq j, hT j hx]
    · obtain ⟨s, t, u, hu, rfl⟩ := hdec j g hg
      exact mul_mem (mul_mem (zpow_mem (Subgroup.subset_closure (.inl (.inl rfl))) s)
        (zpow_mem (Subgroup.subset_closure (.inl (.inr rfl))) t))
        (Subgroup.subset_closure (.inr hu))
  have htwice : D.twiceCosh = cosh (2 * R) := by
    show (Q ^ 2 + (Q ^ 2)⁻¹) / 2 = _
    rw [cosh_eq, exp_neg, hQ, ← exp_nat_mul]
    norm_num
  have hfar : ∀ g : G, g ∈ near ∨ D.twiceCosh < cosh (dist (ρ g o) o) := fun g => by
    rcases (h.dist_ne g).lt_or_gt with hlt | hgt
    · exact .inl (hnear.2 hlt)
    · refine .inr ?_
      rw [htwice, cosh_lt_cosh, abs_of_pos (by positivity), abs_of_nonneg dist_nonneg]
      exact hgt
  have hfar' : ∀ (j) (g : G), (∃ f ∈ cusp j, g⁻¹ * f ∈ D.stab j) ∨
      Q < level o (linearRep (ρ g) (n j)) := fun j g => by
    rw [hstab]
    exact (h.level_ne j g).lt_or_gt.imp hcusp id
  have hroom : exp R / exp (1 / 4) = exp (R - 1 / 4) := (exp_sub _ _).symm
  have hcover : ∀ x, cosh (dist x D.center) ≤ D.coverCosh →
      (∃ w ∈ D.coverList, cosh (dist x (ρ w D.center)) <
        (D.bigRadius / D.room + D.room / D.bigRadius) / 2) ∨
      ∃ j, ∃ f ∈ D.coverCusps j, D.room * level x (D.nullAt ρ j f) < 1 := fun x hx => by
    have hxC : dist x o ≤ C := dist_le_of_cosh_le hx
    rcases h.cover x with ⟨g, hg⟩ | ⟨j, g, hg⟩
    · refine .inl ⟨g, (Set.Finite.mem_toFinset _).2 ?_, ?_⟩
      · show dist (ρ g o) o ≤ C + R
        linarith [dist_triangle_left (ρ g o) o x]
      · show cosh (dist x (ρ g o)) < (Q / exp (1 / 4) + exp (1 / 4) / Q) / 2
        rw [hQ, ← inv_div (exp R), hroom, ← cosh_log (exp_pos _), log_exp, cosh_lt_cosh,
          abs_of_nonneg dist_nonneg, abs_of_pos (by linarith [h.one_lt])]
        linarith
    · have hmem : (g : G ⧸ P j) ∈ (h.finite_level j (exp C)).toFinset := by
        refine (Set.Finite.mem_toFinset _).2 ⟨g, ?_, rfl⟩
        refine (level_le_exp_mul ((h.isFutureNull j).map _) x o).trans_lt ?_
        calc exp (dist x o) * level x (linearRep (ρ g) (n j)) ≤ exp C * exp (-1) :=
              mul_le_mul (exp_le_exp.2 hxC) hg (((h.isFutureNull j).map _).level_pos _).le
                (exp_pos _).le
          _ < exp C := mul_lt_of_lt_one_right (exp_pos _) (exp_lt_one_iff.2 (by norm_num))
      refine .inr ⟨j, _, Finset.mem_image_of_mem _ hmem, ?_⟩
      show exp (1 / 4) * level x (linearRep (ρ _) (n j)) < 1
      rw [hlevP (hout j g)]
      calc exp (1 / 4) * level x (linearRep (ρ g) (n j)) ≤ exp (1 / 4) * exp (-1) :=
            mul_le_mul_of_nonneg_left hg (exp_pos _).le
        _ < 1 := by rw [← exp_add]; exact exp_lt_one_iff.2 (by norm_num)
  obtain ⟨m, M, hm, hM, hcubes⟩ := D.exists_cubes_of_cover hcover
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨D, m, M, rfl, rfl, ?_, hbε⟩
  refine
    { one_lt_bigRadius := one_lt_exp_iff.2 hR
      one_lt_room := one_lt_exp_iff.2 (by norm_num)
      room_lt := exp_lt_exp.2 (by linarith [h.one_lt])
      ball_lt := (le_max_left _ _).trans_lt (lt_add_one _)
      isFutureNull := h.isFutureNull
      fstVec_perp := hb
      sndVec_perp := hc
      gram_pos := hgram
      isTranslation_fst := hpt
      isTranslation_snd := hqt
      fstGen_mem := hpK
      stabList_fix := fun j t ht => h.fix j t (hT j ht)
      stab_eq := fun j g hg => hdec j g (hstab j ▸ hg)
      one_mem := hnear.2 (by simp [hR])
      inv_mem := fun u hu => hnear.2 (by
        rw [← (ρ u).dist_eq, map_inv, IsometryEquiv.apply_inv_self, dist_comm]
        exact hnear.1 hu)
      mul_mem := fun u _ v _ => (hfar _).symm
      mul_coset_mem := fun j u _ f _ => .inr (hfar' j (u * f)).symm
      mul_inv_mem := fun j f _ f' _ t _ k l _ _ => (hfar _).symm
      bound_lt := hN
      eq_or_apart := fun i j f _ f' _ => Or.symm ?_
      grid_large := by simpa using hM
      cubes := by simpa using hcubes
      band_lt := fun j => ?_
      coverList_ball := fun w _ => (hfar w).symm
      coverList_cusp := fun w _ j => ((hfar' j w⁻¹).imp_right fun hlt => ?_).symm
      coverCusps_ball := fun i f _ => (hfar' i f).symm
      coverCusps_cusp := fun i f _ j => ?_
      exists_coset := fun j => ?_
      closure_eq_top := ?_
      eq_one_of_map_eq_one := fun u _ h1 => hρ (h1.trans (map_one ρ).symm) }
  · by_cases hij : i = j ∧ f⁻¹ * f' ∈ P j
    · exact .inl ⟨hij.1, by rw [hstab, hij.1]; exact hij.2⟩
    · refine .inr ((h.two_lt i j _ hij).trans_eq ?_)
      show _ = lorentzProd (linearRep (ρ f) (n i)) (linearRep (ρ f') (n j))
      rw [map_mul, map_mul, mul_apply_eq_comp, map_inv,
        ← lorentzProd_linearRep (ρ f), linearRep_apply_inv_apply]
  · refine lt_of_le_of_lt ?_ (lt_add_one _)
    exact ((Finite.exists_le fun j => ((level o (n j))⁻¹ + level o (n j) * exp (1 / 4) +
      level o (n j) * (-lorentzProd (b j) (b j) + -lorentzProd (c j) (c j)) / 2) / 2).choose_spec
        j).trans (le_max_right _ _)
  · show Q < level (ρ w o) (n j)
    rwa [← level_apply_linearRep (ρ w⁻¹), map_inv, IsometryEquiv.inv_apply_self, ← map_inv]
  · by_cases hij : j = i ∧ f ∈ P i
    · obtain ⟨rfl, hmem⟩ := hij
      exact .inl (h.fix _ f hmem)
    · refine .inr ((h.two_lt j i f hij).trans_eq ?_)
      exact lorentzProd_comm _ _
  · obtain ⟨f, hf, hfp⟩ := hcusp (j := j) (g := 1) (by simpa [hQ] using h.level_lt j)
    refine ⟨f, hf, ?_⟩
    show level o (linearRep (ρ f) (n j)) < exp R
    rw [hlevP hfp]
    simpa using h.level_lt j
  · refine top_le_iff.1 (hgen ▸ Subgroup.closure_mono fun s hs => ⟨hnear.2 ?_, ?_⟩)
    · linarith [hS s hs]
    · rw [htwice, cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos (by positivity)]
      linarith [hS s hs, show dist (ρ s D.center) D.center = dist (ρ s o) o from rfl]

end IsMarginData

/-- **Every group with a lattice of finite index has strict certificates** at any centre, of
radius beyond any bound and with first translations as short as wished. -/
theorem exists_strictCertificate (hρ : Function.Injective ρ) (K : Subgroup G) [K.Normal]
    [K.FiniteIndex] (hΓ : IsTorsionFreeLattice (K.map ρ))
    (htrans : ∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), ∀ g ∈ cuspStab (K.map ρ) a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))
    (o : HalfSpaceModel 2) {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (D : LatticeData G (Fin k)), D.center = o ∧ B < D.bigRadius ∧
      (∃ m N, D.IsStrictCertificate ρ K m N) ∧
        ∀ j, -lorentzProd (D.fstVec j) (D.fstVec j) < δ := by
  obtain ⟨k, R, n, P, hM, hB, hSR⟩ := exists_marginData hρ K hΓ htrans o hS (log (max B 1)) hδ
  obtain ⟨D, m, N, hD, hDR, hstr, hε⟩ := hM.exists_strict hρ hgen hSR
  refine ⟨k, D, hD, ?_, ⟨m, N, hstr⟩, hε⟩
  rw [hDR]
  have := exp_lt_exp.2 hB
  rw [exp_log (zero_lt_one.trans_le (le_max_right _ _))] at this
  exact (le_max_left _ _).trans_lt this

end LowDimensionalTopology
