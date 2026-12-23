/-
The stability of strict certificates of lattices.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.CuspImages
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.StrictCertificate

/-!
# Stability of strict certificates

A strict certificate stays one when the representation, the vectors and the three numbers are
moved a little while its equations are kept: the membership in each alternative persists, and
the equal covering horoballs are those of one coset of a stabiliser.

## Main definitions

* `LowDimensionalTopology.LatticeData.HasEquations`, `LowDimensionalTopology.LatticeData.withNumbers`.

## Main results

* `LowDimensionalTopology.LatticeData.IsStrictCertificate.eventually`: stability.
-/

open Real Set Metric Filter Topology Hyperbolic Hyperbolic.HalfSpaceModel
open Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

namespace LatticeData

variable {G J : Type*} [Group G]

/-- The equations between the vectors and the representation of a certificate. -/
structure HasEquations (D : LatticeData G J) (ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) :
    Prop where
  /-- The cusp vectors are null. -/
  null_self : ∀ j, lorentzProd (D.null j) (D.null j) = 0
  /-- The first vector is horospherical. -/
  fstVec_perp : ∀ j, lorentzProd (D.fstVec j) (D.null j) = 0
  /-- The second vector is horospherical. -/
  sndVec_perp : ∀ j, lorentzProd (D.sndVec j) (D.null j) = 0
  /-- The first generator is the first translation. -/
  isTranslation_fst : ∀ j, IsTranslation (D.null j) (D.fstVec j) (ρ (D.fstGen j))
  /-- The second generator is the second translation. -/
  isTranslation_snd : ∀ j, IsTranslation (D.null j) (D.sndVec j) (ρ (D.sndGen j))
  /-- The other elements of the stabiliser fix the null vector. -/
  stabList_fix : ∀ j, ∀ t ∈ D.stabList j, linearRep (ρ t) (D.null j) = D.null j

variable {D : LatticeData G J} {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}

/-- An element of the stabiliser fixes the null vector. -/
theorem HasEquations.linearRep_null (he : D.HasEquations ρ) {j : J} {p : G}
    (hp : p ∈ D.stab j) : linearRep (ρ p) (D.null j) = D.null j := by
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain (rfl | rfl) | hx := hx
    · exact (he.isTranslation_fst j).linearRep_null (he.null_self j) (he.fstVec_perp j)
    · exact (he.isTranslation_snd j).linearRep_null (he.null_self j) (he.sndVec_perp j)
    · exact he.stabList_fix j x hx
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, map_mul, mul_apply_eq_comp, hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx, map_inv, linearRep_inv_apply]

/-- The data with other numbers and vectors. -/
def withNumbers (D : LatticeData G J) (Q q C : ℝ) (n b c : J → (ℝ × EuclideanSpace ℝ (Fin 3))) :
    LatticeData G J :=
  { D with bigRadius := Q, room := q, coverCosh := C, null := n, fstVec := b, sndVec := c }

/-- **Stability**: a strict certificate persists when the representation, the vectors and the
numbers converge and the equations hold, the centre and the lists staying. -/
theorem IsStrictCertificate.eventually [Finite J] {m N : ℕ} (hs : D.IsStrictCertificate ρ K m N)
    {ι : Type*} {F : Filter ι}
    {ρ' : ι → G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {Q q C : ι → ℝ}
    {n b c : ι → J → (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hρ : ∀ g z, Tendsto (fun t => linearRep (ρ' t g) z) F (𝓝 (linearRep (ρ g) z)))
    (hQ : Tendsto Q F (𝓝 D.bigRadius)) (hq : Tendsto q F (𝓝 D.room))
    (hC : Tendsto C F (𝓝 D.coverCosh)) (hn : ∀ j, Tendsto (fun t => n t j) F (𝓝 (D.null j)))
    (hb : ∀ j, Tendsto (fun t => b t j) F (𝓝 (D.fstVec j)))
    (hc : ∀ j, Tendsto (fun t => c t j) F (𝓝 (D.sndVec j))) :
    ∀ᶠ t in F, (D.withNumbers (Q t) (q t) (C t) (n t) (b t) (c t)).HasEquations (ρ' t) →
      (D.withNumbers (Q t) (q t) (C t) (n t) (b t) (c t)).IsStrictCertificate (ρ' t) K m N := by
  have hP : ∀ {f g : ι → (ℝ × EuclideanSpace ℝ (Fin 3))} {u v : (ℝ × EuclideanSpace ℝ (Fin 3))},
      Tendsto f F (𝓝 u) → Tendsto g F (𝓝 v) →
      Tendsto (fun t => lorentzProd (f t) (g t)) F (𝓝 (lorentzProd u v)) := fun hf hg => by
    simp only [lorentzProd_apply]
    exact (hf.fst_nhds.mul hg.fst_nhds).sub (hf.snd_nhds.inner hg.snd_nhds)
  have hgr : ∀ j, Tendsto (fun t => gram (b t j) (c t j)) F
      (𝓝 (gram (D.fstVec j) (D.sndVec j))) := fun j => by
    simp only [gram]
    exact ((hP (hb j) (hb j)).mul (hP (hc j) (hc j))).sub ((hP (hb j) (hc j)).pow 2)
  have hsum : ∀ j, Tendsto (fun t => -lorentzProd (b t j) (b t j) + -lorentzProd (c t j) (c t j)) F
      (𝓝 (-lorentzProd (D.fstVec j) (D.fstVec j) + -lorentzProd (D.sndVec j) (D.sndVec j))) :=
    fun j => (hP (hb j) (hb j)).neg.add (hP (hc j) (hc j)).neg
  set x := D.center
  have hpt : ∀ g, Tendsto (fun t => hyperboloid (ρ' t g x)) F (𝓝 (hyperboloid (ρ g x))) :=
    fun g => by simpa only [linearRep_hyperboloid] using hρ g (hyperboloid x)
  have hd : ∀ g, Tendsto (fun t => cosh (dist (ρ' t g x) x)) F (𝓝 (cosh (dist (ρ g x) x))) :=
    fun g => by
      simp only [← lorentzProd_hyperboloid]
      exact hP (hpt g) tendsto_const_nhds
  have hd' : ∀ g h, Tendsto (fun t => cosh (dist (ρ' t g x) (ρ' t h x))) F
      (𝓝 (cosh (dist (ρ g x) (ρ h x)))) := fun g h => by
    simp only [← lorentzProd_hyperboloid]
    exact hP (hpt g) (hpt h)
  have hnull : ∀ j g, Tendsto (fun t => linearRep (ρ' t g) (n t j)) F
      (𝓝 (D.nullAt ρ j g)) := fun j g => by
    have e : ∀ (T : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)))
        (z : (ℝ × EuclideanSpace ℝ (Fin 3))), T z =
        ∑ i, (Module.finBasis ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).repr z i • T
            (Module.finBasis ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) i) := fun T z => by
      conv_lhs => rw [← (Module.finBasis ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).sum_repr z]
      simp only [map_sum, map_smul]
    rw [nullAt, e]
    refine Tendsto.congr (fun t => (e (linearRep (ρ' t g)) (n t j)).symm) ?_
    exact tendsto_finsetSum _ fun i _ => ((((Module.finBasis ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).coord
        i
      ).continuous_of_finiteDimensional.tendsto _).comp (hn j)).smul (hρ g _)
  have htwice : Tendsto (fun t => (Q t ^ 2 + (Q t ^ 2)⁻¹) / 2) F (𝓝 D.twiceCosh) :=
    ((hQ.pow 2).add ((hQ.pow 2).inv₀
      (pow_ne_zero 2 (zero_lt_one.trans hs.one_lt_bigRadius).ne'))).div_const 2
  have hlev : ∀ j, Tendsto (fun t => level x (n t j)) F (𝓝 (level x (D.null j))) :=
    fun j => hP tendsto_const_nhds (hn j)
  have hlevg : ∀ j g, Tendsto (fun t => level x (linearRep (ρ' t g) (n t j))) F
      (𝓝 (level x (D.nullAt ρ j g))) := fun j g => hP tendsto_const_nhds (hnull j g)
  have hlev' : ∀ j g, Tendsto (fun t => level (ρ' t g x) (n t j)) F
      (𝓝 (level (ρ g x) (D.null j))) := fun j g => hP (hpt g) (hn j)
  have hev : ∀ {f g : ι → ℝ} {u v : ℝ}, Tendsto f F (𝓝 u) → Tendsto g F (𝓝 v) → u < v →
      ∀ᶠ t in F, f t < g t := fun hf hg h => hf.eventually_lt hg h
  have hfut := hs.isFutureNull
  have hsum0 : ∀ j, 0 < -lorentzProd (D.fstVec j) (D.fstVec j) +
      -lorentzProd (D.sndVec j) (D.sndVec j) := fun j => by
    have hb := lorentzProd_self_nonpos (hfut j) (hs.fstVec_perp j)
    have hc := lorentzProd_self_nonpos (hfut j) (hs.sndVec_perp j)
    have hg := hs.gram_pos j
    rw [gram] at hg
    rcases hb.lt_or_eq with hb | hb
    · linarith
    · rw [hb, zero_mul] at hg
      linarith [sq_nonneg (lorentzProd (D.fstVec j) (D.sndVec j))]
  have e1 : ∀ᶠ t in F, 1 < Q t ∧ 1 < q t ∧ q t < Q t ∧ (Q t + (Q t)⁻¹) / 2 < C t :=
    ((hQ.eventually_const_lt hs.one_lt_bigRadius).and ((hq.eventually_const_lt hs.one_lt_room).and
      ((hev hq hQ hs.room_lt).and (hev ((hQ.add (hQ.inv₀
        (zero_lt_one.trans hs.one_lt_bigRadius).ne')).div_const 2) hC hs.ball_lt))))
  have e2 : ∀ᶠ t in F, ∀ j, 0 < (n t j).1 ∧ 0 < gram (b t j) (c t j) ∧
      ((level x (n t j))⁻¹ + level x (n t j) * q t + level x (n t j) *
        (-lorentzProd (b t j) (b t j) + -lorentzProd (c t j) (c t j)) / 2) / 2 < C t ∧
      (∀ f ∈ D.cuspList j, ∀ f' ∈ D.cuspList j, ∀ s ∈ D.stabList j,
        Q t ^ 2 * cosh (dist (ρ' t f⁻¹ x) (ρ' t (s * f'⁻¹) x)) <
          1 + level (ρ' t (s * f'⁻¹) x) (n t j) ^ 2 * gram (b t j) (c t j) *
            ((D.bound j : ℝ) + 1) ^ 2 / (2 * (-lorentzProd (b t j) (b t j) +
              -lorentzProd (c t j) (c t j)))) ∧
      ∃ f ∈ D.cuspList j, level x (linearRep (ρ' t f) (n t j)) < Q t := by
    refine eventually_all.2 fun j => ((hn j).fst_nhds.eventually_const_lt (hfut j).2).and
      (((hgr j).eventually_const_lt (hs.gram_pos j)).and ((hev ?_ hC (hs.band_lt j)).and
        (((eventually_all_finset _).2 fun f hf => (eventually_all_finset _).2 fun f' hf' =>
          (eventually_all_finset _).2 fun s hss => hev ((hQ.pow 2).mul (hd' _ _)) ?_
            (hs.bound_lt j f hf f' hf' s hss)).and ?_)))
    · exact ((((hlev j).inv₀ ((hfut j).level_pos x).ne').add ((hlev j).mul hq)).add
        (((hlev j).mul (hsum j)).div_const 2)).div_const 2
    · exact (((((hlev' j _).pow 2).mul (hgr j)).mul_const _).div ((hsum j).const_mul 2)
        (mul_pos two_pos (hsum0 j)).ne').const_add 1
    · obtain ⟨f, hf, hlt⟩ := hs.exists_coset j
      exact (hev (hlevg j f) hQ hlt).mono fun t ht => ⟨f, hf, ht⟩
  have e3 : ∀ᶠ t in F, ∀ u ∈ D.nearList, (u = 1 ∨ ρ' t u ≠ 1) ∧
      ∀ v ∈ D.nearList, u * v ∈ D.nearList ∨
        (Q t ^ 2 + (Q t ^ 2)⁻¹) / 2 < cosh (dist (ρ' t (u * v) x) x) := by
    refine (eventually_all_finset _).2 fun u hu => .and ?_ ((eventually_all_finset _).2 fun v hv =>
      (hs.mul_mem u hu v hv).elim (fun h => (hev htwice (hd _) h).mono fun _ => Or.inr)
        fun h => .of_forall fun _ => .inl h)
    rcases em (ρ u = 1) with h | h
    · exact .of_forall fun _ => .inl (hs.eq_one_of_map_eq_one u hu h)
    obtain ⟨y, hy⟩ : ∃ y, ρ u y ≠ y := by
      by_contra hcon
      push Not at hcon
      exact h (IsometryEquiv.ext hcon)
    have hne : linearRep (ρ u) (hyperboloid y) ≠ hyperboloid y := fun he' => hy
      (isModel_coord.injective (congrArg Prod.snd ((linearRep_hyperboloid (ρ u) y).symm.trans he')))
    exact ((hρ u (hyperboloid y)).eventually_ne hne).mono fun t ht =>
      .inr fun h1 => ht (by rw [h1, map_one, one_apply_eq_self])
  have e4 : ∀ᶠ t in F, ∀ j, ∀ f ∈ D.cuspList j, (∀ u ∈ D.nearList,
      (∃ f' ∈ D.cuspList j, (u * f)⁻¹ * f' ∈ D.stab j) ∨
        (Q t ^ 2 + (Q t ^ 2)⁻¹) / 2 < cosh (dist (ρ' t u x) x) ∨
          Q t < level x (linearRep (ρ' t (u * f)) (n t j))) ∧
      (∀ f' ∈ D.cuspList j, ∀ s ∈ D.stabList j, ∀ k ∈ Finset.Icc (-(D.bound j : ℤ)) (D.bound j),
        ∀ l ∈ Finset.Icc (-(D.bound j : ℤ)) (D.bound j),
          f * (D.fstGen j ^ k * D.sndGen j ^ l * s) * f'⁻¹ ∈ D.nearList ∨
            (Q t ^ 2 + (Q t ^ 2)⁻¹) / 2 <
              cosh (dist (ρ' t (f * (D.fstGen j ^ k * D.sndGen j ^ l * s) * f'⁻¹) x) x)) ∧
      ∀ i, ∀ f' ∈ D.cuspList i, (j = i ∧ f⁻¹ * f' ∈ D.stab j) ∨
        2 < lorentzProd (linearRep (ρ' t f) (n t j)) (linearRep (ρ' t f') (n t i)) := by
    refine eventually_all.2 fun j => (eventually_all_finset _).2 fun f hf => ?_
    refine ((eventually_all_finset _).2 fun u hu => ?_).and (((eventually_all_finset _).2
      fun f' hf' => (eventually_all_finset _).2 fun s hss => (eventually_all_finset _).2
        fun k hk => (eventually_all_finset _).2 fun l hl => ?_).and
          (eventually_all.2 fun i => (eventually_all_finset _).2 fun f' hf' => ?_))
    · rcases hs.mul_coset_mem j u hu f hf with h | h | h
      exacts [(hev htwice (hd u) h).mono fun _ h => .inr (.inl h),
        (hev hQ (hlevg j _) h).mono fun _ h => .inr (.inr h), .of_forall fun _ => .inl h]
    · rw [Finset.mem_Icc, ← abs_le] at hk hl
      rcases hs.mul_inv_mem j f hf f' hf' s hss k l hk hl with h | h
      exacts [(hev htwice (hd _) h).mono fun _ => Or.inr, .of_forall fun _ => .inl h]
    · rcases hs.eq_or_apart j i f hf f' hf' with h | h
      exacts [((hP (hnull j f) (hnull i f')).eventually_const_lt h).mono fun _ => Or.inr,
        .of_forall fun _ => .inl h]
  have e5 : ∀ᶠ t in F, ∀ w ∈ D.coverList,
      (w ∈ D.nearList ∨ (Q t ^ 2 + (Q t ^ 2)⁻¹) / 2 < cosh (dist (ρ' t w x) x)) ∧
      ∀ j, (∃ f ∈ D.cuspList j, (w⁻¹)⁻¹ * f ∈ D.stab j) ∨ Q t < level (ρ' t w x) (n t j) :=
    (eventually_all_finset _).2 fun w hw => .and ((hs.coverList_ball w hw).elim
      (fun h => (hev htwice (hd w) h).mono fun _ => Or.inr) fun h => .of_forall fun _ => .inl h)
      (eventually_all.2 fun j => (hs.coverList_cusp w hw j).elim
        (fun h => (hev hQ (hlev' j w) h).mono fun _ => Or.inr) fun h => .of_forall fun _ => .inl h)
  have e6 : ∀ᶠ t in F, ∀ i, ∀ f ∈ D.coverCusps i,
      ((∃ f' ∈ D.cuspList i, f⁻¹ * f' ∈ D.stab i) ∨
        Q t < level x (linearRep (ρ' t f) (n t i))) ∧
      ∀ j, (i = j ∧ f ∈ D.stab i) ∨ 2 < lorentzProd (linearRep (ρ' t f) (n t i)) (n t j) :=
    eventually_all.2 fun i => (eventually_all_finset _).2 fun f hf => .and
      ((hs.coverCusps_ball i f hf).elim (fun h => (hev hQ (hlevg i f) h).mono fun _ => Or.inr)
        fun h => .of_forall fun _ => .inl h)
      (eventually_all.2 fun j => (hs.coverCusps_cusp i f hf j).elim
        (fun h => .of_forall fun _ => .inl (by
          obtain ⟨h₁, h₂⟩ := hs.isCertificate.eq_of_orthogonal (i := j) (j := i) (g := f)
            (by rw [h]; exact (hfut j).1)
          exact ⟨h₁.symm, h₂⟩))
        fun h => ((hP (hnull i f) (hn j)).eventually_const_lt h).mono fun _ => Or.inr)
  have e7 : ∀ᶠ t in F, ∀ u ∈ D.nearList, cosh (dist (ρ u x) x) < D.twiceCosh →
      cosh (dist (ρ' t u x) x) < (Q t ^ 2 + (Q t ^ 2)⁻¹) / 2 :=
    (eventually_all_finset _).2 fun u _ => by
      by_cases h : cosh (dist (ρ u x) x) < D.twiceCosh
      exacts [(hev (hd u) htwice h).mono fun _ ht _ => ht, .of_forall fun _ h' => absurd h' h]
  have hcubes := hs.cubes
  set K₀ := (Finset.univ : Finset (Fin 3)).pi fun _ => Finset.Ico (-(N : ℤ)) N
  have e8 : ∀ᶠ t in F, 2 * C t * time (coord x) < ((m + 1 : ℕ) : ℝ)⁻¹ * N ∧
      ∀ g ∈ K₀, ∀ k : Fin 3 → ℤ, k = (fun i => g i (Finset.mem_univ i)) →
        C t + 4 * ((m + 1 : ℕ) : ℝ)⁻¹ * time (coord x) <
            lorentzProd (lift (cubeCorner ((m + 1 : ℕ) : ℝ)⁻¹ k 0)) (hyperboloid x) ∨
          (∃ w ∈ D.coverList, ∀ e, lorentzProd (lift (cubeCorner ((m + 1 : ℕ) : ℝ)⁻¹ k e))
            (hyperboloid (ρ' t w x)) < (Q t / q t + q t / Q t) / 2) ∨
          ∃ j, ∃ f ∈ D.coverCusps j, ∀ e,
            q t * lorentzProd (lift (cubeCorner ((m + 1 : ℕ) : ℝ)⁻¹ k e))
              (linearRep (ρ' t f) (n t j)) < 1 := by
    refine (hev ((hC.const_mul 2).mul_const _) tendsto_const_nhds hs.grid_large).and
      ((eventually_all_finset _).2 fun g hg => ?_)
    have hk : ∀ i, -(N : ℤ) ≤ g i (Finset.mem_univ i) ∧ g i (Finset.mem_univ i) < N := fun i =>
      Finset.mem_Ico.1 (Finset.mem_pi.1 hg i (Finset.mem_univ i))
    rcases hcubes _ hk with h | ⟨w, hw, h⟩ | ⟨j, f, hf, h⟩
    · refine (hev (hC.add_const _) tendsto_const_nhds h).mono fun t ht k hk => ?_
      subst hk
      exact .inl ht
    · have hq0 : D.room ≠ 0 := (zero_lt_one.trans hs.one_lt_room).ne'
      have hQ0 : D.bigRadius ≠ 0 := (zero_lt_one.trans hs.one_lt_bigRadius).ne'
      refine (eventually_all.2 fun e => hev (hP tendsto_const_nhds (hpt w))
        (((hQ.div hq hq0).add (hq.div hQ hQ0)).div_const 2) (h e)).mono fun t ht k hk => ?_
      subst hk
      exact .inr (.inl ⟨w, hw, ht⟩)
    · refine (eventually_all.2 fun e => (hq.mul (hP tendsto_const_nhds
        (hnull j f))).eventually_lt_const (h e)).mono fun t ht k hk => ?_
      subst hk
      exact .inr (.inr ⟨j, f, hf, ht⟩)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with t h1 h2 h3 h4 h5 h6 h7 h8 he
  exact
    { one_lt_bigRadius := h1.1
      one_lt_room := h1.2.1
      room_lt := h1.2.2.1
      ball_lt := h1.2.2.2
      isFutureNull := fun j => ⟨he.null_self j, (h2 j).1⟩
      fstVec_perp := he.fstVec_perp
      sndVec_perp := he.sndVec_perp
      gram_pos := fun j => (h2 j).2.1
      isTranslation_fst := he.isTranslation_fst
      isTranslation_snd := he.isTranslation_snd
      fstGen_mem := hs.fstGen_mem
      stabList_fix := he.stabList_fix
      stab_eq := hs.stab_eq
      one_mem := hs.one_mem
      inv_mem := hs.inv_mem
      mul_mem := fun u hu v hv => ((h3 u hu).2 v hv).symm
      mul_coset_mem := fun j u hu f hf => or_assoc.1 ((h4 j f hf).1 u hu).symm
      mul_inv_mem := fun j f hf f' hf' s hss k l hk hl => ((h4 j f hf).2.1 f' hf' s hss k
        (Finset.mem_Icc.2 (abs_le.1 hk)) l (Finset.mem_Icc.2 (abs_le.1 hl))).symm
      bound_lt := fun j => (h2 j).2.2.2.1
      eq_or_apart := fun i j f hf f' hf' => ((h4 i f hf).2.2 j f' hf').symm
      grid_large := h8.1
      cubes := fun k hk => h8.2 (fun i _ => k i)
        (Finset.mem_pi.2 fun i _ => Finset.mem_Ico.2 (hk i)) k rfl
      band_lt := fun j => (h2 j).2.2.1
      coverList_ball := fun w hw => (h5 w hw).1.symm
      coverList_cusp := fun w hw j => ((h5 w hw).2 j).symm
      coverCusps_ball := fun i f hf => (h6 i f hf).1.symm
      coverCusps_cusp := fun i f hf j => ((h6 i f hf).2 j).imp_left fun h => by
        obtain ⟨rfl, hmem⟩ := h
        exact he.linearRep_null hmem
      exists_coset := fun j => (h2 j).2.2.2.2
      closure_eq_top := top_le_iff.1 (hs.closure_eq_top ▸
        Subgroup.closure_mono fun u hu => ⟨hu.1, h7 u hu.1 hu.2⟩)
      eq_one_of_map_eq_one := fun u hu h => (h3 u hu).1.resolve_right fun h' => h' h }

end LatticeData

end LowDimensionalTopology
