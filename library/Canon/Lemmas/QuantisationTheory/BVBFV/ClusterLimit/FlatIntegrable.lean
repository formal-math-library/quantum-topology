/-
Flat clusters on base vectors and a frame of the positions are integrable.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.LoopVanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Negligible

/-!
# Integrability of flat clusters

Let the factors of a product be forms in base, relative positions and width which are bounded on
velocities respecting the scales and homogeneous in positions and width.  Then for almost every
base point the product at width one, evaluated on base vectors followed by a frame of the
positions, is integrable in the positions.  For base vectors in a basis this follows from the
bound uniform in the width, applied to the product completed by the coordinates of the other
basis vectors of the base.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_integrable_flatCluster`
-/

open MeasureTheory Module Filter Set Metric Function BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- A product of factors with measurable values has measurable values. -/
theorem aestronglyMeasurable_wedgeValue {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {μ : Measure X} {ι : Type*} (L : List ι) (q : ι → ℕ)
    (a : X → ∀ i, V [⋀^Fin (q i)]→L[ℝ] ℝ)
    (ha : ∀ i ∈ L, ∀ u, AEStronglyMeasurable (fun x => a x i u) μ) {N : ℕ} (w : Fin N → V) :
    AEStronglyMeasurable
      (fun x => wedgeValue (L.map fun i => (⟨q i, a x i⟩ : HomForm V)) w) μ := by
  induction L generalizing N with
  | nil => simp only [List.map_nil]; exact aestronglyMeasurable_const
  | cons i L ih =>
    simp only [List.map_cons]
    by_cases hN : q i + (L.map q).sum = N
    · have hterm : ∀ σ : Equiv.Perm (Fin (q i + (L.map q).sum)), AEStronglyMeasurable (fun x =>
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (a x i (w ∘ Fin.cast hN ∘ σ ∘ Fin.castAdd (L.map q).sum) *
            wedgeValue (L.map fun j => (⟨q j, a x j⟩ : HomForm V))
              (w ∘ Fin.cast hN ∘ σ ∘ Fin.natAdd (q i)))) μ := fun σ =>
        aestronglyMeasurable_const.mul ((ha i (List.mem_cons_self ..) _).mul
          (ih (fun j hj => ha j (List.mem_cons_of_mem i hj)) _))
      refine ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ => hterm σ).const_mul
        (((q i).factorial : ℝ) * (L.map q).sum.factorial)⁻¹).congr
        (Eventually.of_forall fun x => ?_)
      exact (wedgeValue_cons (⟨q i, a x i⟩ : HomForm V) (L.map fun j => ⟨q j, a x j⟩)
        (degreeSum_map L q (a x)) hN w).symm
    · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr (Eventually.of_forall fun x => ?_)
      refine (wedgeValue_of_degree_ne _ ?_ w).symm
      rw [degreeSum, degreeSum_map]
      exact hN

variable {n d : ℕ} {J K : Type*} [Fintype J] [Fintype K] {W Y : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] {H : J → W × Y →L[ℝ] ℝ} {D : K → W × Y →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}

/-- **Flat clusters are integrable.**  The constant `C` fixes the velocities on which the factors
have to be bounded. -/
theorem exists_integrable_flatCluster (μ : Measure W) [μ.IsAddHaarMeasure] (ν : Measure Y)
    [ν.IsAddHaarMeasure] (b : Basis (Fin d) ℝ Y) (hH : ∀ j, H j ≠ 0) (hD : ∀ a, D a ≠ 0) :
    ∃ C, ∀ (S : Set W), IsCompact S → ∀ {ι : Type} (L : List ι) (q : ι → ℕ)
      (a : (W × Y) × ℝ → ∀ i, ((W × Y) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) (R : ℝ), 0 ≤ R →
      (∀ w ∈ S, ∀ y ∈ closedBall (0 : Y) 1, ∀ σ ∈ Ioc (0 : ℝ) 1,
        ∀ i ∈ L, ∀ u : Fin (q i) → (W × Y) × ℝ, (∀ l, IsSeamTame H D C (w, y) σ (u l)) →
          |a ((w, y), σ) i u| ≤ R) →
      (∀ w ∈ S, ∀ (y : Y) (c σ : ℝ), 0 < c → 0 < σ → ∀ i ∈ L, ∀ u : Fin (q i) → (W × Y) × ℝ,
        a ((w, c • y), c * σ) i (fun l => (((u l).1.1, c • (u l).1.2), c * (u l).2)) =
          a ((w, y), σ) i u) →
      (∀ i ∈ L, ∀ u : Fin (q i) → (W × Y) × ℝ,
        AEStronglyMeasurable (fun z => a (z, 1) i u) ((μ.restrict S).prod ν)) →
      ∀ᵐ w ∂μ.restrict S, ∀ (m : ℕ) (c : Fin m → W), Integrable (fun y => wedgeValue
        (L.map fun i => (⟨q i, a ((w, y), 1) i⟩ : HomForm ((W × Y) × ℝ)))
        (Fin.append (fun k => ((c k, 0), 0)) fun j => ((0, b j), 0))) ν := by
  classical
  set bW := Module.finBasis ℝ W
  set e : Basis (Fin (finrank ℝ W + d)) ℝ (W × Y) := (bW.prod b).reindex finSumFinEquiv
  obtain ⟨C, g, -, hgS, hbound⟩ := exists_seamScaleBound H D (μ.prod ν) e
  refine ⟨C, fun S hS ι L q a R hR hR' hhom hmeas => ?_⟩
  set m₀ := (L.map q).sum - d
  let fr : (Fin m₀ → Fin (finrank ℝ W)) → Fin (m₀ + d) → W × Y := fun r =>
    Fin.append (fun k => (bW (r k), 0)) fun j => (0, b j)
  let Φ : (Fin m₀ → Fin (finrank ℝ W)) → W × Y → ℝ := fun r z => wedgeValue
    (L.map fun i => (⟨q i, a (z, 1) i⟩ : HomForm ((W × Y) × ℝ))) fun k => (fr r k, 0)
  -- the flat product on base vectors of the basis is integrable in base and positions
  have key : ∀ r, (L.map q).sum = m₀ + d → Integrable (Φ r) ((μ.restrict S).prod ν) := by
    intro r hsum
    by_cases hr : Injective r
    swap
    · refine (integrable_zero _ _ _).congr (Eventually.of_forall fun z => ?_)
      obtain ⟨i, j, hij, hne⟩ : ∃ i j, r i = r j ∧ i ≠ j := by
        simpa [Injective] using hr
      obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
        (L.map fun i => (⟨q i, a (z, 1) i⟩ : HomForm ((W × Y) × ℝ))) (m₀ + d)
      show (0 : ℝ) = Φ r z
      simp only [Φ, ← hΩ]
      exact (Ω.map_eq_zero_of_eq _ (i := Fin.castAdd d i) (j := Fin.castAdd d j)
        (by simp [fr, hij]) (by simpa [Fin.ext_iff] using hne)).symm
    -- the coordinates of the other basis vectors complete the product
    let T : Finset (Fin (finrank ℝ W)) := (Finset.univ.image r)ᶜ
    have hT : T.card + (m₀ + d) = finrank ℝ W + d := by
      have h1 := Fintype.card_le_of_injective r hr
      simp only [T, Finset.card_compl, Finset.card_image_of_injective _ hr, Finset.card_univ,
        Fintype.card_fin] at h1 ⊢
      omega
    let k : Fin T.card → Fin (finrank ℝ W) := fun j => T.equivFin.symm j
    have hk : Injective k := Subtype.val_injective.comp T.equivFin.symm.injective
    have hkr : ∀ j l, r l ≠ k j := fun j l h =>
      Finset.mem_compl.1 (T.equivFin.symm j).2 (Finset.mem_image.2 ⟨l, Finset.mem_univ _, h⟩)
    let π : (W × Y) × ℝ →L[ℝ] (Fin T.card → ℝ) := ContinuousLinearMap.pi fun j =>
      ((bW.coord (k j)).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ W Y)).comp
        (ContinuousLinearMap.fst ℝ (W × Y) ℝ)
    let q' : Option ι → ℕ := fun o => o.elim T.card q
    let a' : (W × Y) × ℝ → ∀ o, ((W × Y) × ℝ) [⋀^Fin (q' o)]→L[ℝ] ℝ := fun p o =>
      match o with
      | none => coordinateDet π
      | some i => a p i
    set R' := R + ‖coordinateDet π‖ * |C| ^ T.card
    obtain ⟨B, hB0, hB⟩ := exists_wedgeValue_bound (V := (W × Y) × ℝ)
      (none :: L.map some) q' R' (by positivity) (finrank ℝ W + d)
    let v : Fin T.card → (W × Y) × ℝ := fun j => ((bW (k j), 0), 0)
    let f : Fin (finrank ℝ W + d) → W × Y :=
      Fin.append (fun j => ((bW (k j), 0) : W × Y)) (fr r) ∘ Fin.cast hT.symm
    have hcompl : ∀ p, wedgeValue (L.map fun i => (⟨q i, a p i⟩ : HomForm ((W × Y) × ℝ)))
        (fun l => ((fr r l, 0) : (W × Y) × ℝ)) =
        wedgeValue ((none :: L.map some).map fun o =>
          (⟨q' o, a' p o⟩ : HomForm ((W × Y) × ℝ))) fun l => (f l, 0) := fun p => by
      have hv : (fun l => ((f l, 0) : (W × Y) × ℝ)) =
          Fin.append v (fun l => (fr r l, 0)) ∘ Fin.cast hT.symm := funext fun l => by
        simp only [f, comp_apply]
        generalize Fin.cast hT.symm l = l'
        refine Fin.addCases (fun i => ?_) (fun i => ?_) l' <;> simp [v]
      rw [hv, ← wedgeValue_congr_cast _ hT.symm, List.map_cons, List.map_map]
      refine (wedgeValue_detForm_cons π ?_ v _ (fun i => ?_) fun l => ?_).symm
      · exact (degreeSum_map L q (a p)).trans hsum
      · funext j
        simp [π, v, Pi.single_apply, hk.eq_iff, eq_comm, Finsupp.single_apply]
      · funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) l
        · simp [π, fr, hkr j i]
        · simp [π, fr]
    have hmeasS : (μ.restrict S).prod ν = (μ.prod ν).restrict (S ×ˢ univ) :=
      Measure.restrict_prod_eq_prod_univ S
    obtain ⟨C', hC'⟩ := hgS _ (hS.isBounded.prod (isBounded_closedBall (x := (0 : Y)) (r := 1)))
    refine integrable_of_scaled_bound (g := fun h z => |e.det f| * B * g h z)
      (C := |e.det f| * B * C') (fun σ hσ => ?_)
      (aestronglyMeasurable_wedgeValue L q (fun z => a (z, 1)) hmeas _) fun σ hσ => ?_
    · have hset : unitTube ∩ S ×ˢ univ = S ×ˢ closedBall (0 : Y) 1 := by
        ext z
        simp [unitTube, and_comm]
      rw [IntegrableOn, hmeasS, Measure.restrict_restrict measurableSet_unitTube, hset]
      refine ⟨(hC' σ hσ).1.const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC' σ hσ).2 (by positivity)
    rw [hmeasS]
    filter_upwards [ae_restrict_mem (hS.measurableSet.prod MeasurableSet.univ),
      ae_restrict_of_ae (ae_scales_ne_zero (μ.prod ν) hH hD)] with ⟨w, y⟩ hwS hne hz
    obtain ⟨hw, -⟩ := hwS
    obtain ⟨hHz, hDz⟩ := hne
    have hy : y ∈ closedBall (0 : Y) 1 := hz.2
    obtain ⟨ω, hω⟩ := exists_alternatingMap_eq_wedgeValue
      ((none :: L.map some).map fun o =>
        (⟨q' o, a' ((w, y), σ) o⟩ : HomForm ((W × Y) × ℝ))) (finrank ℝ W + d)
    have hωe : |ω fun l => (e l, 0)| ≤ B * g σ (w, y) :=
      (hbound σ hσ (w, y) hHz hDz).2 ω B hB0 fun u hu => by
        rw [hω]
        refine hB {x | IsSeamTame H D C (w, y) σ x} _ ?_ u hu
        rintro (_ | i) ho u' hu'
        · refine le_trans ?_ (le_add_of_nonneg_left hR)
          refine ((coordinateDet π).le_opNorm u').trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (Finset.prod_le_prod (fun j _ => norm_nonneg _)
            (g := fun _ => |C|) fun j _ => ?_).trans_eq (by simp)
          exact (max_le (hu' j).1 (hu' j).2.1).trans (le_abs_self C)
        · exact (hR' w hw y hy σ hσ i (by simpa using ho) u' hu').trans
            (le_add_of_nonneg_right (by positivity))
    have hscale : (σ ^ finrank ℝ Y)⁻¹ * Φ r (w, σ⁻¹ • y) = wedgeValue
        (L.map fun i => (⟨q i, a ((w, y), σ) i⟩ : HomForm ((W × Y) × ℝ)))
        fun l => ((fr r l, 0) : (W × Y) × ℝ) := by
      have h1 := wedgeValue_map_congr L q (a ((w, σ⁻¹ • y), 1)) (a ((w, y), σ))
        (fun x : (W × Y) × ℝ => (((x.1.1, σ⁻¹ • x.1.2), σ⁻¹ * x.2) : (W × Y) × ℝ)) id
        (fun i hi u => by
          have h2 := hhom w hw y σ⁻¹ σ (inv_pos.2 hσ.1) hσ.1 i hi u
          rwa [inv_mul_cancel₀ hσ.1.ne'] at h2) (fun l => ((fr r l, 0) : (W × Y) × ℝ))
      simp only [CompTriple.comp_eq] at h1
      obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
        (L.map fun i => (⟨q i, a ((w, σ⁻¹ • y), 1) i⟩ : HomForm ((W × Y) × ℝ))) (m₀ + d)
      rw [← h1]
      simp only [Φ, ← hΩ, comp_def]
      rw [show (fun l => ((((fr r l).1, σ⁻¹ • (fr r l).2), σ⁻¹ * 0) : (W × Y) × ℝ)) =
          fun l => Fin.append (fun _ : Fin m₀ => (1 : ℝ)) (fun _ : Fin d => σ⁻¹) l •
            ((fr r l, 0) : (W × Y) × ℝ) from funext fun l => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp [fr],
        AlternatingMap.map_smul_univ, Fin.prod_univ_add, smul_eq_mul]
      simp [finrank_eq_card_basis b]
    rw [hscale, hcompl, ← hω]
    show |(ω.compLinearMap (LinearMap.inl ℝ (W × Y) ℝ)) f| ≤ _
    rw [(ω.compLinearMap (LinearMap.inl ℝ (W × Y) ℝ)).eq_smul_basis_det e,
      AlternatingMap.smul_apply, smul_eq_mul, abs_mul, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hωe (abs_nonneg _)
  -- Fubini, and expansion of base vectors in the basis
  by_cases hsum : (L.map q).sum = m₀ + d
  swap
  · refine Eventually.of_forall fun w m c => (integrable_zero _ _ _).congr
      (Eventually.of_forall fun y => (wedgeValue_of_degree_ne _ ?_ _).symm)
    rw [degreeSum_map]
    omega
  filter_upwards [ae_all_iff.2 fun r => (key r hsum).prod_right_ae] with w hw m c
  by_cases hm : (L.map q).sum = m + d
  swap
  · refine (integrable_zero _ _ _).congr
      (Eventually.of_forall fun y => (wedgeValue_of_degree_ne _ ?_ _).symm)
    rwa [degreeSum_map]
  obtain rfl : m = m₀ := by omega
  choose Ω hΩ using fun y => exists_alternatingMap_eq_wedgeValue
    (L.map fun i => (⟨q i, a ((w, y), 1) i⟩ : HomForm ((W × Y) × ℝ))) (m₀ + d)
  let F : Y → MultilinearMap ℝ (fun _ : Fin m₀ => W) ℝ := fun y =>
    motionPart ((Ω y).compLinearMap (LinearMap.inl ℝ (W × Y) ℝ)) b
  have hF : ∀ y c', F y c' = wedgeValue
      (L.map fun i => (⟨q i, a ((w, y), 1) i⟩ : HomForm ((W × Y) × ℝ)))
      (Fin.append (fun k => ((c' k, 0), 0)) fun j => ((0, b j), 0)) := fun y c' => by
    refine (hΩ y _).trans (congrArg _ (funext fun l => ?_))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp
  refine Integrable.congr ?_ (Eventually.of_forall fun y => hF y c)
  have hexp : ∀ y, F y c = ∑ r : Fin m₀ → Fin (finrank ℝ W),
      (∏ l, bW.repr (c l) (r l)) * Φ r (w, y) := fun y => by
    conv_lhs => rw [show c = fun l => ∑ i, bW.repr (c l) i • bW i from
      funext fun l => (bW.sum_repr (c l)).symm, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, hF]
    congr 2
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp [fr]
  simp only [hexp]
  exact integrable_finsetSum _ fun r _ => (hw r).const_mul _

end QuantisationTheory.BVBFV.ClusterLimit

end
