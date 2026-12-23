import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence.Domination
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence.Term
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence.WordPartner
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionLimit
import Canon.Other.Proofs.Knot.KnotType

/-!
# Convergence of the Kontsevich integral

On the simplex of levels the integrand is a sum over words in pairs of arcs. In a word of non-zero
class each singularity of order one has a nearer level, so the product of the rates is dominated
by a product of one integrable function of each level, uniformly along a compact family with one
critical mesh. Hence the preliminary integral of every Morse link converges absolutely.

## Main results

* `Canon.Kontsevich.exists_prod_rate_bound`: the uniform majorant.
* `Canon.Kontsevich.IsMorseCurves.exists_hasIntegral`: convergence.
* `Canon.Kontsevich.IsMorseCurves.integrableOn_absWeight`: absolute convergence of the weights.
* `Canon.Link.exists_isKontsevichIntegral`, `Canon.Knot.exists_isKontsevichIntegral`.
-/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace Canon

open FiniteType

namespace Kontsevich

variable {n m : ℕ} {M : Mesh n} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- No level of the simplex is the height of a marked parameter. -/
lemma IsCriticalMesh.ne_value (h : IsCriticalMesh M γ) {t : ℝ} (ht : t ∈ levels γ) (q : M.Arc) :
    t ≠ M.value γ q := fun e =>
  ht.2 (q.1, M.start q) e.symm ((h.critical q.1 _
    ⟨M.zero_le_start q, (M.start_lt_stop q).le.trans (M.stop_le_one q)⟩).2 ⟨_, rfl⟩)

variable {X : Type*} [TopologicalSpace X] {G : X → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {K : Set X}

/-- Along a compact family with one critical mesh the products of the rates in the words of
non-zero class are bounded by one multiple of the product of integrable singularities at the
critical values. -/
theorem exists_prod_rate_bound (hG : IsC2Family G) (hK : IsCompact K)
    (hM : ∀ x ∈ K, IsCriticalMesh M (G x)) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ t ∈ simplex (G x) m, ∀ c : Fin m → M.Pair,
      M.wordClass (M.GoesUp (G x)) c ≠ 0 →
        ∏ j, ‖M.pairRate (G x) (c j) (t j)‖ ≤
          C * ∏ j, (1 + ∑ q : M.Arc, |t j - M.value (G x) q| ^ (-majorantExponent m)) := by
  classical
  obtain ⟨C, hC, hrate⟩ := exists_pairRate_bound hG hK hM
  obtain ⟨g, hg, hgap⟩ := exists_value_gap hG hK hM
  obtain ⟨B, hB, hdom⟩ := exists_prod_le_of_partner M.Arc m hC hg
  refine ⟨B, hB, fun x hx t ht c hc => ?_⟩
  by_cases htc : ∀ j, t j ∈ M.pairLevels (G x) (c j)
  · refine hdom (fun q => M.value (G x) q) t _ (fun j => M.shared (c j))
      (fun q k => M.Meets q (c k).1.1 ∨ M.Meets q (c k).1.2)
      (fun j q => (hM x hx).ne_value (ht.2 j) q)
      (fun j => ⟨norm_nonneg _, hrate x hx (c j) (t j)⟩)
      (fun j q hq => (hM x hx).exists_nearer hc ht.1 htc hq) fun k q q' hk hq' hne => ?_
    have hq'2 : M.Meets q' (c k).1.1 ∧ M.Meets q' (c k).1.2 := by
      simpa [Mesh.shared] using hq'
    have hends : ∀ b, M.Meets q b → M.Meets q' b →
        g ≤ |M.value (G x) q - M.value (G x) q'| := by
      rintro b (rfl | rfl) (rfl | rfl)
      · exact absurd rfl hne
      · exact hgap x hx _
      · rw [abs_sub_comm]; exact hgap x hx _
      · exact absurd rfl hne
    exact hk.elim (fun h => hends _ h hq'2.1) fun h => hends _ h hq'2.2
  · obtain ⟨j, hj⟩ := not_forall.1 htc
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [Mesh.pairRate, indicator_of_notMem hj, norm_zero])]
    exact mul_nonneg hB (Finset.prod_nonneg fun j _ => add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))

/-- The heights of closed curves are bounded. -/
lemma exists_simplex_subset_box (hs : ∀ i, Continuous (γ i)) (hp : ∀ i, Periodic (γ i) 1) (m : ℕ) :
    ∃ L R : ℝ, simplex γ m ⊆ pi univ fun _ => Icc L R := by
  have hb : BddAbove (⋃ i, range (height ∘ γ i)) ∧ BddBelow (⋃ i, range (height ∘ γ i)) := by
    have hc : IsCompact (⋃ i, range (height ∘ γ i)) := isCompact_iUnion fun i =>
      Periodic.compact_of_continuous ((hp i).comp height) one_ne_zero
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hs i))
    exact ⟨hc.bddAbove, hc.bddBelow⟩
  obtain ⟨⟨R, hR⟩, L, hL⟩ := hb
  refine ⟨L, R, fun t ht j _ => ?_⟩
  obtain ⟨a, ha⟩ := (ht.2 j).1
  have hmem : t j ∈ ⋃ i, range (height ∘ γ i) := mem_iUnion.2 ⟨a.1, a.2, ha⟩
  exact ⟨hL hmem, hR hmem⟩

namespace IsCriticalMesh

/-- A critical value is the height at a marked parameter. -/
lemma exists_value_eq (h : IsCriticalMesh M γ) {a : Fin n × ℝ} (ha : heightSpeed γ a = 0) :
    ∃ q : M.Arc, M.value γ q = heightAt γ a := by
  obtain ⟨i, x⟩ := a
  have hs : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hd : deriv (height ∘ γ i) (Int.fract x) = 0 := by
    have := (periodic_deriv ((h.periodic i).comp height)).sub_int_mul_eq (x := x) ⌊x⌋
    rw [mul_one] at this
    exact this.trans ha
  obtain ⟨k, hk⟩ := (h.critical i _ (Ico_subset_Icc_self hs)).1 hd
  have hkl : k ≠ Fin.last _ := fun e => by
    rw [e, M.point_last] at hk
    exact hs.2.ne hk.symm
  refine ⟨⟨i, k.castPred hkl⟩, ?_⟩
  show height (γ i (M.point i (k.castPred hkl).castSucc)) = height (γ i x)
  rw [Fin.castSucc_castPred, hk]
  exact congrArg height (comp_fract h.periodic i x)

/-- A level inside the heights of some arc is regular unless it is the value of a marked
parameter. -/
lemma mem_levels (h : IsCriticalMesh M γ) {t : ℝ} {b : M.Arc}
    (hb : t ∈ Ioo (M.bottom γ b) (M.top γ b)) (hne : ∀ q, t ≠ M.value γ q) : t ∈ levels γ := by
  refine ⟨⟨M.arcPoint γ b t, (h.arcParam_mem (Ioo_subset_Icc_self hb)).2⟩, fun a ha h0 => ?_⟩
  obtain ⟨q, hq⟩ := h.exists_value_eq h0
  exact hne q (ha ▸ hq).symm

/-- The rate of a pair of arcs is measurable. -/
lemma measurable_pairRate (h : IsCriticalMesh M γ) (p : M.Pair) :
    Measurable (M.pairRate γ p) := by
  classical
  have e : M.pairRate γ p = (M.pairLevels γ p).piecewise (M.pairRate γ p) 0 := funext fun t => by
    by_cases ht : t ∈ M.pairLevels γ p
    · rw [piecewise_eq_of_mem _ _ _ ht]
    · rw [piecewise_eq_of_notMem _ _ _ ht, Mesh.pairRate, indicator_of_notMem ht, Pi.zero_apply]
  rw [e]
  exact (h.continuousOn_pairRate p).measurable_piecewise continuousOn_const measurableSet_Ioo

/-- One curve is a family over a point. -/
lemma isC2Family (h : IsCriticalMesh M γ) : IsC2Family fun _ : Unit => γ := by
  have hd : ∀ i, Continuous (deriv (γ i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (h.smooth i)).2.continuous
  have hd2 : ∀ i, Continuous (deriv (deriv (height ∘ γ i))) := fun i =>
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 (h.contDiff_height i)).2).2.continuous
  exact ⟨fun _ i => h.smooth i, fun _ i => h.periodic i,
    fun i => (h.smooth i).continuous.comp continuous_snd, fun i => (hd i).comp continuous_snd,
    fun i => (hd2 i).comp continuous_snd⟩

/-- The product of the rates in a word of non-zero class is integrable over the simplex. -/
theorem integrableOn_prod_pairRate (h : IsCriticalMesh M γ) {c : Fin m → M.Pair}
    (hc : M.wordClass (M.GoesUp γ) c ≠ 0) :
    IntegrableOn (fun t => ∏ j, M.pairRate γ (c j) (t j)) (simplex γ m) := by
  obtain ⟨C, -, hbd⟩ := exists_prod_rate_bound h.isC2Family isCompact_univ (M := M) (fun _ _ => h) m
  obtain ⟨L, R, hbox⟩ := exists_simplex_subset_box (fun i => (h.smooth i).continuous) h.periodic m
  refine (((integrableOn_prod_majorant (fun q => M.value γ q) (majorantExponent_lt_one m) L R m
    ).mono_set hbox).const_mul C).mono'
    (Finset.measurable_prod _ fun j _ => (h.measurable_pairRate (c j)).comp (measurable_pi_apply j)
      ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' (measurableSet_simplex h.smooth h.periodic m)]
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [norm_prod]
  exact hbd () (mem_univ _) t ht c hc

/-- Every linear functional of the integrand is integrable over the simplex. -/
theorem integrableOn_integrand (h : IsCriticalMesh M γ)
    (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    IntegrableOn (fun t => φ (integrand γ m t)) (simplex γ m) := by
  refine IntegrableOn.congr_fun (f := fun t => ∑ c : Fin m → M.Pair,
    (∏ j, M.pairRate γ (c j) (t j)) * φ (M.wordClass (M.GoesUp γ) c)) ?_
    (fun t ht => by simp [h.integrand_eq ht, map_sum]) (measurableSet_simplex h.smooth h.periodic m)
  refine integrable_finsetSum _ fun c _ => ?_
  by_cases hc : M.wordClass (M.GoesUp γ) c = 0
  · simp [hc]
  · exact (h.integrableOn_prod_pairRate hc).mul_const _

open scoped Classical in
/-- On the simplex the sum of the absolute weights of the pairings with non-zero diagram is a sum
over words. -/
theorem absWeight_eq (h : IsCriticalMesh M γ) {t : Fin m → ℝ} (ht : t ∈ simplex γ m) :
    absWeight γ m t = ∑ c ∈ Finset.univ.filter
      (fun c : Fin m → M.Pair => M.wordClass (M.GoesUp γ) c ≠ 0),
        ∏ j, ‖M.pairRate γ (c j) (t j)‖ := by
  obtain ⟨hanti, hlev⟩ := ht
  set C := Finset.univ.filter fun c : Fin m → M.Pair =>
    (∀ j, t j ∈ M.pairLevels γ (c j)) ∧ M.wordClass (M.GoesUp γ) c ≠ 0
  rw [← Finset.sum_subset (s₁ := C) (fun c hc => by simp_all [C]) fun c hc hc' => ?_]
  swap
  · have h0 := (Finset.mem_filter.1 hc).2
    obtain ⟨j, hj⟩ := not_forall.1 fun hall =>
      hc' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hall, h0⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [Mesh.pairRate, indicator_of_notMem hj, norm_zero])
  have hclass : ∀ c : Fin m → M.Pair,
      M.wordClass (M.GoesUp γ) c = 0 ↔
        ChordSpace.ofDiagram ℂ (pairingDiagram (M.wordPairing (M.GoesUp γ) c)) = 0 := fun c => by
    refine smul_eq_zero_iff_right (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero ?_ ?_) <;>
      (unfold Mesh.arcSign; split_ifs <;> simp)
  have hC : ∀ c ∈ (C : Set (Fin m → M.Pair)),
      (∀ j, t j ∈ M.pairLevels γ (c j)) ∧ M.wordClass (M.GoesUp γ) c ≠ 0 :=
    fun c hc => (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
  rw [absWeight, ← finsum_mem_coe_finset]
  refine (finsum_mem_eq_of_bijOn (t := livePairings γ t)
    (fun (c : Fin m → M.Pair) j => M.chordOf γ (c j) (t j))
    ⟨fun c hc => ⟨fun j => (h.bijOn_chordOf (hlev j)).mapsTo ((hC c hc).1 j), ?_⟩,
      fun c hc d hd he => funext fun j => (h.bijOn_chordOf (hlev j)).injOn
        ((hC c hc).1 j) ((hC d hd).1 j) (congrFun he j),
      fun P hP => ?_⟩ fun c hc => ?_).symm
  · rw [h.pairingDiagram_chordOf hanti (hC c hc).1]
    exact fun e => (hC c hc).2 ((hclass c).2 e)
  · choose c hc hcP using fun j => (h.bijOn_chordOf (hlev j)).surjOn (hP.1 j)
    refine ⟨c, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, fun e => ?_⟩),
      funext hcP⟩
    refine hP.2 ?_
    rw [show P = fun j => M.chordOf γ (c j) (t j) from (funext hcP).symm,
      h.pairingDiagram_chordOf hanti hc, (hclass c).1 e]
  · rw [pairingWeight, norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Mesh.pairRate, indicator_of_mem ((hC c hc).1 j), norm_mul, norm_mul]
    simp [downSign, apply_ite norm]

/-- The sum of the absolute weights is integrable over the simplex. -/
theorem integrableOn_absWeight (h : IsCriticalMesh M γ) (m : ℕ) :
    IntegrableOn (absWeight γ m) (simplex γ m) := by
  classical
  have hsum : IntegrableOn (fun t => ∑ c ∈ Finset.univ.filter
      (fun c : Fin m → M.Pair => M.wordClass (M.GoesUp γ) c ≠ 0),
      ∏ j, ‖M.pairRate γ (c j) (t j)‖) (simplex γ m) :=
    integrable_finsetSum _ fun c hc => by
      simpa only [norm_prod] using
        (h.integrableOn_prod_pairRate (Finset.mem_filter.1 hc).2).norm
  exact hsum.congr_fun (fun t ht => (h.absWeight_eq ht).symm)
    (measurableSet_simplex h.smooth h.periodic m)

end IsCriticalMesh

/-- The sum of the absolute weights does not depend on the parameters. -/
lemma absWeight_reparamCurves (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (φ : Fin n → CircleReparam) {t : Fin m → ℝ} (ht : Injective t) :
    absWeight (reparamCurves φ γ) m t = absWeight γ m t := by
  refine finsum_mem_eq_of_bijOn (oldChord φ ∘ ·)
    ⟨fun P hP => ⟨fun j => oldChord_mem hp (hP.1 j), ?_⟩,
      fun P hP Q hQ h => funext fun j => (bijOn_oldChord hp (t j)).injOn (hP.1 j) (hQ.1 j)
        (congrFun h j), fun Q hQ => ?_⟩ fun P hP => ?_
  · rw [pairingDiagram_reparamCurves hp ht hP.1]
    exact hP.2
  · choose P hP hPQ using fun j => (bijOn_oldChord (φ := φ) hp (t j)).surjOn (hQ.1 j)
    refine ⟨P, ⟨hP, ?_⟩, funext hPQ⟩
    rw [← pairingDiagram_reparamCurves hp ht hP, show oldChord φ ∘ P = Q from funext hPQ]
    exact hQ.2
  · rw [pairingWeight_reparamCurves hγ hp]

/-- The Kontsevich integral of the curves of a Morse link converges absolutely: the sum of the
absolute weights of the pairings with non-zero diagram is integrable. -/
theorem IsMorseCurves.integrableOn_absWeight (h : IsMorseCurves γ) (m : ℕ) :
    IntegrableOn (absWeight γ m) (simplex γ m) := by
  obtain ⟨φ, M, hM⟩ := exists_isCriticalMesh_reparam h
  have hS : simplex (reparamCurves φ γ) m = simplex γ m := by
    simp [simplex, levels_reparamCurves h.smooth h.periodic]
  exact (hS ▸ hM.integrableOn_absWeight m).congr_fun
    (fun t ht => absWeight_reparamCurves h.smooth h.periodic φ ht.1.injective)
    (measurableSet_simplex h.smooth h.periodic m)

/-- The preliminary integral of the curves of a Morse link converges. -/
theorem IsMorseCurves.exists_hasIntegral (h : IsMorseCurves γ) : ∃ Z, HasIntegral γ Z := by
  obtain ⟨φ, M, hM⟩ := exists_isCriticalMesh_reparam h
  suffices key : ∀ m, ∃ x, HasTerm γ m x from ⟨_, fun m => (key m).choose_spec⟩
  intro m
  refine exists_hasTerm γ fun ψ => ?_
  have hS : simplex (reparamCurves φ γ) m = simplex γ m := by
    simp [simplex, levels_reparamCurves h.smooth h.periodic]
  exact (hS ▸ hM.integrableOn_integrand ψ).congr_fun
    (fun t ht => by simp [integrand_reparamCurves h.smooth h.periodic ht.1.injective])
    (measurableSet_simplex h.smooth h.periodic m)

end Kontsevich

open Kontsevich

/-- Every Morse link has a preliminary Kontsevich integral. -/
theorem Link.exists_isKontsevichIntegral {L : Link} (hL : L.IsMorse) :
    ∃ Z, L.IsKontsevichIntegral Z := by
  obtain ⟨Z, hZ⟩ := (isMorseCurves_curve hL).exists_hasIntegral
  exact ⟨Z, hL, hZ⟩

/-- Every Morse knot has a preliminary Kontsevich integral. -/
theorem Knot.exists_isKontsevichIntegral {K : Knot} (hK : K.1.IsMorse) :
    ∃ Z, K.IsKontsevichIntegral Z := by
  have h : IsMorseCurves fun _ : Fin 1 => K.curve :=
    ⟨⟨fun _ => K.contDiff_curve, fun _ => K.periodic_curve, fun _ => K.deriv_curve_ne_zero,
      fun i j s t e => ⟨Subsingleton.elim i j, (K.1.eq_imp _ _ _ _ e).2⟩⟩, fun _ => hK _⟩
  obtain ⟨Z, hZ⟩ := h.exists_hasIntegral
  exact ⟨Z, hK, hZ⟩

end Canon
