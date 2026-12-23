import Canon.Other.Proofs.Lemmas.Analysis.AffineFamily
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Perturbation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Small perturbations of a moving link and their jets

Small perturbations of the projection still give a moving link, with the same two ends. At
interior times the jets of the perturbed projection at up to six points take any values, so a
linear condition on these jets with more dimensions than the points have freedom holds for few
perturbations only.
-/

noncomputable section

open Set Filter Topology Module
open scoped ContDiff

namespace Canon

variable {m : ℕ}

section TrigDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contDiff_iteratedDeriv_trigMonomial (a : ℕ × ℕ) (r : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv r (trigMonomial a)) := by
  rw [iteratedDeriv_eq_iterate]
  exact (contDiff_trigMonomial a).iterate_deriv r

lemma contDiff_trigDeriv (r : ℕ) (i : Fin m) :
    ContDiff ℝ ∞ fun q : (Fin m → TrigIndex → E) × ℝ => trigDeriv r q.1 i q.2 := by
  refine ContDiff.sum fun a _ => ?_
  exact ((contDiff_iteratedDeriv_trigMonomial _ r).comp contDiff_snd).smul
    (((contDiff_apply ℝ E a).comp (contDiff_apply ℝ (TrigIndex → E) i)).comp contDiff_fst)

lemma hasDerivAt_trigDeriv (r : ℕ) (p : Fin m → TrigIndex → E) (i : Fin m) (t : ℝ) :
    HasDerivAt (trigDeriv r p i) (trigDeriv (r + 1) p i t) t := by
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.smul_const ?_ (p i a)
  rw [iteratedDeriv_succ]
  exact ((contDiff_iteratedDeriv_trigMonomial _ r).differentiable (by simp) t).hasDerivAt

lemma periodic_trigDeriv (r : ℕ) (p : Fin m → TrigIndex → E) (i : Fin m) :
    Function.Periodic (trigDeriv r p i) 1 := fun t => Finset.sum_congr rfl fun a _ => by
  have h := congrFun (iteratedDeriv_comp_add_const (n := r) (f := trigMonomial a.exponents)
    (s := 1)) t
  rw [funext (periodic_trigMonomial a.exponents)] at h
  rw [← h]

lemma trigDeriv_add (r : ℕ) (p q : Fin m → TrigIndex → E) (i : Fin m) (t : ℝ) :
    trigDeriv r (p + q) i t = trigDeriv r p i t + trigDeriv r q i t := by
  simp [trigDeriv, Finset.sum_add_distrib]

lemma trigDeriv_smul (r : ℕ) (c : ℝ) (p : Fin m → TrigIndex → E) (i : Fin m) (t : ℝ) :
    trigDeriv r (c • p) i t = c • trigDeriv r p i t := by
  simp [trigDeriv, Finset.smul_sum, smul_comm c]

/-- Derivatives in the plane of orders at most three at six or fewer points can be prescribed. -/
lemma exists_trigDeriv_eq {k : ℕ} (hk : k ≤ 6) (i : Fin k → Fin m) (t : Fin k → ℝ)
    (hne : ∀ l l', l ≠ l' → ¬ (i l = i l' ∧ ∃ n : ℤ, t l' = t l + n))
    (v : Fin k → Fin 4 → ℝ × ℝ) :
    ∃ p : Fin m → TrigIndex → ℝ × ℝ, ∀ l (r : Fin 4), trigDeriv r p (i l) (t l) = v l r := by
  obtain ⟨p₁, h₁⟩ := trigJets_surjective hk i t hne fun l r => (v l r).1
  obtain ⟨p₂, h₂⟩ := trigJets_surjective hk i t hne fun l r => (v l r).2
  refine ⟨fun j a => (p₁ j a, p₂ j a), fun l r => Prod.ext ?_ ?_⟩
  · exact Prod.fst_sum.trans (congrFun (congrFun h₁ l) r)
  · exact Prod.snd_sum.trans (congrFun (congrFun h₂ l) r)

end TrigDeriv

lemma hasDerivAt_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    {τ t : ℝ} (hf : DifferentiableAt ℝ f (τ, t)) :
    HasDerivAt (fun u => f (u, t)) (partialTime f (τ, t)) τ := by
  simpa using hasDerivAt_along (hasDerivAt_const τ t) hf

lemma contDiff_perturbDeriv_uncurry (r : ℕ) (i : Fin m) :
    ContDiff ℝ ∞ fun q : PerturbCoefficients m × ℝ × ℝ => perturbDeriv r q.1 i q.2 := by
  have hτ : ContDiff ℝ ∞ fun q : PerturbCoefficients m × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun q : PerturbCoefficients m × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have h : ∀ π : PerturbCoefficients m → Fin m → TrigIndex → ℝ × ℝ, ContDiff ℝ ∞ π →
      ContDiff ℝ ∞ fun q : PerturbCoefficients m × ℝ × ℝ => trigDeriv r (π q.1) i q.2.2 := fun π hπ =>
    (contDiff_trigDeriv r i).comp ((hπ.comp contDiff_fst).prodMk ht)
  exact (hτ.mul (contDiff_const.sub hτ)).smul
    ((h _ contDiff_fst).add (hτ.smul (h _ contDiff_snd)))

lemma contDiff_perturbDeriv (r : ℕ) (p : PerturbCoefficients m) (i : Fin m) :
    ContDiff ℝ ∞ (perturbDeriv r p i) :=
  (contDiff_perturbDeriv_uncurry r i).comp (contDiff_const.prodMk contDiff_id)

lemma hasDerivAt_perturbDeriv_param (r : ℕ) (p : PerturbCoefficients m) (i : Fin m)
    (τ t : ℝ) :
    HasDerivAt (fun s => perturbDeriv r p i (τ, s)) (perturbDeriv (r + 1) p i (τ, t)) t :=
  ((hasDerivAt_trigDeriv r p.1 i t).add
    ((hasDerivAt_trigDeriv r p.2 i t).const_smul τ)).const_smul (τ * (1 - τ))

lemma hasDerivAt_perturbDeriv_time (r : ℕ) (p : PerturbCoefficients m) (i : Fin m)
    (τ t : ℝ) :
    HasDerivAt (fun u => perturbDeriv r p i (u, t))
      ((1 - 2 * τ) • (trigDeriv r p.1 i t + τ • trigDeriv r p.2 i t) +
        (τ * (1 - τ)) • trigDeriv r p.2 i t) τ := by
  have hw : HasDerivAt (fun u : ℝ => u * (1 - u)) (1 - 2 * τ) τ :=
    ((hasDerivAt_id τ).mul ((hasDerivAt_id τ).const_sub 1)).congr_deriv (by simp; ring)
  have hu : HasDerivAt (fun u : ℝ => trigDeriv r p.1 i t + u • trigDeriv r p.2 i t)
      (trigDeriv r p.2 i t) τ := by
    simpa using ((hasDerivAt_id τ).smul_const (trigDeriv r p.2 i t)).const_add
      (trigDeriv r p.1 i t)
  exact (hw.smul hu).congr_deriv (add_comm _ _)

lemma partialParam_add_perturbDeriv {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (r : ℕ)
    (p : PerturbCoefficients m) (i : Fin m) :
    partialParam (fun z => f z + perturbDeriv r p i z) =
      fun z => partialParam f z + perturbDeriv (r + 1) p i z := by
  funext ⟨τ, t⟩
  exact (hasDerivAt_param
      ((hf.add (contDiff_perturbDeriv r p i)).differentiable (by simp) _)).unique
    ((hasDerivAt_param (hf.differentiable (by simp) _)).add
      (hasDerivAt_perturbDeriv_param r p i τ t))

lemma partialTime_add_perturbDeriv {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (r : ℕ)
    (p : PerturbCoefficients m) (i : Fin m) (τ t : ℝ) :
    partialTime (fun z => f z + perturbDeriv r p i z) (τ, t) = partialTime f (τ, t) +
      ((1 - 2 * τ) • (trigDeriv r p.1 i t + τ • trigDeriv r p.2 i t) +
        (τ * (1 - τ)) • trigDeriv r p.2 i t) :=
  (hasDerivAt_time ((hf.add (contDiff_perturbDeriv r p i)).differentiable (by simp) _)).unique
    ((hasDerivAt_time (hf.differentiable (by simp) _)).add
      (hasDerivAt_perturbDeriv_time r p i τ t))

lemma perturbPlane_eq (f : Fin m → ℝ × ℝ → ℝ × ℝ) (p : PerturbCoefficients m) (i : Fin m) :
    perturbPlane f p i = fun z => f i z + perturbDeriv 0 p i z := rfl

/-- What the perturbation adds to the jets at `k` points of time `τ`. -/
def jetShift {k : ℕ} (i : Fin k → Fin m) (τ : ℝ) (t : Fin k → ℝ)
    (p : PerturbCoefficients m) (l : Fin k) : Fin 6 → ℝ × ℝ :=
  let u := fun r => trigDeriv r p.1 (i l) (t l) + τ • trigDeriv r p.2 (i l) (t l)
  let w := τ * (1 - τ)
  ![w • u 0, w • u 1, w • u 2, w • u 3,
    (1 - 2 * τ) • u 0 + w • trigDeriv 0 p.2 (i l) (t l),
    (1 - 2 * τ) • u 1 + w • trigDeriv 1 p.2 (i l) (t l)]

lemma planeJet_perturbPlane {f : Fin m → ℝ × ℝ → ℝ × ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {k : ℕ} (i : Fin k → Fin m) (τ : ℝ) (t : Fin k → ℝ)
    (p : PerturbCoefficients m) (l : Fin k) :
    planeJet (perturbPlane f p (i l)) (τ, t l) =
      planeJet (f (i l)) (τ, t l) + jetShift i τ t p l := by
  have h₀ := hf (i l)
  have h₁ := contDiff_partialParam h₀
  have h₂ := contDiff_partialParam h₁
  rw [perturbPlane_eq]
  simp only [planeJet, partialParam_add_perturbDeriv h₀,
    partialParam_add_perturbDeriv h₁, partialParam_add_perturbDeriv h₂,
    partialTime_add_perturbDeriv h₀, partialTime_add_perturbDeriv h₁]
  simp only [perturbDeriv, jetShift, Matrix.cons_add_cons, Matrix.empty_add_empty]

/-- The shifts of the jets, as a linear map of the coefficients. -/
def jetShiftMap {k : ℕ} (i : Fin k → Fin m) (τ : ℝ) (t : Fin k → ℝ) :
    PerturbCoefficients m →L[ℝ] Fin k → Fin 6 → ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := jetShift i τ t
      map_add' := fun p q => by
        funext l j
        fin_cases j <;> simp [jetShift, trigDeriv_add] <;> module
      map_smul' := fun c p => by
        funext l j
        fin_cases j <;> simp [jetShift, trigDeriv_smul] <;> module }

/-- At an interior time the shifts of the jets at six or fewer points take all values. -/
theorem jetShiftMap_surjective {k : ℕ} (hk : k ≤ 6) (i : Fin k → Fin m) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (t : Fin k → ℝ)
    (hne : ∀ l l', l ≠ l' → ¬ SameParam (i l, t l) (i l', t l')) :
    Function.Surjective (jetShiftMap i τ t) := fun J => by
  have hw : τ * (1 - τ) ≠ 0 := mul_ne_zero hτ.1.ne' (by linarith [hτ.2])
  set w := τ * (1 - τ) with hw'
  let U : Fin k → Fin 4 → ℝ × ℝ := fun l r => w⁻¹ • J l (r.castAdd 2)
  let B : Fin k → Fin 4 → ℝ × ℝ := fun l =>
    ![w⁻¹ • (J l 4 - (1 - 2 * τ) • U l 0), w⁻¹ • (J l 5 - (1 - 2 * τ) • U l 1), 0, 0]
  obtain ⟨c, hc⟩ := exists_trigDeriv_eq hk i t hne U
  obtain ⟨q, hq⟩ := exists_trigDeriv_eq hk i t hne B
  refine ⟨(c - τ • q, q), funext fun l => ?_⟩
  have hu : ∀ r : Fin 4, trigDeriv r (c - τ • q) (i l) (t l) + τ • trigDeriv r q (i l) (t l) =
      U l r := fun r => by
    rw [← trigDeriv_smul, ← trigDeriv_add, sub_add_cancel, hc]
  have hu0 := hu 0
  have hu1 := hu 1
  have hu2 := hu 2
  have hu3 := hu 3
  have hb0 := hq l 0
  have hb1 := hq l 1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hu0 hu1 hu2 hb0 hb1
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl] at hu3
  show jetShift i τ t (c - τ • q, q) l = J l
  simp only [jetShift, ← hw', hu0, hu1, hu2, hu3]
  simp only [hb0, hb1]
  funext j
  fin_cases j <;> simp [U, B, hw, smul_smul]

lemma contDiff_planeJet {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (planeJet f) := by
  refine contDiff_pi.2 fun j => ?_
  fin_cases j
  exacts [hf, contDiff_partialParam hf, contDiff_partialParam (contDiff_partialParam hf),
    contDiff_partialParam (contDiff_partialParam (contDiff_partialParam hf)),
    contDiff_partialTime hf, contDiff_partialTime (contDiff_partialParam hf)]

/-- A linear condition on the jets at up to six distinct points of an interior time, in more
dimensions than the family of time and points, holds for few perturbations only. -/
theorem dimH_setOf_exists_planeJet_lt {f : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ 6) (i : Fin k → Fin m) {U : Set X}
    (hU : IsOpen U) {τ : X → ℝ} {t : X → Fin k → ℝ} (hτ₁ : ContDiffOn ℝ 1 τ U)
    (ht₁ : ContDiffOn ℝ 1 t U) (hτ : ∀ x ∈ U, τ x ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ x ∈ U, ∀ l l', l ≠ l' → ¬ SameParam (i l, t x l) (i l', t x l'))
    {L : X → (Fin k → Fin 6 → ℝ × ℝ) →L[ℝ] V} (hL : ContDiffOn ℝ 1 L U)
    (hsurj : ∀ x ∈ U, Function.Surjective (L x)) (hdim : finrank ℝ X < finrank ℝ V) :
    dimH {p : PerturbCoefficients m |
      ∃ x ∈ U, L x (fun l => planeJet (perturbPlane f p (i l)) (τ x, t x l)) = 0} <
      finrank ℝ (PerturbCoefficients m) := by
  have hP : 0 < finrank ℝ (PerturbCoefficients m) := by
    have : Nontrivial (PerturbCoefficients m) := by
      have : Nonempty (Fin m) := ⟨i ⟨0, hk₀⟩⟩
      infer_instance
    exact finrank_pos
  have htl : ∀ l, ContDiffOn ℝ 1 (fun x => t x l) U := fun l => contDiffOn_pi.1 ht₁ l
  let A : X → PerturbCoefficients m →L[ℝ] V := fun x => (L x).comp (jetShiftMap i (τ x) (t x))
  have hA : ContDiffOn ℝ 1 A U := by
    refine contDiffOn_clm_apply.2 fun p => hL.clm_apply (contDiffOn_pi.2 fun l => ?_)
    have hu : ∀ (r : ℕ) (c : Fin m → TrigIndex → ℝ × ℝ),
        ContDiffOn ℝ 1 (fun x => trigDeriv r c (i l) (t x l)) U := fun r c =>
      (((contDiff_trigDeriv r (i l)).comp (contDiff_const.prodMk contDiff_id)).of_le
        (mod_cast le_top)).comp_contDiffOn (g := fun s => trigDeriv r c (i l) s) (htl l)
    refine contDiffOn_pi.2 fun j => ?_
    have hw := hτ₁.mul (contDiffOn_const (c := (1 : ℝ)).sub hτ₁)
    have hw' := (contDiffOn_const (c := (1 : ℝ))).sub ((contDiffOn_const (c := (2 : ℝ))).mul hτ₁)
    have hv : ∀ r, ContDiffOn ℝ 1
        (fun x => trigDeriv r p.1 (i l) (t x l) + τ x • trigDeriv r p.2 (i l) (t x l)) U :=
      fun r => (hu r p.1).add (hτ₁.smul (hu r p.2))
    fin_cases j
    exacts [hw.smul (hv 0), hw.smul (hv 1), hw.smul (hv 2), hw.smul (hv 3),
      (hw'.smul (hv 0)).add (hw.smul (hu 0 p.2)), (hw'.smul (hv 1)).add (hw.smul (hu 1 p.2))]
  let b : X → V := fun x => L x fun l => planeJet (f (i l)) (τ x, t x l)
  have hb : ContDiffOn ℝ 1 b U := hL.clm_apply (contDiffOn_pi.2 fun l =>
    ((contDiff_planeJet (hf (i l))).of_le (mod_cast le_top)).comp_contDiffOn
      (hτ₁.prodMk (htl l)))
  refine lt_of_le_of_lt (dimH_mono ?_) (dimH_setOf_exists_affine_eq_zero_lt hU hA hb
    (fun x hx => (hsurj x hx).comp (jetShiftMap_surjective hk i (hτ x hx) _ (hne x hx))) hdim hP)
  rintro p ⟨x, hx, hp⟩
  refine ⟨x, hx, ?_⟩
  rw [← hp]
  simp only [planeJet_perturbPlane hf]
  show L x (jetShiftMap i (τ x) (t x) p) + L x _ = L x _
  rw [← map_add, add_comm]
  rfl

namespace CurveFamily

variable (F : CurveFamily)

lemma contDiff_perturbedPlane (p : F.Coefficients) (i : Fin F.numComponents) :
    ContDiff ℝ ∞ (F.perturbedPlane p i) :=
  (F.contDiff_plane i).add (contDiff_perturbDeriv 0 p i)

lemma periodic_perturbedPlane (p : F.Coefficients) (i : Fin F.numComponents) (τ t : ℝ) :
    F.perturbedPlane p i (τ, t + 1) = F.perturbedPlane p i (τ, t) := by
  simp [perturbPlane, perturbDeriv, F.periodic_plane i τ t, periodic_trigDeriv 0 p.1 i t,
    periodic_trigDeriv 0 p.2 i t]

lemma perturbedPlane_of_mul_eq_zero (p : F.Coefficients) (i : Fin F.numComponents) {τ : ℝ}
    (h : τ * (1 - τ) = 0) (t : ℝ) : F.perturbedPlane p i (τ, t) = F.plane i (τ, t) := by
  simp [perturbPlane, perturbDeriv, h]

lemma partialParam_perturbedPlane (p : F.Coefficients) (i : Fin F.numComponents) :
    partialParam (F.perturbedPlane p i) =
      fun z => partialParam (F.plane i) z + perturbDeriv 1 p i z := by
  rw [perturbedPlane, perturbPlane_eq, partialParam_add_perturbDeriv (F.contDiff_plane i)]

/-- A perturbation keeps the moving link embedded and immersed. -/
def IsAdmissible (p : F.Coefficients) : Prop :=
  (∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j s t, F.perturbedPlane p i (τ, s) = F.perturbedPlane p j (τ, t) →
    F.height i (τ, s) = F.height j (τ, t) → i = j ∧ ∃ k : ℤ, t = s + k) ∧
  ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i t,
    partialParam (F.perturbedPlane p i) (τ, t) ≠ 0 ∨ partialParam (F.height i) (τ, t) ≠ 0

/-- The moving link with the perturbed projection and the same heights. -/
def perturb (p : F.Coefficients) (h : F.IsAdmissible p) : CurveFamily where
  numComponents := F.numComponents
  plane := F.perturbedPlane p
  height := F.height
  contDiff_plane := F.contDiff_perturbedPlane p
  contDiff_height := F.contDiff_height
  periodic_plane := F.periodic_perturbedPlane p
  periodic_height := F.periodic_height
  injective := h.1
  immersed := h.2

/-- A perturbed moving link has the same link at a time at which the perturbation vanishes. -/
theorem link_perturb_of_mul_eq_zero (p : F.Coefficients) (h : F.IsAdmissible p) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (h₀ : τ * (1 - τ) = 0) : (F.perturb p h).link hτ = F.link hτ := by
  simp only [link, perturb]
  congr 1
  funext i t
  rw [F.perturbedPlane_of_mul_eq_zero p i h₀]

/-- A perturbed moving link has the same link at the time `0`. -/
theorem link_perturb_zero (p : F.Coefficients) (h : F.IsAdmissible p) :
    (F.perturb p h).link ⟨le_rfl, zero_le_one⟩ = F.link ⟨le_rfl, zero_le_one⟩ :=
  F.link_perturb_of_mul_eq_zero p h _ (by simp)

/-- A perturbed moving link has the same link at the time `1`. -/
theorem link_perturb_one (p : F.Coefficients) (h : F.IsAdmissible p) :
    (F.perturb p h).link ⟨zero_le_one, le_rfl⟩ = F.link ⟨zero_le_one, le_rfl⟩ :=
  F.link_perturb_of_mul_eq_zero p h _ (by simp)

lemma continuous_perturbedPlane (i : Fin F.numComponents) :
    Continuous fun q : F.Coefficients × ℝ × ℝ => F.perturbedPlane q.1 i q.2 :=
  ((F.contDiff_plane i).continuous.comp continuous_snd).add
    (contDiff_perturbDeriv_uncurry 0 i).continuous

lemma continuous_partialParam_perturbedPlane (i : Fin F.numComponents) :
    Continuous fun q : F.Coefficients × ℝ × ℝ => partialParam (F.perturbedPlane q.1 i) q.2 := by
  simp only [partialParam_perturbedPlane]
  exact ((contDiff_partialParam (F.contDiff_plane i)).continuous.comp continuous_snd).add
    (contDiff_perturbDeriv_uncurry 1 i).continuous

lemma perturbedPlane_zero (i : Fin F.numComponents) :
    F.perturbedPlane 0 i = F.plane i := by
  funext z
  simp [perturbPlane, perturbDeriv, trigDeriv]

/-- Near a parameter of a component, small perturbations stay embedded. -/
lemma eventually_eq_of_perturbed_eq {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents)
    (s : ℝ) (k : ℤ) :
    ∀ᶠ q : F.Coefficients × ℝ × ℝ × ℝ in 𝓝 (0, τ, s, s + k),
      F.perturbedPlane q.1 i (q.2.1, q.2.2.1) = F.perturbedPlane q.1 i (q.2.1, q.2.2.2) →
      F.height i (q.2.1, q.2.2.1) = F.height i (q.2.1, q.2.2.2) → q.2.2.2 = q.2.2.1 + k := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ,
      Λ (partialParam (F.plane i) (τ, s), partialParam (F.height i) (τ, s)) ≠ 0 := by
    by_cases h1 : (partialParam (F.plane i) (τ, s)).1 = 0
    · by_cases h2 : (partialParam (F.plane i) (τ, s)).2 = 0
      · refine ⟨.snd ℝ _ _, ?_⟩
        exact (F.immersed τ hτ i s).resolve_left fun h => h (Prod.ext h1 h2)
      · exact ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ _ _), h2⟩
    · exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ _ _), h1⟩
  let g : F.Coefficients × ℝ × ℝ → ℝ := fun q =>
    Λ (partialParam (F.perturbedPlane q.1 i) q.2, partialParam (F.height i) q.2)
  have hg : Continuous g :=
    Λ.continuous.comp ((F.continuous_partialParam_perturbedPlane i).prodMk
      ((contDiff_partialParam (F.contDiff_height i)).continuous.comp continuous_snd))
  have hg₀ : g (0, τ, s) ≠ 0 := by simpa [g, perturbedPlane_zero] using hΛ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.continuousAt.eventually_ne hg₀)
  have hmap : Tendsto (fun q : F.Coefficients × ℝ × ℝ × ℝ =>
      ((q.1, q.2.1, q.2.2.1), (q.1, q.2.1, q.2.2.2 - (k : ℝ)))) (𝓝 (0, τ, s, s + k))
      (𝓝 ((0, τ, s), (0, τ, s))) := by
    have : Continuous fun q : F.Coefficients × ℝ × ℝ × ℝ =>
        ((q.1, q.2.1, q.2.2.1), (q.1, q.2.1, q.2.2.2 - (k : ℝ))) := by fun_prop
    simpa using this.tendsto (0, τ, s, s + k)
  filter_upwards [hmap.eventually (prod_mem_nhds (Metric.ball_mem_nhds _ hr)
    (Metric.ball_mem_nhds _ hr))] with q hq hp hh
  obtain ⟨h₁, h₂⟩ := hq
  obtain ⟨p, τ', a, c⟩ := q
  dsimp only at h₁ h₂ hp hh ⊢
  let φ : ℝ → ℝ := fun v => Λ (F.perturbedPlane p i (τ', v), F.height i (τ', v))
  have hd : ∀ v, HasDerivAt φ (g (p, τ', v)) v := fun v =>
    Λ.hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_param ((F.contDiff_perturbedPlane p i).differentiable (by simp) _)).prodMk
        (hasDerivAt_param ((F.contDiff_height i).differentiable (by simp) _)))
  have hφ : φ (c - k) = φ a := by
    have e₁ : F.perturbedPlane p i (τ', c - k) = F.perturbedPlane p i (τ', c) := by
      have hper : Function.Periodic (fun u => F.perturbedPlane p i (τ', u)) 1 :=
        F.periodic_perturbedPlane p i τ'
      have := hper.sub_int_mul_eq k (x := c)
      simp only [mul_one] at this
      exact this
    have e₂ : F.height i (τ', c - k) = F.height i (τ', c) := by
      rw [← F.height_add_int i τ' (c - k) k, sub_add_cancel]
    simp only [φ, e₁, e₂, hp, hh]
  have key : ∀ a b, (p, τ', a) ∈ Metric.ball (0, τ, s) r → (p, τ', b) ∈ Metric.ball (0, τ, s) r →
      a < b → φ a ≠ φ b := by
    intro a b ha hb hab he
    obtain ⟨u, hu, hu₀⟩ := exists_hasDerivAt_eq_zero hab
      (fun u _ => (hd u).continuousAt.continuousWithinAt) he fun u _ => hd u
    refine hball (p, τ', u) ?_ hu₀
    simp only [← ball_prod_same, mem_prod] at ha hb ⊢
    exact ⟨ha.1, ha.2.1, (convex_ball s r).ordConnected.out ha.2.2 hb.2.2 (Ioo_subset_Icc_self hu)⟩
  rcases lt_trichotomy a (c - k) with hlt | heq | hlt
  · exact absurd hφ.symm (key _ _ h₁ h₂ hlt)
  · linarith
  · exact absurd hφ (key _ _ h₂ h₁ hlt)

/-- All small perturbations are admissible. -/
theorem eventually_isAdmissible : ∀ᶠ p in 𝓝 (0 : F.Coefficients), F.IsAdmissible p := by
  have hI : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hinj : ∀ᶠ p in 𝓝 (0 : F.Coefficients), ∀ i j,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      F.perturbedPlane p i (w.1, w.2.1) = F.perturbedPlane p j (w.1, w.2.2) →
      F.height i (w.1, w.2.1) = F.height j (w.1, w.2.2) → i = j ∧ ∃ k : ℤ, w.2.2 = w.2.1 + k := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
        fun ⟨τ, s, t⟩ ⟨hτ, hs, ht⟩ => ?_
    by_cases h : F.plane i (τ, s) = F.plane j (τ, t) ∧ F.height i (τ, s) = F.height j (τ, t)
    · obtain ⟨rfl, k, rfl⟩ := F.injective τ hτ i j s t h.1 h.2
      filter_upwards [F.eventually_eq_of_perturbed_eq hτ i s k] with q hq hp hh
      exact ⟨rfl, k, hq hp hh⟩
    · rcases not_and_or.1 h with hne | hne
      · have hc : Continuous fun q : F.Coefficients × ℝ × ℝ × ℝ =>
            F.perturbedPlane q.1 i (q.2.1, q.2.2.1) - F.perturbedPlane q.1 j (q.2.1, q.2.2.2) :=
          ((F.continuous_perturbedPlane i).comp
            (f := fun q : F.Coefficients × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1)) (by fun_prop)).sub
            ((F.continuous_perturbedPlane j).comp
              (f := fun q : F.Coefficients × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.2)) (by fun_prop))
        have hne' : F.perturbedPlane 0 i (τ, s) - F.perturbedPlane 0 j (τ, t) ≠ 0 := by
          simpa [perturbedPlane_zero, sub_eq_zero] using hne
        filter_upwards [(hc.continuousAt (x := (0, τ, s, t))).eventually_ne hne'] with q hq hp
        exact absurd (sub_eq_zero.2 hp) hq
      · have hc : Continuous fun q : F.Coefficients × ℝ × ℝ × ℝ =>
            F.height i (q.2.1, q.2.2.1) - F.height j (q.2.1, q.2.2.2) :=
          ((F.contDiff_height i).continuous.comp (by fun_prop)).sub
            ((F.contDiff_height j).continuous.comp (by fun_prop))
        filter_upwards [(hc.continuousAt (x := (0, τ, s, t))).eventually_ne
          (sub_ne_zero.2 hne)] with q hq _ hh
        exact absurd (sub_eq_zero.2 hh) hq
  have himm : ∀ᶠ p in 𝓝 (0 : F.Coefficients), ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      partialParam (F.perturbedPlane p i) w ≠ 0 ∨ partialParam (F.height i) w ≠ 0 := by
    refine eventually_all.2 fun i => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun ⟨τ, t⟩ ⟨hτ, ht⟩ => ?_
    rcases F.immersed τ hτ i t with h | h
    · filter_upwards [((F.continuous_partialParam_perturbedPlane i).continuousAt
        (x := (0, τ, t))).eventually_ne (by simpa [perturbedPlane_zero] using h)] with q hq
      exact Or.inl hq
    · filter_upwards [(((contDiff_partialParam (F.contDiff_height i)).continuous.comp
        (continuous_snd (X := F.Coefficients))).continuousAt (x := (0, τ, t))).eventually_ne h]
        with q hq
      exact Or.inr hq
  filter_upwards [hinj, himm] with p hp hp'
  refine ⟨fun τ hτ i j s t he hh => ?_, fun τ hτ i t => ?_⟩
  · have hper : ∀ l u, F.perturbedPlane p l (τ, Int.fract u) = F.perturbedPlane p l (τ, u) :=
      fun l u => by
        have hp₁ : Function.Periodic (fun v => F.perturbedPlane p l (τ, v)) 1 :=
          F.periodic_perturbedPlane p l τ
        have := hp₁.sub_int_mul_eq ⌊u⌋ (x := u)
        simp only [mul_one, Int.self_sub_floor] at this
        exact this
    have hht : ∀ l u, F.height l (τ, Int.fract u) = F.height l (τ, u) := fun l u => by
      rw [← F.height_add_int l τ (Int.fract u) ⌊u⌋, Int.fract_add_floor]
    obtain ⟨rfl, k, hk⟩ := hp i j (τ, Int.fract s, Int.fract t) ⟨hτ, hI s, hI t⟩
      (by simp only [hper, he]) (by simp only [hht, hh])
    refine ⟨rfl, k + ⌊t⌋ - ⌊s⌋, ?_⟩
    simp only [Int.fract] at hk
    push_cast
    linarith
  · have h := hp' i (τ, Int.fract t) ⟨hτ, hI t⟩
    have e₁ : partialParam (F.perturbedPlane p i) (τ, Int.fract t) =
        partialParam (F.perturbedPlane p i) (τ, t) := by
      have hp₁ : Function.Periodic (fun u => partialParam (F.perturbedPlane p i) (τ, u)) 1 :=
        fun u => by
          have hu := fderiv_eq_of_translate (f := F.perturbedPlane p i) (v := (0, (1 : ℝ)))
            (fun q => by
              rw [show q + (0, (1 : ℝ)) = (q.1, q.2 + 1) by ext <;> simp]
              exact F.periodic_perturbedPlane p i q.1 q.2) (τ, u)
          simp only [Prod.mk_add_mk, add_zero] at hu
          simp only [partialParam, hu]
      have := hp₁.sub_int_mul_eq ⌊t⌋ (x := t)
      simp only [mul_one, Int.self_sub_floor] at this
      exact this
    have e₂ : partialParam (F.height i) (τ, Int.fract t) = partialParam (F.height i) (τ, t) := by
      have hu := fderiv_eq_of_translate (f := F.height i) (v := (0, (⌊t⌋ : ℝ)))
        (fun q => by
          rw [show q + (0, (⌊t⌋ : ℝ)) = (q.1, q.2 + ⌊t⌋) by ext <;> simp]
          exact F.height_add_int i q.1 q.2 ⌊t⌋) (τ, Int.fract t)
      simp only [Prod.mk_add_mk, add_zero, Int.fract_add_floor] at hu
      simp only [partialParam, hu]
    rwa [e₁, e₂] at h

end CurveFamily

end Canon
