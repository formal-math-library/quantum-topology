/-
The infinite-volume spectral flow as the flow of a path of interactions.
-/
import Canon.Lemmas.LatticeDynamics.LimitPieces
import Canon.Lemmas.Quantum.Lattice.OnSiteAction

/-!
# The spectral flow as the flow of an interaction

For an admissible path of interactions on `ℤ ^ ν` the limits of the pieces of the generators of
growing volumes are the terms of a path of interactions dominated by every inverse power of the
distance, whose flow is the infinite-volume spectral flow.  A homomorphism that preserves the local
algebras and fixes the given path fixes these terms: it commutes with the averages over sites,
because the average at a site does not depend on the unitaries averaged over, as the trace shows.

* `Quantum.Lattice.IsQuasiLocalAlgebra.average_eq_siteTwirl`: averages at a site are unique.
* `Quantum.Lattice.IsQuasiLocalAlgebra.map_expect`: their covariance.
* `Quantum.Lattice.exists_flowTerms`: the interaction of the spectral flow.
-/

open Set Filter Topology MeasureTheory LatticeDynamics Quantum.SpectralFlow
open scoped CStarAlgebra ComplexOrder

namespace Quantum.Lattice

/-- A cube determines its centre and its radius. -/
theorem injective_supGeometry_ball {ν : ℕ} [NeZero ν] :
    Function.Injective fun q : (Fin ν → ℤ) × ℕ => (supGeometry (Fin ν)).ball q.1 q.2 := by
  rintro ⟨x, n⟩ ⟨y, m⟩ (h : latticeCube x n = latticeCube y m)
  have h1 : ∀ z : Fin ν → ℤ, (∀ i, (z i - x i).natAbs ≤ n) ↔ ∀ i, (z i - y i).natAbs ≤ m := fun z => by
    rw [← mem_latticeCube, ← mem_latticeCube, h]
  have h2 := (h1 fun i => x i + n).1 fun i => by omega
  have h3 := (h1 fun i => x i - n).1 fun i => by omega
  have h4 := (h1 fun i => y i + m).2 fun i => by omega
  have h5 := (h1 fun i => y i - m).2 fun i => by omega
  have hnm : n = m := by
    have := h2 0; have := h3 0; have := h4 0; have := h5 0; omega
  refine Prod.ext (funext fun i => ?_) hnm
  have := h2 i; have := h3 i
  show x i = y i
  omega

/-- Inverse powers of the distance above the dimension are summable weights on the lattice. -/
theorem isSummableWeight_inv_one_add_dist_pow {ν p : ℕ} (hp : ν + 2 ≤ p) :
    IsSummableWeight fun x y : Fin ν → ℤ => ((1 + dist x y) ^ p)⁻¹ := by
  simp only [dist_eq_supGeometry]
  exact LatticeDynamics.isSummableWeight_inv_one_add_dist_pow (supGeometry (Fin ν))
    (by simpa [supGeometry] using hp)

namespace IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
include hι

/-- **Averages at a site are unique.** An average of conjugations by unitaries of a site that
removes the site from the support of an element is the average of the net: in a finite volume both
have the same trace against everything that commutes with the site. -/
theorem average_eq_siteTwirl {x : V} {S : Finset V} {a : A} (ha : a ∈ localRange ι S)
    {G : Finset A} (hne : G.Nonempty) (u : A → A)
    (hu : ∀ g ∈ G, u g ∈ unitary A ∧ u g ∈ localRange ι {x})
    (h : (G.card : ℂ)⁻¹ • ∑ g ∈ G, star (u g) * a * u g ∈ localRange ι (S.erase x)) :
    (G.card : ℂ)⁻¹ • ∑ g ∈ G, star (u g) * a * u g = hι.isLocalNet_localRange.siteTwirl x a := by
  set hP := hι.isLocalNet_localRange
  set U := insert x S
  have hSU : S ⊆ U := Finset.subset_insert x S
  obtain ⟨e, (he : ι U e = _)⟩ := hP.mono ((Finset.erase_subset x S).trans hSU)
    (sub_mem h (hP.siteTwirl_mem (x := x) ha))
  obtain ⟨a, rfl : ι U a = _⟩ := hP.mono hSU ha
  let tr : VolumeOp d U → ℂ := fun c => Matrix.trace (opMatrix c)
  have hmul : ∀ b c : VolumeOp d U, opMatrix (b * c) = opMatrix b * opMatrix c := fun b c =>
    map_mul _ b c
  have hkey : ∀ H : Finset A, H.Nonempty → ∀ w : A → A,
      (∀ g ∈ H, w g ∈ unitary A ∧ w g ∈ localRange ι {x}) →
      ∀ E : VolumeOp d U, ι U E = (H.card : ℂ)⁻¹ • ∑ g ∈ H, star (w g) * ι U a * w g →
      tr (E * star e) = tr (a * star e) := by
    intro H hH w hw E hE
    have hmem : ∀ g ∈ H, ∃ v : VolumeOp d U, ι U v = w g := fun g hg =>
      hP.mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x S)) (hw g hg).2
    choose! v hv using hmem
    have hconj : ∀ g ∈ H, tr (star (v g) * a * v g * star e) = tr (a * star e) := fun g hg => by
      have huv : v g * star (v g) = 1 := hι.injective U (by
        rw [map_mul, map_star, hv g hg, map_one, Unitary.mul_star_self_of_mem (hw g hg).1])
      have hc : v g * star e = star e * v g := hι.injective U (by
        rw [map_mul, map_mul, map_star, hv g hg, he]
        exact hP.commute (S := {x}) (T := S.erase x) (by simp) _ (hw g hg).2 _
          (star_mem (sub_mem h (hP.siteTwirl_mem ha))))
      calc tr (star (v g) * a * v g * star e) = tr (star (v g) * (a * star e * v g)) := by
            rw [mul_assoc, hc]; simp only [mul_assoc]
        _ = tr (a * star e * v g * star (v g)) := by
            simp only [tr, hmul]; rw [Matrix.trace_mul_comm]
        _ = tr (a * star e) := by rw [mul_assoc (a * star e), huv, mul_one]
    have hE' : E = (H.card : ℂ)⁻¹ • ∑ g ∈ H, star (v g) * a * v g := hι.injective U (by
      rw [hE, map_smul, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun g hg => by simp [← hv g hg, map_star]))
    rw [hE', smul_mul_assoc, Finset.sum_mul]
    simp only [tr, opMatrix, map_smul, map_sum, Matrix.trace_smul, Matrix.trace_sum]
    simp only [tr, opMatrix] at hconj
    rw [Finset.sum_congr rfl fun g hg => hconj g hg, Finset.sum_const, smul_eq_mul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hH.card_pos.ne'), one_mul]
  obtain ⟨E₁, (hE₁ : ι U E₁ = _)⟩ := hP.mono ((Finset.erase_subset x S).trans hSU) h
  obtain ⟨E₂, (hE₂ : ι U E₂ = _)⟩ := hP.mono ((Finset.erase_subset x S).trans hSU)
    (hP.siteTwirl_mem (x := x) (a := ι U a) (S := S) (by exact ha))
  have he' : e = E₁ - E₂ := hι.injective U (by rw [he, map_sub, hE₁, hE₂])
  have h0 : tr (e * star e) = 0 := by
    have h1 := hkey G hne u hu E₁ hE₁
    have h2 := hkey (hP.twirlSet x) (hP.twirlSet_nonempty x) id
      (fun g hg => hP.mem_twirlSet hg) E₂ (hE₂.trans (hP.siteTwirl_apply x _))
    conv_lhs => enter [1, 1]; rw [he']
    simp only [tr, sub_mul, opMatrix, map_sub, Matrix.trace_sub] at h1 h2 ⊢
    rw [h1, h2, sub_self]
  have he0 : e = 0 := opMatrix_injective (by
    simp only [tr, hmul] at h0
    rw [show opMatrix (star e) = (opMatrix e).conjTranspose from
      (Matrix.toEuclideanCLM (n := ∀ x : U, Fin (d x)) (𝕜 := ℂ)).symm.map_star' _] at h0
    rw [Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 h0]
    exact (map_zero _).symm)
  exact sub_eq_zero.1 (by rw [← he, he0, map_zero])

/-- A homomorphism that maps every local algebra into itself commutes with the averages over
finite sets of sites on local elements. -/
theorem map_expect (f : A →⋆ₐ[ℂ] A) (hf : ∀ X a, f (ι X a) ∈ localRange ι X) (T : Finset V)
    {S : Finset V} {a : A} (ha : a ∈ localRange ι S) :
    f (hι.isLocalNet_localRange.expect T a) = hι.isLocalNet_localRange.expect T (f a) := by
  set hP := hι.isLocalNet_localRange
  have hmem : ∀ {X : Finset V} {b : A}, b ∈ localRange ι X → f b ∈ localRange ι X := by
    rintro X _ ⟨b, rfl⟩
    exact hf X b
  induction T using Finset.induction_on generalizing S a with
  | empty => simp
  | insert x T hx ih =>
    rw [hP.expect_insert hx, hP.expect_insert hx, ih (hP.siteTwirl_mem ha)]
    congr 1
    have heq : f (hP.siteTwirl x a) = ((hP.twirlSet x).card : ℂ)⁻¹ •
        ∑ u ∈ hP.twirlSet x, star (f u) * f a * f u := by
      simp [hP.siteTwirl_apply, map_star]
    rw [heq]
    exact hι.average_eq_siteTwirl (hmem ha) (hP.twirlSet_nonempty x) f
      (fun g hg => ⟨Unitary.map_mem f (hP.mem_twirlSet hg).1, hmem (hP.mem_twirlSet hg).2⟩)
      (heq ▸ hmem (hP.siteTwirl_mem ha))

end IsQuasiLocalAlgebra

variable {ν : ℕ} {d : (Fin ν → ℤ) → ℕ} {R C : ℝ}
  {Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}

/-- A homomorphism that fixes the path fixes its derivatives. -/
theorem IsAdmissibleFamily.map_derivInteraction (hΦ : IsAdmissibleFamily dist R C Φ)
    (f : A →⋆ₐ[ℂ] A) {X : Finset (Fin ν → ℤ)}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, f (ι X (Φ s X)) = ι X (Φ s X)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    f (ι X (derivInteraction Φ s X)) = ι X (derivInteraction Φ s X) :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one s hs)
    ((hΦ.hasDerivWithinAt_map (f.comp (ι X)) hs).congr (fun r hr => (hf r hr).symm) (hf s hs).symm)
    (hΦ.hasDerivWithinAt_map (ι X) hs)

/-- **The spectral flow is the flow of an interaction.** There are terms, dominated by every
inverse power of the distance and fixed by every homomorphism that preserves the local algebras and
fixes the path, whose flows along all finite volumes converge to the infinite-volume spectral
flow. -/
theorem exists_flowTerms [NeZero ν] (hΦ : IsAdmissibleFamily dist R C Φ)
    (hι : IsQuasiLocalAlgebra d ι) {Λ : ℕ → Finset (Fin ν → ℤ)} (hΛ : Monotone Λ)
    (hΛ' : ∀ x, ∃ n, x ∈ Λ n) {W : ℝ → ℝ} (hW : Integrable W) (hodd : ∀ t, W (-t) = -W t)
    {K η : ℝ} (hη : 0 < η) (hdec : ∀ t, |W t| ≤ K * Real.exp (-(η * logDampedExponent |t|))) :
    ∃ (b : Finset (Fin ν → ℤ) → ℝ) (Ψ : Finset (Fin ν → ℤ) → ℝ → A),
      (∀ p : ℕ, IsDominatedPath (localRange ι) (fun x y => ((1 + dist x y) ^ p)⁻¹) b Ψ) ∧
      (∀ f : A →⋆ₐ[ℂ] A, (∀ X a, f (ι X a) ∈ localRange ι X) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, f (ι X (Φ s X)) = ι X (Φ s X)) →
        ∀ X r, f (Ψ X r) = Ψ X r) ∧
      ∀ {D : ∀ n, ℝ → VolumeOp d (Λ n)}, (∀ n s, D n s = generator W
          (volumeHamiltonian (Φ s) (Λ n)) (volumeHamiltonian (derivInteraction Φ s) (Λ n))) →
        ∀ {U : ∀ n, ℝ → ℝ → VolumeOp d (Λ n)},
          (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator (D n) s (U n s)) →
        ∀ {α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A}, (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          Tendsto (fun n => star (ι (Λ n) (U n s t)) * a * ι (Λ n) (U n s t)) atTop
            (𝓝 (α s t a))) →
        ∀ {U' : Finset (Fin ν → ℤ) → ℝ → ℝ → A}, (∀ S, IsVolumePropagator Ψ S (U' S)) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
          Tendsto (fun S => star (U' S s t) * a * U' S s t) atTop (𝓝 (α s t a)) := by
  classical
  set G := supGeometry (Fin ν)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hΦ.norm_le 0 (left_mem_Icc.2 zero_le_one) ∅)
  set R' := ⌊max R 0⌋₊
  have hR : ∀ x y : Fin ν → ℤ, R' < G.dist x y → R < dist x y := fun x y h => by
    rw [dist_eq_supGeometry]
    exact (le_max_left _ _).trans_lt (Nat.lt_of_floor_lt h)
  set E := smallSetSequence G R' Λ hΛ hΛ'
  have hP := hι.isLocalNet_localRange
  set h : SmallSet G R' → ℝ → A := fun i r => ι i.1 (Φ (clamp r) i.1)
  set a : SmallSet G R' → ℝ → A := fun i r => ι i.1 (derivInteraction Φ (clamp r) i.1)
  have hmem : ∀ i r, h i r ∈ localRange ι (E.supp i) := fun i r => apply_mem_localRange i.1 _
  have hsa : ∀ i r, IsSelfAdjoint (h i r) := fun i r =>
    (hΦ.isSelfAdjoint _ (clamp_mem r) i.1).map _
  have hnorm : ∀ i r, ‖h i r‖ ≤ C := fun i r => hΦ.norm_map_le _ (clamp_mem r)
  have hamem : ∀ i r, a i r ∈ localRange ι (E.supp i) := fun i r => apply_mem_localRange i.1 _
  have hasa : ∀ i r, IsSelfAdjoint (a i r) := fun i r =>
    (hΦ.isSelfAdjoint_derivInteraction i.1 (clamp_mem r)).map _
  have hanorm : ∀ i r, ‖a i r‖ ≤ C := fun i r => hΦ.norm_map_deriv_le _ (clamp_mem r)
  have hhc : ∀ i, Continuous (h i) := fun i => hΦ.continuous_map_clamp _
  have hac : ∀ i, Continuous (a i) := fun i => hΦ.continuous_map_deriv_clamp _
  obtain ⟨c₁, C₁, hc₁, hC₁, hf⟩ :=
    exists_norm_volumePiece_le G E hP hC hη hW hdec hmem hsa hnorm hamem hanorm
  choose L hLc hLp hLlim using fun q =>
    exists_limitPiece G E hP hC hW hmem hsa hnorm hamem hasa hanorm hhc hac q (hf · q)
  set ball : (Fin ν → ℤ) × ℕ → Finset (Fin ν → ℤ) := fun q => G.ball q.1 q.2
  have hinj : Function.Injective ball := injective_supGeometry_ball
  set Ψ : Finset (Fin ν → ℤ) → ℝ → A := fun X r => Function.extend ball (fun q => -L q r) 0 X
  set b : Finset (Fin ν → ℤ) → ℝ :=
    Function.extend ball (fun q => C₁ * Real.exp (-(c₁ * logDampedExponent q.2))) 0
  have hdom : ∀ p : ℕ,
      IsDominatedPath (localRange ι) (fun x y => ((1 + dist x y) ^ p)⁻¹) b Ψ := fun p => by
    simp only [dist_eq_supGeometry]
    exact isDominatedPath_extend_ball G hinj hc₁ hC₁.le (L := fun q r => -L q r)
      (fun q r => neg_mem (hLp q r).1) (fun q r => (hLp q r).2.1.neg) (fun q => (hLc q).neg)
      (fun q r => (norm_neg _).trans_le (hLp q r).2.2) p
  refine ⟨b, Ψ, hdom, fun f hf' hfΦ X r => ?_, ?_⟩
  · by_cases hX : ∃ q, ball q = X
    swap
    · simp [Ψ, Function.extend_apply' _ _ X hX]
    obtain ⟨q, rfl⟩ := hX
    simp only [Ψ, hinj.extend_apply, map_neg, neg_inj]
    refine tendsto_nhds_unique (((map_continuous f).tendsto _).comp
      ((hLlim q).tendsto_at r)) (((hLlim q).tendsto_at r).congr fun j => ?_)
    exact (apply_volumePiece G E hP hW hmem hsa hamem f
      (fun T S x hx => hι.map_expect f hf' T hx) (fun i r => hfΦ _ (clamp_mem r) i.1)
      (fun i r => hΦ.map_derivInteraction f (fun s hs => hfΦ s hs i.1) (clamp_mem r)) j q r).symm
  intro D hD U hU α hα U' hU' s hs t ht e
  choose V hV1 hVu hV hVm _ hVD using fun n => exists_flowPropagator hΦ (Λ n) hW
  have heq : ∀ n, U n s t = V n s t := fun n =>
    (hVD n (D n) (hD n)).2 s hs (U n s) (hU n s hs) t ht
  have hgen : ∀ n r, ι (Λ n) (clampedGenerator Φ W (Λ n) r) = smearedEvolution W
      (LatticeDynamics.volumeHamiltonian G E (fun i => h i r) n)
      (LatticeDynamics.volumeHamiltonian G E (fun i => a i r) n) := fun n r => by
    rw [clampedGenerator_eq hΦ (Λ n) hR hW hodd r, map_smearedEvolution _ hW
      (LatticeDynamics.isSelfAdjoint_sum _ _ fun i _ => by
        rw [← includeHom_apply]
        exact (hΦ.isSelfAdjoint _ (clamp_mem r) _).map _), map_sum, map_sum]
    simp only [hι.apply_includeOp]
    rfl
  have hF := isSummableWeight_inv_one_add_dist_pow (ν := ν) le_rfl
  have hseq : Tendsto Λ atTop atTop := tendsto_atTop_atTop_of_monotone hΛ fun S => by
    obtain ⟨N, hN⟩ := E.exists_subset_volume S
    exact ⟨N, hN N le_rfl⟩
  have hlocal : ∀ (X : Finset (Fin ν → ℤ)), ∀ c ∈ localRange ι X,
      Tendsto (fun n => star (U' (Λ n) s t) * c * U' (Λ n) s t) atTop (𝓝 (α s t c)) := by
    intro X c hc
    have h1 : Tendsto (fun n => star (U' (Λ n) s t) * c * U' (Λ n) s t -
        star (ι (Λ n) (V n s t)) * c * ι (Λ n) (V n s t)) atTop (𝓝 0) :=
      tendsto_conj_sub_conj G E hP hinj hC hη hW hdec hmem hsa hnorm hamem hasa hanorm hhc hac
        hc₁ hf (fun q r => (hLp q r).1) (fun q r => (hLp q r).2.1) hLc
        (fun q r => (hLp q r).2.2) hLlim (U := fun j s t => ι (Λ j) (V j s t))
        (fun j s => by rw [hV1, map_one]) (fun j s t => Unitary.map_mem _ (hVu j s t))
        (fun j s t => hasDerivAt_map_propagator (ι (Λ j)) (hgen j t) (hV j s t))
        (fun j r s t => by rw [← map_mul, hVm]) hU' X hc hs ht
    simpa [heq] using h1.add (hα c s hs t ht)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨c, hc, hec⟩ := Metric.mem_closure_iff.1 (hι.dense e) (ε / 4) (by positivity)
  obtain ⟨X, c, rfl⟩ := mem_iUnion.1 hc
  obtain ⟨S₀, hS₀⟩ := exists_forall_norm_conj_sub_lt hP hι.dense hF (hdom (ν + 2)) (ι X c)
    (show 0 < ε / 4 by positivity)
  obtain ⟨n, hn1, hn2⟩ := ((hseq.eventually (eventually_ge_atTop S₀)).and (Metric.tendsto_nhds.1
    (hlocal X _ (apply_mem_localRange X c)) (ε / 4) (by positivity))).exists
  filter_upwards [eventually_ge_atTop S₀] with S hS
  rw [dist_eq_norm] at hec
  have hα1 : ‖α s t (ι X c) - α s t e‖ = ‖ι X c - e‖ := by
    rw [← map_sub, StarAlgEquiv.norm_map]
  calc dist (star (U' S s t) * e * U' S s t) (α s t e)
      ≤ ‖star (U' S s t) * (e - ι X c) * U' S s t‖ +
        (‖star (U' S s t) * ι X c * U' S s t - star (U' (Λ n) s t) * ι X c * U' (Λ n) s t‖ +
          dist (star (U' (Λ n) s t) * ι X c * U' (Λ n) s t) (α s t (ι X c)) +
          ‖α s t (ι X c) - α s t e‖) := by
        rw [dist_eq_norm, dist_eq_norm, show star (U' S s t) * e * U' S s t - α s t e =
          star (U' S s t) * (e - ι X c) * U' S s t +
          ((star (U' S s t) * ι X c * U' S s t - star (U' (Λ n) s t) * ι X c * U' (Λ n) s t) +
            (star (U' (Λ n) s t) * ι X c * U' (Λ n) s t - α s t (ι X c)) +
            (α s t (ι X c) - α s t e)) by simp only [mul_sub, sub_mul]; abel]
        exact (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) _)
    _ < ε := by
        have h1 := norm_star_mul_mul_le ((hU' S).mem_unitary s t) (e - ι X c)
        have h2 := hS₀ S (Λ n) hS hn1 _ _ (hU' S) (hU' (Λ n)) s hs t ht
        rw [hα1, norm_sub_rev (ι X c)]
        linarith

end Quantum.Lattice
