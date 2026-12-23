/-
The first Chern class of the classes of triangles that differ by triply periodic domains.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.TripleShift

/-!
# The Chern pairing along the translates of a class of triangles

Suppose that every class of triangles with given vertices has translates by all triply periodic
domains and that the number `μ - 2 n_z` of a translate by `P` exceeds that of the class by a value
additive in `P` plus the square of `P`.  Then that additive value is the Chern pairing of the
class, a translate by `R` adds twice the intersection with `R` to it, and for a negative definite
triple the classes realise one coset of twice the lattice, each with square `l M⁻¹ l` and shift
`(l M⁻¹ l + n) / 4`.

## Main definitions

* `FloerAnalysis.HasQuadraticIndex`: translates exist and their index is quadratic.

## Main results

* `FloerAnalysis.HasQuadraticIndex.exists_pairing`: the Chern pairing exists and is additive.
* `FloerAnalysis.HasQuadraticIndex.pairing_translate`: its change along a translate.
* `FloerAnalysis.NegDefTriple.exists_translate_pairing`: the coset of realised values.
* `FloerAnalysis.NegDefTriple.hasTriangleShift_iff`: the shift from the values of the pairing.
-/

open scoped Manifold Topology Matrix
open Set Matrix HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- Sums of triply periodic domains are triply periodic. -/
theorem IsTriplyPeriodicDomain.sum {ι : Type*} [Fintype ι] {P : ι → S → ℤ} (w : ι → ℤ)
    (h : ∀ i, IsTriplyPeriodicDomain a b c z (P i)) :
    IsTriplyPeriodicDomain a b c z fun p => ∑ i, w i * P i p := by
  choose ja jb jc hb using h
  exact ⟨_, _, _, HasPeriodicBoundary.sum w hb⟩

/-- A combination of two boundaries is a boundary. -/
theorem HasPeriodicBoundary.combination {P P' : S → ℤ} {ja jb jc ja' jb' jc' : Fin d → ℤ}
    (m m' : ℤ) (h : HasPeriodicBoundary a b c z P ja jb jc)
    (h' : HasPeriodicBoundary a b c z P' ja' jb' jc') :
    HasPeriodicBoundary a b c z (m • P + m' • P') (m • ja + m' • ja') (m • jb + m' • jb')
      (m • jc + m' • jc') := by
  have := HasPeriodicBoundary.sum (P := ![P, P']) (ja := ![ja, ja']) (jb := ![jb, jb'])
    (jc := ![jc, jc']) ![m, m'] (Fin.forall_fin_two.2 ⟨h, h'⟩)
  convert this using 1 <;> funext i <;> simp [Fin.sum_univ_two]

/-- Sums, differences and multiples of triply periodic domains are triply periodic. -/
theorem IsTriplyPeriodicDomain.combination {P P' : S → ℤ} (m m' : ℤ)
    (h : IsTriplyPeriodicDomain a b c z P) (h' : IsTriplyPeriodicDomain a b c z P') :
    IsTriplyPeriodicDomain a b c z (m • P + m' • P') := by
  obtain ⟨_, _, _, hP⟩ := h
  obtain ⟨_, _, _, hP'⟩ := h'
  exact ⟨_, _, _, hP.combination m m' hP'⟩

/-- Minus a triply periodic domain is one. -/
theorem IsTriplyPeriodicDomain.neg {P : S → ℤ} (h : IsTriplyPeriodicDomain a b c z P) :
    IsTriplyPeriodicDomain a b c z (-P) := by
  simpa using h.combination (-1) 0 h

/-- Sums of two triply periodic domains are triply periodic. -/
theorem IsTriplyPeriodicDomain.add {P P' : S → ℤ} (h : IsTriplyPeriodicDomain a b c z P)
    (h' : IsTriplyPeriodicDomain a b c z P') : IsTriplyPeriodicDomain a b c z (P + P') := by
  simpa using h.combination 1 1 h'

/-- The square of a sum. -/
theorem HasIntersectionPairing.exists_add {P R : S → ℤ} {qP qR qPR qRP : ℤ}
    (hS : HasFreeSides a b c) (hP : HasIntersectionPairing a b c z P P qP)
    (hR : HasIntersectionPairing a b c z R R qR) (hPR : HasIntersectionPairing a b c z P R qPR)
    (hRP : HasIntersectionPairing a b c z R P qRP) (m : ℤ) :
    HasIntersectionPairing a b c z (R + m • P) (R + m • P) (qR + m * (qPR + qRP) + m * m * qP) := by
  obtain ⟨ja, jb, jc, -, -, -, hp, -⟩ := id hP
  obtain ⟨ka, kb, kc, -, -, -, hr, -⟩ := id hR
  have hsum : HasPeriodicBoundary a b c z (R + m • P) (ka + m • ja) (kb + m • jb) (kc + m • jc) := by
    simpa using hr.combination 1 m hp
  refine ⟨_, _, _, _, _, _, hsum, hsum, ?_⟩
  rw [hR.eq_sum hS hr hr (fun _ _ => rfl) fun _ _ => rfl,
    hP.eq_sum hS hp hp (fun _ _ => rfl) fun _ _ => rfl,
    hPR.eq_sum hS hp hr (fun _ _ => rfl) fun _ _ => rfl,
    hRP.eq_sum hS hr hp (fun _ _ => rfl) fun _ _ => rfl]
  simp only [sum_sum_eq_dotProduct, mulVec_add, dotProduct_add, add_dotProduct, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Every pair of triply periodic domains has an intersection number. -/
theorem IsTriplyPeriodicDomain.exists_intersectionPairing {P P' : S → ℤ}
    (h : IsTriplyPeriodicDomain a b c z P) (h' : IsTriplyPeriodicDomain a b c z P') :
    ∃ q, HasIntersectionPairing a b c z P P' q := by
  obtain ⟨ja, jb, jc, hP⟩ := h
  obtain ⟨ja', jb', jc', hP'⟩ := h'
  exact ⟨_, _, _, _, _, _, _, hP, hP', rfl⟩

variable [Nonempty S] {x y v : SymmetricProductSpace S d}

/-- Translations add. -/
theorem IsTranslatedBy.trans
    {ψ ψ' ψ'' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {P R : S → ℤ} (h : IsTranslatedBy ψ ψ' P) (h' : IsTranslatedBy ψ' ψ'' R) :
    IsTranslatedBy ψ ψ'' (P + R) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  refine ⟨k + k', fun p hp => ?_⟩
  obtain ⟨n, hn, hn'⟩ := hk p hp
  obtain ⟨m, hm, hm'⟩ := hk' p hp
  simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
    not_exists] at hp
  obtain rfl : m = n + P p + k := (existsUnique_isTriangleMultiplicity (a := range ∘ a)
    (b := range ∘ b) (c := range ∘ c) hp.1.1 hp.1.2 hp.2 ψ').unique hm hn'
  exact ⟨n, hn, by rwa [Pi.add_apply, show n + (P p + R p) + (k + k') = n + P p + k + R p + k' by
    ring]⟩

/-- The classes of triangles with vertices `x`, `y`, `v` have translates by all triply periodic
domains, and along a translate the number `μ - 2 n_z` changes by a value additive in the domain
plus the square of the domain. -/
structure HasQuadraticIndex (a b c : Fin d → Circle → S) (z : S)
    (x y v : SymmetricProductSpace S d) : Prop where
  /-- Translates exist. -/
  exists_translate : ∀ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
    (torus (range ∘ c)) x y v) (P : S → ℤ), IsTriplyPeriodicDomain a b c z P →
      ∃ ψ', IsTranslatedBy ψ ψ' P
  /-- Every class has a number `μ - 2 n_z`. -/
  exists_index : ∀ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
    x y v, ∃ F, HasShiftedIndex z ψ F
  /-- That number is quadratic along translates. -/
  quadratic : ∀ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
    x y v, ∃ L : (S → ℤ) → ℤ,
      (∀ P P', IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z P' →
        L (P + P') = L P + L P') ∧
      (∀ P P', IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z P' →
        EqOn P P' (offTriple a b c) → L P = L P') ∧
      ∀ ψ' P q F F', IsTriplyPeriodicDomain a b c z P → IsTranslatedBy ψ ψ' P →
        HasIntersectionPairing a b c z P P q → HasShiftedIndex z ψ F → HasShiftedIndex z ψ' F' →
          F' = F + L P + q

namespace HasQuadraticIndex

variable (hQ : HasQuadraticIndex a b c z x y v)
  {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
include hQ

/-- **The Chern pairing exists, is unique and is additive.** -/
theorem exists_pairing (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
    (torus (range ∘ c)) x y v) :
    ∃ L : (S → ℤ) → ℤ,
      (∀ P P', IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z P' →
        L (P + P') = L P + L P') ∧
      (∀ P P', IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z P' →
        EqOn P P' (offTriple a b c) → L P = L P') ∧
      ∀ P, IsTriplyPeriodicDomain a b c z P →
        ∀ l, HasTriangleChernPairing z ψ P l ↔ l = L P := by
  obtain ⟨L, hadd, hcongr, hq⟩ := hQ.quadratic ψ
  refine ⟨L, hadd, hcongr, fun P hP l => ?_⟩
  obtain ⟨ja, jb, jc, hb⟩ := id hP
  have h1 : HasIntersectionPairing a b c z P P
      (∑ i, ∑ j, jb i * jc j * algebraicIntersection (b i) (c j)) :=
    ⟨_, _, _, _, _, _, hb, hb, rfl⟩
  have h2 : HasIntersectionPairing a b c z (-P) (-P)
      (∑ i, ∑ j, jb i * jc j * algebraicIntersection (b i) (c j)) := by
    have hb' : HasPeriodicBoundary a b c z (-P) (-ja) (-jb) (-jc) := by
      simpa using hb.combination (-1) 0 hb
    exact ⟨_, _, _, _, _, _, hb', hb', by simp⟩
  have hLn : L (-P) = -L P := by
    have h00 := hadd P (-P) hP hP.neg
    have h0 : IsTriplyPeriodicDomain a b c z 0 := by simpa using hP.combination 0 0 hP
    have hz := hadd 0 0 h0 h0
    rw [add_zero] at hz
    rw [add_neg_cancel] at h00
    linarith
  obtain ⟨F, hF⟩ := hQ.exists_index ψ
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, f₁, f₂, e⟩
    have e₁ := hq ψ₁ P _ F F₁ hP t₁ h1 hF f₁
    have e₂ := hq ψ₂ (-P) _ F F₂ hP.neg t₂ h2 hF f₂
    linarith
  · rintro rfl
    obtain ⟨ψ₁, t₁⟩ := hQ.exists_translate ψ P hP
    obtain ⟨ψ₂, t₂⟩ := hQ.exists_translate ψ (-P) hP.neg
    obtain ⟨F₁, f₁⟩ := hQ.exists_index ψ₁
    obtain ⟨F₂, f₂⟩ := hQ.exists_index ψ₂
    refine ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, f₁, f₂, ?_⟩
    have e₁ := hq ψ₁ P _ F F₁ hP t₁ h1 hF f₁
    have e₂ := hq ψ₂ (-P) _ F F₂ hP.neg t₂ h2 hF f₂
    linarith

/-- **A translate by `R` adds twice the symmetrised intersection with `R` to the pairing.** -/
theorem pairing_translate (hS : HasFreeSides a b c) {R P : S → ℤ}
    (ht : IsTranslatedBy ψ ψ' R) (hR : IsTriplyPeriodicDomain a b c z R)
    (hP : IsTriplyPeriodicDomain a b c z P) {qPR qRP l l' : ℤ}
    (hPR : HasIntersectionPairing a b c z P R qPR) (hRP : HasIntersectionPairing a b c z R P qRP)
    (hl : HasTriangleChernPairing z ψ P l) (hl' : HasTriangleChernPairing z ψ' P l') :
    l' = l + qPR + qRP := by
  obtain ⟨qR, hqR⟩ := hR.exists_intersectionPairing hR
  obtain ⟨L, hadd, -, hq⟩ := hQ.quadratic ψ
  obtain ⟨F, hF⟩ := hQ.exists_index ψ
  obtain ⟨ja, jb, jc, hb⟩ := id hP
  have hb' : HasPeriodicBoundary a b c z (-P) (-ja) (-jb) (-jc) := by
    simpa using hb.combination (-1) 0 hb
  set qP := ∑ i, ∑ j, jb i * jc j * algebraicIntersection (b i) (c j) with hqPdef
  have hqP : HasIntersectionPairing a b c z P P qP := ⟨_, _, _, _, _, _, hb, hb, rfl⟩
  have hqN : HasIntersectionPairing a b c z (-P) (-P) qP :=
    ⟨_, _, _, _, _, _, hb', hb', by simp [hqPdef]⟩
  have hsum₁ := HasIntersectionPairing.exists_add hS hqP hqR hPR hRP 1
  have hsum₂ := HasIntersectionPairing.exists_add hS hqP hqR hPR hRP (-1)
  rw [one_smul] at hsum₁
  rw [neg_one_smul] at hsum₂
  -- the four classes as translates of `ψ`
  obtain ⟨φ₁, φ₂, G₁, G₂, u₁, u₂, g₁, g₂, e⟩ := hl
  obtain ⟨χ₁, χ₂, K₁, K₂, w₁, w₂, k₁, k₂, e'⟩ := hl'
  have a₁ := hq φ₁ P qP F G₁ hP u₁ hqP hF g₁
  have a₂ := hq φ₂ (-P) qP F G₂ hP.neg u₂ hqN hF g₂
  have b₁ := hq χ₁ (R + P) _ F K₁ (hR.add hP) (ht.trans w₁) hsum₁ hF k₁
  have b₂ := hq χ₂ (R + -P) _ F K₂ (hR.add hP.neg) (ht.trans w₂) hsum₂ hF k₂
  rw [hadd R P hR hP] at b₁
  rw [hadd R (-P) hR hP.neg] at b₂
  linarith

end HasQuadraticIndex

namespace NegDefTriple

variable {n : ℕ} {P : Fin n → S → ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
  (H : NegDefTriple a b c z P M) (hQ : HasQuadraticIndex a b c z x y v)
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}

omit [Nonempty S] in
include H in
/-- The matrix of the intersection numbers is symmetric. -/
theorem transpose_eq : Mᵀ = M := by
  ext i j
  simpa using H.negDef.isHermitian.apply i j

include H hQ

/-- **The realised values of the pairing fill a coset of twice the lattice.** -/
theorem exists_translate_pairing {l : Fin n → ℤ}
    (hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i)) (w : Fin n → ℤ) :
    ∃ ψ', IsTranslatedBy ψ ψ' (fun p => ∑ i, w i * P i p) ∧
      ∀ i, HasTriangleChernPairing z ψ' (P i) (l i + 2 * (M *ᵥ w) i) := by
  classical
  have hR := IsTriplyPeriodicDomain.sum w H.periodic
  obtain ⟨ψ', ht⟩ := hQ.exists_translate ψ _ hR
  refine ⟨ψ', ht, fun i => ?_⟩
  obtain ⟨K, -, -, hK⟩ := hQ.exists_pairing ψ'
  have hk := (hK _ (H.periodic i) _).2 rfl
  obtain ⟨q₁, h₁⟩ := (H.periodic i).exists_intersectionPairing hR
  obtain ⟨q₂, h₂⟩ := hR.exists_intersectionPairing (H.periodic i)
  have e₁ : q₁ = (M *ᵥ w) i := by
    have := h₁.eq_linearCombination H.free H.periodic H.pairing (m := 1) (m' := 1)
      (Pi.single i 1) w (fun p _ => by simp [Pi.single_apply]) (fun p _ => by simp)
    simpa using this
  have e₂ : q₂ = (M *ᵥ w) i := by
    have := h₂.eq_linearCombination H.free H.periodic H.pairing (m := 1) (m' := 1)
      w (Pi.single i 1) (fun p _ => by simp) (fun p _ => by simp [Pi.single_apply])
    rw [dotProduct_mulVec, dotProduct_single, ← mulVec_transpose, H.transpose_eq] at this
    simpa using this
  have e := hQ.pairing_translate H.free ht hR (H.periodic i) h₁ h₂ (hl i) hk
  rwa [e, e₁, e₂, show l i + (M *ᵥ w) i + (M *ᵥ w) i = l i + 2 * (M *ᵥ w) i by ring] at hk

/-- **The square of a class is `l M⁻¹ l`** for its values `l` on the spanning domains. -/
theorem hasTriangleChernSquare_iff {l : Fin n → ℤ}
    (hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i)) {q : ℚ} :
    HasTriangleChernSquare z ψ q ↔
      q = (fun i => (l i : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (l i : ℚ) := by
  classical
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing ψ
  have hlL : ∀ i, l i = L (P i) := fun i => (hL _ (H.periodic i) _).1 (hl i)
  refine ⟨fun hq => ?_, ?_⟩
  · obtain ⟨l', hl', rfl⟩ := H.square_eq hq
    rw [show l' = l from funext fun i => ((hL _ (H.periodic i) _).1 (hl' i)).trans (hlL i).symm]
  rintro rfl
  set Q : Matrix (Fin n) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hdet : M.det ≠ 0 := fun h0 => by
    have := (isUnit_det_of_negDef H.negDef).ne_zero
    rw [show M.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix M from rfl, ← RingHom.map_det,
      h0, map_zero] at this
    exact this rfl
  -- `M w = m l` with `m = det²`
  set m : ℤ := M.det * M.det with hm
  set w : Fin n → ℤ := M.det • (M.adjugate *ᵥ l) with hw
  have hMw : M *ᵥ w = m • l := by
    rw [hw, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, hm]
  have hm0 : 0 < m := mul_self_pos.2 hdet
  have hR := IsTriplyPeriodicDomain.sum w H.periodic
  obtain ⟨Qi, hQi⟩ := hR.exists_intersectionPairing hR
  have hQv : Qi = w ⬝ᵥ M *ᵥ w := by
    simpa using hQi.eq_linearCombination H.free H.periodic H.pairing (m := 1) (m' := 1) w w
      (fun p _ => by simp) fun p _ => by simp
  refine ⟨_, m, Qi, hm0, hQi, fun R hRp => ?_, ?_⟩
  · refine ⟨L R, (hL R hRp _).2 rfl, ?_⟩
    obtain ⟨q₁, h₁⟩ := hR.exists_intersectionPairing hRp
    obtain ⟨k, r, hk, hr⟩ := H.span R hRp
    have e := h₁.eq_linearCombination H.free H.periodic H.pairing (m := 1) (m' := k) w r
      (fun p _ => by simp) hr
    -- the pairing is additive, so `k L R = ∑ r_i l_i`
    have h0 : L 0 = 0 := by
      have hz : IsTriplyPeriodicDomain a b c z 0 := by simpa using hRp.combination 0 0 hRp
      have := hadd 0 0 hz hz
      rw [add_zero] at this
      linarith
    have hmul : ∀ {T : S → ℤ}, IsTriplyPeriodicDomain a b c z T → ∀ j : ℤ, L (j • T) = j * L T := by
      intro T hT j
      have hp : ∀ j : ℤ, IsTriplyPeriodicDomain a b c z (j • T) := fun j => by
        simpa using hT.combination j 0 hT
      induction j with
      | zero => simpa using h0
      | succ j ih => rw [add_smul, one_smul, hadd _ _ (hp j) hT, ih]; ring
      | pred j ih =>
        have := hadd _ _ (hp (-(j : ℤ) - 1)) hT
        rw [sub_smul, one_smul, sub_add_cancel, ih] at this
        rw [sub_smul, one_smul]
        linarith
    have hsum : ∀ s : Finset (Fin n), IsTriplyPeriodicDomain a b c z (∑ i ∈ s, r i • P i) ∧
        L (∑ i ∈ s, r i • P i) = ∑ i ∈ s, r i * l i := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨by simpa using hRp.combination 0 0 hRp, by simpa using h0⟩
      | insert i s his ih =>
        have hi : IsTriplyPeriodicDomain a b c z (r i • P i) := by
          simpa using (H.periodic i).combination (r i) 0 hRp
        rw [Finset.sum_insert his, Finset.sum_insert his]
        exact ⟨hi.add ih.1, by rw [hadd _ _ hi ih.1, hmul (H.periodic i), ih.2, hlL i]⟩
    have hkL : k * L R = ∑ i, r i * l i := by
      rw [← (hsum Finset.univ).2, ← hmul hRp]
      refine hcongr _ _ (by simpa using hRp.combination k 0 hRp) (hsum _).1 fun p hp => ?_
      simp [hr p hp, Finset.sum_apply]
    have : q₁ = m * L R := by
      refine mul_left_cancel₀ hk ?_
      rw [one_mul] at e
      rw [e, dotProduct_mulVec, ← mulVec_transpose, H.transpose_eq, hMw, smul_dotProduct,
        dotProduct_comm, smul_eq_mul, mul_left_comm, hkL]
      rfl
    exact this ▸ h₁
  · have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm0.ne'
    have hMw' : Q *ᵥ (fun i => (w i : ℚ)) = (m : ℚ) • fun i => (l i : ℚ) := funext fun i => by
      simpa [Q, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (congrFun hMw i)
    rw [← dotProduct_inv_mulVec_unique (isUnit_det_of_negDef H.negDef) hm' hMw', hQv]
    simp [mulVec, dotProduct]

/-- **The shift of a class of a negative definite two-handle triple** on `n` components is
`(l M⁻¹ l + n) / 4`. -/
theorem hasTriangleShift_iff (hT : IsTwoHandleTriple a b c z n) {l : Fin n → ℤ}
    (hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i)) {r : ℚ} :
    HasTriangleShift z n ψ r ↔
      r = ((fun i => (l i : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun i => (l i : ℚ)) + n) / 4 := by
  refine ⟨fun hr => ?_, ?_⟩
  · obtain ⟨q, hq, -, rfl⟩ := H.shift_eq hr
    rw [(H.hasTriangleChernSquare_iff hQ hl).1 hq]
  rintro rfl
  refine ⟨hT, _, -(n : ℤ), (H.hasTriangleChernSquare_iff hQ hl).2 rfl,
    ⟨n, P, M, H.periodic, H.span, H.pairing, ?_⟩, ?_⟩
  · have hQ' := negDef_map_ratCast H.negDef
    rw [Matrix.map_map, show ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = Int.cast from
      funext fun x => Rat.cast_intCast x] at hQ'
    rw [signature_of_negDef hQ', Fintype.card_fin]
  · push_cast
    ring

end NegDefTriple

end FloerAnalysis
