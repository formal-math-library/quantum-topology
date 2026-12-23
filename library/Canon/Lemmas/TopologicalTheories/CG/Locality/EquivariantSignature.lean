/-
Signatures of equivariantly local pairings at characters.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.DoubledSignature
import Canon.Lemmas.TopologicalTheories.CG.Locality.EquivariantLocal
import Canon.Lemmas.TopologicalTheories.CG.Locality.Intertwined

/-!
# Signatures at characters

Let a finite commutative group `G` act by isometries on a compact space, and let `d`, `φ`, `ψ` be
equivariantly local matrices over `ℂ[G]` with `φ ψ φ` homotopic to `φ`.  If a character `η` is
trivial on the isotropy groups, then at a character `χ` and at `χ η` the signatures of `φ` on the
cocycles agree: the dilated chain form is a periodic family intertwined near every orbit.

## Main results

* `FarTopology.CG.exists_radius_signature_charEval_eq`.
-/

open Matrix TopologicalFour.LTwo

noncomputable section

namespace FarTopology.CG

attribute [local instance] groupStarRing

variable {G : Type} [CommGroup G]

/-- Evaluation at a character of square matrices. -/
abbrev evalMatrix {J : Type} [Fintype J] [DecidableEq J] (χ : G →* Circle) :
    Matrix J J (MonoidAlgebra ℂ G) →+* Matrix J J ℂ :=
  (charEval χ).mapMatrix

/-- Evaluation commutes with the involutions. -/
theorem evalMatrix_star {J : Type} [Fintype J] [DecidableEq J] (χ : G →* Circle)
    (M : Matrix J J (MonoidAlgebra ℂ G)) : evalMatrix χ (star M) = star (evalMatrix χ M) :=
  charEval_conjTranspose χ M

/-- A hermitian pair gives one at every character. -/
theorem hermitianPair_eval {J : Type} [Fintype J] [DecidableEq J] (χ : G →* Circle)
    {d φ ψ : Matrix J J (MonoidAlgebra ℂ G)} (h : HermitianPair d φ ψ) :
    HermitianPair (evalMatrix χ d) (evalMatrix χ φ) (evalMatrix χ ψ) where
  mul_dd := by rw [← map_mul, h.mul_dd, map_zero]
  star_φ := by rw [← evalMatrix_star, h.star_φ]
  star_ψ := by rw [← evalMatrix_star, h.star_ψ]
  chain_φ := by rw [← evalMatrix_star, ← map_mul, h.chain_φ, map_mul]
  chain_ψ := by rw [← evalMatrix_star, ← map_mul, h.chain_ψ, map_mul]

/-- Evaluation of a matrix of blocks. -/
theorem evalMatrix_fromBlocks {J : Type} [Fintype J] [DecidableEq J] (χ : G →* Circle)
    (A B C D : Matrix J J (MonoidAlgebra ℂ G)) :
    evalMatrix χ (fromBlocks A B C D) =
      fromBlocks (evalMatrix χ A) (evalMatrix χ B) (evalMatrix χ C) (evalMatrix χ D) :=
  fromBlocks_map A B C D _

/-- The signature of a chain form dilated by a pseudo-inverse is twice that of the chain form. -/
theorem sig_dilation {J : Type} [Fintype J] [DecidableEq J] {A B : Matrix J J ℂ} (hA : star A = A)
    (hB : star B = B) (h1 : A * B * A = A) :
    (realForm (doubledPairing A B)).signatureOn ⊤ = 2 * (realForm A).signatureOn ⊤ := by
  have hp : HermitianPair (0 : Matrix J J ℂ) A B :=
    ⟨mul_zero 0, hA, hB, by simp, by simp⟩
  have h := signatureOn_doubledPairing hp (H := 0) (by simp [h1])
  have hz : cycles (0 : Matrix J J ℂ) = ⊤ := eq_top_iff.2 fun x _ => mem_cycles.2 (zero_mulVec x)
  have hz' : cycles (doubledDifferential (0 : Matrix J J ℂ)) = ⊤ := eq_top_iff.2 fun x _ =>
    mem_cycles.2 (by rw [doubledDifferential, conjTranspose_zero, fromBlocks_zero, zero_mulVec])
  rwa [hz, hz'] at h

variable {Y : Type*} [MetricSpace Y] [MulAction G Y] [IsIsometricSMul G Y]

/-- The dilated chain form of an equivariantly local pairing, with its inverse and its signatures
at the characters. -/
theorem exists_dilation [Fintype G] {J : Type} [Fintype J] [DecidableEq J] {p : J → Y} {r : ℝ}
    (hr : 0 ≤ r) {d φ ψ H : Matrix J J (MonoidAlgebra ℂ G)} (hd : IsEquivariantlyLocal p p r d)
    (hφ : IsEquivariantlyLocal p p r φ) (hψ : IsEquivariantlyLocal p p r ψ)
    (hH : IsEquivariantlyLocal p p r H) (h : HermitianPair d φ ψ)
    (hhom : φ * ψ * φ - φ = star d * H + H * d) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (q : K → Y)
      (D E : Matrix K K (MonoidAlgebra ℂ G)),
      IsEquivariantlyLocal q q (80 * r) D ∧ IsEquivariantlyLocal q q (80 * r) E ∧
      star D = D ∧ star E = E ∧ D * E = 1 ∧ E * D = 1 ∧
      ∀ χ : G →* Circle, (realForm (evalMatrix χ D)).signatureOn ⊤ =
        4 * (realForm (evalMatrix χ φ)).signatureOn (cycles (evalMatrix χ d)) := by
  obtain ⟨hp', hH', hG'⟩ := h.improve hhom
  set ψ' := ψ * φ * ψ with hψ'
  set H' := H * ψ * φ + H with hH'def
  set G' := ψ * H' * ψ with hG'def
  -- radii of the improved data
  have lψ' : IsEquivariantlyLocal p p (3 * r) ψ' := ((hψ.mul hφ).mul hψ).mono (by linarith)
  have lH' : IsEquivariantlyLocal p p (3 * r) H' :=
    (((hH.mul hψ).mul hφ).mono (by linarith)).add (hH.mono (by linarith))
  have lG' : IsEquivariantlyLocal p p (5 * r) G' := ((hψ.mul lH').mul hψ).mono (by linarith)
  have lone := isEquivariantlyLocal_one (G := G) p
  -- the doubled data
  have he := hermitianEquiv_doubled hp' hH' hG'
  set d₂ := doubledDifferential d with hd₂def
  set φ₂ := doubledPairing φ ψ' with hφ₂def
  set ψ₂ := fromBlocks ψ' (1 - ψ' * φ) (1 - φ * ψ') φ with hψ₂def
  set h₂ := fromBlocks (-(G' * φ)) (G' + G') (H' + H') (-(φ * G')) with hh₂def
  set p₂ := Sum.elim p p
  have lK : IsEquivariantlyLocal p p (4 * r) (1 - φ * ψ') :=
    (lone.mono (by linarith)).sub ((hφ.mul lψ').mono (by linarith))
  have lK' : IsEquivariantlyLocal p p (4 * r) (1 - ψ' * φ) :=
    (lone.mono (by linarith)).sub ((lψ'.mul hφ).mono (by linarith))
  have ld₂ : IsEquivariantlyLocal p₂ p₂ r d₂ := isEquivariantlyLocal_fromBlocks hd
    (isEquivariantlyLocal_zero r) (isEquivariantlyLocal_zero r) hd.conjTranspose
  have lφ₂ : IsEquivariantlyLocal p₂ p₂ (4 * r) φ₂ := isEquivariantlyLocal_fromBlocks
    (hφ.mono (by linarith)) lK lK' (lψ'.mono (by linarith))
  have lψ₂ : IsEquivariantlyLocal p₂ p₂ (4 * r) ψ₂ := isEquivariantlyLocal_fromBlocks
    (lψ'.mono (by linarith)) lK' lK (hφ.mono (by linarith))
  have lh₂ : IsEquivariantlyLocal p₂ p₂ (6 * r) h₂ := isEquivariantlyLocal_fromBlocks
    ((lG'.mul hφ).neg.mono (by linarith)) ((lG'.add lG').mono (by linarith))
    ((lH'.add lH').mono (by linarith)) ((hφ.mul lG').neg.mono (by linarith))
  -- the corrected homotopy and the pseudo-inverse
  obtain ⟨h', x, hh', hx, hxs, hhom₂, hTL⟩ := he.exists_correction
  have lg : IsEquivariantlyLocal p₂ p₂ (10 * r) (φ₂ * h₂ - star h₂ * φ₂) :=
    ((lφ₂.mul lh₂).mono (by linarith)).sub ((lh₂.conjTranspose.mul lφ₂).mono (by linarith))
  have lh' : IsEquivariantlyLocal p₂ p₂ (16 * r) h' := by
    rw [hh']
    exact (lh₂.mono (by linarith)).sub (((lψ₂.mul lg).mono (by linarith)).smul _)
  have lx : IsEquivariantlyLocal p₂ p₂ (16 * r) x := by
    rw [hx]
    exact ((((lh₂.conjTranspose.mul lg).mono (by linarith)).sub
      ((lg.mul lh₂).mono (by linarith))).smul _).neg
  set A := chainForm φ₂ d₂ with hA
  set B₀ := fromBlocks ψ₂ h' h'ᴴ x with hB₀
  have hφ₂s : φ₂ᴴ = φ₂ := he.star_φ
  have hψ₂s : ψ₂ᴴ = ψ₂ := he.star_ψ
  have hAs : star A = A := by
    simp only [hA, chainForm, star_eq_conjTranspose, fromBlocks_conjTranspose, hφ₂s,
      conjTranspose_conjTranspose, conjTranspose_zero]
  have hB₀s : star B₀ = B₀ := by
    simp only [hB₀, star_eq_conjTranspose, fromBlocks_conjTranspose, hψ₂s,
      conjTranspose_conjTranspose, (show xᴴ = x from hxs)]
  have hadj : φ₂ * ψ₂ + h'ᴴ * d₂ᴴ + d₂ᴴ * h'ᴴ = 1 := by
    have := congrArg star hhom₂
    simpa only [star_add, star_mul, he.star_φ, he.star_ψ, star_one, star_eq_conjTranspose] using
      this
  have hABA : A * B₀ * A = A := by
    have f1 : (φ₂ * ψ₂ + d₂ᴴ * h'ᴴ) * φ₂ + (φ₂ * h' + d₂ᴴ * x) * d₂ = φ₂ := by
      have := hTL
      simp only [star_eq_conjTranspose] at this
      simp only [add_mul]
      rw [← add_assoc]
      exact this
    have f2 : (φ₂ * ψ₂ + d₂ᴴ * h'ᴴ) * d₂ᴴ = d₂ᴴ := by
      rw [show φ₂ * ψ₂ + d₂ᴴ * h'ᴴ = 1 - h'ᴴ * d₂ᴴ by rw [← hadj]; abel, sub_mul, one_mul,
        mul_assoc, ← conjTranspose_mul, he.mul_dd, conjTranspose_zero, mul_zero, sub_zero]
    have hc2 : d₂ * ψ₂ = ψ₂ * d₂ᴴ := he.chain_ψ
    have f3 : d₂ * ψ₂ * φ₂ + d₂ * h' * d₂ = d₂ := by
      rw [mul_assoc, mul_assoc, ← mul_add, show ψ₂ * φ₂ + h' * d₂ = 1 - d₂ * h' by
        rw [← hhom₂]; abel, mul_sub, mul_one, ← mul_assoc, he.mul_dd, zero_mul, sub_zero]
    have f4 : d₂ * ψ₂ * d₂ᴴ = 0 := by
      rw [mul_assoc, ← hc2, ← mul_assoc, he.mul_dd, zero_mul]
    simp only [hA, hB₀, chainForm, fromBlocks_multiply, mul_zero, zero_mul, add_zero, f1, f2, f3,
      f4]
  set B := B₀ * A * B₀ with hB
  have hBs : star B = B := by rw [hB, star_mul, star_mul, hAs, hB₀s, mul_assoc]
  have hABA' : A * B * A = A :=
    calc A * (B₀ * A * B₀) * A = A * B₀ * A * B₀ * A := by simp only [mul_assoc]
      _ = A := by rw [hABA, hABA]
  have hBAB : B * A * B = B :=
    calc B₀ * A * B₀ * A * (B₀ * A * B₀)
        = B₀ * (A * B₀ * A) * B₀ * A * B₀ := by simp only [mul_assoc]
      _ = B₀ * A * B₀ * A * B₀ := by rw [hABA]
      _ = B₀ * (A * B₀ * A) * B₀ := by simp only [mul_assoc]
      _ = B₀ * A * B₀ := by rw [hABA]
  set p₄ := Sum.elim p₂ p₂
  have lA : IsEquivariantlyLocal p₄ p₄ (4 * r) A := isEquivariantlyLocal_fromBlocks lφ₂
    (ld₂.conjTranspose.mono (by linarith)) (ld₂.mono (by linarith)) (isEquivariantlyLocal_zero _)
  have lB₀ : IsEquivariantlyLocal p₄ p₄ (16 * r) B₀ := isEquivariantlyLocal_fromBlocks
    (lψ₂.mono (by linarith)) lh' lh'.conjTranspose lx
  have lB : IsEquivariantlyLocal p₄ p₄ (36 * r) B := ((lB₀.mul lA).mul lB₀).mono (by linarith)
  have lone₄ := isEquivariantlyLocal_one (G := G) p₄
  have l1 : IsEquivariantlyLocal p₄ p₄ (80 * r) (1 - A * B) :=
    (lone₄.mono (by linarith)).sub ((lA.mul lB).mono (by linarith))
  have l2 : IsEquivariantlyLocal p₄ p₄ (80 * r) (1 - B * A) :=
    (lone₄.mono (by linarith)).sub ((lB.mul lA).mono (by linarith))
  let _ := orbitPseudoMetric G Y
  have hdil := exists_isLocalPair_dilation hAs hBs hABA' hBAB (r := 36 * r) (by linarith)
    ((lA.mono (by linarith)).isLocal) lB.isLocal
  refine ⟨_, inferInstance, inferInstance, Sum.elim p₄ p₄, _, _,
    isEquivariantlyLocal_fromBlocks (lA.mono (by linarith)) l1 l2 (lB.mono (by linarith)),
    isEquivariantlyLocal_fromBlocks (lB.mono (by linarith)) l2 l1 (lA.mono (by linarith)),
    hdil.star_A, hdil.star_B, hdil.mul_AB.trans locus_univ, hdil.mul_BA.trans locus_univ,
    fun χ => ?_⟩
  have hpair := hermitianPair_eval χ hp'
  have e1 : evalMatrix χ (fromBlocks A (1 - A * B) (1 - B * A) B) =
      doubledPairing (evalMatrix χ A) (evalMatrix χ B) := by
    simp only [doubledPairing, evalMatrix_fromBlocks, map_sub, map_one, map_mul]
  have e2 : evalMatrix χ φ₂ = doubledPairing (evalMatrix χ φ) (evalMatrix χ ψ') := by
    simp only [hφ₂def, doubledPairing, evalMatrix_fromBlocks, map_sub, map_one, map_mul]
  have e3 : evalMatrix χ d₂ = doubledDifferential (evalMatrix χ d) := by
    rw [hd₂def, doubledDifferential, doubledDifferential, evalMatrix_fromBlocks, map_zero,
      ← star_eq_conjTranspose, evalMatrix_star]
    rfl
  have e4 : evalMatrix χ A =
      fromBlocks (evalMatrix χ φ₂) (evalMatrix χ d₂)ᴴ (evalMatrix χ d₂) 0 := by
    rw [hA, chainForm, evalMatrix_fromBlocks, map_zero, ← star_eq_conjTranspose, evalMatrix_star]
    rfl
  have hφ₂h : (evalMatrix χ φ₂).IsHermitian :=
    (evalMatrix_star χ φ₂).symm.trans (congrArg (evalMatrix χ) he.star_φ)
  rw [e1, sig_dilation (by rw [← evalMatrix_star, hAs]) (by rw [← evalMatrix_star, hBs])
    (by rw [← map_mul, ← map_mul, hABA']), e4, sig_chainForm hφ₂h, e2, e3,
    signatureOn_doubledPairing (H := evalMatrix χ H') hpair (by
      rw [← map_mul, ← map_mul, ← map_sub, hH', map_add, map_mul, map_mul, evalMatrix_star]
      rfl)]
  ring

/-- **Multiplying a character by one trivial on the isotropy groups keeps the signature.** -/
theorem exists_radius_signature_charEval_eq [Fintype G] [CompactSpace Y] (η : G →* Circle)
    (hη : ∀ (g : G) (x : Y), g • x = x → η g = 1) :
    ∃ r₀ > 0, ∀ (J : Type) [Fintype J] [DecidableEq J] (p : J → Y) (r : ℝ)
      (d φ ψ H : Matrix J J (MonoidAlgebra ℂ G)), 0 ≤ r → r ≤ r₀ →
      IsEquivariantlyLocal p p r d → IsEquivariantlyLocal p p r φ →
      IsEquivariantlyLocal p p r ψ → IsEquivariantlyLocal p p r H → HermitianPair d φ ψ →
      φ * ψ * φ - φ = star d * H + H * d → ∀ χ : G →* Circle,
        (realForm (evalMatrix (χ * η) φ)).signatureOn (cycles (evalMatrix (χ * η) d)) =
          (realForm (evalMatrix χ φ)).signatureOn (cycles (evalMatrix χ d)) := by
  classical
  obtain ⟨σ, hσ, hση⟩ := exists_trivial_radius η hη
  set ρ := σ / 3 with hρdef
  have hρ : 0 < ρ := div_pos hσ three_pos
  obtain ⟨t, -, htfin, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := Y)) (show 0 < ρ / 8 by positivity)
  have := htfin.fintype
  obtain ⟨k, ⟨e⟩⟩ : ∃ k, Nonempty (Fin k ≃ t) := ⟨_, ⟨(Fintype.equivFin t).symm⟩⟩
  choose hg hgauge using fun i : Fin k => exists_isometricGauge hση
    (show 3 * ρ ≤ σ by rw [hρdef]; linarith) (e i : Y)
  refine ⟨ρ / (640 * 8 ^ k), by positivity,
    fun J _ _ p r d φ ψ H hr hr₀ hd hφ hψ hH h hhom χ => ?_⟩
  obtain ⟨K, _, _, q, D, E, lD, lE, hDs, hEs, hDE, hED, hsig⟩ :=
    exists_dilation hr hd hφ hψ hH h hhom
  have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  have hrk : 8 ^ k * (80 * r) ≤ ρ / 8 := by
    calc 8 ^ k * (80 * r) ≤ 8 ^ k * (80 * (ρ / (640 * 8 ^ k))) := by gcongr
      _ = ρ / 8 := by field_simp; ring
  have hr80 : 80 * r ≤ ρ / 8 := (le_mul_of_one_le_left (by positivity) h8).trans hrk
  let C : Fin k → Set Y := fun i => {y | ∃ g : G, dist y (g • (e i : Y)) ≤ ρ / 8}
  have hC : ∀ y, ∃ i, y ∈ C i := fun y => by
    obtain ⟨b, hb, hby⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ y))
    exact ⟨e.symm ⟨b, hb⟩, 1, by rw [one_smul, Equiv.apply_symm_apply]; exact hby.le⟩
  have hval : ∀ i j (u v : K), (∃ z ∈ C i, ∃ b : G, dist (q u) (b • z) ≤ ρ / 8) →
      evalMatrix (χ * η ^ (j + 1)) D u v =
        (hg i (q u) : ℂ) * evalMatrix (χ * η ^ j) D u v * ((hg i (q v))⁻¹ : Circle) := by
    rintro i j u v ⟨z, ⟨a, ha⟩, b, hb⟩
    have hx : dist (q u) ((b * a) • (e i : Y)) ≤ ρ / 2 := by
      refine (dist_triangle _ (b • z) _).trans ?_
      rw [mul_smul, dist_smul]
      linarith
    have h1 : evalMatrix (χ * η ^ (j + 1)) D u v =
        ((hg i (q u) * (hg i (q v))⁻¹ : Circle) : ℂ) * evalMatrix (χ * η ^ j) D u v := by
      show charEval (χ * η ^ (j + 1)) (D u v) = _ * charEval (χ * η ^ j) (D u v)
      rw [pow_succ, ← mul_assoc]
      exact charEval_mul_eq _ _ fun g hne =>
        hgauge i (q u) (q v) g (b * a) hx ((lD u v g hne).trans (by linarith))
    rw [h1, Circle.coe_mul]
    ring
  let _ := orbitPseudoMetric G Y
  have hk := sig_eq_of_intertwined (p := q) (k := k) (C := C)
    (r := 80 * r) (ρ := ρ / 8) (N := Fintype.card G)
    (A := fun j => evalMatrix (χ * η ^ j) D) (B := fun j => evalMatrix (χ * η ^ j) E)
    hC (by positivity) hrk Fintype.card_pos
    (fun j => by
      have hN : η ^ Fintype.card G = 1 := MonoidHom.ext fun g => by
        rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one, map_one, MonoidHom.one_apply]
      simp [pow_add, hN])
    (fun j => {
      star_A := by rw [← evalMatrix_star, hDs]
      star_B := by rw [← evalMatrix_star, hEs]
      mul_AB := by rw [← map_mul, hDE, map_one, locus_univ]
      mul_BA := by rw [← map_mul, hED, map_one, locus_univ]
      mul_AQ := by rw [locus_univ, mul_one]
      mul_BQ := by rw [locus_univ, mul_one]
      local_A := fun u v hne => lD.isLocal u v fun h0 => hne (by simp [h0])
      local_B := fun u v hne => lE.isLocal u v fun h0 => hne (by simp [h0]) })
    (fun i u => hg i (q u))
    (fun i j u v hu => by
      obtain ⟨z, hzC, hz⟩ := hu
      obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        fun g : G => ‹MetricSpace Y›.dist (q u) (g • z)
      exact hval i j u v ⟨z, hzC, b, hb ▸ hz⟩) 1
  simp only [pow_one, pow_zero, mul_one, sig_eq, Int.cast_inj, hsig] at hk
  linarith

end FarTopology.CG
