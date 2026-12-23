/-
Non-degeneracy of the symplectic form of the twisted surface.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TorusBlock

/-!
# The form of the twisted surface has no radical

At every tuple of the chart a tangent vector orthogonal to all others is zero: up to an
infinitesimal conjugation the pairs on one commutator remove it block by block, and the block of
the torus removes the conjugation, the slice being transversal to conjugation.

## Main results

* `FarTopology.SkeinFloer.twistedSurfaceForm_separatingLeft`: at every tuple of the chart.
* `FarTopology.SkeinFloer.eq_zero_of_twistedSurfaceForm_eq_zero`: at the representations.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} {x : SurfaceTuple g}

/-- The crossed homomorphism of zero values. -/
theorem blockCocycle_zero {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
    (ad : G →* Module.End ℂ M) (A B : G) (m : ℕ) : blockCocycle ad A B 0 0 m = 0 := by
  unfold blockCocycle
  split <;> simp

/-- The tangent vector with given right translates at the generators of one block. -/
def blockVector (x : SurfaceTuple g) (i : Fin g) (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    SurfaceTuple g := fun s =>
  Matrix.of.symm (if s = Sum.inl i then a * matrixAt x s
    else if s = Sum.inr i then b * matrixAt x s else 0)

/-- The infinitesimal conjugation by `X`. -/
def conjVector (x : SurfaceTuple g) (X : Matrix (Fin 2) (Fin 2) ℂ) : SurfaceTuple g := fun s =>
  Matrix.of.symm (X * matrixAt x s - matrixAt x s * X)

section

variable (hx : ∀ s, (matrixAt x s).det = 1)

/-- The element before a block. -/
def prefixSpecial (c : ℕ) (hc : c ≤ g) : SL(2, ℂ) :=
  ⟨Matrix.of (prefixArray (4 * c) x), (hasLogDerivAt_prefixArray hx c hc).1⟩

/-- The elements before consecutive blocks differ by a commutator. -/
theorem prefixSpecial_succ (i : Fin g) : prefixSpecial hx (i.1 + 1) i.2 =
    prefixSpecial hx i.1 i.2.le * (specialAt hx (Sum.inl i) * specialAt hx (Sum.inr i) *
      (specialAt hx (Sum.inl i))⁻¹ * (specialAt hx (Sum.inr i))⁻¹) := by
  refine Subtype.ext ((prefixArray_surface x i (m := 4) le_rfl).trans ?_)
  show _ = Matrix.of (prefixArray (4 * i.1) x) * (matrixAt x (Sum.inl i) * matrixAt x (Sum.inr i) *
    (matrixAt x (Sum.inl i)).adjugate * (matrixAt x (Sum.inr i)).adjugate)
  simp [commutatorLetters, Matrix.mul_assoc]

/-- The prefix at the end of a block. -/
theorem prefixDeriv_succ (i : Fin g) {v : SurfaceTuple g}
    (hv : ∀ s, (letterVariation x v s).trace = 0) :
    prefixDeriv (4 * (i.1 + 1)) x v = prefixDeriv (4 * i.1) x v +
      conjAction (prefixSpecial hx i.1 i.2.le) (blockCocycle conjAction
        (specialAt hx (Sum.inl i)) (specialAt hx (Sum.inr i))
        (letterVariation x v (Sum.inl i)) (letterVariation x v (Sum.inr i)) 4) :=
  prefixDeriv_block hx i (m := 4) le_rfl hv

include hx in
/-- The right translates of an infinitesimal conjugation. -/
theorem letterVariation_conjVector (X : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin g ⊕ Fin g) :
    letterVariation x (conjVector x X) s = X - conjAction (specialAt hx s) X := by
  rw [letterVariation, conjVector, Equiv.apply_symm_apply, Matrix.sub_mul, Matrix.mul_assoc X,
    mul_adjugate, hx s, one_smul, Matrix.mul_one]
  rfl

include hx in
/-- The right translates of a vector on one block. -/
theorem letterVariation_blockVector (i : Fin g) (a b : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin g ⊕ Fin g) : letterVariation x (blockVector x i a b) s =
      if s = Sum.inl i then a else if s = Sum.inr i then b else 0 := by
  rw [letterVariation, blockVector, Equiv.apply_symm_apply]
  split_ifs <;> simp [Matrix.mul_assoc, mul_adjugate, hx]

include hx in
/-- An infinitesimal conjugation along the prefixes. -/
theorem prefixDeriv_conjVector (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ c (hc : c ≤ g), prefixDeriv (4 * c) x (conjVector x X) =
      X - conjAction (prefixSpecial hx c hc) X := by
  have hv : ∀ s, (letterVariation x (conjVector x X) s).trace = 0 := fun s => by
    rw [letterVariation_conjVector hx, Matrix.trace_sub, trace_conjAction, sub_self]
  intro c hc
  induction c with
  | zero =>
    rw [show prefixSpecial hx 0 hc = 1 from Subtype.ext (by simp [prefixSpecial, prefixArray]; rfl),
      map_one]
    simp [prefixDeriv_zero]
  | succ c ih =>
    rw [prefixDeriv_succ hx ⟨c, hc⟩ hv, ih (by omega), letterVariation_conjVector hx,
      letterVariation_conjVector hx, blockCocycle_conj, prefixSpecial_succ hx ⟨c, hc⟩, map_sub,
      ← Module.End.mul_apply, ← map_mul]
    abel

/-- A linear functional is given on the traceless matrices by a traceless matrix. -/
theorem exists_traceForm₂_eq (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Z.trace = 0 ∧
      ∀ G : Matrix (Fin 2) (Fin 2) ℂ, G.trace = 0 → traceForm₂ Z G = φ G := by
  refine ⟨!![φ !![1, 0; 0, -1] / 2, φ !![0, 0; 1, 0]; φ !![0, 1; 0, 0],
    -(φ !![1, 0; 0, -1] / 2)], by simp [Matrix.trace_fin_two], fun G hG => ?_⟩
  rw [Matrix.trace_fin_two] at hG
  have hdec : G = G 0 0 • !![1, 0; 0, -1] + G 0 1 • !![0, 1; 0, 0] +
      G 1 0 • !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination hG
  conv_rhs => rw [hdec]
  simp only [map_add, map_smul, smul_eq_mul]
  change (_ * G).trace = _
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  linear_combination (-(φ !![1, 0; 0, -1]) / 2) * hG

include hx in
/-- The product along the surface of an infinitesimal conjugation and a tangent vector. -/
theorem surfacePairing_conjVector (X : Matrix (Fin 2) (Fin 2) ℂ) {u : SurfaceTuple g}
    (hu : ∀ s, (letterVariation x u s).trace = 0) :
    surfacePairing x hx (conjVector x X) u =
      traceForm₂ (prefixDeriv (4 * g) x u)
          (commutatorProduct x * X * (commutatorProduct x).adjugate) +
        traceForm₂ (prefixDeriv (4 * g) x u) X := by
  have hw : ∀ s, (letterVariation x (conjVector x X) s).trace = 0 := fun s => by
    rw [letterVariation_conjVector hx, Matrix.trace_sub, trace_conjAction, sub_self]
  let φ : ℕ → ℂ := fun c => if hc : c ≤ g then
    traceForm₂ (prefixDeriv (4 * c) x u) (conjAction (prefixSpecial hx c hc) X) +
      traceForm₂ (prefixDeriv (4 * c) x u) X else 0
  have hsum : surfacePairing x hx (conjVector x X) u = φ g - φ 0 := by
    rw [← Finset.sum_range_sub φ, ← Fin.sum_univ_eq_sum_range (fun c => φ (c + 1) - φ c),
      surfacePairing]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [φ, dif_pos i.2.le, dif_pos (show i.1 + 1 ≤ g from i.2)]
    rw [← show 4 * (i.1 + 1) = 4 * i.1 + 4 by ring, prefixDeriv_succ hx i hu,
      prefixDeriv_succ hx i hw, prefixDeriv_conjVector hx X i.1 i.2.le,
      letterVariation_conjVector hx, letterVariation_conjVector hx, blockCocycle_conj,
      blockPairing_swap, blockPairing_conj traceForm₂_conjAction traceForm₂_comm,
      prefixSpecial_succ hx i]
    simp only [add_sub_cancel_left, map_sub, map_add, map_mul, Module.End.mul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, traceForm₂_conjAction,
      traceForm₂_comm X (conjAction (prefixSpecial hx i.1 i.2.le) _),
      traceForm₂_comm X (blockCocycle conjAction _ _ _ _ _)]
    ring
  have hzero : φ 0 = 0 := by simp [φ, prefixDeriv_zero]
  rw [hsum, hzero, sub_zero]
  simp only [φ, dif_pos le_rfl]
  rw [conjAction_apply, show (prefixSpecial hx g le_rfl).1 = commutatorProduct x from
    prefixArray_four_mul x]

variable {u : SurfaceTuple g} (hu : ∀ s, (letterVariation x u s).trace = 0)
  (hcor : ∀ w, (∀ s, (letterVariation x w s).trace = 0) → surfacePairing x hx u w +
    traceForm₂ (prefixDeriv (4 * g) x u) (prefixDeriv (4 * g) x w) = 0)

include hx hu hcor in
/-- A vector with no corrected product along the surface vanishes on every block. -/
theorem letterVariation_eq_zero_of_surfacePairing (c : ℕ) (hc : c ≤ g) :
    prefixDeriv (4 * c) x u = 0 ∧ ∀ i : Fin g, i.1 < c →
      letterVariation x u (Sum.inl i) = 0 ∧ letterVariation x u (Sum.inr i) = 0 := by
  induction c with
  | zero => exact ⟨prefixDeriv_zero x u, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ c ih =>
    obtain ⟨hE, hbelow⟩ := ih (by omega)
    set i : Fin g := ⟨c, hc⟩ with hi
    set A := specialAt hx (Sum.inl i) with hA
    set B := specialAt hx (Sum.inr i) with hB
    set a := letterVariation x u (Sum.inl i) with ha
    set b := letterVariation x u (Sum.inr i) with hb
    have key : ∀ a' b' : Matrix (Fin 2) (Fin 2) ℂ, a'.trace = 0 → b'.trace = 0 →
        blockPairing conjAction traceForm₂ A B a b a' b' +
          traceForm₂ (blockCocycle conjAction A B a b 4)
            (blockCocycle conjAction A B a' b' 4) = 0 := by
      intro a' b' ha' hb'
      set w := blockVector x i a' b' with hwdef
      have hlw : ∀ j : Fin g, letterVariation x w (Sum.inl j) = (if j = i then a' else 0) ∧
          letterVariation x w (Sum.inr j) = (if j = i then b' else 0) := fun j => by
        simp [hwdef, letterVariation_blockVector hx]
      have hw : ∀ s, (letterVariation x w s).trace = 0 := fun s => by
        rw [hwdef, letterVariation_blockVector hx]
        split_ifs <;> simp [ha', hb']
      set Fw := conjAction (prefixSpecial hx c (by omega))
        (blockCocycle conjAction A B a' b' 4) with hFw
      have hEw : ∀ n ≤ g, prefixDeriv (4 * n) x w = if c < n then Fw else 0 := by
        intro n hn
        induction n with
        | zero => simp [prefixDeriv_zero]
        | succ n ihn =>
          rw [prefixDeriv_succ hx ⟨n, hn⟩ hw, ihn (by omega), (hlw _).1, (hlw _).2]
          rcases eq_or_ne n c with rfl | hne
          · simp [hi, hFw, hA, hB]
          · rw [if_neg (fun h => hne (congrArg Fin.val h)),
              if_neg (fun h => hne (congrArg Fin.val h)), blockCocycle_zero, map_zero, add_zero]
            exact if_congr (by omega) rfl rfl
      let ψ : ℕ → ℂ := fun n =>
        traceForm₂ Fw (prefixDeriv (4 * (if c < n then n else c + 1)) x u)
      have h := (hcor w hw).symm
      rw [surfacePairing] at h
      have hterm : ∀ j : Fin g,
          traceForm₂ (prefixDeriv (4 * j.1) x u)
              (prefixDeriv (4 * j.1 + 4) x w - prefixDeriv (4 * j.1) x w) -
            traceForm₂ (prefixDeriv (4 * j.1) x w)
              (prefixDeriv (4 * j.1 + 4) x u - prefixDeriv (4 * j.1) x u) +
            blockPairing conjAction traceForm₂ (specialAt hx (Sum.inl j))
              (specialAt hx (Sum.inr j)) (letterVariation x u (Sum.inl j))
              (letterVariation x u (Sum.inr j)) (letterVariation x w (Sum.inl j))
              (letterVariation x w (Sum.inr j)) =
          (if j = i then blockPairing conjAction traceForm₂ A B a b a' b' else 0) -
            (ψ (j.1 + 1) - ψ j.1) := by
        intro j
        rw [← show 4 * (j.1 + 1) = 4 * j.1 + 4 by ring, hEw j.1 j.2.le, hEw (j.1 + 1) j.2,
          (hlw j).1, (hlw j).2]
        rcases lt_trichotomy j.1 c with hj | hj | hj
        · obtain ⟨h1, h2⟩ := hbelow j hj
          have hne : j ≠ i := fun h => hj.ne (congrArg Fin.val h)
          simp [ψ, h1, h2, hne, show ¬ c < j.1 by omega, show ¬ c < j.1 + 1 by omega,
            blockPairing, blockCocycle_zero]
        · obtain rfl : j = i := Fin.ext hj
          simp [ψ, hi, hE, hA, hB, ha, hb]
        · have hne : j ≠ i := fun h => hj.ne' (congrArg Fin.val h)
          simp [ψ, hne, hj, show c < j.1 + 1 by omega, blockPairing, blockCocycle_zero]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ i), Fin.sum_univ_eq_sum_range (fun n => ψ (n + 1) - ψ n),
        Finset.sum_range_sub ψ] at h
      simp only [ψ, if_pos (show c < g by omega), show ¬ c < 0 by omega, if_false] at h
      rw [hEw g le_rfl, if_pos (show c < g by omega),
        traceForm₂_comm (prefixDeriv (4 * g) x u) Fw] at h
      rw [prefixDeriv_succ hx i hu, show prefixDeriv (4 * i.1) x u = 0 from hE, zero_add, hFw,
        traceForm₂_conjAction, traceForm₂_comm (blockCocycle conjAction A B a' b' 4)] at h
      linear_combination -h
    obtain ⟨ha0, hb0⟩ := eq_zero_of_blockPairing_eq_zero (A := A) (B := B) (hu _) (hu _) key
    refine ⟨?_, fun j hj => ?_⟩
    · rw [show c + 1 = i.1 + 1 from rfl, prefixDeriv_succ hx i hu,
        show prefixDeriv (4 * i.1) x u = 0 from hE, ha0, hb0, blockCocycle_zero,
        map_zero, add_zero]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
      · exact hbelow j hlt
      · obtain rfl : j = i := Fin.ext heq
        exact ⟨ha0, hb0⟩

end

/-- **Non-degeneracy.**  At a tuple of the chart a tangent vector which the form pairs to zero
with every tangent vector is zero. -/
theorem twistedSurfaceForm_separatingLeft (hx : x ∈ twistedNeighbourhood g)
    {u : SurfaceTuple g} (hu : ∀ s, (letterVariation x u s).trace = 0)
    (hrad : ∀ w, (∀ s, (letterVariation x w s).trace = 0) →
      twistedSurfaceForm stabilise x u w = 0) :
    u = 0 := by
  obtain ⟨hx, hC⟩ := hx
  set C := commutatorProduct x with hCdef
  have hdet : C.det = 1 := det_commutatorProduct_of_det hx
  set F : SurfaceTuple g → Matrix (Fin 2) (Fin 2) ℂ := fun v => prefixDeriv (4 * g) x v with hF
  have hFt : ∀ {v : SurfaceTuple g}, (∀ s, (letterVariation x v s).trace = 0) →
      (F v).trace = 0 := fun hv => trace_prefixDeriv hx hv g le_rfl
  have hadd : ∀ F₁ F₂ G, torusPairing hC (F₁ - F₂) G =
      torusPairing hC F₁ G - torusPairing hC F₂ G := fun F₁ F₂ G => by
    simp only [torusPairing, map_sub, blockPairing_sub]
  let K : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun G => torusPairing hC (F u) G
      map_add' := fun G G' => by
        simp only [torusPairing, blockPairing, blockCocycle, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, map_add, map_sub, map_zero, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.zero_apply]
        ring
      map_smul' := fun t G => by
        simp only [torusPairing, blockPairing, blockCocycle, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, map_add, map_sub, map_zero, map_smul,
          LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
  obtain ⟨Z, hZt, hZ⟩ := exists_traceForm₂_eq K
  set Y := (1 / 2 : ℂ) • (F u - Z) with hYdef
  have hY : Y.trace = 0 := by simp [hYdef, Matrix.trace_sub, hFt hu, hZt]
  set c := conjVector x Y with hc
  have hcv : ∀ s, (letterVariation x c s).trace = 0 := fun s => by
    rw [hc, letterVariation_conjVector hx, Matrix.trace_sub, trace_conjAction, sub_self]
  have hFc : F c = Y - C * Y * C.adjugate := by
    rw [hF]
    show prefixDeriv (4 * g) x c = _
    rw [hc, prefixDeriv_conjVector hx Y g le_rfl, conjAction_apply,
      show (prefixSpecial hx g le_rfl).1 = C from prefixArray_four_mul x]
  have huc : ∀ s, (letterVariation x (u - c) s).trace = 0 := fun s => by
    have h : letterVariation x (u - c) s = letterVariation x u s - letterVariation x c s :=
      Matrix.sub_mul _ _ _
    rw [h, Matrix.trace_sub, hu, hcv, sub_zero]
  have hFuc : F (u - c) = F u - F c := map_sub _ _ _
  have hcor : ∀ w, (∀ s, (letterVariation x w s).trace = 0) → surfacePairing x hx (u - c) w +
      traceForm₂ (prefixDeriv (4 * g) x (u - c)) (prefixDeriv (4 * g) x w) = 0 := fun w hw => by
    have h1 := twistedSurfaceForm_eq_sum_blocks hx hC huc hw
    have h2 := twistedSurfaceForm_eq_sum_blocks hx hC hcv hw
    rw [map_sub, LinearMap.sub_apply, hrad w hw, zero_sub, mul_neg, h2,
      surfacePairing_conjVector hx Y hw] at h1
    have h3 : traceForm₂ Z (F w) = torusPairing hC (F u) (F w) := hZ _ (hFt hw)
    have h4 : F u - F c = Z + (Y + C * Y * C.adjugate) := by
      have h5 : Y + Y = F u - Z := by rw [hYdef]; module
      rw [hFc]
      linear_combination (norm := abel) -h5
    have h6 : traceForm₂ (F (u - c)) (F w) = traceForm₂ Z (F w) +
        (traceForm₂ (F w) Y + traceForm₂ (F w) (C * Y * C.adjugate)) := by
      rw [hFuc, h4, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        traceForm₂_comm Y, traceForm₂_comm (C * Y * C.adjugate)]
    have h7 := hadd (F u) (F c) (F w)
    rw [← hFuc] at h7
    change -(traceForm₂ (F w) (C * Y * C.adjugate) + traceForm₂ (F w) Y +
      torusPairing hC (F c) (F w)) =
        surfacePairing x hx (u - c) w + torusPairing hC (F (u - c)) (F w) at h1
    change surfacePairing x hx (u - c) w + traceForm₂ (F (u - c)) (F w) = 0
    linear_combination -h1 + h6 - h7 + h3
  have h0 : u - c = 0 := by
    have h : ∀ s, letterVariation x (u - c) s = 0 := by
      rintro (i | i)
      exacts [((letterVariation_eq_zero_of_surfacePairing hx huc hcor g le_rfl).2 i i.2).1,
        ((letterVariation_eq_zero_of_surfacePairing hx huc hcor g le_rfl).2 i i.2).2]
    funext s
    have h' := congrArg (fun M => M * matrixAt x s) (h s)
    simp only [letterVariation, Matrix.mul_assoc, adjugate_mul, hx s, one_smul, Matrix.mul_one,
      Matrix.zero_mul] at h'
    exact Matrix.of.injective (h'.trans Matrix.of_zero.symm)
  have hu' : u = c := sub_eq_zero.1 h0
  have hYC : Y + C * Y * C.adjugate = -Z := by
    have h5 : Y + Y = F u - Z := by rw [hYdef]; module
    rw [hu', hFc] at h5
    linear_combination (norm := abel) h5
  have hY0 : Y = 0 := eq_zero_of_torusPairing hdet hC hY fun G hG => by
    have h := hZ G hG
    change traceForm₂ Z G = torusPairing hC (F u) G at h
    rw [hu', hFc, ← neg_neg Z, ← hYC, map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply,
      traceForm₂_comm Y, traceForm₂_comm (C * Y * C.adjugate)] at h
    rw [← h, add_comm]
  rw [hu', hc, hY0]
  funext s
  simp [conjVector]

/-- At a representation of the surface a tangent vector which the form pairs to zero with every
tangent vector is zero. -/
theorem eq_zero_of_twistedSurfaceForm_eq_zero (hx : ∀ s, (matrixAt x s).det = 1)
    (hC : commutatorProduct x = 1) {u : SurfaceTuple g}
    (hu : ∀ s, (letterVariation x u s).trace = 0)
    (hrad : ∀ w, (∀ s, (letterVariation x w s).trace = 0) →
      twistedSurfaceForm stabilise x u w = 0) :
    u = 0 :=
  twistedSurfaceForm_separatingLeft ⟨hx, hC ▸ one_mem_sliceDomain⟩ hu
    hrad

end FarTopology.SkeinFloer
