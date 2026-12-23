/-
Moving the generators `B_i` past `P_Θ`.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.BraidWord
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoidealGen

/-!
# Moving the generators `B_i` past `P_Θ`

With `T_w (F_j) = -K_(τ j)⁻¹ E_(τ j)` for `j ∈ X` and `w_X² = 1`:

* `T_w (E_(τ i)) K_i⁻¹` commutes with `E_j` for `j ∈ X` (`Uq.commute_E_braidImageE_mul_K`);
* `K_β B_i = q ^ (-(α_i, β)) B_i K_β` when `Θ β = β` (`Uq.K_mul_coidealGen`);
* `B_i P_Θ ⊆ P_Θ B_i + P_Θ` (`Uq.coidealGen_mul_mem`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The pairing of the root lattice is invariant under diagram automorphisms. -/
theorem rootLattice_pairing_mapDomain {τ : Equiv.Perm I} (hτ : C.IsFormAutomorphism τ) (i : I)
    (μ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing (τ i) (Finsupp.mapDomain τ μ) = (RootDatum.rootLattice
        C).pairing i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single l n =>
    rw [Finsupp.mapDomain_single, Uq.rootLattice_pairing_single, Uq.rootLattice_pairing_single,
      hτ.cartan_apply, hτ.d_apply]

/-- A simple root orthogonal to the letters of a word pairs with `v` as with `w v`. -/
theorem rootLattice_pairing_wordProd {i : I} {w : List I} (hw : ∀ l ∈ w, C.cartan i l = 0)
    (v : I →₀ ℤ) : (RootDatum.rootLattice C).pairing i (C.wordProd w v) = (RootDatum.rootLattice
        C).pairing i v := by
  induction w with
  | nil => rw [wordProd_nil]; rfl
  | cons m w ih =>
    have hm : C.cartan m i = 0 := by
      have h := C.symm i m
      rw [hw m (List.mem_cons_self ..), mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast (C.d_pos m).ne')
    rw [wordProd_cons, AddMonoidHom.comp_apply, Uq.rootLattice_pairing_reflection,
      ih fun x hx => hw x (List.mem_cons_of_mem _ hx), hm]
    simp

end CartanDatum

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I}

variable (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  {X : Set I} {τ : Equiv.Perm I} {w : List I}

include hC hq in
/-- `T_w (E_(τ i)) K_i⁻¹` commutes with `E_j` for `j` in `X`. -/
theorem commute_E_braidImageE_mul_K (hτ : C.IsFormAutomorphism τ)
    (hinv : Function.Involutive τ) (hτX : ∀ i, τ i ∈ X ↔ i ∈ X)
    (hwX : ∀ a ∈ X, C.wordProd w (Finsupp.single a 1) = -Finsupp.single (τ a) 1)
    (hTF : ∀ a ∈ X, braidWord k q hC hq w (F k q (RootDatum.rootLattice C) a) =
      -(K k q (RootDatum.rootLattice C) (Finsupp.single (τ a) (-1)) * E k q (RootDatum.rootLattice
          C) (τ a)))
    {i j : I} (hi : i ∉ X) (hj : j ∈ X) :
    Commute (E k q (RootDatum.rootLattice C) j)
      (braidImageE k q C w (τ i) * K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) := by
  set T := braidWord k q hC hq w
  have hp : (RootDatum.rootLattice C).pairing (τ i) (Finsupp.single (τ j) (-1)) =
      (RootDatum.rootLattice C).pairing i (Finsupp.single j (-1)) := by
    rw [← Finsupp.mapDomain_single (f := τ), C.rootLattice_pairing_mapDomain hτ]
  have hsymm : (RootDatum.rootLattice C).pairing j (Finsupp.single i (-1)) =
      (RootDatum.rootLattice C).pairing i (Finsupp.single j (-1)) := by
    rw [rootLattice_pairing_single, rootLattice_pairing_single, C.symm i j]
  have hE : E k q (RootDatum.rootLattice C) j =
      -T (K k q (RootDatum.rootLattice C) (Finsupp.single (τ j) (-1)) * F k q
          (RootDatum.rootLattice C) (τ j)) := by
    have h1 : C.wordProd w (Finsupp.single (τ j) (-1)) = Finsupp.single j 1 := by
      rw [Finsupp.single_neg, map_neg, hwX _ ((hτX j).mpr hj), hinv j, neg_neg]
    rw [map_mul, hTF _ ((hτX j).mpr hj), braidWord_K, h1, hinv j, mul_neg, neg_neg, ← mul_assoc,
      K_mul_K, Finsupp.single_neg, add_neg_cancel, K_zero, one_mul]
  have hne : τ i ≠ τ j := fun h => hi ((τ.injective h) ▸ hj)
  have h0 : K k q (RootDatum.rootLattice C) (Finsupp.single (τ j) (-1)) * F k q
      (RootDatum.rootLattice C) (τ j) * E k q (RootDatum.rootLattice C) (τ i) =
      ((q ^ (RootDatum.rootLattice C).pairing i (Finsupp.single j (-1)) : kˣ) : k) •
        (E k q (RootDatum.rootLattice C) (τ i) * (K k q (RootDatum.rootLattice C) (Finsupp.single
            (τ j) (-1)) * F k q (RootDatum.rootLattice C) (τ j))) := by
    rw [mul_assoc, ← E_mul_F_comm hne, ← mul_assoc, K_mul_E, smul_mul_assoc, hp, mul_assoc]
  have hu : E k q (RootDatum.rootLattice C) j * braidImageE k q C w (τ i) =
      ((q ^ (RootDatum.rootLattice C).pairing i (Finsupp.single j (-1)) : kˣ) : k) •
        (braidImageE k q C w (τ i) * E k q (RootDatum.rootLattice C) j) := by
    rw [braidImageE_eq_braidWord hC hq, hE, neg_mul, mul_neg, ← map_mul, ← map_mul, h0,
      map_smul, smul_neg]
  change _ * (_ * _) = _ * _ * _
  rw [← mul_assoc, hu, mul_assoc (braidImageE k q C w (τ i)) _ (E k q (RootDatum.rootLattice C) j),
      K_mul_E,
    mul_smul_comm, hsymm, ← mul_assoc, smul_mul_assoc]

variable {c s : {i // i ∉ X} → k}

include hC hq in
/-- Conjugation of `B_i` by `K_β` with `Θ β = β`. -/
theorem K_mul_coidealGen (hτ : C.IsFormAutomorphism τ)
    (hwX : ∀ l ∈ w, l ∈ X) (hww : ∀ v, C.wordProd w (C.wordProd w v) = v)
    (hs : ∀ j, s j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    {β : I →₀ ℤ} (hβ : C.thetaWord τ w β = β) (i : I) :
    K k q (RootDatum.rootLattice C) β * coidealGen k q C X τ w c s i =
      ((q ^ (-(RootDatum.rootLattice C).pairing i β) : kˣ) : k) • (coidealGen k q C X τ w c s i * K
          k q (RootDatum.rootLattice C) β) := by
  by_cases hi : i ∈ X
  · rw [coidealGen_of_mem hi, K_mul_F]
  have hθ : -C.wordProd w (Finsupp.mapDomain τ β) = β := hβ
  have hu : K k q (RootDatum.rootLattice C) β * (braidImageE k q C w (τ i) * K k q
      (RootDatum.rootLattice C) (Finsupp.single i (-1))) =
      ((q ^ (-(RootDatum.rootLattice C).pairing i β) : kˣ) : k) •
        (braidImageE k q C w (τ i) * K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) * K k
            q (RootDatum.rootLattice C) β) := by
    have hp : (RootDatum.rootLattice C).pairing (τ i) (C.wordProd w β) = -(RootDatum.rootLattice
        C).pairing i β := by
      have h1 : C.wordProd w β = -Finsupp.mapDomain τ β := by
        conv_lhs => rw [← hθ, map_neg, hww]
      rw [h1, map_neg, C.rootLattice_pairing_mapDomain hτ]
    have h2 : K k q (RootDatum.rootLattice C) β = braidWord k q hC hq w (K k q
        (RootDatum.rootLattice C) (C.wordProd w β)) := by
      rw [braidWord_K, hww]
    have h3 : K k q (RootDatum.rootLattice C) β * braidImageE k q C w (τ i) =
        ((q ^ (-(RootDatum.rootLattice C).pairing i β) : kˣ) : k) • (braidImageE k q C w (τ i) * K
            k q (RootDatum.rootLattice C) β) := by
      rw [h2, braidImageE_eq_braidWord hC hq, ← map_mul, ← map_mul, K_mul_E, hp, map_smul]
    rw [← mul_assoc, h3, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_K, K_mul_K, add_comm]
  rw [coidealGen_of_notMem hi, mul_add, mul_add, add_mul, add_mul, smul_add, smul_add, K_mul_F,
    mul_smul_comm, mul_smul_comm, hu, smul_mul_assoc, smul_mul_assoc, K_mul_K, K_mul_K,
    add_comm β]
  congr 1
  · rw [smul_comm]
  · by_cases h0 : s ⟨i, hi⟩ = 0
    · simp [h0]
    obtain ⟨hti, hperp⟩ := hs ⟨i, hi⟩ h0
    have hp : (RootDatum.rootLattice C).pairing i β = 0 := by
      have h1 := congrArg ((RootDatum.rootLattice C).pairing i) hθ
      rw [map_neg, C.rootLattice_pairing_wordProd fun l hl => hperp l (hwX l hl)] at h1
      have h2 := C.rootLattice_pairing_mapDomain hτ i β
      rw [show τ i = i from hti] at h2
      change -(RootDatum.rootLattice C).pairing i (Finsupp.mapDomain τ β) = _ at h1
      omega
    rw [hp, neg_zero, zpow_zero, Units.val_one, one_smul]

include hC hq in
/-- `B_i P_Θ ⊆ P_Θ B_i + P_Θ`. -/
theorem coidealGen_mul_mem (hτ : C.IsFormAutomorphism τ) (hinv : Function.Involutive τ)
    (hτX : ∀ i, τ i ∈ X ↔ i ∈ X)
    (hX : ∀ j ∈ X, C.thetaWord τ w (Finsupp.single j 1) = Finsupp.single j 1)
    (hwX : ∀ l ∈ w, l ∈ X) (hww : ∀ v, C.wordProd w (C.wordProd w v) = v)
    (hTF : ∀ a ∈ X, braidWord k q hC hq w (F k q (RootDatum.rootLattice C) a) =
      -(K k q (RootDatum.rootLattice C) (Finsupp.single (τ a) (-1)) * E k q (RootDatum.rootLattice
          C) (τ a)))
    (hs : ∀ j, s j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    (i : I) {a : (Uq k q (RootDatum.rootLattice C))} (ha : a ∈ thetaPositive k q C X τ w) :
    ∃ a₁ ∈ thetaPositive k q C X τ w, ∃ a₀ ∈ thetaPositive k q C X τ w,
      coidealGen k q C X τ w c s i * a = a₁ * coidealGen k q C X τ w c s i + a₀ := by
  have hwα : ∀ a ∈ X, C.wordProd w (Finsupp.single a 1) = -Finsupp.single (τ a) 1 := by
    intro a ha
    have h := hX (τ a) ((hτX a).mpr ha)
    have h1 : C.thetaWord τ w (Finsupp.single (τ a) 1) =
        -C.wordProd w (Finsupp.single (τ (τ a)) 1) := by
      simp [CartanDatum.thetaWord, Finsupp.mapDomain_single]
    rw [h1, hinv a] at h
    rw [← h, neg_neg]
  set B := coidealGen k q C X τ w c s i with hB
  set P := thetaPositive k q C X τ w
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩ | ⟨β, hβ, rfl⟩
    · by_cases hi : i ∈ X
      · have hKj : ∀ n : ℤ, K k q (RootDatum.rootLattice C) (Finsupp.single j n) ∈ P := fun n => by
          refine K_mem_thetaPositive ?_
          rw [← Finsupp.smul_single_one, map_zsmul, hX j hj]
        rw [hB, coidealGen_of_mem hi]
        by_cases hji : j = i
        · subst hji
          have h := E_mul_F_sub (k := k) (q := q) (R := (RootDatum.rootLattice C)) j
          rw [LatticeDatum.rootLattice_root, ← Finsupp.single_neg] at h
          refine ⟨_, E_mem_thetaPositive hj,
            -((((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ •
              (K k q (RootDatum.rootLattice C) (Finsupp.single j 1) - K k q (RootDatum.rootLattice
                  C) (Finsupp.single j (-1)))),
            neg_mem (Subalgebra.smul_mem _ (sub_mem (hKj 1) (hKj (-1))) _), ?_⟩
          rw [← h]
          abel
        · exact ⟨_, E_mem_thetaPositive hj, 0, zero_mem _, by rw [add_zero, E_mul_F_comm hji]⟩
      · refine ⟨_, E_mem_thetaPositive hj, 0, zero_mem _, ?_⟩
        rw [add_zero]
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        have hcomm := commute_E_braidImageE_mul_K hC hq hτ hinv hτX hwα hTF hi hj
        have hsK : s ⟨i, hi⟩ • (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) * E k q
            (RootDatum.rootLattice C) j) =
            s ⟨i, hi⟩ • (E k q (RootDatum.rootLattice C) j * K k q (RootDatum.rootLattice C)
                (Finsupp.single i (-1))) := by
          by_cases h0 : s ⟨i, hi⟩ = 0
          · simp [h0]
          rw [K_single_mul_E, (hs ⟨i, hi⟩ h0).2 j hj, mul_zero, zpow_zero, Units.val_one,
            one_smul]
        rw [hB, coidealGen_of_notMem hi, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc,
          smul_mul_assoc, mul_smul_comm, mul_smul_comm, hsK, hcomm.eq, E_mul_F_comm hji]
    · refine ⟨((q ^ (RootDatum.rootLattice C).pairing i β : kˣ) : k) • K k q (RootDatum.rootLattice
        C) β,
        Subalgebra.smul_mem _ (K_mem_thetaPositive hβ) _, 0, zero_mem _, ?_⟩
      rw [add_zero, smul_mul_assoc, K_mul_coidealGen hC hq hτ hwX hww hs hβ i, smul_smul,
        ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  | algebraMap r =>
    exact ⟨_, Subalgebra.algebraMap_mem P r, 0, zero_mem _, by rw [add_zero, Algebra.commutes]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, h₁, a₀, h₀, h⟩ := hx
    obtain ⟨b₁, g₁, b₀, g₀, g⟩ := hy
    exact ⟨_, add_mem h₁ g₁, _, add_mem h₀ g₀, by rw [mul_add, h, g, add_mul]; abel⟩
  | mul x y _ hyP hx hy =>
    obtain ⟨a₁, h₁, a₀, h₀, h⟩ := hx
    obtain ⟨b₁, g₁, b₀, g₀, g⟩ := hy
    refine ⟨a₁ * b₁, mul_mem h₁ g₁, a₁ * b₀ + a₀ * y, add_mem (mul_mem h₁ g₀) (mul_mem h₀ hyP), ?_⟩
    rw [← mul_assoc, h, add_mul, mul_assoc, g, mul_add, ← mul_assoc]
    abel

end Uq

end QuantumGroup
