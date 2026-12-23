/-
The data of an isomorphism along one chain of a vertical vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Realisation
import Canon.Lemmas.LowDimensionalTopology.Mirror.Rigidity
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Ends

/-!
# Isomorphisms along chains

Let an isomorphism of vertical groups carry each pair of a chain by two signs to a pair.  The
pairs follow one another with one direction and one shift, the conjugating elements differ by
powers of the fibre, and the circle of the chain goes to the circle of the image, in that
direction, up to a power of the fibre.

## Main definitions

* `LowDimensionalTopology.Fibred.Chained`: the circle carries a chain.

## Main results

* `LowDimensionalTopology.Fibred.exists_chain_data`: the data of a chain.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems DihedralGroup

namespace LowDimensionalTopology.Fibred

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {full : Fin n → Bool} {full' : Fin n' → Bool} {len : Fin n → ℕ}
  {len' : Fin n' → ℕ}

/-- The circle carries a chain. -/
def Chained (full : Fin n → Bool) (len : Fin n → ℕ) (j : Fin n) : Prop :=
  full j = false ∧ 0 < len j

/-- The subgroup of a reflection in a chain is that of the fibre. -/
theorem reflectionSubgroup_of_chained {j : Fin n} (h : full j = false) (i : Fin (len j)) :
    reflectionSubgroup ε g α β full len ⟨j, i⟩ = Subgroup.zpowers fibre := by
  simp [reflectionSubgroup, h]

/-- Conjugate reflections of chains have one index. -/
theorem chainIndex_eq_of_conj {j l : Fin n} (hj : 0 < len j) (hl : 0 < len l) {i m : ℤ}
    {A B : VerticalGroup ε g α β full len}
    (h : A * chainRefl hj i * A⁻¹ = B * chainRefl hl m * B⁻¹) :
    (⟨j, chainIndex hj i⟩ : Σ j, Fin (len j)) = ⟨l, chainIndex hl m⟩ := by
  set P : VerticalGroup ε g α β full len := vIncl (periph j ^ (i / (len j : ℤ)))
  set Q : VerticalGroup ε g α β full len := vIncl (periph l ^ (m / (len l : ℤ)))
  have hP : chainRefl hj i = P * vMirror ⟨j, chainIndex hj i⟩ * P⁻¹ := rfl
  have hQ : chainRefl hl m = Q * vMirror ⟨l, chainIndex hl m⟩ * Q⁻¹ := rfl
  refine (MirrorGroup.eq_and_mem_of_conj_mirror (x := Q⁻¹ * B⁻¹ * A * P) ?_).1
  calc Q⁻¹ * B⁻¹ * A * P * vMirror ⟨j, chainIndex hj i⟩ * (Q⁻¹ * B⁻¹ * A * P)⁻¹
      = Q⁻¹ * B⁻¹ * (A * chainRefl hj i * A⁻¹) * B * Q := by rw [hP]; group
    _ = vMirror ⟨l, chainIndex hl m⟩ := by rw [h, hQ]; group

/-- What carries a reflection of a chain to the same reflection lies over the fibre. -/
theorem toBase_mem_zpowers_of_conj {j : Fin n} (hj : 0 < len j) (hf : full j = false) {i : ℤ}
    {A B : VerticalGroup ε g α β full len}
    (h : A * chainRefl hj i * A⁻¹ = B * chainRefl hj i * B⁻¹) :
    (MirrorGroup.toBase _ B)⁻¹ * MirrorGroup.toBase _ A ∈
      Subgroup.zpowers (fibre : BorderedGroup ε g n α β) := by
  set p : BorderedGroup ε g n α β := periph j ^ (i / (len j : ℤ))
  have hP : (chainRefl hj i : VerticalGroup ε g α β full len) =
      vIncl p * vMirror ⟨j, chainIndex hj i⟩ * (vIncl p)⁻¹ := rfl
  have h1 := (MirrorGroup.eq_and_mem_of_conj_mirror (j := ⟨j, chainIndex hj i⟩)
    (k := ⟨j, chainIndex hj i⟩) (H := reflectionSubgroup ε g α β full len)
    (x := (vIncl p)⁻¹ * B⁻¹ * A * vIncl p) (by
      calc (vIncl p)⁻¹ * B⁻¹ * A * vIncl p * vMirror ⟨j, chainIndex hj i⟩ *
            ((vIncl p)⁻¹ * B⁻¹ * A * vIncl p)⁻¹
          = (vIncl p)⁻¹ * B⁻¹ * (A * chainRefl hj i * A⁻¹) * B * vIncl p := by
            rw [hP]; group
        _ = vMirror ⟨j, chainIndex hj i⟩ := by rw [h, hP]; group)).2
  rw [reflectionSubgroup_of_chained hf, map_mul, map_mul, map_mul, map_inv, map_inv,
    MirrorGroup.toBase_incl] at h1
  have h2 := (normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n) (α := α)
    (β := β)).conj_mem _ h1 p
  rwa [show p * (p⁻¹ * (MirrorGroup.toBase _ B)⁻¹ * MirrorGroup.toBase _ A * p) * p⁻¹ =
    (MirrorGroup.toBase _ B)⁻¹ * MirrorGroup.toBase _ A by group] at h2

variable {Ψ : VerticalGroup ε g α β full len →* VerticalGroup ε' g' α' β' full' len'}

/-- A pair of a chain that goes to a pair by two signs: where its reflections and its centre
go. -/
theorem exists_pair_images {j : Fin n} {h : 0 < len j} {j' : Fin n'} {h' : 0 < len' j'}
    {i : ℤ} {p : ℤ} {sc dc : ℤˣ}
    (hA : GraphSystems.ActsBy annulusMatrixMap Ψ (verticalAnnulusEnd h i)
      (verticalAnnulusEnd h' p) (signMatrix sc dc)) :
    ∃ (x : VerticalGroup ε' g' α' β' full' len') (q : ℤ), endShift dc q 0 = p ∧
      Ψ (chainRefl h i) = x * chainRefl h' q * x⁻¹ ∧
      Ψ (chainRefl h (i + 1)) = x * chainRefl h' (q + dc) * x⁻¹ ∧
      Ψ (vIncl fibre) = x * vIncl fibre ^ (sc : ℤ) * x⁻¹ := by
  obtain ⟨x, hx⟩ := hA
  simp only [annulusMatrixMap_signMatrix, annulusMap_apply] at hx
  have h0 := hx (1, sr 0)
  have h1 := hx (1, sr 1)
  have hc := hx (Multiplicative.ofAdd 1, 1)
  simp only [verticalAnnulusEnd_central, map_one, toAdd_ofAdd, zpow_one, toAdd_zpow, smul_eq_mul,
    mul_one] at hc
  simp only [pairMap, MonoidHom.coe_mk, one_zpow,
    verticalAnnulusEnd_sr_zero, verticalAnnulusEnd_sr_one] at h0 h1
  rcases Int.units_eq_one_or dc with rfl | rfl
  · refine ⟨x, p, by simp [endShift], ?_, ?_, hc⟩
    · simpa [verticalAnnulusEnd_sr_zero] using h0
    · simpa [verticalAnnulusEnd_sr_one] using h1
  · refine ⟨x, p + 1, by simp [endShift], ?_, ?_, hc⟩
    · simpa [verticalAnnulusEnd_sr_one] using h0
    · simpa [verticalAnnulusEnd_sr_zero] using h1

/-- **The data along a chain.** -/
theorem exists_chain_data {φ : BorderedGroup ε g n α β →* BorderedGroup ε' g' n' α' β'} {s : ℤˣ}
    (hφ : ∀ x, MirrorGroup.toBase _ (Ψ x) = φ (MirrorGroup.toBase _ x))
    (hs : φ fibre = fibre ^ (s : ℤ))
    (hinf : ∀ m : ℤ, (fibre : BorderedGroup ε' g' n' α' β') ^ m = 1 → m = 0)
    {j : Fin n} (h : 0 < len j) {j' : Fin n'} (h' : 0 < len' j') (hf' : full' j' = false)
    (hlen : len' j' = len j) (T : Fin (len j) → Fin (len' j')) (hT : Function.Injective T)
    (sc dc : Fin (len j) → ℤˣ)
    (hA : ∀ i : Fin (len j), GraphSystems.ActsBy annulusMatrixMap Ψ
      (verticalAnnulusEnd h (i : ℕ)) (verticalAnnulusEnd h' (T i : ℕ))
      (signMatrix (sc i) (dc i))) :
    ∃ (a : ℤˣ) (k t : ℤ) (y : BorderedGroup ε' g' n' α' β'),
      φ (periph j) = y * (periph j' ^ (a : ℤ) * fibre ^ k) * y⁻¹ ∧
        ∀ i : Fin (len j), T i = chainIndex h' (endShift a t (i : ℕ)) ∧
          sc i = s * sign y ∧ dc i = a := by
  -- the images of the pairs at all integers
  have key : ∀ i : ℤ, ∃ (x : VerticalGroup ε' g' α' β' full' len') (q : ℤ),
      T (chainIndex h i) = chainIndex h' (endShift (dc (chainIndex h i)) q 0) ∧
      Ψ (chainRefl h i) = x * chainRefl h' q * x⁻¹ ∧
      Ψ (chainRefl h (i + 1)) = x * chainRefl h' (q + dc (chainIndex h i)) * x⁻¹ ∧
      Ψ (vIncl fibre) = x * vIncl fibre ^ (sc (chainIndex h i) : ℤ) * x⁻¹ := fun i => by
    obtain ⟨x, q, hq, h0, h1, hc⟩ := exists_pair_images (hA (chainIndex h i))
    have hi : i = ((chainIndex h i : ℕ) : ℤ) + i / len j * len j := by
      rw [coe_chainIndex]
      exact (Int.emod_add_ediv_mul i _).symm
    set C := Ψ (vIncl (periph j ^ (i / (len j : ℤ))))
    refine ⟨C * x, q, by rw [hq, chainIndex_natCast], ?_, ?_, ?_⟩
    · conv_lhs => rw [hi, chainRefl_add_length, map_mul, map_mul, h0, map_inv]
      simp only [C]
      group
    · conv_lhs => rw [hi, add_right_comm, chainRefl_add_length, map_mul, map_mul, h1, map_inv]
      simp only [C]
      group
    · have hcomm : Commute C (Ψ (vIncl fibre)) :=
        (((commute_periph_fibre j).zpow_left _).map vIncl).map Ψ
      rw [← mul_inv_eq_iff_eq_mul.2 hcomm.eq, hc]
      group
  obtain ⟨x₀, t, hT₀, h₀, h₁, hc₀⟩ := key 0
  set a := dc (chainIndex h 0)
  set y := MirrorGroup.toBase _ x₀
  -- the sign of the centre at an element over `y`
  have hsc : ∀ (x : VerticalGroup ε' g' α' β' full' len') (i : Fin (len j)),
      y⁻¹ * MirrorGroup.toBase _ x ∈ Subgroup.zpowers (fibre : BorderedGroup ε' g' n' α' β') →
      Ψ (vIncl fibre) = x * vIncl fibre ^ (sc i : ℤ) * x⁻¹ → sc i = s * sign y := by
    intro x i hx hcen
    have h2 := congrArg (MirrorGroup.toBase _) hcen
    rw [hφ, MirrorGroup.toBase_incl, hs, map_mul, map_mul, map_inv, map_zpow,
      MirrorGroup.toBase_incl, ← conj_zpow, conj_fibre_bordered, ← zpow_mul] at h2
    have h3 : sign (MirrorGroup.toBase _ x) = sign y := by
      obtain ⟨m, hm⟩ := hx
      have := congrArg sign hm
      rw [map_mul, map_inv, map_zpow, sign_fibre, one_zpow, eq_comm, inv_mul_eq_one] at this
      exact this.symm
    have h4 : (s : ℤ) = (sign y : ℤˣ) * (sc i : ℤ) := by
      have := hinf ((s : ℤ) - (sign y : ℤˣ) * (sc i : ℤ))
        (by rw [zpow_sub, h2, h3, mul_inv_cancel])
      omega
    rw [← Units.val_mul] at h4
    rw [Units.ext h4, mul_right_comm, Int.units_mul_self, one_mul]
  have step : ∀ i : ℕ, ∃ x : VerticalGroup ε' g' α' β' full' len',
      Ψ (chainRefl h i) = x * chainRefl h' ((a : ℤ) * i + t) * x⁻¹ ∧
      Ψ (chainRefl h (i + 1)) = x * chainRefl h' ((a : ℤ) * (i + 1) + t) * x⁻¹ ∧
      y⁻¹ * MirrorGroup.toBase _ x ∈ Subgroup.zpowers (fibre : BorderedGroup ε' g' n' α' β') ∧
      T (chainIndex h i) = chainIndex h' (endShift a t i) ∧ dc (chainIndex h i) = a ∧
      sc (chainIndex h i) = s * sign y := by
    intro i
    induction i with
    | zero =>
      refine ⟨x₀, by simpa using h₀, ?_, ?_, by simpa using hT₀, rfl, hsc _ _ ?_ hc₀⟩
      · simpa [add_comm] using h₁
      all_goals rw [inv_mul_cancel]; exact one_mem _
    | succ i ih =>
      obtain ⟨x, -, hxi, hxy, hTi, hdi, -⟩ := ih
      obtain ⟨z, q, hTq, hz₀, hz₁, hzc⟩ := key ((i : ℤ) + 1)
      set R := (a : ℤ) * ((i : ℤ) + 1) + t
      have heq : x * chainRefl h' R * x⁻¹ = z * chainRefl h' q * z⁻¹ := hxi.symm.trans hz₀
      obtain ⟨m, hm⟩ : (len' j' : ℤ) ∣ q - R := by
        have h2 : chainIndex h' R = chainIndex h' q :=
          eq_of_heq (Sigma.mk.inj (chainIndex_eq_of_conj h' h' heq)).2
        have h3 := congrArg (fun u : Fin (len' j') => ((u : ℕ) : ℤ)) h2
        simp only [coe_chainIndex] at h3
        exact Int.ModEq.dvd h3
      set z' := z * vIncl (periph j' ^ m)
      have hqR : q = R + m * len' j' := by linarith [mul_comm m (len' j' : ℤ)]
      have hz₀' : Ψ (chainRefl h ((i : ℤ) + 1)) = z' * chainRefl h' R * z'⁻¹ := by
        rw [hz₀, hqR, chainRefl_add_length]
        simp only [z']
        group
      have hz₁' : Ψ (chainRefl h ((i : ℤ) + 1 + 1)) =
          z' * chainRefl h' (R + dc (chainIndex h ((i : ℤ) + 1))) * z'⁻¹ := by
        rw [hz₁, hqR, add_right_comm, chainRefl_add_length]
        simp only [z']
        group
      have hzy : y⁻¹ * MirrorGroup.toBase _ z' ∈
          Subgroup.zpowers (fibre : BorderedGroup ε' g' n' α' β') := by
        have h2 := toBase_mem_zpowers_of_conj h' hf' (hz₀'.symm.trans hxi)
        have h3 := mul_mem hxy h2
        rwa [show y⁻¹ * MirrorGroup.toBase _ x * ((MirrorGroup.toBase _ x)⁻¹ *
          MirrorGroup.toBase _ z') = y⁻¹ * MirrorGroup.toBase _ z' by group] at h3
      set δ := dc (chainIndex h ((i : ℤ) + 1)) with hδ
      have hTz : T (chainIndex h ((i : ℤ) + 1)) = chainIndex h' (endShift δ R 0) := by
        rw [hTq]
        refine chainIndex_eq_of_dvd h' ⟨-m, ?_⟩
        rcases Int.units_eq_one_or δ with e | e <;> simp [endShift, e, hqR] <;> ring
      have hδa : δ = a := by
        by_contra hne
        have hTeq : T (chainIndex h ((i : ℤ) + 1)) = T (chainIndex h i) := by
          rw [hTz, hTi]
          congr 1
          rcases Int.units_eq_one_or δ with e | e <;> rcases Int.units_eq_one_or a with e' | e'
          all_goals first
            | exact absurd (e.trans e'.symm) hne
            | (simp [endShift, e, e', R]; ring)
        exact hne (hδ.trans ((congrArg dc (hT hTeq)).trans hdi))
      have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
      refine ⟨z', ?_, ?_, hzy, ?_, by rw [hcast, ← hδ, hδa], ?_⟩
      · rw [hcast]; exact hz₀'
      · rw [hcast, hz₁', hδa]
        congr 3
        simp only [R]
        ring
      · rw [hcast, hTz, hδa]
        congr 1
        rcases Int.units_eq_one_or a with e | e <;> simp [endShift, e, R]
        ring
      · refine hsc z' _ hzy ?_
        rw [hcast, hzc]
        simp only [z']
        have hcomm : Commute (vIncl (periph j' ^ m))
            ((vIncl fibre : VerticalGroup ε' g' α' β' full' len') ^ (sc (chainIndex h
              ((i : ℤ) + 1)) : ℤ)) :=
          (((commute_periph_fibre j').zpow_left m).map vIncl).zpow_right _
        rw [mul_inv_rev, show ∀ A B C : VerticalGroup ε' g' α' β' full' len',
          A * B * C * (B⁻¹ * A⁻¹) = A * (B * C * B⁻¹) * A⁻¹ from fun A B C => by group,
          mul_inv_eq_iff_eq_mul.2 hcomm.eq]
  obtain ⟨x, hx, -, hxy, -⟩ := step (len j)
  refine ⟨a, ?_⟩
  -- the circle
  have hk : (chainRefl h ((len j : ℕ) : ℤ) : VerticalGroup ε g α β full len) =
      vIncl (periph j ^ (1 : ℤ)) * chainRefl h 0 * (vIncl (periph j ^ (1 : ℤ)))⁻¹ := by
    rw [← chainRefl_add_length, zero_add, one_mul]
  rw [hk, map_mul, map_mul, map_inv, h₀, show (a : ℤ) * (len j : ℕ) + t = t + a * len' j' by
    rw [hlen, add_comm], chainRefl_add_length] at hx
  set C := vIncl (periph j' ^ (a : ℤ))
  have hmem := toBase_mem_zpowers_of_conj h' hf' (A := Ψ (vIncl (periph j ^ (1 : ℤ))) * x₀)
    (B := x * C) (i := t) (by
      rw [mul_inv_rev, mul_inv_rev]
      simpa only [mul_assoc] using hx)
  obtain ⟨l, hl⟩ := hxy
  obtain ⟨m, hm⟩ := hmem
  simp only [map_mul, MirrorGroup.toBase_incl, hφ, zpow_one, C] at hm
  refine ⟨l + m, t, y, ?_, fun i => ?_⟩
  · have hc : Commute (periph j' ^ (a : ℤ) : BorderedGroup ε' g' n' α' β') (fibre ^ l) :=
      (commute_periph_fibre j').zpow_zpow _ _
    calc φ (periph j) = MirrorGroup.toBase _ x * periph j' ^ (a : ℤ) * fibre ^ m * y⁻¹ := by
          rw [hm]; simp only [y]; group
      _ = y * fibre ^ l * periph j' ^ (a : ℤ) * fibre ^ m * y⁻¹ := by
          rw [show fibre ^ l = y⁻¹ * MirrorGroup.toBase _ x from hl]; group
      _ = _ := by
          rw [mul_assoc y, ← hc.eq, zpow_add]
          group
  · obtain ⟨_, -, -, -, hTi, hdi, hsi⟩ := step i
    rw [chainIndex_natCast] at hTi hdi hsi
    exact ⟨hTi, hsi, hdi⟩

end LowDimensionalTopology.Fibred
