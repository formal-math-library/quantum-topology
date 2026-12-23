/-
The invariant of type A of a coloured closed braid as a specialised HOMFLY value of a cable.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableTrace
import Canon.Lemmas.QuantumInvariant.TypeACabling.IdempotentModule
import Canon.Lemmas.QuantumInvariant.ModuleIndependence
import Canon.QuantumInvariant.DefiningColour

/-!
# Coloured invariants of type `A_n` through cables

The state sum of a closed braid coloured by the simple modules of Young diagrams with at most
`n + 1` rows is the value at `x = t⁻¹`, `v = t ^ (-(n + 1) ^ 2)`, `s = t ^ (n + 1)` of the closure
of the cabled braid with the idempotent of Aiston and Morton on each component
(`QuantumInvariant.braidValue_eq_skeinTrace_aistonMorton`).
-/

namespace QuantumInvariant

open IsLinkValue QuantumGroup CartanDatum ReshetikhinTuraev

variable {K : Type*} [Field K] {n : ℕ}

/-- There is a module with the matrices of the vector module. -/
theorem exists_chain_generators (q : Kˣ) (hq : (q : K) - ((q⁻¹ : Kˣ) : K) ≠ 0) :
    ∃ ρ : Uq K q (RootDatum.rootLattice (typeA n)) →ₐ[K] Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      (∀ i, ρ (Uq.E K _ _ i) = Matrix.single i.castSucc i.succ 1) ∧
      (∀ i, ρ (Uq.F K _ _ i) = Matrix.single i.succ i.castSucc 1) ∧
      ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
        ((q ^ (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K) := by
  refine ⟨slDefiningColour.quantumRep K n q, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [slDefiningColour.quantumRep, dif_pos hq, Uq.liftRootLattice_E]
    rfl
  · rw [slDefiningColour.quantumRep, dif_pos hq, Uq.liftRootLattice_F]
    rfl
  · rw [slDefiningColour.quantumRep, dif_pos hq, Uq.liftRootLattice_K_single]
    rfl

variable [CharZero K] (t : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (t ^ (typeA n).index) (RootDatum.rootLattice (typeA n)) →ₐ[K] Matrix ι ι K}

/-- **Coloured invariants of type `A_n` are specialised values of cables with idempotents.** -/
theorem braidValue_eq_skeinTrace_aistonMorton (ht : Transcendental ℤ (t : K))
    {col : ι → Fin n → ℤ} (hρ : IsHighestWeightSum (typeA n) t ρ col) {w₀ : List (Fin n)}
    (hw₀ : (typeA n).IsLongestWord w₀) {k p : ℕ} (w : List (Fin (k - 1) × Bool))
    (lam : Fin p → YoungDiagram) (hlam : ∀ c, (lam c).colLen 0 ≤ n + 1)
    (hcol : ∀ c, ∃ a, col a = fun i : Fin n =>
      ((lam c).rowLen i : ℤ) - (lam c).rowLen ((i : ℕ) + 1))
    (f : Fin p → Fin k) (hf : ∀ a, ∃! c, (Braid.strandPerm w).SameCycle (f c) a)
    (s : Fin k → ℕ) (hs : ∀ c a, (Braid.strandPerm w).SameCycle (f c) a → s a = (lam c).cells.card)
    {M : ℕ} (hM : ∑ a, s a = M) (α : Fin p → K)
    (hα : ∀ c,
      Homfly.braidSkeinClass ((hX t : Kˣ) : K)⁻¹ (((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹) _
          (Homfly.aistonMortonSum (hX t) (hS t n) (lam c)) *
        Homfly.braidSkeinClass ((hX t : Kˣ) : K)⁻¹ (((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹) _
          (Homfly.aistonMortonSum (hX t) (hS t n) (lam c)) =
        α c • Homfly.braidSkeinClass ((hX t : Kˣ) : K)⁻¹
          (((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹) _
          (Homfly.aistonMortonSum (hX t) (hS t n) (lam c))) :
    braidValue (typeA n) t ρ col (braiding (typeA n) t ρ ρ w₀) w
        (fun j μ => if ∃ c, Component.mk w (f c) = j ∧
          (fun i : Fin n => ((lam c).rowLen i : ℤ) - (lam c).rowLen ((i : ℕ) + 1)) = μ
          then 1 else 0) =
      Homfly.skeinTrace (hX t) (hV t n) (hS t n) M
        ((List.ofFn fun c => Homfly.SkeinAlgebra.shiftAlg _ _
            (Braid.cableOffset s (Equiv.refl _) (f c))
            (show Braid.cableOffset s (Equiv.refl _) (f c) + (lam c).cells.card ≤ M from
              hs c (f c) (Equiv.Perm.SameCycle.refl _ _) ▸ Braid.cableOffset_add_le hM _ _)
            ((α c)⁻¹ • Homfly.braidSkeinClass ((hX t : Kˣ) : K)⁻¹
              (((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹) _
              (Homfly.aistonMortonSum (hX t) (hS t n) (lam c)))).prod *
          Homfly.SkeinAlgebra.ofBraid _ _ (Braid.cableBraid s hM w (Equiv.refl _))) := by
  classical
  set r := hS t n with hr
  set x := hX t with hx
  set y := fun c => Homfly.braidSkeinClass ((x : Kˣ) : K)⁻¹ ((r : K) - (r : K)⁻¹) _
    (Homfly.aistonMortonSum x r (lam c)) with hy
  set wt : Fin p → Fin n → ℤ := fun c i =>
    ((lam c).rowLen i : ℤ) - (lam c).rowLen ((i : ℕ) + 1) with hwt
  have ht0 := not_isOfFinOrder_of_transcendental t ht
  have hq : ∀ k : ℕ, k ≠ 0 → (t ^ (typeA n).index) ^ k ≠ 1 :=
    fun k hk => pow_index_pow_ne_one (typeA n) t (isFiniteType_typeA n) ht0 k hk
  obtain ⟨ρv, hE, hF, hK⟩ := exists_chain_generators (n := n) (t ^ (typeA n).index)
    (pow_index_sub_inv_ne_zero (typeA n) t (isFiniteType_typeA n) ht0)
  -- the labels of the components
  choose lab hlab huniq using hf
  have hlabf : ∀ c, lab (f c) = c := fun c => (huniq (f c) c (Equiv.Perm.SameCycle.refl _ _)).symm
  have hlab' : ∀ a b, Component.mk w a = Component.mk w b → lab a = lab b := fun a b h =>
    (huniq b (lab a) ((hlab a).trans ((Component.mk_eq_mk_iff w a b).1 h)))
  let lab' : Component w → Fin p := fun j => lab (Function.surjInv (Component.mk_surjective w) j)
  have hlabmk : ∀ a, lab' (Component.mk w a) = lab a := fun a =>
    hlab' _ a (Function.surjInv_eq _ _)
  obtain rfl : s = fun a => (lam (lab' (Component.mk w a))).cells.card := funext fun a => by
    rw [hlabmk]
    exact hs _ a (hlab a)
  -- the modules of the components
  have hmod : ∀ c, α c ≠ 0 ∧ ∃ (A : Matrix (Fin (lam c).cells.card → Fin (n + 1)) ι K)
      (B : Matrix ι (Fin (lam c).cells.card → Fin (n + 1)) K),
      (∀ u, tensorPowRep (typeA n) t ρv (lam c).cells.card u * A = A * ρ u) ∧
      (∀ g q, col q ≠ wt c → A g q = 0) ∧
      B * A = Matrix.diagonal (fun q => if col q = wt c then 1 else 0) ∧
      A * B = (skeinOp (vectorCrossing t) (isUnit_det_vectorCrossing t)
        (vectorCrossing_yangBaxter t ρv ht0 hE hF hK) (vectorCrossing_skein t) _
        ((α c)⁻¹ • y c)).unop := by
    intro c
    obtain ⟨β, hβ, hββ, d, ρμ, A, B, hd, hhw, hBA, hAB, hint⟩ :=
      exists_idempotentModule t ρv ht hE hF hK (lam c) (hlam c)
        (rfl : (lam c).cells.card = (lam c).cells.card)
    rw [Homfly.aistonMortonAt_self] at hββ hAB
    have hne : y c ≠ 0 := by
      have hz : ((r : K) - (r : K)⁻¹) = (r : K) - ((r⁻¹ : Kˣ) : K) := by
        rw [Units.val_inv_eq_inv_val]
      obtain ⟨h, -⟩ := Homfly.exists_smul_mul_self x r
        (z := (r : K) - ((r⁻¹ : Kˣ) : K)) rfl (by
          rw [hr, hS, Units.val_pow_eq_pow_val]
          exact ht.pow (Nat.succ_pos n)) (lam c)
      have key : ∀ a z : K, a = ((x⁻¹ : Kˣ) : K) → z = (r : K) - ((r⁻¹ : Kˣ) : K) →
          Homfly.braidSkeinClass a z _ (Homfly.aistonMortonSum x r (lam c)) ≠ 0 := by
        rintro a z rfl rfl
        exact h
      exact key _ _ (Units.val_inv_eq_inv_val _).symm hz
    have hαβ : α c = β := smul_left_injective K hne ((hα c).symm.trans hββ)
    obtain ⟨P, Q, hP, -, hQP, hPQ, hPint⟩ := exists_colourIntertwiner (typeA n) t ρ ρμ
      (isFiniteType_typeA n) hq hρ hhw (wt c)
      ⟨fun _ => ⟨⟨0, hd⟩, rfl⟩, fun _ => hcol c⟩
    refine ⟨hαβ ▸ hβ, A * P, Q * B, fun u => ?_, fun g q hgq => ?_, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, (hint u).1, Matrix.mul_assoc, ← hPint, ← Matrix.mul_assoc]
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [by_contra fun h => hgq (hP b q h).2, mul_zero]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, Matrix.one_mul, hQP]
    · have h1 : P * Q = 1 := by
        rw [hPQ]
        simp [hwt]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, h1, Matrix.one_mul, hAB, map_smul,
        MulOpposite.unop_smul, hαβ]
  choose hα0 A B hA hAwt hBA hAB using hmod
  have hyy : ∀ c, ((α c)⁻¹ • y c) * ((α c)⁻¹ • y c) = (α c)⁻¹ • y c := fun c => by
    rw [smul_mul_smul_comm, hα c, smul_smul, mul_assoc, inv_mul_cancel₀ (hα0 c), mul_one]
  -- the cable
  have hR : ∀ a, ∃ b ∈ (List.ofFn f).toFinset, (Braid.strandPerm w).SameCycle b a := fun a =>
    ⟨f (lab a), List.mem_toFinset.2 (List.mem_ofFn.2 ⟨_, rfl⟩), hlab a⟩
  have h := braidValue_eq_skeinTrace_cableBraid (m := fun c => (lam c).cells.card)
    (fun c => (α c)⁻¹ • y c) hq (isHighestWeightSum_of_chain_generators t ρv hE hF hK)
    (isUnit_det_vectorCrossing t) (isBraiding_vectorCrossing t ρv ht0 hE hF hK)
    (vectorCrossing_yangBaxter t ρv ht0 hE hF hK) (vectorCrossing_skein t)
    (v := hV t n) (skeinTrace_eq_trace_vector t ρv ht0 hE hF hK w₀ hw₀)
    hρ hw₀ hA hAwt hBA hAB hyy w lab' hM _ hR
  refine Eq.trans (congrArg _ (funext fun j => funext fun μ => if_congr ?_ rfl rfl)) (h.trans ?_)
  · obtain ⟨a, rfl⟩ := Component.mk_surjective w j
    rw [hlabmk]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [← hlab' _ _ hc, hlabf]
    · rintro rfl
      exact ⟨lab a, (Component.mk_eq_mk_iff w _ _).2 (hlab a), rfl⟩
  · congr 2
    have hinj : (List.ofFn f).Nodup := List.nodup_ofFn.2 fun c c' h => by
      rw [← hlabf c, h, hlabf]
    rw [Finset.noncommProd_toFinset _ _ _ hinj, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun c => ?_))
    have heq : ∀ {c c' : Fin p} (_ : c = c') (o : ℕ) (h : o + (lam c).cells.card ≤ M)
        (h' : o + (lam c').cells.card ≤ M),
        Homfly.SkeinAlgebra.shiftAlg _ _ o h ((α c)⁻¹ • y c) =
          Homfly.SkeinAlgebra.shiftAlg _ _ o h' ((α c')⁻¹ • y c') := by
      rintro c c' rfl o h h'
      rfl
    exact heq ((hlabmk (f c)).trans (hlabf c)) _ _ _

end QuantumInvariant
