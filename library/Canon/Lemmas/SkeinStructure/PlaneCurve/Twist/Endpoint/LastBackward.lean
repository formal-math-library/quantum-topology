/-
Every good chain at the last index lies over one ideal.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.ContentSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastLevels
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FrameOps

/-!
# Good chains at the last index

No cell has a residue in `[n, D - n]` at `t = (D - 1) / D`, so a good chain is constant there.
This member is `x ^ n` times an ideal of colength `m`, `m + (n choose 2) = l + (sum of contents)`,
and the members below and above give a flag by the contents on the ideal modulo `x`, whose graded
pair follows the pattern.

## Main results

* `SkeinStructure.PlaneCurve.exists_eq_lastChain`: the good chains are chains over ideals.
-/

open Set Module Polynomial Matrix

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D L n l m : ℕ}

/-- A lattice moved by `x y` into its multiples of `x`, whose top coefficients vanish below
`x ^ n`, is `x ^ n` times the preimage of an ideal. -/
theorem exists_ideal_of_lattice (hf : f.Monic)
    {N : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)} (hx : N.map (mulX L f.natDegree) ≤ N)
    (hz : ∀ v ∈ N, mulX L f.natDegree (mulY f L f.natDegree v) ∈ N.map (mulX L f.natDegree))
    (htop : ∀ v ∈ N, ∀ q : Fin L × Fin f.natDegree, (q.2 : ℕ) + 1 = f.natDegree →
      (q.1 : ℕ) < f.natDegree → v q = 0)
    {k : ℕ} (hk : finrank ℂ N + k = L * f.natDegree) (hkL : k + f.natDegree + 1 ≤ L) :
    ∃ m, ∃ h : m + 1 ≤ L, m + f.natDegree * f.natDegree = k ∧
      ∃ W ∈ idealSubspaces f m,
        (W.comap (restrictLevel f.natDegree h)).map (mulX L f.natDegree ^ f.natDegree) = N := by
  set X := mulX L f.natDegree
  set Y := mulY f L f.natDegree
  have hker : LinearMap.ker X ≤ N := by
    rw [← pow_one X]
    exact (ker_mulX_pow_le_range (k := k) (by omega)).trans
      (range_mulX_pow_le_of_finrank hx hk.ge)
  have hy : N ≤ N.comap Y := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := hz v hv
    have := add_mem hw (hker (show Y v - w ∈ LinearMap.ker X by
      rw [LinearMap.mem_ker, map_sub, hwv, sub_self]))
    simpa using this
  have hcomap : ∀ i, N.comap (X ^ i) ≤ (N.comap (X ^ i)).comap Y := fun i v hv => by
    have := hy (Submodule.mem_comap.1 hv)
    rw [Submodule.mem_comap, ← Module.End.mul_apply,
      ((commute_mulX_mulY hf).symm.pow_right i).eq] at this
    exact this
  have hrange : ∀ i ≤ f.natDegree, N ≤ LinearMap.range (X ^ i) := by
    intro i hi
    induction i with
    | zero => simp [Module.End.one_eq_id]
    | succ i ih =>
      intro w hw
      obtain ⟨u, rfl⟩ := ih (by omega) hw
      have hU0 : N.comap (X ^ i) ≤ LinearMap.ker (topCoeff L f.natDegree) := fun v hv => by
        have e := htop _ (Submodule.mem_comap.1 hv) (⟨i, by omega⟩, ⟨f.natDegree - 1, by omega⟩)
          (by simp only; omega) (by simp only; omega)
        simp only [X, mulX_pow_apply, le_refl, if_true, Nat.sub_self] at e
        rw [LinearMap.mem_ker, topCoeff, dif_pos ⟨by omega, by omega⟩]
        exact e
      obtain ⟨t, rfl⟩ := le_range_mulX_of_le_ker_topCoeff (hcomap i) hU0 hw
      exact ⟨t, by rw [pow_succ, Module.End.mul_apply]⟩
  set U := N.comap (X ^ f.natDegree)
  have hmap : U.map (X ^ f.natDegree) = N := Submodule.map_comap_eq_self (hrange _ le_rfl)
  have hU : finrank ℂ N + f.natDegree * f.natDegree = finrank ℂ U := by
    rw [← finrank_ker_mulX_pow (L := L) (n := f.natDegree) (e := f.natDegree) (by omega), ← hmap]
    exact finrank_map_add_finrank_ker _ (LinearMap.ker_le_comap _)
  have hle := U.finrank_le
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  obtain ⟨m, rfl⟩ : ∃ m, k = m + f.natDegree * f.natDegree :=
    ⟨k - f.natDegree * f.natDegree, by omega⟩
  refine ⟨m, by omega, rfl, ?_⟩
  have hm : m + 1 ≤ L := by omega
  have hUx : U ≤ U.comap X := fun v hv => by
    have := hx (Submodule.mem_map_of_mem (Submodule.mem_comap.1 hv))
    rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply] at this
    exact this
  have hUI : (U.map (restrictLevel f.natDegree hm)).comap (restrictLevel f.natDegree hm) = U := by
    rw [Submodule.comap_map_eq, sup_eq_left]
    exact ker_restrictLevel_le hf hm hUx (hcomap _) (m := m) (by omega) (Nat.le_succ m)
  refine ⟨U.map (restrictLevel f.natDegree hm), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hUx hv, restrictLevel_mulX hm v⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hcomap _ hv, restrictLevel_mulY hf hm v⟩
  · have := finrank_comap_restrictLevel hm (U.map (restrictLevel f.natDegree hm))
    rw [hUI] at this
    linarith
  · rw [hUI, hmap]

/-- A periodic chain spanned step by step is spanned in one go up to any position. -/
theorem eq_span_image_sup {V : Type*} [AddCommGroup V] [Module ℂ V] {C : Type*} {β : C → V}
    {s : C → ℕ} {E : ℕ → Submodule ℂ V}
    (hstep : ∀ u < D, E u = Submodule.span ℂ (β '' {p | s p = u}) ⊔ E (u + 1)) {v : ℕ}
    (hv : v ≤ D) {u : ℕ} (hu : u ≤ v) :
    E u = Submodule.span ℂ (β '' {p | u ≤ s p ∧ s p < v}) ⊔ E v := by
  induction hk : v - u generalizing u with
  | zero =>
    obtain rfl : u = v := by omega
    rw [show {p | u ≤ s p ∧ s p < u} = ∅ from eq_empty_iff_forall_notMem.2 fun p hp =>
      by have := hp.1; have := hp.2; omega, image_empty, Submodule.span_empty, bot_sup_eq]
  | succ k ih =>
    rw [hstep u (by omega), ih (u := u + 1) (by omega) (by omega), ← sup_assoc,
      ← Submodule.span_union, ← image_union]
    congr
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega

/-- The residues of the cells at the last index, for a diagram of `n` cells. -/
theorem cellResidue_last_spec (hμ : μ.cells.card = n) (hD : 2 * n + 2 ≤ D) (p : μ.cells) :
    cellResidue D (D - 1) p.1 < D ∧ |content p.1| < n ∧ (cellResidue D (D - 1) p.1 : ℤ) =
      if 0 ≤ content p.1 then content p.1 else D + content p.1 :=
  ⟨cellResidue_lt (by omega) p.1, hμ ▸ abs_content_lt_card p.2,
    cellResidue_last (by omega) p.2⟩

/-- **The ideal under a good chain at the last index.** The member beside all residues is `x ^ n`
times the preimage of an ideal, of colength fixed by the index. -/
theorem exists_ideal_of_chain (hf : f.Monic) (hμ : μ.cells.card = f.natDegree)
    (hD : 2 * f.natDegree + 2 ≤ D)
    {F : Fin D → Submodule ℂ (Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ)}
    {b : μ.cells → Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ}
    (hzF : ∀ u < D, (periodic (chainBound f.natDegree l) f.natDegree D F u).map
        (mulX (chainBound f.natDegree l) f.natDegree *
          mulY f (chainBound f.natDegree l) f.natDegree) ≤
      periodic (chainBound f.natDegree l) f.natDegree D F (u + (D - 1)))
    (htopF : ∀ u : Fin D, ∀ v ∈ F u, ∀ q : Fin (chainBound f.natDegree l) × Fin f.natDegree,
      (q.2 : ℕ) + 1 = f.natDegree →
        (q.1 : ℕ) + 1 < f.natDegree + (if (u : ℕ) = 0 then 0 else 1) → v q = 0)
    (hindex : (finrank ℂ (periodic (chainBound f.natDegree l) f.natDegree D F 0) : ℤ) + l +
      (f.natDegree.choose 2 : ℕ) + cellShift μ D (D - 1) =
        chainBound f.natDegree l * f.natDegree)
    (hpiece : ∀ u < D, periodic (chainBound f.natDegree l) f.natDegree D F u =
        Submodule.span ℂ (b '' {p | cellResidue D (D - 1) p.1 = u}) ⊔
          periodic (chainBound f.natDegree l) f.natDegree D F (u + 1) ∧
      finrank ℂ (periodic (chainBound f.natDegree l) f.natDegree D F u) =
        finrank ℂ (periodic (chainBound f.natDegree l) f.natDegree D F (u + 1)) +
          (μ.cells.filter fun p => cellResidue D (D - 1) p = u).card) :
    ∃ m, ∃ h : m + 1 ≤ chainBound f.natDegree l,
      m + (f.natDegree + 1) + 1 ≤ chainBound f.natDegree l ∧
      (m : ℤ) + (f.natDegree.choose 2 : ℕ) = l + μ.contentSum ∧
      ∃ W ∈ idealSubspaces f m, (W.comap (restrictLevel f.natDegree h)).map
          (mulX (chainBound f.natDegree l) f.natDegree ^ f.natDegree) =
        periodic (chainBound f.natDegree l) f.natDegree D F (f.natDegree + 1) := by
  classical
  set X := mulX (chainBound f.natDegree l) f.natDegree
  set Y := mulY f (chainBound f.natDegree l) f.natDegree
  set E := periodic (chainBound f.natDegree l) f.natDegree D F
  set r : μ.cells → ℕ := fun p => cellResidue D (D - 1) p.1
  have hD0 : 0 < D := by omega
  have hr : ∀ p : μ.cells, r p < D ∧ |content p.1| < f.natDegree ∧
      (r p : ℤ) = if 0 ≤ content p.1 then content p.1 else D + content p.1 :=
    cellResidue_last_spec hμ hD
  have hE : ∀ u, ∀ hu : u < D, E u = F ⟨u, hu⟩ := fun u hu => periodic_lt F hu
  have hper : ∀ u < D, E (u + D) = (E u).map X := fun u hu => periodic_add_self F hu
  have hsup : ∀ v ≤ D, ∀ u ≤ v, E u = Submodule.span ℂ (b '' {p | u ≤ r p ∧ r p < v}) ⊔ E v :=
    fun v hv u hu => eq_span_image_sup (fun u hu => (hpiece u hu).1) hv hu
  have hEanti : ∀ j ≤ D, ∀ i ≤ j, E j ≤ E i := fun j hj i hi =>
    le_sup_right.trans_eq (hsup j hj i hi).symm
  have hrank : ∀ v ≤ D, finrank ℂ (E 0) = finrank ℂ (E v) +
      (μ.cells.filter fun p => cellResidue D (D - 1) p < v).card := by
    intro v hv
    induction v with
    | zero => simp
    | succ v ih =>
      rw [ih (by omega), (hpiece v (by omega)).2, add_assoc, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.2 fun p _ hp => by omega), ← Finset.filter_or]
      congr 2
      exact Finset.filter_congr fun p _ => by omega
  -- the member beside all residues
  set N := E (f.natDegree + 1) with hN
  have hNn : E f.natDegree = N := by
    rw [hsup (f.natDegree + 1) (by omega) f.natDegree (Nat.le_succ _), sup_eq_right,
      Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, h1, h2⟩ := hr p
    rw [abs_lt] at h1
    have hp1 := hp.1
    have hp2 := hp.2
    split_ifs at h2 <;> omega
  have hD1 : E D = (E 0).map X := by simpa using hper 0 hD0
  have hxE0 : (E 0).map X ≤ N := hD1 ▸ hEanti D le_rfl _ (by omega)
  have hN0 : N ≤ E 0 := hEanti _ (by omega) 0 (Nat.zero_le _)
  have hNz : ∀ v ∈ N, X (Y v) ∈ N.map X := fun v hv => by
    have := hzF (f.natDegree + 1) (by omega) (Submodule.mem_map_of_mem hv)
    rw [Nat.add_right_comm, add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ D),
      hper _ (by omega), hNn] at this
    exact this
  have hNtop : ∀ v ∈ N, ∀ q : Fin (chainBound f.natDegree l) × Fin f.natDegree,
      (q.2 : ℕ) + 1 = f.natDegree → (q.1 : ℕ) < f.natDegree → v q = 0 := fun v hv q hq2 hq1 =>
    htopF ⟨f.natDegree + 1, by omega⟩ v (by rw [← hE _ _]; exact hv) q hq2
      (by simp only [Nat.succ_ne_zero, if_false]; omega)
  have hcs := contentSum_le μ
  rw [hμ] at hcs
  have hch : (f.natDegree.choose 2) * 2 + f.natDegree = f.natDegree * f.natDegree := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd,
      Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hidx : (finrank ℂ N : ℤ) + l + (f.natDegree.choose 2 : ℕ) + μ.contentSum + f.natDegree =
      (chainBound f.natDegree l * f.natDegree : ℕ) := by
    have h1 := hrank (f.natDegree + 1) (by omega)
    have h2 : (μ.cells.filter fun p => cellResidue D (D - 1) p < f.natDegree + 1).card =
        (μ.cells.filter fun p => ¬ content p < 0).card :=
      congrArg Finset.card (Finset.filter_congr fun p hp => by
        obtain ⟨-, h1, h2⟩ := hr ⟨p, hp⟩
        rw [abs_lt] at h1
        simp only [r] at h1 h2
        split_ifs at h2 <;> omega)
    have h3 := Finset.card_filter_add_card_filter_not (s := μ.cells) fun p => content p < 0
    rw [cellShift_last (by omega)] at hindex
    rw [h2] at h1
    push_cast at hindex ⊢
    change (finrank ℂ (E 0) : ℤ) + _ + _ + _ = _ at hindex
    rw [hμ] at h3
    linarith
  have hle := N.finrank_le
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  obtain ⟨m, hm, hmk, W, hW, hWN⟩ := exists_ideal_of_lattice hf
    ((Submodule.map_mono hN0).trans hxE0) hNz hNtop
    (k := chainBound f.natDegree l * f.natDegree - finrank ℂ N) (by omega)
    (by simp only [chainBound, mul_assoc] at hidx hle ⊢; omega)
  have hmB : m + (f.natDegree + 1) + 1 ≤ chainBound f.natDegree l := by
    simp only [chainBound, mul_assoc]
    omega
  exact ⟨m, hm, hmB, by omega, W, hW, hWN⟩

/-- Vectors of the preimage of an ideal which span it modulo `x` give a basis of the ideal
modulo `x`; the lifts of its levels are spanned by them and the multiples of `x`. -/
theorem exists_basis_lastLift_eq {m : ℕ} {L : ℕ} (h : m + 1 ≤ L) (hμ : μ.cells.card = f.natDegree)
    {W : Submodule ℂ (Fin (m + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f m)
    {g : Matrix (Fin (m + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ}
    {φ : Matrix (Fin f.natDegree) (Fin (m + 1) × Fin f.natDegree) ℂ}
    {a : End ℂ (Fin f.natDegree → ℂ)} {η : Dual ℂ (Fin f.natDegree → ℂ)}
    (hg : IdealFrame f m W g φ a η) {s : μ.cells → Fin L × Fin f.natDegree → ℂ}
    (hs : ∀ p, s p ∈ W.comap (restrictLevel f.natDegree h))
    (hspanU : W.comap (restrictLevel f.natDegree h) ≤ Submodule.span ℂ (Set.range s) ⊔
      (W.comap (restrictLevel f.natDegree h)).map (mulX L f.natDegree)) :
    ∃ B : Basis μ.cells ℂ (Fin f.natDegree → ℂ),
      (∀ p, B p = φ *ᵥ restrictLevel f.natDegree h (s p)) ∧
      ∀ c, lastLift h W φ (levelSpan μ 1 B c) = Submodule.span ℂ (s '' {p | c ≤ content p.1}) ⊔
        (W.comap (restrictLevel f.natDegree h)).map (mulX L f.natDegree) := by
  set U := W.comap (restrictLevel f.natDegree h)
  set ψ := φ.toLin' ∘ₗ restrictLevel f.natDegree h
  have hUx : U.map (mulX L f.natDegree) ≤ U := by
    rintro _ ⟨v, hv, rfl⟩
    simpa only [U, Submodule.mem_comap, restrictLevel_mulX] using hW.1 hv
  have hψ : (U.map (mulX L f.natDegree)).map ψ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [LinearMap.comp_apply, Matrix.toLin'_apply, restrictLevel_mulX]
    exact (hg.map_eq_zero_iff _ (hW.1 hv)).2 (Submodule.mem_map_of_mem hv)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun p => ψ (s p)) := fun z _ => by
    have hz := restrictLevel_extendLevel h (g *ᵥ z)
    have := Submodule.mem_map_of_mem (f := ψ)
      (hspanU (show extendLevel f.natDegree L (m + 1) (g *ᵥ z) ∈ U by
        rw [Submodule.mem_comap, hz]; exact hg.mem z))
    rw [LinearMap.comp_apply, hz, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hg.leftInverse,
      Matrix.one_mulVec, Submodule.map_sup, hψ, sup_bot_eq, Submodule.map_span] at this
    rwa [show Set.range (fun p => ψ (s p)) = ψ '' Set.range s from range_comp ψ s]
  let B : Basis μ.cells ℂ (Fin f.natDegree → ℂ) :=
    basisOfTopLeSpanOfCardEqFinrank _ hspan (by simp [hμ])
  have hB : ∀ p, B p = ψ (s p) := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _)
  refine ⟨B, hB, fun c => ?_⟩
  have hlevel : levelSpan μ 1 B c =
      (Submodule.span ℂ (s '' {p | c ≤ content p.1}) ⊔ U.map (mulX L f.natDegree)).map ψ := by
    rw [Submodule.map_sup, hψ, sup_bot_eq, Submodule.map_span, levelSpan, image_image]
    simp only [one_mul, hB]
  have hTU : Submodule.span ℂ (s '' {p | c ≤ content p.1}) ⊔ U.map (mulX L f.natDegree) ≤ U :=
    sup_le (Submodule.span_le.2 (by rintro _ ⟨p, -, rfl⟩; exact hs p)) hUx
  refine le_antisymm (fun v hv => ?_) fun v hv =>
    ⟨hTU hv, hlevel.ge (Submodule.mem_map_of_mem hv)⟩
  obtain ⟨hvW, hvc⟩ := hv
  obtain ⟨t, ht, htv⟩ := hlevel.le hvc
  have hbot : v - t ∈ U.map (mulX L f.natDegree) := by
    obtain ⟨w, hw, hwv⟩ := (lastLift_bot hW hg h).le (mem_lastLift.2
      ⟨sub_mem (show v ∈ U from hvW) (hTU ht), by
        rw [Submodule.mem_bot, map_sub, Matrix.mulVec_sub, sub_eq_zero]; exact htv.symm⟩)
    exact ⟨w, (mem_lastLift.1 hw).1, hwv⟩
  exact (add_sub_cancel t v).subst (motive := fun x => x ∈ _)
    (add_mem ht (Submodule.mem_sup_right hbot))

/-- **Every good chain at the last index is the chain of a flag over an ideal.** -/
theorem exists_eq_lastChain (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) (hD : 2 * f.natDegree + 2 ≤ D)
    {C : Submodule ℂ (Fin D × (Fin (chainBound f.natDegree l) × Fin f.natDegree) → ℂ)}
    (hC : C ∈ goodChains f μ D (D - 1) l) :
    ∃ (l' : ℕ) (h : l' + 1 ≤ chainBound f.natDegree l),
      (l' : ℤ) + (f.natDegree.choose 2 : ℕ) = l + μ.contentSum ∧
      ∃ W ∈ idealSubspaces f l', ∀ g φ a η, IdealFrame f l' W g φ a η →
        ∃ P ∈ levelFlags μ 1 (fun _ => ⊤) a η, C = lastChain h D W φ P := by
  classical
  obtain ⟨F, rfl, hanti, hzF, htopF, hindex, b, hbmem, hpiece, hgood, hdiag⟩ := hC
  obtain ⟨m, hm, hmB, hidx, W, hW, hWN⟩ := exists_ideal_of_chain hf hμ hD hzF htopF hindex hpiece
  refine ⟨m, hm, hidx, W, hW, fun g φ a η hg => ?_⟩
  set X := mulX (chainBound f.natDegree l) f.natDegree
  set Y := mulY f (chainBound f.natDegree l) f.natDegree
  set E := periodic (chainBound f.natDegree l) f.natDegree D F
  set r : μ.cells → ℕ := fun p => cellResidue D (D - 1) p.1
  have hD0 : 0 < D := by omega
  have hr : ∀ p : μ.cells, r p < D ∧ |content p.1| < f.natDegree ∧
      (r p : ℤ) = if 0 ≤ content p.1 then content p.1 else D + content p.1 :=
    cellResidue_last_spec hμ hD
  have hE : ∀ u, ∀ hu : u < D, E u = F ⟨u, hu⟩ := fun u hu => periodic_lt F hu
  have hper : ∀ u < D, E (u + D) = (E u).map X := fun u hu => periodic_add_self F hu
  have hsup : ∀ v ≤ D, ∀ u ≤ v, E u = Submodule.span ℂ (b '' {p | u ≤ r p ∧ r p < v}) ⊔ E v :=
    fun v hv u hu => eq_span_image_sup (fun u hu => (hpiece u hu).1) hv hu
  have hEanti : ∀ j ≤ D, ∀ i ≤ j, E j ≤ E i := fun j hj i hi =>
    le_sup_right.trans_eq (hsup j hj i hi).symm
  have hD1 : E D = (E 0).map X := by simpa using hper 0 hD0
  have hxE0 : (E 0).map X ≤ E (f.natDegree + 1) := hD1 ▸ hEanti D le_rfl _ (by omega)
  set res := restrictLevel f.natDegree hm
  set U := W.comap res
  have hkerU : ∀ e ≤ f.natDegree + 1, LinearMap.ker (X ^ e) ≤ LinearMap.ker res := fun e he =>
    ker_mulX_pow_le_ker_restrictLevel hm (by omega)
  have hUx : U.map X ≤ U := by
    rintro _ ⟨v, hv, rfl⟩
    simpa only [U, res, X, Submodule.mem_comap, restrictLevel_mulX] using hW.1 hv
  have hbot : ∀ v ∈ U, φ *ᵥ res v = 0 → v ∈ U.map X := fun v hv hv0 => by
    obtain ⟨w, hw, hwv⟩ := (lastLift_bot hW hg hm).le (mem_lastLift.2 ⟨hv, hv0⟩)
    exact ⟨w, (mem_lastLift.1 hw).1, hwv⟩
  have hkerUx : LinearMap.ker res ≤ U.map X := fun v hv =>
    hbot v (by simp [U, LinearMap.mem_ker.1 hv]) (by simp [LinearMap.mem_ker.1 hv])
  -- the lattices below
  set N := E (f.natDegree + 1) with hN
  have hE0 : E 0 ≤ U.map (X ^ (f.natDegree - 1)) := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := hWN.ge (hxE0 (Submodule.mem_map_of_mem hv))
    have hz0 : v - (X ^ (f.natDegree - 1)) w ∈ LinearMap.ker X := by
      rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_succ',
        Nat.sub_add_cancel hn, hwv, sub_self]
    obtain ⟨t, ht⟩ := ker_mulX_pow_le_range (k := f.natDegree - 1) (q := 1)
      (by omega) (show v - (X ^ (f.natDegree - 1)) w ∈ LinearMap.ker (X ^ 1) by
        rw [pow_one]; exact hz0)
    refine ⟨w + t, add_mem hw ((hkerU f.natDegree (Nat.le_succ _)).trans
      (hkerUx.trans hUx) ?_), by rw [map_add, ht, add_sub_cancel]⟩
    rw [LinearMap.mem_ker]
    refine (congrArg (fun e => (X ^ e) t) (Nat.sub_add_cancel hn)).symm.trans ?_
    rw [pow_succ', Module.End.mul_apply, ht, LinearMap.mem_ker.1 hz0]
  have hshift : ∀ p, r p ≤ f.natDegree ∨ f.natDegree + 1 ≤ r p := fun p => by omega
  have hs : ∀ p, ∃ s ∈ U, (X ^ lastShift f.natDegree (r p)) s = b p := fun p => by
    rcases hshift p with h | h
    · rw [lastShift, if_pos h]
      exact hE0 (hEanti _ (hr p).1.le 0 (Nat.zero_le _) (hbmem p))
    · rw [lastShift, if_neg (by omega)]
      exact hWN.ge (hEanti _ (hr p).1.le _ h (hbmem p))
  choose s hsU hsb using hs
  set T : ℤ → Submodule ℂ (Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ) := fun c =>
    Submodule.span ℂ (s '' {p | c ≤ content p.1}) ⊔ U.map X with hT
  have hmapT : ∀ (e : ℕ) (A : Set μ.cells), (∀ p ∈ A, lastShift f.natDegree (r p) = e) →
      (Submodule.span ℂ (s '' A)).map (X ^ e) = Submodule.span ℂ (b '' A) := fun e A hA => by
    rw [Submodule.map_span, ← image_comp]
    exact congrArg _ (image_congr fun p hp => by rw [Function.comp_apply, ← hA p hp, hsb])
  have hNlow : N = (U.map X).map (X ^ (f.natDegree - 1)) := by
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ, Nat.sub_add_cancel hn, hWN]
  have hlow : ∀ u ≤ f.natDegree, E u = (T u).map (X ^ (f.natDegree - 1)) := fun u hu => by
    rw [hsup (f.natDegree + 1) (by omega) u (by omega), ← hN, hT, Submodule.map_sup, ← hNlow,
      hmapT]
    · congr 3
      ext p
      obtain ⟨-, h1, h2⟩ := hr p
      rw [abs_lt] at h1
      simp only [Set.mem_ofPred_eq]
      split_ifs at h2 <;> omega
    · intro p hp
      obtain ⟨-, h1, h2⟩ := hr p
      rw [abs_lt] at h1
      simp only [Set.mem_ofPred_eq] at hp
      rw [lastShift, if_pos]
      split_ifs at h2 <;> omega
  have hhigh : ∀ u, f.natDegree < u → u ≤ D →
      E u = (T ((u : ℤ) - D)).map (X ^ f.natDegree) := fun u hu huD => by
    rw [hsup D le_rfl u huD, hD1, hlow 0 (Nat.zero_le _), ← Submodule.map_comp,
      ← Module.End.mul_eq_comp, ← pow_succ', Nat.sub_add_cancel hn, ← hmapT f.natDegree,
      ← Submodule.map_sup, hT, ← sup_assoc, ← Submodule.span_union, ← image_union]
    · congr 4
      ext p
      obtain ⟨-, h1, h2⟩ := hr p
      rw [abs_lt] at h1
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      split_ifs at h2 <;> omega
    · intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      rw [lastShift, if_neg (by omega)]
  -- the frame modulo `x`
  have hUT : U ≤ Submodule.span ℂ (Set.range s) ⊔ U.map X := fun v hv => by
    have h1 := hhigh (f.natDegree + 1) (by omega) (by omega)
    obtain ⟨t, ht, htv⟩ := (hN.symm.trans h1).le (hWN.le (Submodule.mem_map_of_mem hv))
    have h2 : v - t ∈ LinearMap.ker (X ^ f.natDegree) := by
      rw [LinearMap.mem_ker, map_sub, htv, sub_self]
    have hle : T (((f.natDegree + 1 : ℕ) : ℤ) - D) ≤ Submodule.span ℂ (Set.range s) ⊔ U.map X :=
      sup_le_sup_right (Submodule.span_mono (image_subset_range _ _)) _
    exact (add_sub_cancel t v).subst (motive := fun x => x ∈ _)
      (add_mem (hle ht) (Submodule.mem_sup_right (hkerUx (hkerU _ (Nat.le_succ _) h2))))
  obtain ⟨B, hB, hlift⟩ := exists_basis_lastLift_eq hm hμ hW hg hsU hUT
  have hmember : ∀ u < D, E u =
      (T (lastLevel f.natDegree D u)).map (X ^ lastShift f.natDegree u) := fun u hu => by
    rw [lastLevel, lastShift]
    split_ifs with h
    · exact hlow u h
    · exact hhigh u (by omega) hu.le
  refine ⟨tupleSubspace fun q : μ.cells => levelSpan μ 1 B (1 * content q.1),
    ⟨B, fun p => Submodule.mem_top, fun p => ?_, fun p hp => ?_, rfl⟩, ?_⟩
  · rw [one_mul, sub_add_cancel]
    -- the pattern at `p`, times `x ^ (lastShift + 1)`
    set e := lastShift f.natDegree (r p)
    have he : e ≤ f.natDegree := by simp only [e, lastShift]; split <;> omega
    have hnext : (X ^ ((r p + (D - 1)) / D)) (goodNext μ b p) =
        (X ^ (e + 1)) (goodNext μ s p) := by
      unfold goodNext
      split_ifs with hq
      · obtain ⟨hlt, h1, h2⟩ := hr p
        obtain ⟨-, h3, h4⟩ := hr ⟨_, hq⟩
        rw [abs_lt] at h1 h3
        simp only [content_nextCell] at h3 h4
        rw [← hsb, ← Module.End.mul_apply, ← pow_add]
        congr 2
        simp only [e, lastShift]
        rcases Nat.eq_zero_or_pos (r p) with h0 | h0
        · rw [h0, Nat.div_eq_of_lt (by omega)]
          split_ifs at h2 h4 ⊢ <;> omega
        · rw [Nat.div_eq_of_lt_le (m := r p + (D - 1)) (k := 1) (by omega) (by omega)]
          split_ifs at h2 h4 ⊢ <;> omega
      · simp
    have hg1 := hgood p
    rw [hnext, Nat.add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ D), hper _ (hr p).1,
      hmember _ (hr p).1, lastLevel_cellResidue hμ.le hD p.2, ← Submodule.map_comp,
      ← Module.End.mul_eq_comp, ← pow_succ', ← hsb p, Module.End.mul_apply,
      ← Module.End.mul_apply Y, ((commute_mulX_mulY hf).symm.pow_right e).eq, Module.End.mul_apply,
      ← Module.End.mul_apply X, ← pow_succ', ← map_sub] at hg1
    obtain ⟨t, ht, htv⟩ := hg1
    replace ht := (hlift (content p.1)).ge ht
    suffices heq : φ *ᵥ res t = a (B p) - goodNext μ B p from heq ▸ (mem_lastLift.1 ht).2
    have h0 := congrArg φ.toLin' (LinearMap.mem_ker.1 (hkerU (e + 1) (by omega)
      (show Y (s p) - goodNext μ s p - t ∈ _ by rw [LinearMap.mem_ker, map_sub, htv, sub_self])))
    rw [map_zero, map_sub, map_sub, sub_eq_zero] at h0
    simp only [Matrix.toLin'_apply] at h0
    rw [← h0, map_sub, Matrix.mulVec_sub]
    congr 1
    · rw [hB]
      simp only [Y, res, restrictLevel_mulY hf, hg.map_mulY _ (show _ ∈ W from hsU p)]
    · unfold goodNext
      split_ifs
      · rw [hB]
      · rw [map_zero, Matrix.mulVec_zero]
  · rw [one_mul] at hp
    obtain ⟨-, h1, h2⟩ := hr p
    rw [abs_lt] at h1
    rw [if_pos hp] at h2
    rw [hB]
    simp only [res, hg.map_topCoeff _ (show res (s p) ∈ W from hsU p)]
    rw [topCoeff, dif_pos ⟨Nat.succ_pos m, hn⟩, LinearMap.proj_apply]
    have hcoord : b p (⟨f.natDegree - 1, by omega⟩, ⟨f.natDegree - 1, by omega⟩) =
        res (s p) (⟨0, Nat.succ_pos m⟩, ⟨f.natDegree - 1, by omega⟩) := by
      rw [← hsb p, lastShift, if_pos (by omega), mulX_pow_apply, if_pos (by simp)]
      simp only [res, restrictLevel_apply, Nat.sub_self]
      rfl
    rw [← hcoord]
    by_cases h0 : r p = 0
    · exact hdiag p h0 _ (by simp only; omega) (by simp only; omega)
    · rw [htopF ⟨r p, (hr p).1⟩ (b p) (hE _ (hr p).1 ▸ hbmem p) _ (by simp only; omega)
        (by simp only [if_neg h0]; omega), diagValue, if_neg]
      intro hpp
      simp only [content, hpp, sub_self] at h2
      omega
  · refine congrArg tupleSubspace (funext fun u => ?_)
    rw [flagLevel_tupleSubspace, hlift, ← hmember _ u.isLt, hE _ u.isLt]

end SkeinStructure.PlaneCurve

end
