/-
The chain of a flag over an ideal is good.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.ContentSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastLevels

/-!
# Chains over an ideal are good

The chain of a level flag of `W / x W` at `t = (D - 1) / D` is a good chain: the vectors of a
basis of the flag, lifted and shifted, are adapted to it and follow the pattern.

## Main results

* `SkeinStructure.PlaneCurve.lastChain_mem_goodChains`.
-/

open Set Module Matrix Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D l l' L n : ℕ}

/-- Multiplication by `y` commutes with the powers of `x`. -/
theorem mulY_mulX_pow (hf : f.Monic) (e : ℕ) (v : Fin L × Fin f.natDegree → ℂ) :
    mulY f L f.natDegree ((mulX L f.natDegree ^ e) v) =
      (mulX L f.natDegree ^ e) (mulY f L f.natDegree v) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ', Module.End.mul_apply, mulY_mulX hf, ih, Module.End.mul_apply]

/-- The residue of a cell is the degree of its level. -/
theorem cellResidue_eq_iff_content_eq (hμ : μ.cells.card ≤ n) (hD : 2 * n + 2 ≤ D) {u : ℕ}
    (hu : u < D) (p : μ.cells) :
    cellResidue D (D - 1) p.1 = u ↔ content p.1 = lastLevel n D u := by
  have hr := cellResidue_last (D := D) (by omega) p.2
  have hc := abs_lt.1 (abs_content_lt_card p.2)
  constructor
  · rintro rfl
    exact (lastLevel_cellResidue hμ hD p.2).symm
  · intro h
    rw [lastLevel] at h
    split_ifs at hr h <;> omega

/-- Twice the pairs of `n` letters. -/
theorem two_mul_choose_two_add (n : ℕ) : 2 * ((n.choose 2 : ℕ) : ℤ) + n = n * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linarith [ih]

/-- The cells of the subtype with a property are those of the diagram. -/
theorem card_filter_cells (μ : YoungDiagram) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (μ.cells.filter P).card = ((Finset.univ : Finset μ.cells).filter fun p => P p.1).card := by
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext ⟨i, j⟩
  simp [and_comm]

/-- The chain of a level flag over an ideal is good. -/
theorem lastChain_mem_goodChains (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) (hD : 2 * f.natDegree + 2 ≤ D)
    (hl : (l' : ℤ) + (f.natDegree.choose 2 : ℕ) = l + μ.contentSum)
    (h : l' + 1 ≤ chainBound f.natDegree l)
    {W : Submodule ℂ (Fin (l' + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l')
    {g : Matrix (Fin (l' + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ}
    {φ : Matrix (Fin f.natDegree) (Fin (l' + 1) × Fin f.natDegree) ℂ}
    {a : End ℂ (Fin f.natDegree → ℂ)} {η : Dual ℂ (Fin f.natDegree → ℂ)}
    (hF : IdealFrame f l' W g φ a η) {P : Submodule ℂ (μ.cells × Fin f.natDegree → ℂ)}
    (hP : P ∈ levelFlags μ 1 (fun _ => ⊤) a η) :
    lastChain h D W φ P ∈ goodChains f μ D (D - 1) l := by
  classical
  obtain ⟨b, -, hpat, hη, rfl⟩ := hP
  have hLn : l' + 1 + (f.natDegree + 1) ≤ chainBound f.natDegree l := by
    have h1 := contentSum_le μ
    rw [hμ] at h1
    have h2 : f.natDegree ≤ 3 * f.natDegree * f.natDegree := by nlinarith
    unfold chainBound
    omega
  set LS : ℤ → Submodule ℂ (Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ) :=
    fun c => lastLift h W φ (levelSpan μ 1 b c) with hLS
  set X := mulX (chainBound f.natDegree l) f.natDegree with hX
  let F : Fin D → Submodule ℂ (Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ) := fun u =>
    (LS (lastLevel f.natDegree D u)).map (X ^ lastShift f.natDegree u)
  have hchain : lastChain h D W φ
      (tupleSubspace fun q : μ.cells => levelSpan μ 1 b (1 * content q.1)) = tupleSubspace F := by
    simp only [lastChain, flagLevel_tupleSubspace]
    rfl
  set E := periodic (chainBound f.natDegree l) f.natDegree D F with hEdef
  have hE : ∀ u < D, E u =
      (LS (lastLevel f.natDegree D u)).map (X ^ lastShift f.natDegree u) :=
    fun u hu => periodic_lt F hu
  have hED : ∀ v < D, E (D + v) =
      (LS (lastLevel f.natDegree D v)).map (X ^ (lastShift f.natDegree v + 1)) := fun v hv => by
    rw [hEdef, Nat.add_comm D v, periodic_add_self F hv, periodic_lt F hv, ← Submodule.map_comp,
      ← Module.End.mul_eq_comp, ← pow_succ']
  have hcont : ∀ p : μ.cells, -(f.natDegree : ℤ) < content p.1 ∧
      content p.1 < (f.natDegree : ℤ) := fun p => by
    have := abs_lt.1 (abs_content_lt_card p.2)
    omega
  have hbot : ∀ c : ℤ, (f.natDegree : ℤ) ≤ c → levelSpan μ 1 b c = ⊥ := fun c hc => by
    rw [levelSpan, Submodule.span_eq_bot]
    rintro _ ⟨p, hp, rfl⟩
    have := (hcont p).2
    simp only [Set.mem_ofPred_eq, one_mul] at hp
    omega
  have htop : ∀ c : ℤ, c ≤ -(f.natDegree : ℤ) + 1 → levelSpan μ 1 b c = ⊤ := fun c hc =>
    levelSpan_eq_top b fun p => by have := (hcont p).1; omega
  -- the member one step up
  have hstep : ∀ u < D, E (u + 1) =
      (LS (lastLevel f.natDegree D u + 1)).map (X ^ lastShift f.natDegree u) := fun u hu => by
    rcases eq_or_ne u f.natDegree with rfl | hun
    · rw [hE _ (by omega), lastLevel, lastShift, lastLevel, lastShift, if_neg (by omega),
        if_neg (by omega), if_pos le_rfl, if_pos le_rfl]
      simp only [hLS]
      rw [htop _ (by omega), hbot _ (by omega), hX, map_lastLift_bot hW hF h,
        Nat.sub_add_cancel hn]
    · by_cases hu' : u + 1 < D
      · rw [hE _ hu', lastLevel, lastShift, lastLevel, lastShift]
        by_cases hle : u ≤ f.natDegree
        · rw [if_pos (by omega), if_pos (by omega), if_pos hle, if_pos hle]
          push_cast
          rfl
        · rw [if_neg (by omega), if_neg (by omega), if_neg hle, if_neg hle]
          congr 2
          push_cast
          ring
      · rw [show u + 1 = D + 0 by omega, hED 0 (by omega), lastLevel, lastShift, lastLevel,
          lastShift, if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
          Nat.sub_add_cancel hn]
        congr 2
        omega
  let s : μ.cells → Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ := fun p =>
    extendLevel f.natDegree (chainBound f.natDegree l) (l' + 1) (g *ᵥ b p)
  have hs : ∀ p, restrictLevel f.natDegree h (s p) = g *ᵥ b p := fun p =>
    restrictLevel_extendLevel h _
  have hgφ : ∀ z, φ *ᵥ (g *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, hF.leftInverse, Matrix.one_mulVec]
  let res : μ.cells → ℕ := fun p => cellResidue D (D - 1) p.1
  let bv : μ.cells → Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ := fun p =>
    (X ^ lastShift f.natDegree (res p)) (s p)
  have hres : ∀ p, res p < D := fun p => cellResidue_lt (by omega) p.1
  have hlev : ∀ p, lastLevel f.natDegree D (res p) = content p.1 := fun p =>
    lastLevel_cellResidue hμ.le hD p.2
  -- the top coefficient on a lift
  have htop0 : ∀ c v, v ∈ LS c → ∀ (j : Fin (chainBound f.natDegree l)) (i : Fin f.natDegree),
      (j : ℕ) = 0 → (i : ℕ) + 1 = f.natDegree →
        v (j, i) = η (φ *ᵥ restrictLevel f.natDegree h v) := fun c v hv j i hj hi => by
    rw [hF.map_topCoeff _ hv.1, topCoeff, dif_pos ⟨Nat.succ_pos _, hn⟩, LinearMap.proj_apply,
      restrictLevel_apply]
    exact congrArg v (Prod.ext (Fin.ext hj) (Fin.ext (by simp only; omega)))
  refine ⟨F, hchain, fun u hu => ?_, fun u hu => ?_, fun u v hv q hq hq' => ?_, ?_, bv,
    fun p => ?_, fun u hu => ?_, fun p => ?_, fun p hp q hq hq' => ?_⟩
  · rw [← hEdef, hstep u hu, hE u hu]
    exact Submodule.map_mono (lastLift_mono h (levelSpan_anti b (by omega)))
  · rw [← hEdef, hE u hu]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hy : mulY f (chainBound f.natDegree l) f.natDegree v ∈
        LS (lastLevel f.natDegree D u - 1) := by
      refine mem_lastLift.2 ⟨?_, ?_⟩
      · rw [restrictLevel_mulY hf]
        exact hW.2.1 hv.1
      · rw [restrictLevel_mulY hf, hF.map_mulY _ hv.1]
        exact apply_mem_levelSpan (Or.inl rfl) hpat hv.2
    have hz : (mulX (chainBound f.natDegree l) f.natDegree *
        mulY f (chainBound f.natDegree l) f.natDegree) ((X ^ lastShift f.natDegree u) v) =
        (X ^ (lastShift f.natDegree u + 1)) (mulY f (chainBound f.natDegree l) f.natDegree v) := by
      rw [Module.End.mul_apply, hX, mulY_mulX_pow hf, pow_succ', Module.End.mul_apply]
    rw [hz]
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · rw [zero_add, hE _ (by omega), lastLevel, lastShift, lastShift, if_neg (by omega),
        if_neg (by omega), if_pos (Nat.zero_le _), Nat.sub_add_cancel hn]
      refine Submodule.mem_map_of_mem (lastLift_mono h (levelSpan_anti b ?_) hy)
      rw [lastLevel, if_pos (Nat.zero_le _)]
      omega
    · rw [show u + (D - 1) = D + (u - 1) by omega, hED _ (by omega)]
      rcases eq_or_ne u (f.natDegree + 1) with rfl | hun
      · rw [show lastShift f.natDegree (f.natDegree + 1) = f.natDegree by simp [lastShift],
          show lastLevel f.natDegree D (f.natDegree + 1 - 1) = f.natDegree by simp [lastLevel],
          show lastShift f.natDegree (f.natDegree + 1 - 1) + 1 = f.natDegree by
            simp [lastShift]; omega]
        simp only [hLS]
        rw [hbot _ le_rfl, hX, map_lastLift_bot hW hF h]
        exact Submodule.mem_map_of_mem (lastLift_mono h le_top hy)
      · rw [show lastShift f.natDegree (u - 1) = lastShift f.natDegree u by
          simp only [lastShift]; split_ifs <;> omega]
        refine Submodule.mem_map_of_mem (lastLift_mono h (levelSpan_anti b ?_) hy)
        simp only [lastLevel]
        split_ifs <;> omega
  · obtain ⟨w, hw, rfl⟩ := hv
    rw [hX, mulX_pow_apply]
    split_ifs with he
    · have hq1 := q.1.isLt
      have hu0 : (u : ℕ) ≠ 0 ∧ (u : ℕ) ≤ f.natDegree ∧ (q.1 : ℕ) + 1 = f.natDegree := by
        simp only [lastShift] at he
        split_ifs at he hq' <;> omega
      rw [htop0 _ w hw _ q.2 (by simp only [lastShift, if_pos hu0.2.1]; omega) hq]
      have hz : levelSpan μ 1 b (lastLevel f.natDegree D u) ≤ LinearMap.ker η := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨p, hp, rfl⟩
        simp only [Set.mem_ofPred_eq, lastLevel, if_pos hu0.2.1] at hp
        rw [SetLike.mem_coe, LinearMap.mem_ker, hη p (by omega), diagValue, if_neg]
        intro he'
        simp only [content, he'] at hp
        omega
      exact hz hw.2
    · rfl
  · have hfin := finrank_map_lastLift (e := f.natDegree - 1) (U := levelSpan μ 1 b 0) h
      (by omega) hF.mem hF.leftInverse
    have hcard := finrank_levelSpan (σ := (1 : ℤ)) b 0
    have hneg := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset μ.cells)) fun p => (0 : ℤ) ≤ 1 * content p.1
    rw [Finset.card_univ, Fintype.card_coe, hμ] at hneg
    rw [← hEdef, hE 0 (by omega), cellShift_last (by omega),
      card_filter_cells μ fun p => content p < 0]
    have hfilter : ((Finset.univ : Finset μ.cells).filter fun p => content p.1 < 0) =
        Finset.univ.filter fun p : μ.cells => ¬(0 : ℤ) ≤ 1 * content p.1 := by
      ext p
      simp
    rw [hfilter, show lastLevel f.natDegree D 0 = 0 by simp [lastLevel],
      show lastShift f.natDegree 0 = f.natDegree - 1 by simp [lastShift]]
    have hWdim := hW.2.2
    have h2 := two_mul_choose_two_add f.natDegree
    have he : ((f.natDegree - 1 : ℕ) : ℤ) * f.natDegree =
        f.natDegree * f.natDegree - f.natDegree := by
      rw [Nat.cast_sub hn]
      push_cast
      ring
    zify at hfin hWdim hcard hneg
    linarith
  · rw [← hEdef, hE _ (hres p), hlev]
    exact Submodule.mem_map_of_mem (mem_lastLift.2
      ⟨(hs p).symm ▸ hF.mem _, by rw [hs, hgφ]; exact mem_levelSpan_self b (one_mul _).ge⟩)
  · have hsup : E u = Submodule.span ℂ (bv '' {p | res p = u}) ⊔ E (u + 1) := by
      rw [hE u hu, hstep u hu]
      simp only [hLS]
      rw [lastLift_levelSpan_eq_sup h b (fun p => (hs p).symm ▸ hF.mem _)
        (fun p => by rw [hs, hgφ]) (lastLevel f.natDegree D u), Submodule.map_sup,
        Submodule.map_span, image_image]
      have hset : {p : μ.cells | content p.1 = lastLevel f.natDegree D u} = {p | res p = u} :=
        Set.ext fun p => (cellResidue_eq_iff_content_eq hμ.le hD hu p).symm
      rw [hset]
      congr 2
      refine image_congr fun p hp => ?_
      simp only [bv, show res p = u from hp]
    refine ⟨hsup, ?_⟩
    have h1 := finrank_map_lastLift (e := lastShift f.natDegree u)
      (U := levelSpan μ 1 b (lastLevel f.natDegree D u)) h
      (by simp only [lastShift]; split_ifs <;> omega) hF.mem hF.leftInverse
    have h2 := finrank_map_lastLift (e := lastShift f.natDegree u)
      (U := levelSpan μ 1 b (lastLevel f.natDegree D u + 1)) h
      (by simp only [lastShift]; split_ifs <;> omega) hF.mem hF.leftInverse
    rw [finrank_levelSpan] at h1 h2
    have hcount : ((Finset.univ : Finset μ.cells).filter fun p =>
          lastLevel f.natDegree D u ≤ 1 * content p.1).card =
        ((Finset.univ : Finset μ.cells).filter fun p =>
          lastLevel f.natDegree D u + 1 ≤ 1 * content p.1).card +
        (μ.cells.filter fun p => cellResidue D (D - 1) p = u).card := by
      rw [card_filter_cells μ fun p => cellResidue D (D - 1) p = u, ← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          cellResidue_eq_iff_content_eq hμ.le hD hu p]
        omega
      · refine Finset.disjoint_left.2 fun p hp hp' => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          cellResidue_eq_iff_content_eq hμ.le hD hu p] at hp hp'
        omega
    rw [← hEdef, hE u hu, hstep u hu]
    change finrank ℂ ↥((lastLift h W φ (levelSpan μ 1 b (lastLevel f.natDegree D u))).map
        (mulX (chainBound f.natDegree l) f.natDegree ^ lastShift f.natDegree u)) =
      finrank ℂ ↥((lastLift h W φ (levelSpan μ 1 b (lastLevel f.natDegree D u + 1))).map
        (mulX (chainBound f.natDegree l) f.natDegree ^ lastShift f.natDegree u)) + _
    omega
  · obtain ⟨t, ht, ht'⟩ : ∃ t, restrictLevel f.natDegree h t = g *ᵥ goodNext μ b p ∧
        (X ^ ((res p + (D - 1)) / D)) (goodNext μ bv p) =
          (X ^ (lastShift f.natDegree (res p) + 1)) t := by
      simp only [goodNext]
      split_ifs with hnext
      · refine ⟨s ⟨_, hnext⟩, hs _, ?_⟩
        rw [← Module.End.mul_apply, ← pow_add]
        congr 2
        have hp := cellResidue_last (D := D) (by omega) p.2
        have hq := cellResidue_last (D := D) (by omega) hnext
        have hres' := hres p
        rw [content_nextCell] at hq
        have hdiv : (res p + (D - 1)) / D = if res p = 0 then 0 else 1 := by
          split_ifs with h0
          · rw [h0, zero_add]
            exact Nat.div_eq_of_lt (by omega)
          · exact Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hdiv]
        simp only [lastShift, res] at hres' ⊢
        have := hcont p
        split_ifs at hp hq ⊢ <;> omega
      · exact ⟨0, by simp, by simp⟩
    show (mulX (chainBound f.natDegree l) f.natDegree *
        mulY f (chainBound f.natDegree l) f.natDegree) (bv p) -
      (X ^ ((res p + (D - 1)) / D)) (goodNext μ bv p) ∈ E (res p + (D - 1) + 1)
    rw [ht', show res p + (D - 1) + 1 = D + res p by omega, hED _ (hres p), hlev,
      Module.End.mul_apply]
    simp only [bv, hX]
    rw [mulY_mulX_pow hf, ← Module.End.mul_apply, ← pow_succ', ← map_sub]
    refine Submodule.mem_map_of_mem (mem_lastLift.2 ⟨?_, ?_⟩)
    · rw [map_sub, restrictLevel_mulY hf, hs, ht]
      exact sub_mem (hW.2.1 (hF.mem _)) (hF.mem _)
    · rw [map_sub, restrictLevel_mulY hf, hs, ht, Matrix.mulVec_sub, hF.map_mulY _ (hF.mem _),
        hgφ, hgφ]
      have hp := hpat p
      rwa [one_mul, sub_add_cancel] at hp
  · have hres0 : res p = 0 := hp
    simp only [bv, hres0]
    rw [show lastShift f.natDegree 0 = f.natDegree - 1 by simp [lastShift], hX, mulX_pow_apply,
      if_pos (by omega),
      htop0 (content p.1) (s p) (mem_lastLift.2 ⟨(hs p).symm ▸ hF.mem _,
        by rw [hs, hgφ]; exact mem_levelSpan_self b (one_mul _).ge⟩) _ q.2 (by simp only; omega)
        hq',
      hs, hgφ, hη p]
    have := hlev p
    rw [hres0] at this
    simp [lastLevel] at this
    omega

end SkeinStructure.PlaneCurve

end
