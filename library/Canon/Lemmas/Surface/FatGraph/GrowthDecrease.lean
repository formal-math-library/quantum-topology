/-
A smaller growth when an iterate is not immersed.
-/
import Canon.Lemmas.Surface.FatGraph.FoldRow
import Canon.Lemmas.Surface.FatGraph.RowHeads
import Canon.Lemmas.Surface.FatGraph.ShiftRow
import Canon.Lemmas.Surface.FatGraph.InteriorPinching
import Canon.Lemmas.Surface.FatGraph.Tighten

/-!
# Decrease of the growth

If an iterate of an irreducible representative pinches an interior point, shifts and folds turn it
into a representative which is not tight, and so there is one of smaller growth.

* `Surface.FatGraph.exists_growth_lt_of_not_isImmersed`: the decrease.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

open FatMap

variable {G H : FatGraph}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

variable (hsp : ∀ (G : FatGraph) (g : FatMap G G), Represents g f →
  G.IsConnected ∧ ¬ G.IsContractible Set.univ)
include hsp

/-- **One round of folding.** -/
theorem exists_fold_round {g : FatMap G G} (hr : Represents g f) (hi : g.IsIrreducible)
    (h1 : 1 < g.growth) (ht : g.IsTight) {d x y : G.Dart} (hd : IsTwoValent G d)
    (hrun : g.PinchedRun x y) (hdx : ¬ G.SameVertex d x) :
    (∃ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f ∧ g'.growth < g.growth) ∨
    ∃ (G' : FatGraph) (g' : FatMap G' G') (G₁ : FatGraph) (p : FatMap G' G₁) (h : FatMap G₁ G')
      (s : FatMap G G'),
      Represents g' f ∧ h.comp p = g' ∧ p.IsRealised ∧ (p.comp h).IsIrreducible ∧
      (p.comp h).growth = g.growth ∧ (∀ j, (g'.iter j).comp s = s.comp (g.iter j)) ∧
      p.base (s.base x) = p.base (s.base y) ∧
      IsTwoValent G₁ (p.base (s.base d)) ∧ G₁.σ (p.base (s.base d)) = p.base (s.base (G.σ d)) := by
  classical
  obtain ⟨m, hm, hy, hf⟩ := hrun.exists_adjacent ht
  obtain ⟨T, hT⟩ := exists_shifted_long hr hi h1 hf
  obtain ⟨G', g', s, hr', hi', hgr, hsemi, hinj, hσ, hmk, hf', hlen⟩ := T
  simp only at hT
  set a := s.base x with ha
  have hpow : ∀ i u, (G'.σ ^ i) (s.base u) = s.base ((G.σ ^ i) u) := by
    intro i u
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hσ]
  have hfa : ∀ i < m, g'.Adjacent ((G'.σ ^ i) a) := fun i h => by rw [ha, hpow]; exact hf' i h
  have hla : ∀ i ≤ m, 1 < (g'.word ((G'.σ ^ i) a)).length := fun i h => by
    rw [ha, hpow, hlen i h]; exact hT
  by_cases ht' : g'.IsTight
  swap
  · obtain ⟨G'', g'', h₁, -, h₂⟩ :=
      exists_isSmaller_of_not_isTight (hsp _ _ hr').1 (hsp _ _ hr').2 hr' ht'
    exact Or.inl ⟨G'', g'', h₁, hgr ▸ h₂ hi'⟩
  refine Or.inr ?_
  obtain ⟨G₁, p, h', hcomp, hpr, hps, hprow, hpun⟩ := exists_fold_row m g'.unit (g'.first a)
    (fun _ => rfl) (fun i hi => by rw [g'.σ_pow_first]; exact (hfa i hi).unit)
    (fun i hi j hj e => pow_row_injective hfa hi hj (by
      rw [g'.σ_pow_first, g'.σ_pow_first] at e; exact first_injective _ e))
    (fun i hi => by rw [g'.σ_pow_first]; exact not_sameVertex_first_rev (hla i hi))
    (fun i hi => by
      rw [g'.σ_pow_first]
      exact g'.notMem_marked_of_ne_zero (strandRev_first_ne_zero (hla i hi)))
    (fun i hi j hj hs => by
      rw [g'.σ_pow_first, g'.σ_pow_first] at hs
      exact eq_of_sameVertex_row_heads ht'.isImmersed hfa hla hi hj hs)
  have hrg : Represents (g'.split.comp g'.unit) f :=
    Represents.shift_comp ((g'.unit_comp_split).symm ▸ hr') (isRealised_split _)
  have hsh : (g'.split.comp h').comp p = g'.split.comp g'.unit := by rw [comp_assoc, hcomp]
  have hgrow : (g'.split.comp g'.unit).growth = g'.growth := growth_split_comp_unit g'
  have hfar : ∀ u, ¬ G.SameVertex x u → ¬ g'.subdivision.SameVertex (g'.first a)
      (g'.first (s.base u)) ∧ ∀ i ≤ m, ¬ g'.subdivision.SameVertex
        (g'.subdivision.τ ((g'.subdivision.σ ^ i) (g'.first a))) (g'.first (s.base u)) := by
    intro u hu
    refine ⟨fun hs => hu ?_, fun i hi hs => ?_⟩
    · rw [g'.subdivision_sameVertex, sameVertex_first_iff] at hs
      obtain ⟨k, hk⟩ := hs.2.exists_nat_pow_eq
      rw [ha, hpow] at hk
      exact hinj hk ▸ sameVertex_σ_pow x k
    · rw [g'.σ_pow_first] at hs
      exact not_sameVertex_first_rev (hla i hi) hs.symm
  have hxd : ¬ G.SameVertex x d := fun h => hdx h.symm
  obtain ⟨hm₁, hσ₁, hinj₁⟩ := hpun _ (hfar d hxd).1 (hfar d hxd).2
  have hxd' : ¬ G.SameVertex x (G.σ d) := fun h => hxd (h.trans (sameVertex_σ d).symm)
  obtain ⟨-, hσ₂, -⟩ := hpun _ (hfar _ hxd').1 (hfar _ hxd').2
  rw [σ_first, hσ] at hσ₁ hσ₂
  have hsd : ∀ u, (g'.split.comp s).base u = g'.first (s.base u) := fun u => by
    rw [comp_base, split_base]
  refine ⟨g'.subdivision, g'.split.comp g'.unit, G₁, p, g'.split.comp h', g'.split.comp s, hrg, hsh,
    hpr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact FatMap.IsIrreducible.comm (hsh.symm ▸ isIrreducible_split_comp_unit hi') hps
  · rw [growth_comm, hsh, hgrow, hgr]
  · intro j
    rw [← comp_assoc, ← iter_comm, unit_comp_split, comp_assoc, hsemi, comp_assoc]
  · rw [hsd, hsd, ← hy, ← hpow, ← g'.σ_pow_first, ← ha, hprow m le_rfl]
  · rw [hsd]
    refine ⟨fun h => hd.1 ((hmk d).1 (hm₁.1 h).2), fun e => ?_, ?_⟩
    · rw [hσ₁] at e
      exact hd.2.1 (hinj (first_injective _ (hinj₁ _ e.symm))).symm
    · rw [hσ₁, hσ₂, hd.2.2]
  · rw [hsd, hsd, hσ₁]

/-- **A pinched vertex of valence two gives a smaller growth.** -/
theorem exists_growth_lt_of_pinched (k : ℕ) :
    ∀ {G : FatGraph} {g : FatMap G G}, Represents g f → g.IsIrreducible → 1 < g.growth →
      ∀ {d : G.Dart}, IsTwoValent G d → (g.iter k).PinchedDarts d (G.σ d) →
      ∃ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f ∧ g'.growth < g.growth := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G g hr hi h1 d hd hk
    by_cases ht : g.IsTight
    swap
    · obtain ⟨G', g', h₁, -, h₂⟩ :=
        exists_isSmaller_of_not_isTight (hsp _ _ hr).1 (hsp _ _ hr).2 hr ht
      exact ⟨G', g', h₁, h₂ hi⟩
    by_cases hsmall : ∃ j < k, (g.iter j).PinchedDarts d (G.σ d)
    · obtain ⟨j, hj, hjp⟩ := hsmall
      exact ih j hj hr hi h1 hd hjp
    push Not at hsmall
    obtain _ | _ | m := k
    · exact absurd (iter_zero g ▸ hk) (not_pinchedDarts_id hd.2.1.symm)
    · exact absurd ht (not_isTight_of_pinchedDarts hd (iter_one g ▸ hk))
    -- the turn which is folded
    have hk' : (g.comp (g.iter (m + 1))).PinchedDarts d (G.σ d) := iter_succ g (m + 1) ▸ hk
    rcases pinchedDarts_comp hk' with ⟨-, h⟩ | ⟨hne, h⟩
    · exact absurd h (hsmall (m + 1) (by omega))
    have hrun : ∃ x y, g.PinchedRun x y ∧
        ((x = (g.iter (m + 1)).base d ∧ y = (g.iter (m + 1)).base (G.σ d)) ∨
        (y = (g.iter (m + 1)).base d ∧ x = (g.iter (m + 1)).base (G.σ d))) := by
      rcases h with h | h
      · exact ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨x, y, hrun, hxy⟩ := hrun
    have hdx : ¬ G.SameVertex d x := by
      intro hdx
      -- the image turn would be the turn itself
      have hxne : x ≠ y := fun e => g.lt_irrefl _ (e ▸ hrun.2.1)
      rcases hd.eq_or_eq hdx with hx | hx <;>
        rcases hd.eq_or_eq (hdx.trans hrun.1) with hy | hy
      · exact hxne (hx.trans hy.symm)
      · subst hx hy
        exact hsmall 1 (by omega) ((iter_one g).symm ▸ hd.pinchedDarts_of_run (Or.inl hrun))
      · subst hx hy
        exact hsmall 1 (by omega) ((iter_one g).symm ▸ hd.pinchedDarts_of_run (Or.inr hrun))
      · exact hxne (hx.trans hy.symm)
    obtain h | ⟨G', g', G₁, p, h', s, hr', e, hp, hi₁, hg₁, hsemi, hpxy, hd₁, hσ₁⟩ :=
      exists_fold_round hsp hr hi h1 ht hd hrun hdx
    · exact h
    have hr₁ : Represents (p.comp h') f := Represents.shift_comp (e.symm ▸ hr') hp
    have hg : ((g'.iter (m + 2)).comp s).PinchedDarts d (G.σ d) := by
      rw [hsemi]; exact hk.comp s
    -- composite: before `h'` the turn is already pinched
    rw [iter_succ, ← e, comp_assoc, comp_assoc, e, hsemi] at hg
    have hdir : (p.comp (s.comp (g.iter (m + 1)))).base d =
        (p.comp (s.comp (g.iter (m + 1)))).base (G.σ d) := by
      simp only [comp_base]
      rcases hxy with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b]
      · exact hpxy
      · exact hpxy.symm
    have hP : (p.comp (s.comp (g.iter (m + 1)))).PinchedDarts d (G.σ d) := by
      rcases pinchedDarts_comp hg with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd hdir h
    rw [← hsemi, ← comp_assoc, ← e, iter_comm, comp_assoc] at hP
    rcases pinchedDarts_comp hP with ⟨hh, -⟩ | ⟨-, hP'⟩
    · rw [comp_base, comp_base, ← hσ₁] at hh
      exact absurd hh.symm hd₁.2.1
    rw [comp_base, comp_base, ← hσ₁] at hP'
    obtain ⟨G'', g'', a, b⟩ :=
      ih (m + 1) (by omega) hr₁ hi₁ (hg₁.symm ▸ h1) hd₁ (hd₁.pinchedDarts_of_run hP')
    exact ⟨G'', g'', a, hg₁ ▸ b⟩


/-- **A representative with an iterate which is not immersed can be improved.** -/
theorem exists_growth_lt_of_not_isImmersed {g : FatMap G G} (hr : Represents g f)
    (hi : g.IsIrreducible) (h1 : 1 < g.growth) {k : ℕ} (hk : ¬ (g.iter k).IsImmersed) :
    ∃ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f ∧ g'.growth < g.growth := by
  induction k with
  | zero =>
    refine absurd (fun s t hs => absurd ?_ hs) hk
    exact Nat.lt_one_iff.1 (lt_of_lt_of_eq s.2.2 rfl)
  | succ k ih =>
    by_cases him : (g.iter k).IsImmersed
    swap
    · exact ih him
    rw [iter_succ'] at hk
    obtain ⟨a, b, ha, hab, hp⟩ := exists_pinched_of_not_isImmersed him hk
    have hp' := pinchedDarts_comp_unit hp
    have hd : IsTwoValent g.subdivision a := by
      refine ⟨g.notMem_marked_of_ne_zero ha, fun e => hab ?_, g.σ_σ_of_ne_zero ha⟩
      obtain ⟨i, hi⟩ := (sameVertex_first_iff.1 hp'.1).2.exists_nat_pow_eq
      rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self e i] at hi
      exact hi
    have hb : b = g.subdivision.σ a :=
      (hd.eq_or_eq (sameVertex_first_iff.1 hp'.1).2).resolve_left hab.symm
    have hsh : g.split.comp ((g.iter k).comp g.unit) = (g.split.comp g.unit).iter (k + 1) := by
      have key : g.split.comp (g.iter k) = ((g.split.comp g.unit).iter k).comp g.split := by
        rw [← iter_comm, unit_comp_split]
      rw [← comp_assoc, key, comp_assoc, iter_succ']
    have hpd : ((g.split.comp g.unit).iter (k + 1)).PinchedDarts a (g.subdivision.σ a) :=
      hsh ▸ PinchedDarts.comp (Or.inl (hb ▸ hp')) g.split
    obtain ⟨G', g', hr', hlt⟩ := exists_growth_lt_of_pinched hsp (k + 1)
      (Represents.shift_comp ((g.unit_comp_split).symm ▸ hr) (isRealised_split g))
      (isIrreducible_split_comp_unit hi) ((growth_split_comp_unit g).symm ▸ h1) hd hpd
    exact ⟨G', g', hr', lt_of_lt_of_eq hlt (growth_split_comp_unit g)⟩

end FatGraph

end Surface

end
