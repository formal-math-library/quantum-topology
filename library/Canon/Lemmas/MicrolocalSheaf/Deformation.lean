/-
The non-characteristic deformation lemma for bounded below complexes of flasque sheaves.
-/
import Canon.Lemmas.MicrolocalSheaf.LocalToGlobal
import Canon.Lemmas.MicrolocalSheaf.Restriction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Real

/-!
# The non-characteristic deformation lemma

Let `U t` be a left continuous increasing family of open sets of a Hausdorff space, and `F` a
bounded below complex of flasque sheaves, acyclic outside a set `S` in which the growth of the
family is compact. If the sections supported outside `U t` have acyclic germs at the points of
the limit sets of `U t` that lie outside `U t`, then the cohomology of the sections over `U t`
does not depend on `t`.

## Main results

* `TopCat.SheafComplex.resInjective_and_resSurjective_of_deformation`: restriction between two
  members.
* `TopCat.SheafComplex.resInjective_and_resSurjective_iSup_of_deformation`: restriction from the
  union.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Set

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} {k n₀ : ℤ} {V W : Opens X}

/-- Germwise acyclicity of sections supported outside `V` and outside `W`, for `V ≤ W`, gives that
of the sections over traces on `W` vanishing on `V`. -/
theorem RelAcyclicAt.of_pair (hfl : ∀ i, (F.X i).IsFlasque) {x : X} (hVW : V ≤ W)
    (hV : RelAcyclicAt F V ⊤ x) (hW : x ∉ W → RelAcyclicAt F W ⊤ x) : RelAcyclicAt F V W x := by
  intro k A hxA c hc
  by_cases hxW : x ∈ W
  · obtain ⟨B, hB, hxB, hb⟩ := hV.exists_primitive le_top (show x ∈ A ⊓ W from ⟨hxA, hxW⟩) hc
    refine ⟨B, hB.trans inf_le_left, hxB, ?_⟩
    simpa using hb.res (inf_le_left : B ⊓ W ≤ B)
  have := hfl k
  obtain ⟨c', hc', rfl⟩ := hc.2.exists_extend (inf_le_left : A ⊓ W ≤ A)
  have hdc : IsRelCocycle W (diff F k (k + 1) A c') :=
    ⟨fun j => diff_diff c', by rw [IsRel, res_diff]; exact hc.1 _⟩
  obtain ⟨B, hB, hxB, hbd⟩ := (hW hxW).exists_primitive le_top hxA hdc
  obtain ⟨e, he, hde⟩ := hbd.exists_diff rfl
  have hz : IsRelCocycle V (SheafComplex.res F hB c' - e) := by
    refine ⟨fun j => ?_, (hc'.res hB).sub (he.mono hVW)⟩
    by_cases hj : k + 1 = j
    · obtain rfl := hj
      rw [map_sub, hde, ← res_diff, sub_self]
    · exact diff_of_ne hj _
  obtain ⟨B', hB', hxB', hb⟩ := hV.exists_primitive le_top hxB hz
  refine ⟨B', hB'.trans hB, hxB', ?_⟩
  have := hb.res (inf_le_left : B' ⊓ W ≤ B')
  rw [res_res, map_sub, res_res, he.res_eq_zero (inf_le_left.trans hB') inf_le_right, sub_zero]
    at this
  simpa using this

/-- A relative cocycle over a later member of the family, vanishing on `U s`, is a relative
coboundary on a member soon after `s`. -/
theorem exists_isRelCoboundary_of_deformation [T2Space X] (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) {U : ℝ → Opens X} (hU : Monotone U) {S : Set X}
    (hS : ∀ x ∉ S, ∀ V, RelAcyclicAt F V ⊤ x)
    (hcpt : ∀ s t, s ≤ t → IsCompact (closure ((U t : Set X) \ U s) ∩ S))
    (hZ : ∀ s t, s ≤ t → ∀ x ∈ S, (∀ r > s, x ∈ closure ((U r : Set X) \ U s)) → x ∉ U t →
      RelAcyclicAt F (U t) ⊤ x)
    {s t₀ : ℝ} (hst : s < t₀) {c : sec F k (U t₀)} (hc : IsRelCocycle (U s) c) :
    ∃ (t₁ : ℝ) (h : t₁ ≤ t₀), s < t₁ ∧
      IsRelCoboundary (U s) (SheafComplex.res F (hU h) c) := by
  let a : ℕ → ℝ := fun n => s + (t₀ - s) / (n + 1)
  have has : ∀ n, s < a n := fun n => lt_add_of_pos_right _ (div_pos (sub_pos.2 hst) (by positivity))
  have hanti : Antitone a := fun m n hmn => by
    have : (0 : ℝ) ≤ t₀ - s := (sub_pos.2 hst).le
    dsimp only [a]
    gcongr
  have ha₀ : a 0 = t₀ := by simp [a]
  have hat : ∀ n, a n ≤ t₀ := fun n => (hanti (Nat.zero_le n)).trans_eq ha₀
  let E : ℕ → Set X := fun n => closure ((U (a n) : Set X) \ U s) ∩ S
  have hE : ∀ n, IsCompact (E n) := fun n => hcpt s (a n) (has n).le
  have hEanti : Antitone E := fun m n hmn =>
    inter_subset_inter_left _ (closure_mono (sdiff_subset_sdiff_left (hU (hanti hmn))))
  have hKZ : ∀ x ∈ ⋂ n, E n, x ∈ S ∧ ∀ r > s, x ∈ closure ((U r : Set X) \ U s) := by
    refine fun x hx => ⟨(mem_iInter.1 hx 0).2, fun r hr => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - s) / (r - s))
    refine closure_mono (sdiff_subset_sdiff_left (hU ?_)) (mem_iInter.1 hx n).1
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ (sub_pos.2 hr)] at hn
    show s + (t₀ - s) / (n + 1) ≤ r
    rw [← le_sub_iff_add_le', div_le_iff₀ hpos]
    nlinarith
  have hKc : IsCompact (⋂ n, E n) :=
    (hE 0).of_isClosed_subset (isClosed_iInter fun n => (hE n).isClosed) (iInter_subset E 0)
  obtain ⟨W, hW, hKW, b, hbrel, hdb⟩ := exists_isRelCoboundary_of_isCompact hfl hb k (⋂ n, E n)
    hKc (fun x hx => RelAcyclicAt.of_pair hfl (hU hst.le)
      (hZ s s le_rfl x (hKZ x hx).1 (hKZ x hx).2 fun hxs => by
        obtain ⟨y, hys, hy⟩ := mem_closure_iff.1 (mem_iInter.1 hx 0).1 _ (U s).isOpen hxs
        exact hy.2 hys)
      (hZ s t₀ hst.le x (hKZ x hx).1 (hKZ x hx).2))
    ⊤ (subset_univ _) (SheafComplex.res F inf_le_right c) (hc.res _)
  have := hfl (k - 1)
  obtain ⟨b', hb', hbb'⟩ := hbrel.exists_extend (inf_le_right : W ⊓ U t₀ ≤ U t₀)
  obtain ⟨N, hN⟩ := exists_subset_nhds_of_isCompact' hEanti.directed_ge hE
    (fun n => (hE n).isClosed) (fun x hx => W.isOpen.mem_nhds (hKW hx))
  refine ⟨a N, hat N, has N, ?_⟩
  let c' := c - diff F (k - 1) k (U t₀) b'
  have hc'W : SheafComplex.res F (inf_le_right : W ⊓ U t₀ ≤ U t₀) c' = 0 := by
    rw [map_sub, res_diff, hbb', hdb, res_res, sub_self]
  have hc' : IsRelCocycle (W ⊔ U s) c' := by
    refine ⟨fun j => by rw [map_sub, hc.1, diff_diff, sub_zero], ?_⟩
    refine eq_of_cover₂ (V₁ := W ⊓ U t₀) (V₂ := U t₀ ⊓ U s) (le_inf inf_le_right
      (inf_le_left.trans le_sup_left)) (inf_le_inf_left _ le_sup_right)
      (le_of_eq (by rw [inf_sup_left, inf_comm W])) ?_ ?_
    · rw [map_zero, res_res, hc'W]
    · rw [map_zero, res_res]
      exact (hc.2.sub hb'.diff).res_eq_zero _ inf_le_right
  obtain ⟨b₂, hb₂, hdb₂⟩ := isRelCoboundary_of_forall_relAcyclicAt hfl hb (U' := ⊤) k (U (a N))
    le_top (fun x hx => by
      by_cases hxS : x ∈ S
      · by_cases hxs : x ∈ U s
        · exact relAcyclicAt_of_mem (Or.inr hxs)
        · exact relAcyclicAt_of_mem (Or.inl (hN ⟨subset_closure ⟨hx, hxs⟩, hxS⟩))
      · exact hS x hxS _)
    _ (hc'.res (hU (hat N)))
  refine ⟨b₂ + SheafComplex.res F (hU (hat N)) b', IsRel.add ?_ (hb'.res _), ?_⟩
  · exact hb₂.res_eq_zero _ (inf_le_right.trans le_sup_right)
  · rw [map_add, hdb₂, ← res_diff, ← map_add, sub_add_cancel]

/-- A left continuous family is the union of its members along any sequence from below. -/
theorem le_iSup_of_leftContinuous {U : ℝ → Opens X} (hU : Monotone U)
    (hleft : ∀ t, U t ≤ ⨆ s : Iio t, U s) {t : ℝ} {a : ℕ → ℝ} (ha : ∀ r < t, ∃ n, r ≤ a n) :
    U t ≤ ⨆ n, U (a n) :=
  (hleft t).trans (iSup_le fun r => (ha r r.2).elim fun n hn => le_iSup_of_le n (hU hn))

variable [T2Space X] {U : ℝ → Opens X} {S : Set X}

/-- **Non-characteristic deformation lemma.** In every degree restriction between two members of
the family is bijective in cohomology. -/
theorem resInjective_and_resSurjective_of_deformation (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hU : Monotone U) (hleft : ∀ t, U t ≤ ⨆ s : Iio t, U s)
    (hS : ∀ x ∉ S, ∀ V, RelAcyclicAt F V ⊤ x)
    (hcpt : ∀ s t, s ≤ t → IsCompact (closure ((U t : Set X) \ U s) ∩ S))
    (hZ : ∀ s t, s ≤ t → ∀ x ∈ S, (∀ r > s, x ∈ closure ((U r : Set X) \ U s)) → x ∉ U t →
      RelAcyclicAt F (U t) ⊤ x) :
    ∀ (k : ℤ) (s t : ℝ) (h : s ≤ t),
      ResInjective F k (hU h) ∧ ResSurjective F k (hU h) := by
  refine forall_of_lt_of_step n₀ (fun k hk s t h => ?_) fun k ih s t hst => ?_
  · refine ⟨fun c _ _ => ?_, fun c _ => ⟨0, ⟨fun j => map_zero _, isRel_bot _⟩, ?_⟩⟩
    · rw [eq_zero_of_isZero (hb k hk) c]
      exact isRelCoboundary_zero
    · rw [eq_zero_of_isZero (hb k hk) (_ - c)]
      exact isRelCoboundary_zero
  -- a sequence increasing to a supremum inside the set of good parameters
  have hseq : ∀ {A : Set ℝ} (r : ℝ), IsLUB A r → r ∉ A → A.Nonempty →
      ∃ a : ℕ → ℝ, Monotone a ∧ (∀ n, a n ∈ A) ∧ (∀ q < r, ∃ n, q ≤ a n) := by
    intro A r hr hrA hne
    obtain ⟨a, ha, -, hlim, hmem⟩ := hr.exists_seq_strictMono_tendsto_of_notMem hrA hne
    exact ⟨a, ha.monotone, hmem, fun q hq =>
      ((hlim.eventually (eventually_gt_nhds hq)).exists).imp fun n hn => hn.le⟩
  have hinj : ∀ (s t : ℝ) (h : s ≤ t), ResInjective F k (hU h) := by
    intro s t hst c hc hcs
    let A : Set ℝ := {r | ∃ h : r ≤ t, s ≤ r ∧
      IsRelCoboundary ⊥ (SheafComplex.res F (hU h) c)}
    have hAs : s ∈ A := ⟨hst, le_rfl, hcs⟩
    have hlub : IsLUB A (sSup A) := isLUB_csSup ⟨s, hAs⟩ ⟨t, fun r hr => hr.1⟩
    have hst' : sSup A ≤ t := hlub.2 fun r hr => hr.1
    have hmem : sSup A ∈ A := by
      by_contra hnot
      obtain ⟨a, ha, haA, hcof⟩ := hseq (sSup A) hlub hnot ⟨s, hAs⟩
      have hUa : Monotone fun n => U (a n) := hU.comp ha
      refine hnot ⟨hst', hlub.1 hAs, isRelCoboundary_bot_of_iSup hfl hUa
        (fun n => hU (hlub.1 (haA n))) (le_iSup_of_leftContinuous hU hleft hcof)
        (fun n => (ih (a n) (a (n + 1)) (ha n.le_succ)).2) fun n => ?_⟩
      rw [res_res]
      exact (haA n).2.2
    obtain ⟨hrt, hsr, b, -, hdb⟩ := hmem
    rcases hrt.eq_or_lt with heq | hlt
    · refine ⟨SheafComplex.res F (hU heq.ge) b, isRel_bot _, ?_⟩
      rw [← res_diff, hdb, res_res, res_self]
    · exfalso
      have := hfl (k - 1)
      obtain ⟨b', rfl⟩ := res_surjective (i := k - 1) (F := F) (hU hrt) b
      have hrel : IsRelCocycle (U (sSup A)) (c - diff F (k - 1) k _ b') := by
        refine ⟨fun j => by rw [map_sub, hc.1, diff_diff, sub_zero], ?_⟩
        rw [IsRel, ← res_res (V₂ := U (sSup A)) inf_le_right (hU hrt), map_sub, res_diff, hdb, sub_self, map_zero]
      obtain ⟨t₁, ht₁, hlt₁, b₁, -, hdb₁⟩ := exists_isRelCoboundary_of_deformation hfl hb hU hS
        hcpt hZ hlt hrel
      refine hlt₁.not_ge (hlub.1 ⟨ht₁, hsr.trans hlt₁.le,
        b₁ + SheafComplex.res F (hU ht₁) b', isRel_bot _, ?_⟩)
      rw [map_add, hdb₁, ← res_diff, ← map_add, sub_add_cancel]
  refine ⟨hinj s t hst, fun c hc => ?_⟩
  let A : Set ℝ := {r | ∃ (h : s ≤ r) (_ : r ≤ t), ∃ z : sec F k (U r), IsRelCocycle ⊥ z ∧
    IsRelCoboundary ⊥ (SheafComplex.res F (hU h) z - c)}
  have hAs : s ∈ A := ⟨le_rfl, hst, c, hc, by rw [res_self, sub_self]; exact isRelCoboundary_zero⟩
  have hlub : IsLUB A (sSup A) := isLUB_csSup ⟨s, hAs⟩ ⟨t, fun r hr => hr.2.1⟩
  have hst' : sSup A ≤ t := hlub.2 fun r hr => hr.2.1
  have hmem : sSup A ∈ A := by
    by_contra hnot
    obtain ⟨a, ha, haA, hcof⟩ := hseq (sSup A) hlub hnot ⟨s, hAs⟩
    have hUa : Monotone fun n => U (a n) := hU.comp ha
    choose hsa hat z hz hzc using haA
    obtain ⟨w, hw, hwz⟩ := exists_cocycle_of_iSup hfl hUa
      (fun n => hU (hlub.1 ⟨hsa n, hat n, z n, hz n, hzc n⟩))
      (le_iSup_of_leftContinuous hU hleft hcof) z hz fun n => by
        refine hinj s (a n) (hsa n) _
          ⟨fun j => by rw [map_sub, ← res_diff, (hz (n + 1)).1, (hz n).1, map_zero, sub_zero],
            isRel_bot _⟩ ?_
        have e := (hzc (n + 1)).add (hzc n).neg
        rw [map_sub, res_res]
        convert e using 1
        abel
    refine hnot ⟨hlub.1 hAs, hst', w, hw, ?_⟩
    have e := ((hwz 0).res (hU (hsa 0))).add (hzc 0)
    rw [map_sub, res_res] at e
    convert e using 1
    abel
  obtain ⟨hsr, hrt, z, hz, hzc⟩ := hmem
  rcases hrt.eq_or_lt with heq | hlt
  · refine ⟨SheafComplex.res F (hU heq.ge) z, hz.res _, ?_⟩
    rw [res_res]
    exact hzc
  · exfalso
    have := hfl k
    obtain ⟨z', rfl⟩ := res_surjective (i := k) (F := F) (hU hrt) z
    have hrel : IsRelCocycle (U (sSup A)) (diff F k (k + 1) _ z') := by
      refine ⟨fun j => diff_diff z', ?_⟩
      rw [IsRel, ← res_res (V₂ := U (sSup A)) inf_le_right (hU hrt), res_diff,
        hz.1, map_zero]
    obtain ⟨t₁, ht₁, hlt₁, hcob⟩ := exists_isRelCoboundary_of_deformation hfl hb hU hS
      hcpt hZ hlt hrel
    obtain ⟨e, he, hde⟩ := hcob.exists_diff rfl
    refine hlt₁.not_ge (hlub.1 ⟨hsr.trans hlt₁.le, ht₁,
      SheafComplex.res F (hU ht₁) z' - e, ⟨fun j => ?_, isRel_bot _⟩, ?_⟩)
    · by_cases hj : k + 1 = j
      · obtain rfl := hj
        rw [map_sub, hde, ← res_diff, sub_self]
      · exact diff_of_ne hj _
    · rw [map_sub, res_res, he.res_eq_zero (hU (hsr.trans hlt₁.le)) (hU hsr), sub_zero,
        ← res_res (hU hsr) (hU hrt)]
      exact hzc

/-- The cohomology over the union of the family is that over each of its members. -/
theorem resInjective_and_resSurjective_iSup_of_deformation (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hU : Monotone U) (hleft : ∀ t, U t ≤ ⨆ s : Iio t, U s)
    (hS : ∀ x ∉ S, ∀ V, RelAcyclicAt F V ⊤ x)
    (hcpt : ∀ s t, s ≤ t → IsCompact (closure ((U t : Set X) \ U s) ∩ S))
    (hZ : ∀ s t, s ≤ t → ∀ x ∈ S, (∀ r > s, x ∈ closure ((U r : Set X) \ U s)) → x ∉ U t →
      RelAcyclicAt F (U t) ⊤ x) (k : ℤ) (s : ℝ) :
    ResInjective F k (le_iSup U s) ∧ ResSurjective F k (le_iSup U s) := by
  have hbij := resInjective_and_resSurjective_of_deformation hfl hb hU hleft hS hcpt hZ
  have ha : Monotone fun n : ℕ => s + n := fun m n h => by simpa using h
  have hUa : Monotone fun n : ℕ => U (s + n) := hU.comp ha
  have hcov : (⨆ t, U t) ≤ ⨆ n : ℕ, U (s + n) := iSup_le fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge (t - s)
    exact le_iSup_of_le n (hU (by linarith))
  refine ⟨fun c hc hcs => ?_, fun c hc => ?_⟩
  · refine isRelCoboundary_bot_of_iSup hfl hUa (fun n => le_iSup U _) hcov
      (fun n => (hbij (k - 1) _ _ (ha n.le_succ)).2) fun n => ?_
    refine (hbij k s (s + n) (by simp)).1 _ (hc.res _) ?_
    rw [res_res]
    exact hcs
  · choose z hz hzc using fun n : ℕ => (hbij k s (s + n) (by simp)).2 c hc
    obtain ⟨w, hw, hwz⟩ := exists_cocycle_of_iSup hfl hUa (fun n => le_iSup U _) hcov z hz
      fun n => by
        refine (hbij k s (s + n) (by simp)).1 _
          ⟨fun j => by rw [map_sub, ← res_diff, (hz (n + 1)).1, (hz n).1, map_zero, sub_zero],
            isRel_bot _⟩ ?_
        have e := (hzc (n + 1)).add (hzc n).neg
        rw [map_sub, res_res]
        convert e using 1
        abel
    refine ⟨w, hw, ?_⟩
    have e := ((hwz 0).res (hU (by simp : s ≤ s + (0 : ℕ)))).add (hzc 0)
    rw [map_sub, res_res] at e
    convert e using 1
    abel

end TopCat.SheafComplex
