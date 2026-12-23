import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PassageSquare

/-!
# Rests of given curves

Disjoint curves off the curves `K` of a maximal cut system which do not separate their complement
are completed with `K` to a maximal one. Two curves which cross once or separate the complement of
`K` together, neither alone, have a common rest; so have three curves, two disjoint and separating
together, the third either crossing both once or missing both and separating with each.

## Main results

* `CutVertex.exists_ranges_of_isSystemIn`
* `CutVertex.exists_stepAt_of_pair`, `CutVertex.exists_stepAt_of_triple`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} {x : CutVertex n F} {K : Set (Set F)}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The places outside which the curves are those of `K`, and those curves. -/
private lemma biUnion_ne_compl {u : CutVertex n F} {i : Fin n} {s : Set (Fin n)} {k : ℕ}
    (e : Fin k ≃ {j : Fin n // j ∉ s}) (hs : ∀ j, j ∈ s ↔ (u.curve j).range ∈ K ∨ j = i)
    (hK : K ⊆ u.ranges) (hi : (u.curve i).range ∉ K) :
    (⋃ j ∈ {j | j ≠ i}, (u.curve j).range) = ⋃₀ K ∪ ⋃ l, (u.curve (e l)).range := by
  ext p
  simp only [mem_iUnion, mem_ofPred_eq, mem_union, mem_sUnion, exists_prop]
  constructor
  · rintro ⟨j, hji, hp⟩
    by_cases hj : j ∈ s
    · exact .inl ⟨_, ((hs j).1 hj).resolve_right hji, hp⟩
    · exact .inr ⟨e.symm ⟨j, hj⟩, by simpa using hp⟩
  · rintro (⟨S, hS, hp⟩ | ⟨l, hp⟩)
    · obtain ⟨j, rfl⟩ := hK hS
      exact ⟨j, fun h => hi (h ▸ hS), hp⟩
    · exact ⟨e l, fun h => (e l).2 ((hs _).2 (.inr h)), hp⟩

/-- A system off curves of a maximal cut system is completed with them to a maximal one. -/
theorem exists_ranges_of_isSystemIn (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    (hK : K ⊆ x.ranges) {m : ℕ} {w : Fin m → SimpleClosedCurve (𝓡 2) F}
    (hw : IsSystemIn (⋃₀ K)ᶜ w) :
    ∃ z : CutVertex n F, K ⊆ z.ranges ∧ ∀ j, (w j).range ∈ z.ranges := by
  classical
  set s : Set (Fin n) := {i | (x.curve i).range ∈ K}
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin _).symm
  set c : Fin (Fintype.card s + m) → SimpleClosedCurve (𝓡 2) F :=
    Fin.append (fun l => x.curve (e l)) w
  have hsK : ∀ l p, p ∈ (x.curve (e l)).range → p ∈ ⋃₀ K := fun l p hp => ⟨_, (e l).2, hp⟩
  have hcompl : (⋃ l, (c l).range)ᶜ = (⋃₀ K)ᶜ \ ⋃ j, (w j).range := by
    rw [Set.sdiff_eq, ← compl_union]
    congr 1
    ext p
    simp only [mem_iUnion, mem_union, mem_sUnion]
    constructor
    · rintro ⟨l, hl⟩
      induction l using Fin.addCases with
      | left l => exact .inl (hsK l p (by simpa [c] using hl))
      | right l => exact .inr ⟨l, by simpa [c] using hl⟩
    · rintro (⟨S, hS, hp⟩ | ⟨j, hp⟩)
      · obtain ⟨i, rfl⟩ := hK hS
        exact ⟨Fin.castAdd m (e.symm ⟨i, hS⟩), by simpa [c] using hp⟩
      · exact ⟨Fin.natAdd _ j, by simpa [c] using hp⟩
  have hc : IsCutSystem c := by
    refine ⟨fun l l' hll => ?_, ?_, hcompl ▸ hw.isPreconnected⟩
    · change Disjoint (c l).range (c l').range
      have hcross : ∀ l j, Disjoint (x.curve (e l)).range (w j).range := fun l j =>
        disjoint_left.2 fun p hp hp' => hw.subset j hp' (hsK l p hp)
      induction l using Fin.addCases with
      | left l =>
        induction l' using Fin.addCases with
        | left l' =>
          simpa [c] using x.isCutSystem.1 fun h => hll (by rw [e.injective (Subtype.ext h)])
        | right l' => simpa [c] using hcross l l'
      | right l =>
        induction l' using Fin.addCases with
        | left l' => simpa [c] using (hcross l' l).symm
        | right l' => simpa [c] using hw.disjoint fun h => hll (by rw [h])
    · have hd : closure (⋃ l, (c l).range)ᶜ = univ := by
        rw [closure_compl, compl_univ_iff]
        exact interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun l => (c l).toFun)
          (s := fun _ => univ) (by simp) (fun l t _ => ((c l).contMDiff_toFun t).of_le (by simp))
          (by simp [SimpleClosedCurve.range])
      rw [← closure_nonempty_iff, hd]
      obtain ⟨p, -⟩ := x.isCutSystem.2.nonempty
      exact ⟨p, trivial⟩
  have hle := le_of_isCutSystem o x hc
  obtain ⟨z, hz⟩ := exists_curve_castLE_eq o x hc hle
  refine ⟨z, fun S hS => ?_, fun j => ⟨Fin.castLE hle (Fin.natAdd _ j), by
    change (z.curve _).range = _
    rw [hz]
    simp [c]⟩⟩
  obtain ⟨i, rfl⟩ := hK hS
  refine ⟨Fin.castLE hle (Fin.castAdd m (e.symm ⟨i, hS⟩)), ?_⟩
  change (z.curve _).range = _
  rw [hz]
  simp [c]

/-- The rest of a system holding a curve may be replaced by one with given properties. -/
private lemma exists_rest (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    (hK : K ⊆ x.ranges) {a : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ (⋃₀ K)ᶜ)
    (hna : IsPreconnected ((⋃₀ K)ᶜ \ a.range)) {P : Set F → Prop}
    (hP : ∀ (m : ℕ) (y : Fin m → SimpleClosedCurve (𝓡 2) F),
      IsSystemIn ((⋃₀ K)ᶜ \ a.range) y →
        ∃ w : Fin m → SimpleClosedCurve (𝓡 2) F, IsSystemIn ((⋃₀ K)ᶜ \ a.range) w ∧
          P (⋃ j, (w j).range)) :
    ∃ (u : CutVertex n F) (i : Fin n) (R : Set F), (u.curve i).range = a.range ∧
      K ⊆ u.ranges ∧ (u.curve i).range ∉ K ∧
      (⋃ j ∈ {j | j ≠ i}, (u.curve j).range)ᶜ = (⋃₀ K)ᶜ \ R ∧ P R := by
  classical
  obtain ⟨u₀, hK₀, h₀⟩ := exists_ranges_of_isSystemIn o x hK (w := fun _ : Fin 1 => a)
    ⟨fun _ => ha, fun i j hij => absurd (Subsingleton.elim i j) hij, by rwa [iUnion_const]⟩
  obtain ⟨i, hi⟩ := h₀ 0
  change (u₀.curve i).range = a.range at hi
  have hiK : (u₀.curve i).range ∉ K := fun h =>
    ha ⟨0, rfl⟩ (mem_sUnion_of_mem (hi.symm.subset ⟨0, rfl⟩) h)
  set s : Set (Fin n) := {j | (u₀.curve j).range ∈ K ∨ j = i}
  let e : Fin (Fintype.card {j : Fin n // j ∉ s}) ≃ {j : Fin n // j ∉ s} :=
    (Fintype.equivFin _).symm
  have hset : (⋃ j ∈ s, (u₀.curve j).range)ᶜ = (⋃₀ K)ᶜ \ a.range := by
    rw [← biUnion_eq_sUnion hK₀, ← hi, Set.sdiff_eq, ← compl_union]
    congr 1
    simp only [s, mem_ofPred_eq, iUnion_or, iUnion_union_distrib, iUnion_iUnion_eq_left]
  obtain ⟨w, hw, hPw⟩ := hP _ _ (hset ▸ isSystemIn_compl u₀ s e)
  obtain ⟨u, hus, hue⟩ := exists_eq_of_isSystemIn o u₀ s e (w := w) (by rwa [hset])
  have hsK : K ⊆ u.ranges := fun S hS => by
    obtain ⟨j, rfl⟩ := hK₀ hS
    exact ⟨j, by change (u.curve j).range = _; rw [hus j (.inl hS)]⟩
  have hui : (u.curve i).range = (u₀.curve i).range := by rw [hus i (.inr rfl)]
  have hmem : ∀ j, j ∈ s ↔ (u.curve j).range ∈ K ∨ j = i := fun j => by
    constructor
    · intro hj
      rw [hus j hj]
      exact hj
    · rintro (hj | rfl)
      · by_contra hjs
        have hwK := hw.subset (e.symm ⟨j, hjs⟩)
        rw [← hue, Equiv.apply_symm_apply] at hwK
        exact (hwK ⟨0, rfl⟩).1 (mem_sUnion_of_mem (t := (u.curve j).range) ⟨0, rfl⟩ hj)
      · exact .inr rfl
  refine ⟨u, i, ⋃ l, (w l).range, hui.trans hi, hsK, hui ▸ hiK, ?_, hPw⟩
  rw [biUnion_ne_compl e hmem hsK (hui ▸ hiK), compl_union, Set.sdiff_eq]
  simp only [hue]

/-- A curve of the complement of the other places, not separating it, makes a vertex with them. -/
private lemma exists_swap (o : ManifoldOrientation (𝓡 2) F) (u : CutVertex n F) {i : Fin n}
    {R : Set F} (hK : K ⊆ u.ranges) (hi : (u.curve i).range ∉ K)
    (hR : (⋃ j ∈ {j | j ≠ i}, (u.curve j).range)ᶜ = (⋃₀ K)ᶜ \ R)
    {b : SimpleClosedCurve (𝓡 2) F} (hb : b.range ⊆ (⋃₀ K)ᶜ \ R)
    (hn : IsPreconnected (((⋃₀ K)ᶜ \ R) \ b.range)) :
    ∃ v : CutVertex n F, K ⊆ v.ranges ∧ (v.curve i).range = b.range ∧
      ∀ j, j ≠ i → (v.curve j).range = (u.curve j).range := by
  let e : Fin 1 ≃ {j : Fin n // j ∉ {j | j ≠ i}} :=
    { toFun := fun _ => ⟨i, fun h => h rfl⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun j => Subtype.ext (not_not.1 j.2).symm }
  obtain ⟨v, hvs, hve⟩ := exists_eq_of_isSystemIn o u _ e (w := fun _ => b)
    ⟨fun _ => hR ▸ hb, fun l l' h => absurd (Subsingleton.elim l l') h, by
      rw [iUnion_const, hR]; exact hn⟩
  refine ⟨v, fun S hS => ?_, congrArg SimpleClosedCurve.range (hve 0), fun j hj => by rw [hvs j hj]⟩
  obtain ⟨j, rfl⟩ := hK hS
  exact ⟨j, by
    change (v.curve j).range = _
    rw [hvs j fun h => hi (h ▸ hS)]⟩

/-- The rest off two curves crossing once, connected with the one, is connected with the other. -/
private lemma isPreconnected_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {m : ℕ} {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U)
    (hb : b.range ⊆ U) (h : a.MeetsOnce b) {w : Fin m → SimpleClosedCurve (𝓡 2) F}
    (hw : IsSystemIn (U \ a.range) w) (hbw : ∀ j, Disjoint b.range (w j).range) :
    IsPreconnected ((U \ ⋃ j, (w j).range) \ b.range) := by
  set U' := U \ ⋃ j, (w j).range
  have hU' : IsOpen U' :=
    hU.sdiff (isClosed_iUnion_of_finite fun j => (w j).isCompact_range.isClosed)
  have hab := isPreconnected_diff_diff_of_meetsOnce o hU'
    (subset_sdiff.2 ⟨ha, disjoint_iUnion_right.2 fun j => (subset_sdiff.1 (hw.subset j)).2.symm⟩)
    (subset_sdiff.2 ⟨hb, disjoint_iUnion_right.2 hbw⟩) h.1 h.2 (by
      simpa only [U', Set.sdiff_sdiff, union_comm] using hw.isPreconnected)
  have hcons : (⋃ j : Fin 2, (![a, b] j).range) = a.range ∪ b.range := by
    ext z; simp [Fin.exists_fin_two]
  exact isPreconnected_diff_of_subset_curves hU' ![a, b] (by rwa [hcons, ← Set.sdiff_sdiff])
    (hcons ▸ subset_union_right)

/-- Two curves off `K`, neither separating its complement, which cross once or separate it
together, are the changed curves of a step which keeps `K`. -/
theorem exists_stepAt_of_pair (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    (hK : K ⊆ x.ranges) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ (⋃₀ K)ᶜ)
    (hb : b.range ⊆ (⋃₀ K)ᶜ) (hna : IsPreconnected ((⋃₀ K)ᶜ \ a.range))
    (hnb : IsPreconnected ((⋃₀ K)ᶜ \ b.range))
    (h : Disjoint a.range b.range ∧ ¬ IsPreconnected (((⋃₀ K)ᶜ \ a.range) \ b.range) ∨
      a.MeetsOnce b) :
    ∃ (u v : CutVertex n F) (i : Fin n), IsStepAt i u v ∧ K ⊆ u.ranges ∧ K ⊆ v.ranges ∧
      (u.curve i).range = a.range ∧ (v.curve i).range = b.range := by
  have hU : IsOpen (⋃₀ K)ᶜ := isOpen_compl_sUnion hK
  obtain ⟨u, i, R, hua, hKu, hiK, hR, hbR, hn⟩ := exists_rest o x hK ha hna
    (P := fun R => b.range ⊆ (⋃₀ K)ᶜ \ R ∧ IsPreconnected (((⋃₀ K)ᶜ \ R) \ b.range))
    fun m y hy => by
      rcases h with ⟨hab, hsep⟩ | hab
      · obtain ⟨w, hwV, hbw, hwpw, hwn⟩ := exists_disjoint_system_of_separating o
          (hU.sdiff a.isCompact_range.isClosed) (subset_sdiff.2 ⟨hb, hab.symm⟩) hsep y hy.subset
          hy.disjoint hy.isPreconnected
        refine ⟨w, ⟨hwV, hwpw, hwn⟩, subset_sdiff.2 ⟨hb, disjoint_iUnion_right.2 hbw⟩, ?_⟩
        have h6 := isPreconnected_diff_iUnion_of_separating_pair o hU ha hb hab hnb hsep w
          (fun j => (subset_sdiff.1 (hwV j)).2.symm) hbw hwn
        rwa [Set.sdiff_sdiff, union_comm, ← Set.sdiff_sdiff] at h6
      · obtain ⟨w, hwU, haw, hbw, hwpw, hwn⟩ := exists_disjoint_system_of_meetsOnce o m hU ha hb
          hab.1 hab.2 y (fun j => (hy.subset j).trans sdiff_subset)
          (fun j => (subset_sdiff.1 (hy.subset j)).2.symm) hy.disjoint hy.isPreconnected
        have hw : IsSystemIn ((⋃₀ K)ᶜ \ a.range) w :=
          ⟨fun j => subset_sdiff.2 ⟨hwU j, (haw j).symm⟩, hwpw, hwn⟩
        exact ⟨w, hw, subset_sdiff.2 ⟨hb, disjoint_iUnion_right.2 hbw⟩,
          isPreconnected_of_meetsOnce o hU ha hb hab hw hbw⟩
  obtain ⟨v, hKv, hvb, hvu⟩ := exists_swap o u hKu hiK hR hbR hn
  exact ⟨u, v, i, h.imp (fun h => ⟨by rw [hua, hvb]; exact h.1, fun j hj => (hvu j hj).symm⟩)
    (fun h => ⟨⟨h.1.of_range_eq hua hvb, by rw [hua, hvb]; exact h.2⟩,
      fun j hj => (hvu j hj).symm⟩), hKu, hKv, hua, hvb⟩

/-- Two disjoint curves off `K` which separate its complement together, and a third which crosses
both once or misses both and separates with each, are changed curves of steps between three
systems with a common rest. -/
theorem exists_stepAt_of_triple (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    (hK : K ⊆ x.ranges) {a b c : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ (⋃₀ K)ᶜ)
    (hb : b.range ⊆ (⋃₀ K)ᶜ) (hc : c.range ⊆ (⋃₀ K)ᶜ)
    (hna : IsPreconnected ((⋃₀ K)ᶜ \ a.range)) (hnb : IsPreconnected ((⋃₀ K)ᶜ \ b.range))
    (hnc : IsPreconnected ((⋃₀ K)ᶜ \ c.range)) (hac : Disjoint a.range c.range)
    (hsac : ¬ IsPreconnected (((⋃₀ K)ᶜ \ a.range) \ c.range))
    (h : Disjoint a.range b.range ∧ Disjoint b.range c.range ∧
        ¬ IsPreconnected (((⋃₀ K)ᶜ \ a.range) \ b.range) ∧
        ¬ IsPreconnected (((⋃₀ K)ᶜ \ b.range) \ c.range) ∨
      a.MeetsOnce b ∧ b.MeetsOnce c) :
    ∃ (u v w : CutVertex n F) (i : Fin n), IsStepAt i u v ∧ IsStepAt i v w ∧ IsStepAt i u w ∧
      K ⊆ u.ranges ∧ K ⊆ v.ranges ∧ K ⊆ w.ranges ∧ (u.curve i).range = a.range ∧
      (v.curve i).range = b.range ∧ (w.curve i).range = c.range := by
  have hU : IsOpen (⋃₀ K)ᶜ := isOpen_compl_sUnion hK
  obtain ⟨u, i, R, hua, hKu, hiK, hR, ⟨hbR, hnbR⟩, hcR, hncR⟩ := exists_rest o x hK ha hna
    (P := fun R => (b.range ⊆ (⋃₀ K)ᶜ \ R ∧ IsPreconnected (((⋃₀ K)ᶜ \ R) \ b.range)) ∧
      c.range ⊆ (⋃₀ K)ᶜ \ R ∧ IsPreconnected (((⋃₀ K)ᶜ \ R) \ c.range))
    fun m y hy => by
      have hpair : ∀ {d : SimpleClosedCurve (𝓡 2) F}, d.range ⊆ (⋃₀ K)ᶜ →
          IsPreconnected ((⋃₀ K)ᶜ \ d.range) → Disjoint a.range d.range →
          ¬ IsPreconnected (((⋃₀ K)ᶜ \ a.range) \ d.range) →
          ∀ {w : Fin m → SimpleClosedCurve (𝓡 2) F}, IsSystemIn ((⋃₀ K)ᶜ \ a.range) w →
          (∀ j, Disjoint d.range (w j).range) →
          IsPreconnected (((⋃₀ K)ᶜ \ ⋃ j, (w j).range) \ d.range) := by
        intro d hd hnd had hsd w hw hdw
        have h6 := isPreconnected_diff_iUnion_of_separating_pair o hU ha hd had hnd hsd w
          (fun j => (subset_sdiff.1 (hw.subset j)).2.symm) hdw hw.isPreconnected
        rwa [Set.sdiff_sdiff, union_comm, ← Set.sdiff_sdiff] at h6
      rcases h with ⟨hab, hbc, hsab, -⟩ | ⟨hab, hbc⟩
      · obtain ⟨w, hwV, hbw, hcw, hwpw, hwn⟩ := exists_disjoint_system_of_separating_two o
          (hU.sdiff a.isCompact_range.isClosed) (subset_sdiff.2 ⟨hb, hab.symm⟩)
          (subset_sdiff.2 ⟨hc, hac.symm⟩) hbc hsab hsac y hy.subset hy.disjoint hy.isPreconnected
        exact ⟨w, ⟨hwV, hwpw, hwn⟩,
          ⟨subset_sdiff.2 ⟨hb, disjoint_iUnion_right.2 hbw⟩,
            hpair hb hnb hab hsab ⟨hwV, hwpw, hwn⟩ hbw⟩,
          subset_sdiff.2 ⟨hc, disjoint_iUnion_right.2 hcw⟩,
          hpair hc hnc hac hsac ⟨hwV, hwpw, hwn⟩ hcw⟩
      · obtain ⟨w, hwV, hcw, hbw, hwpw, hwn⟩ :=
          exists_disjoint_system_of_separating_meetsOnce o hU ha (subset_sdiff.2 ⟨hc, hac.symm⟩) hb
            hab.1 hab.2 (by
              obtain ⟨p, hp⟩ := ncard_eq_one.1 hbc.2
              rw [inter_comm, hp]
              exact subsingleton_singleton) hsac y hy.subset hy.disjoint hy.isPreconnected
        exact ⟨w, ⟨hwV, hwpw, hwn⟩,
          ⟨subset_sdiff.2 ⟨hb, disjoint_iUnion_right.2 hbw⟩,
            isPreconnected_of_meetsOnce o hU ha hb hab ⟨hwV, hwpw, hwn⟩ hbw⟩,
          subset_sdiff.2 ⟨hc, disjoint_iUnion_right.2 hcw⟩,
          hpair hc hnc hac hsac ⟨hwV, hwpw, hwn⟩ hcw⟩
  obtain ⟨v, hKv, hvb, hvu⟩ := exists_swap o u hKu hiK hR hbR hnbR
  obtain ⟨w, hKw, hwc, hwu⟩ := exists_swap o u hKu hiK hR hcR hncR
  have step : ∀ {p q : CutVertex n F} {γ δ : SimpleClosedCurve (𝓡 2) F},
      (p.curve i).range = γ.range → (q.curve i).range = δ.range →
      (∀ j, j ≠ i → (p.curve j).range = (q.curve j).range) →
      (Disjoint γ.range δ.range ∨ γ.MeetsOnce δ) → IsStepAt i p q := fun hp hq hj hd =>
    hd.imp (fun hd => ⟨by rw [hp, hq]; exact hd, hj⟩)
      fun hd => ⟨⟨hd.1.of_range_eq hp hq, by rw [hp, hq]; exact hd.2⟩, hj⟩
  exact ⟨u, v, w, i,
    step hua hvb (fun j hj => (hvu j hj).symm) (h.imp (·.1) (·.1)),
    step hvb hwc (fun j hj => (hvu j hj).trans (hwu j hj).symm) (h.imp (·.2.1) (·.2)),
    step hua hwc (fun j hj => (hwu j hj).symm) (.inl hac), hKu, hKv, hKw, hua, hvb, hwc⟩

end Canon.CutVertex
