import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.ChainCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.BridgesCompose
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Flow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Rests

/-!
# Triangles of near curves with a disjoint pair

Near curves off the curves kept have bridges, and for three of them of which two are disjoint the
bridges compose: the curves lie in systems with a common rest, in which this is a face of the
graph, or a curve missing all three reduces the question to such triangles.

## Main results

* `CutVertex.exists_isBridge`: near curves have bridges;
* `CutVertex.bridgesCompose_of_disjoint`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {x y : CutVertex n F} {K : Set (Set F)}

/-- One more curve kept leaves the rest off it. -/
private lemma compl_sUnion_insert {X : Type*} (S : Set X) (K : Set (Set X)) :
    (⋃₀ insert S K)ᶜ = (⋃₀ K)ᶜ \ S := by
  rw [sUnion_insert, compl_union, inter_comm]
  rfl

/-- A curve which does not separate a set is a system of it. -/
private lemma isSystemIn_one {V : Set F} {a : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ V)
    (hna : IsPreconnected (V \ a.range)) : IsSystemIn V fun _ : Fin 1 => a :=
  ⟨fun _ => ha, fun i j hij => absurd (Subsingleton.elim i j) hij, by rwa [iUnion_const]⟩

/-- Two disjoint curves which together do not separate a set are a system of it. -/
private lemma isSystemIn_two {V : Set F} {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ V)
    (hb : b.range ⊆ V) (hab : Disjoint a.range b.range)
    (hnab : IsPreconnected ((V \ a.range) \ b.range)) : IsSystemIn V ![a, b] := by
  refine ⟨by simp [Fin.forall_fin_two, ha, hb], fun i j hij => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hab | exact hab.symm
  · convert hnab using 1
    ext p
    simp [Fin.exists_fin_two, and_assoc]

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- A curve off those kept which does not separate the rest lies in a system with them. -/
theorem exists_ranges_insert (o : ManifoldOrientation (𝓡 2) F) (hx : K ⊆ x.ranges)
    (a : NonseparatingCurve (⋃₀ K)ᶜ) :
    ∃ z : CutVertex n F, insert a.1.range K ⊆ z.ranges := by
  obtain ⟨z, hz, hza⟩ := exists_ranges_of_isSystemIn o x hx (isSystemIn_one a.2.1 a.2.2)
  exact ⟨z, insert_subset (hza 0) hz⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve off the curves kept is none of them. -/
theorem range_notMem_of_subset {a : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ (⋃₀ K)ᶜ) :
    a.range ∉ K :=
  fun h => ha ⟨0, rfl⟩ ⟨_, h, 0, rfl⟩

/-- Near curves have a bridge between any systems with them. -/
theorem exists_isBridge (o : ManifoldOrientation (𝓡 2) F) (hx : K ⊆ x.ranges)
    {a b : NonseparatingCurve (⋃₀ K)ᶜ} (hab : a.IsNear b) {u v : CutVertex n F}
    (hu : insert a.1.range K ⊆ u.ranges) (hv : insert b.1.range K ⊆ v.ranges) :
    ∃ f : u ⟶ v, IsBridge K a.1.range b.1.range f := by
  have hpass : ∃ (p q : CutVertex n F) (s : p ⟶ q), IsPassage K a.1.range b.1.range s := by
    rcases hab with he | ⟨ht, hle⟩
    · exact ⟨u, u, _, .common u (insert_subset_iff.1 hu).2 (insert_subset_iff.1 hu).1
        (he ▸ (insert_subset_iff.1 hu).1)⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
    · have hd : Disjoint a.1.range b.1.range :=
        disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o ht)).1 h0)
      by_cases hpre : IsPreconnected (((⋃₀ K)ᶜ \ a.1.range) \ b.1.range)
      · obtain ⟨z, hz, hzab⟩ :=
          exists_ranges_of_isSystemIn o x hx (isSystemIn_two a.2.1 b.2.1 hd hpre)
        exact ⟨z, z, _, .common z hz (hzab 0) (hzab 1)⟩
      · obtain ⟨p, q, i, hs, hp, hq, hpa, hqb⟩ :=
          exists_stepAt_of_pair o x hx a.2.1 b.2.1 a.2.2 b.2.2 (.inl ⟨hd, hpre⟩)
        exact ⟨p, q, _, .step hs hp hq hpa hqb fun _ => hpre⟩
    · obtain ⟨p, q, i, hs, hp, hq, hpa, hqb⟩ :=
        exists_stepAt_of_pair o x hx a.2.1 b.2.1 a.2.2 b.2.2 (.inr ⟨ht, h1⟩)
      exact ⟨p, q, _, .step hs hp hq hpa hqb fun hd => by simp [hd.inter_eq] at h1⟩
  obtain ⟨p, q, s, hs⟩ := hpass
  exact IsBridge.exists_of_isPassage o hs hu hv

/-- Bridges through given systems compose everywhere if they compose there. -/
theorem BridgesCompose.intro (o : ManifoldOrientation (𝓡 2) F)
    (hthin : ∀ c ∉ K, IsThin n (insert c K)) {a b c : Set F} (ha : a ∉ K) (hb : b ∉ K)
    (hc : c ∉ K) {u v w : CutVertex n F} {s : u ⟶ v} {t : v ⟶ w} (hs : IsBridge K a b s)
    (ht : IsBridge K b c t) (hst : IsBridge K a c (s ≫ t)) : BridgesCompose n K a b c := by
  intro x y z f g h hf hg hh
  obtain ⟨α, hα⟩ := exists_isExactIn o hf.subset_ranges.1 hs.subset_ranges.1
  obtain ⟨β, hβ⟩ := exists_isExactIn o hs.subset_ranges.2 hf.subset_ranges.2
  obtain ⟨γ, hγ⟩ := exists_isExactIn o ht.subset_ranges.2 hg.subset_ranges.2
  rw [hf.unique o hthin ha hb ((hs.comp_left hα).comp_right hβ),
    hg.unique o hthin hb hc ((ht.comp_left hβ.inv).comp_right hγ),
    hh.unique o hthin ha hc ((hst.comp_left hα).comp_right hγ)]
  simp

variable (o : ManifoldOrientation (𝓡 2) F) (hx : K ⊆ x.ranges)
  (hthin : ∀ c ∉ K, IsThin n (insert c K)) {a b c : NonseparatingCurve (⋃₀ K)ᶜ}

include o hx hthin

/-- A step from the first to the last curve whose rest contains the middle one. -/
private theorem bridgesCompose_of_middle
    (hsep : Disjoint a.1.range c.1.range →
      ¬ IsPreconnected (((⋃₀ K)ᶜ \ a.1.range) \ c.1.range))
    (hpair : (Disjoint a.1.range c.1.range) ∨
      a.1.IsTransverse c.1 ∧ (a.1.range ∩ c.1.range).ncard = 1)
    (hba : Disjoint b.1.range a.1.range)
    (hpba : IsPreconnected (((⋃₀ K)ᶜ \ b.1.range) \ a.1.range))
    (hbc : Disjoint b.1.range c.1.range)
    (hpbc : IsPreconnected (((⋃₀ K)ᶜ \ b.1.range) \ c.1.range)) :
    BridgesCompose n K a.1.range b.1.range c.1.range := by
  obtain ⟨z, hz⟩ := exists_ranges_insert o hx b
  have hU : IsOpen (⋃₀ K)ᶜ := isOpen_compl_sUnion hx
  have hkept := compl_sUnion_insert b.1.range K
  obtain ⟨u, v, i, hs, hu, hv, hua, hvc⟩ := exists_stepAt_of_pair (K := insert b.1.range K) o z hz
    (a := a.1) (b := c.1) (hkept ▸ subset_sdiff.2 ⟨a.2.1, hba.symm⟩)
    (hkept ▸ subset_sdiff.2 ⟨c.2.1, hbc.symm⟩) (hkept ▸ hpba) (hkept ▸ hpbc)
    (hpair.imp (fun hd => ⟨hd, fun hp => hsep hd (by
      simpa using isPreconnected_diff_of_subset_curves
        ((hU.sdiff a.1.isCompact_range.isClosed).sdiff c.1.isCompact_range.isClosed)
        (fun _ : Unit => b.1) (by
          rw [hkept] at hp
          rwa [iUnion_const, Set.sdiff_sdiff_comm, Set.sdiff_sdiff_comm (s := (⋃₀ K)ᶜ)])
        (empty_subset _))⟩) id)
  obtain ⟨hub, huK⟩ := insert_subset_iff.1 hu
  obtain ⟨hvb, hvK⟩ := insert_subset_iff.1 hv
  have ha : a.1.range ∈ u.ranges := ⟨i, hua⟩
  have hc : c.1.range ∈ v.ranges := ⟨i, hvc⟩
  refine .intro o hthin (range_notMem_of_subset a.2.1) (range_notMem_of_subset b.2.1)
    (range_notMem_of_subset c.2.1) (.one huK ha hub)
    ((IsBridge.one hvK hvb hc).comp_left (.stepAt hs hu hv)) ?_
  rw [Category.id_comp, Category.comp_id]
  exact .of_isPassage (.step hs huK hvK hua hvc hsep)

omit hthin in
/-- If of three disjoint curves one pair does not separate, neither do both others, or one of
them does. -/
private theorem not_separating_pairs (hac : Disjoint a.1.range c.1.range)
    (hab : Disjoint a.1.range b.1.range) (hbc : Disjoint b.1.range c.1.range)
    (hpac : IsPreconnected (((⋃₀ K)ᶜ \ c.1.range) \ a.1.range))
    (hsab : ¬ IsPreconnected (((⋃₀ K)ᶜ \ b.1.range) \ a.1.range)) :
    IsPreconnected (((⋃₀ K)ᶜ \ c.1.range) \ b.1.range) := by
  have hU : IsOpen (⋃₀ K)ᶜ := isOpen_compl_sUnion hx
  have hV := hU.sdiff c.1.isCompact_range.isClosed
  obtain ⟨e, he, hte, he1⟩ := exists_dual o hV (subset_sdiff.2 ⟨a.2.1, hac⟩) hpac
  obtain ⟨d, hd, -, -, hdb, hdb1⟩ := exists_meetsOnce_both o hU hV sdiff_subset
    (subset_sdiff.2 ⟨a.2.1, hac⟩) he hte.symm (by rw [inter_comm]; exact he1) b.1
    (subset_sdiff.2 ⟨b.2.1, hbc⟩) hab b.2.2 hsab
  exact isPreconnected_diff_of_odd o hV c.2.2 (subset_sdiff.2 ⟨b.2.1, hbc⟩) hd hdb.symm
    (by rw [inter_comm, hdb1]; exact odd_one)

/-- Two curves crossing once and a third missing both. -/
private theorem bridgesCompose_of_once (hac : a.1.IsTransverse c.1)
    (hac1 : (a.1.range ∩ c.1.range).ncard = 1) (hba : Disjoint b.1.range a.1.range)
    (hbc : Disjoint b.1.range c.1.range) : BridgesCompose n K a.1.range b.1.range c.1.range := by
  have hU : IsOpen (⋃₀ K)ᶜ := isOpen_compl_sUnion hx
  have hV := hU.sdiff b.1.isCompact_range.isClosed
  have ha' := subset_sdiff.2 ⟨a.2.1, hba.symm⟩
  have hc' := subset_sdiff.2 ⟨c.2.1, hbc.symm⟩
  exact bridgesCompose_of_middle o hx hthin
    (fun hd => by simp [hd.inter_eq] at hac1) (.inr ⟨hac, hac1⟩) hba
    (isPreconnected_diff_of_odd o hV b.2.2 ha' hc' hac (by rw [hac1]; exact odd_one)) hbc
    (isPreconnected_diff_of_odd o hV b.2.2 hc' ha' hac.symm
      (by rw [inter_comm, hac1]; exact odd_one))

/-- Three disjoint curves each two of which do not separate. -/
private theorem bridgesCompose_of_pairs (hab : Disjoint a.1.range b.1.range)
    (hac : Disjoint a.1.range c.1.range) (hbc : Disjoint b.1.range c.1.range)
    (hpab : IsPreconnected (((⋃₀ K)ᶜ \ a.1.range) \ b.1.range))
    (hpac : IsPreconnected (((⋃₀ K)ᶜ \ a.1.range) \ c.1.range))
    (hpbc : IsPreconnected (((⋃₀ K)ᶜ \ b.1.range) \ c.1.range)) :
    BridgesCompose n K a.1.range b.1.range c.1.range := by
  have ha := range_notMem_of_subset a.2.1
  have hb := range_notMem_of_subset b.2.1
  have hc := range_notMem_of_subset c.2.1
  have hU : IsOpen (⋃₀ K)ᶜ := isOpen_compl_sUnion hx
  obtain ⟨z, hz⟩ := exists_ranges_insert o hx a
  have hkept := compl_sUnion_insert a.1.range K
  by_cases hall : IsPreconnected ((((⋃₀ K)ᶜ \ a.1.range) \ b.1.range) \ c.1.range)
  · -- a system with the three curves
    obtain ⟨w, hw, hwbc⟩ := exists_ranges_of_isSystemIn o z hz (w := ![b.1, c.1])
      (hkept ▸ isSystemIn_two (subset_sdiff.2 ⟨b.2.1, hab.symm⟩) (subset_sdiff.2 ⟨c.2.1, hac.symm⟩)
        hbc hall)
    obtain ⟨hwa, hwK⟩ := insert_subset_iff.1 hw
    refine .intro o hthin ha hb hc (.one hwK hwa (hwbc 0)) (.one hwK (hwbc 0) (hwbc 1)) ?_
    rw [Category.comp_id]
    exact .one hwK hwa (hwbc 1)
  · obtain ⟨u, v, i, hs, hu, hv, hub, hvc⟩ := exists_stepAt_of_pair (K := insert a.1.range K) o z hz
      (a := b.1) (b := c.1) (hkept ▸ subset_sdiff.2 ⟨b.2.1, hab.symm⟩)
      (hkept ▸ subset_sdiff.2 ⟨c.2.1, hac.symm⟩) (hkept ▸ hpab) (hkept ▸ hpac)
      (.inl ⟨hbc, hkept ▸ hall⟩)
    obtain ⟨⟨k, hk⟩, huK⟩ := insert_subset_iff.1 hu
    replace hk : (u.curve k).range = a.1.range := hk
    obtain ⟨hva, hvK⟩ := insert_subset_iff.1 hv
    have hki : k ≠ i := fun h => disjoint_left.1 hab ⟨0, rfl⟩
      ((show a.1.range = b.1.range by rw [← hk, h]; exact hub).subset ⟨0, rfl⟩)
    -- the system with the last two curves and the same rest
    set s : Set (Fin n) := {j | j ≠ k} with hsdef
    let e : Fin 1 ≃ {j : Fin n // j ∉ s} :=
      { toFun := fun _ => ⟨k, fun h => h rfl⟩
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun j => Subtype.ext (not_not.1 j.2).symm }
    set T := (⋃ j ∈ {j : Fin n | j ≠ k ∧ j ≠ i}, (u.curve j).range)
    have hTc : IsClosed T := (toFinite _).isClosed_biUnion fun j _ =>
      (u.curve j).isCompact_range.isClosed
    have hTu : ∀ j, j ≠ k → j ≠ i → (u.curve j).range ⊆ T := fun j h₁ h₂ =>
      subset_biUnion_of_mem (u := fun j => (u.curve j).range) 
        (show j ∈ {j : Fin n | _} from ⟨h₁, h₂⟩)
    set w : Fin 1 → SimpleClosedCurve (𝓡 2) F := fun _ => c.1
    have hwsys : IsSystemIn (⋃ j ∈ s, (u.curve j).range)ᶜ w := by
      have hcT : Disjoint T c.1.range := disjoint_iUnion₂_left.2 fun j hj => by
        rw [hs.range_eq_of_ne hj.2, ← hvc]
        exact v.isCutSystem.1 hj.2
      have haT : Disjoint T a.1.range := disjoint_iUnion₂_left.2 fun j hj => by
        rw [← hk]
        exact u.isCutSystem.1 hj.1
      have hU' := hU.sdiff b.1.isCompact_range.isClosed
      refine isSystemIn_one ?_ ?_
      · refine subset_compl_iff_disjoint_left.2 (disjoint_iUnion₂_left.2 fun j hj => ?_)
        rcases eq_or_ne j i with rfl | hji
        · rw [hub]; exact hbc
        · exact hcT.mono_left (hTu j hj hji)
      -- the rests of the first curve are rests of the last, off the middle one
      let f : Fin (Fintype.card {j : Fin n // j ≠ k ∧ j ≠ i}) ≃ {j : Fin n // j ≠ k ∧ j ≠ i} :=
        (Fintype.equivFin _).symm
      have hTf : (⋃ l, (u.curve (f l)).range) = T := by
        ext p
        simp only [T, mem_iUnion, mem_ofPred_eq, exists_prop]
        exact ⟨fun ⟨l, hl⟩ => ⟨_, (f l).2, hl⟩, fun ⟨j, hj, hl⟩ => ⟨f.symm ⟨j, hj⟩, by simpa⟩⟩
      have hsplit : ∀ p, p ∈ (⋃ j, (u.curve j).range) ↔
          p ∈ b.1.range ∨ p ∈ a.1.range ∨ p ∈ T := fun p => by
        rw [← hub, ← hk]
        simp only [T, mem_iUnion, mem_ofPred_eq, exists_prop]
        constructor
        · rintro ⟨j, hj⟩
          rcases eq_or_ne j i with rfl | h₁
          · exact .inl hj
          rcases eq_or_ne j k with rfl | h₂
          exacts [.inr (.inl hj), .inr (.inr ⟨j, ⟨h₂, h₁⟩, hj⟩)]
        · rintro (h | h | ⟨j, -, h⟩) <;> exact ⟨_, h⟩
      have hab' : IsPreconnected ((((⋃₀ K)ᶜ \ b.1.range) \ a.1.range) \ T) := by
        refine (congrArg IsPreconnected ?_).mpr u.isCutSystem.2.isPreconnected
        ext p
        simp only [mem_sdiff, mem_compl_iff, hsplit, not_or]
        refine ⟨fun h => ⟨h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨⟨?_, h.1⟩, h.2.1⟩, h.2.2⟩⟩
        rintro ⟨S, hS, hp⟩
        obtain ⟨j, rfl⟩ := huK hS
        exact ((hsplit p).1 (mem_iUnion.2 ⟨j, hp⟩)).elim h.1 fun h' => h'.elim h.2.1 h.2.2
      have h := isPreconnected_diff_iUnion_of_separating_pair o hU'
        (subset_sdiff.2 ⟨a.2.1, hab⟩) (subset_sdiff.2 ⟨c.2.1, hbc.symm⟩) hac hpbc
        (by rwa [Set.sdiff_sdiff_comm (s := (⋃₀ K)ᶜ) (t := b.1.range)]) (fun l => u.curve (f l))
        (fun l => (haT.mono_left (hTu _ (f l).2.1 (f l).2.2)).symm)
        (fun l => (hcT.mono_left (hTu _ (f l).2.1 (f l).2.2)).symm) (by rwa [hTf])
      rw [hTf] at h
      refine (congrArg IsPreconnected ?_).mpr h
      ext p
      simp only [mem_sdiff, mem_compl_iff, mem_iUnion, s, mem_ofPred_eq, exists_prop, not_exists,
        not_and]
      constructor
      · intro hp
        have hi := hp.1 i hki.symm
        rw [hub] at hi
        refine ⟨⟨⟨fun ⟨S, hS, hpS⟩ => ?_, hi⟩, hp.2⟩, fun hpT => ?_⟩
        · obtain ⟨j, rfl⟩ := huK hS
          refine hp.1 j (fun e => ha ?_) hpS
          rw [← hk, ← e]
          exact hS
        · obtain ⟨j, ⟨hj₁, -⟩, hj⟩ := mem_iUnion₂.1 hpT
          exact hp.1 j hj₁ hj
      · rintro ⟨⟨⟨-, hb'⟩, hc'⟩, hT⟩
        refine ⟨fun j hj hp => ?_, hc'⟩
        rcases eq_or_ne j i with rfl | hji
        exacts [hb' (hub ▸ hp), hT (hTu j hj hji hp)]
    obtain ⟨q, hqs, hqe⟩ := exists_eq_of_isSystemIn o u s e hwsys
    have hqk : q.curve k = c.1 := hqe 0
    have hqK : K ⊆ q.ranges := fun S hS => by
      obtain ⟨j, rfl⟩ := huK hS
      refine ⟨j, show (q.curve j).range = _ from ?_⟩
      rw [hqs j fun e' => ha (hk ▸ e' ▸ hS)]
    have hqb : b.1.range ∈ q.ranges :=
      ⟨i, show (q.curve i).range = _ by rw [hqs i hki.symm, hub]⟩
    have hqc : c.1.range ∈ q.ranges := ⟨k, show (q.curve k).range = _ by rw [hqk]⟩
    have huq : IsStepAt k u q := .inl ⟨by rw [hk, hqk]; exact hac, fun j hj => by rw [hqs j hj]⟩
    -- the step from the last system back to that with the first curve
    have hσ : ∀ j, j ≠ i → (q.curve j).range = (v.curve (Equiv.swap i k j)).range := fun j hj => by
      rcases eq_or_ne j k with rfl | hjk
      · rw [Equiv.swap_apply_right, hqk, hvc]
      · rw [Equiv.swap_apply_of_ne_of_ne hj hjk, hqs j hjk, hs.range_eq_of_ne hj]
    have hd : Disjoint (q.curve i).range (v.curve (Equiv.swap i k i)).range := by
      rw [Equiv.swap_apply_left, hqs i hki.symm, hub, ← hs.range_eq_of_ne hki, hk]
      exact hab.symm
    have hqv : q.IsStep v := .inl (.inr ⟨i, _, hd, hσ⟩)
    have hn : u.IsNeutralStep v :=
      .inr ⟨i, Equiv.refl _, by rw [Equiv.refl_apply, hub, hvc]; exact hbc,
      fun j hj => hs.range_eq_of_ne hj⟩
    have heq : ofStep hs.isStep = ofStep huq.isStep ≫ ofStep hqv :=
      (ofStep_comp_neutral (.inr ⟨k, Equiv.refl _, by rw [Equiv.refl_apply, hk, hqk]; exact hac,
        fun j hj => huq.range_eq_of_ne hj⟩) (.inr ⟨i, _, hd, hσ⟩) hn).symm
    refine .intro o hthin ha hb hc (.one huK ⟨k, hk⟩ ⟨i, hub⟩) (t := ofStep hs.isStep) ?_ ?_
    · rw [heq]
      have h := ((IsBridge.one hqK hqb hqc).comp_left (IsExactIn.stepAt huq
        (insert_subset ⟨i, hub⟩ huK) (insert_subset hqb hqK))).comp_right
        (isExactIn_of_disjoint i _ hd hσ hqv (insert_subset hqc hqK)
          (insert_subset ⟨i, hvc⟩ hvK))
      simpa using h
    · rw [Category.id_comp]
      simpa using (IsBridge.one hvK hva ⟨i, hvc⟩).comp_left (IsExactIn.stepAt hs hu hv)

/-- Three pairwise disjoint curves. -/
private theorem bridgesCompose_of_three_disjoint (hab : Disjoint a.1.range b.1.range)
    (hac : Disjoint a.1.range c.1.range) (hbc : Disjoint b.1.range c.1.range) :
    BridgesCompose n K a.1.range b.1.range c.1.range := by
  by_cases p : IsPreconnected (((⋃₀ K)ᶜ \ a.1.range) \ b.1.range) <;>
    by_cases q : IsPreconnected (((⋃₀ K)ᶜ \ a.1.range) \ c.1.range) <;>
    by_cases r : IsPreconnected (((⋃₀ K)ᶜ \ b.1.range) \ c.1.range)
  · exact bridgesCompose_of_pairs o hx hthin hab hac hbc p q r
  · -- the last two separate
    refine (bridgesCompose_of_middle (a := b) (b := a) (c := c) o hx hthin (fun _ => r)
      (.inl hbc) hab p hac q).swap
  · exact bridgesCompose_of_middle o hx hthin (fun _ => q) (.inl hac) hab.symm
      (by rwa [Set.sdiff_sdiff_comm]) hbc r
  · -- with two separating pairs the third separates
    exact absurd (not_separating_pairs (a := a) (b := c) (c := b) o hx hab hac hbc.symm
      (by rwa [Set.sdiff_sdiff_comm]) (by rwa [Set.sdiff_sdiff_comm])) r
  · exact (bridgesCompose_of_middle (a := a) (b := c) (c := b) o hx hthin (fun _ => p)
      (.inl hab) hac.symm (by rwa [Set.sdiff_sdiff_comm]) hbc.symm
      (by rwa [Set.sdiff_sdiff_comm])).swap.rotate
  · exact absurd (not_separating_pairs (a := a) (b := b) (c := c) o hx hac hab hbc
      (by rwa [Set.sdiff_sdiff_comm]) (by rwa [Set.sdiff_sdiff_comm]))
      (by rwa [Set.sdiff_sdiff_comm])
  · exact absurd (not_separating_pairs (a := b) (b := a) (c := c) o hx hbc hab.symm hac
      (by rwa [Set.sdiff_sdiff_comm]) p) (by rwa [Set.sdiff_sdiff_comm])
  · obtain ⟨u, v, w, i, h₁, h₂, h₃, hu, hv, hw, hua, hvb, hwc⟩ :=
      exists_stepAt_of_triple o x hx a.2.1 b.2.1 c.2.1 a.2.2 b.2.2 c.2.2 hac q
        (.inl ⟨hab, hbc, p, r⟩)
    have hd : ∀ {x y : CutVertex n F} (h : IsStepAt i x y),
        Disjoint (x.curve i).range (y.curve i).range → x.IsNeutralStep y := fun h hd =>
      .inr ⟨i, Equiv.refl _, hd, fun j hj => h.range_eq_of_ne hj⟩
    refine .intro o hthin (range_notMem_of_subset a.2.1) (range_notMem_of_subset b.2.1)
      (range_notMem_of_subset c.2.1) (.of_isPassage (.step h₁ hu hv hua hvb fun _ => p))
      (.of_isPassage (.step h₂ hv hw hvb hwc fun _ => r)) ?_
    rw [ofStep_comp_neutral (h₃ := h₃.isStep) (hd h₁ (by rwa [hua, hvb]))
      (hd h₂ (by rwa [hvb, hwc])) (hd h₃ (by rwa [hua, hwc]))]
    exact .of_isPassage (.step h₃ hu hw hua hwc fun _ => q)

/-- Two disjoint curves and one crossing each once. -/
private theorem bridgesCompose_of_chain (hab : Disjoint a.1.range b.1.range)
    (hac : a.1.IsTransverse c.1) (hac1 : (a.1.range ∩ c.1.range).ncard = 1)
    (hbc : b.1.IsTransverse c.1) (hbc1 : (b.1.range ∩ c.1.range).ncard = 1) :
    BridgesCompose n K a.1.range b.1.range c.1.range := by
  have hU : IsOpen (⋃₀ K)ᶜ := isOpen_compl_sUnion hx
  by_cases p : IsPreconnected (((⋃₀ K)ᶜ \ a.1.range) \ b.1.range)
  · -- a curve missing all three
    obtain ⟨z, hzU, haz, hcz, hbz, hzp⟩ := exists_disjoint_of_chain o hU a.2.1 c.2.1 b.2.1 hac
      hac1 hbc hbc1 hab p
    set d : NonseparatingCurve (⋃₀ K)ᶜ := ⟨z, hzU, hzp⟩
    obtain ⟨w, hw⟩ := exists_ranges_insert o hx d
    refine BridgesCompose.cone (d := d.1.range) (w := w)
      (fun u hu => exists_isBridge o hx (.of_disjoint (b := d) haz) hu hw)
      (fun u hu => exists_isBridge o hx (.of_disjoint (b := d) hbz) hu hw)
      (fun u hu => exists_isBridge o hx (.of_disjoint (b := d) hcz) hu hw)
      (bridgesCompose_of_three_disjoint o hx hthin hab haz hbz) ?_
      (bridgesCompose_of_once (b := d) o hx hthin hac hac1 haz.symm hcz.symm)
    exact (bridgesCompose_of_once (a := b) (b := d) (c := c) o hx hthin hbc hbc1 hbz.symm
      hcz.symm).swap.rotate
  · obtain ⟨u, v, w, i, h₁, h₂, h₃, hu, hv, hw, hua, hvc, hwb⟩ :=
      exists_stepAt_of_triple o x hx a.2.1 c.2.1 b.2.1 a.2.2 c.2.2 b.2.2 hab p
        (.inr ⟨⟨hac, hac1⟩, hbc.symm, by rw [inter_comm]; exact hbc1⟩)
    have hdis : IsDisjointStepAt i u w := by
      rcases h₃ with h | h
      · exact h
      · exact absurd (by rwa [hua, hwb]) h.not_disjoint
    have hs : IsSimpleStepAt i w v := by
      rcases h₂.symm with h | h
      · have := h.1
        rw [hwb, hvc] at this
        simp [this.inter_eq] at hbc1
      · exact h
    have hs' : IsSimpleStepAt i u v := by
      rcases h₁ with h | h
      · have := h.1
        rw [hua, hvc] at this
        simp [this.inter_eq] at hac1
      · exact h
    refine .intro o hthin (range_notMem_of_subset a.2.1) (range_notMem_of_subset b.2.1)
      (range_notMem_of_subset c.2.1) (.of_isPassage (.step h₃ hu hw hua hwb fun _ => p))
      (.of_isPassage (.step h₂.symm hw hv hwb hvc fun hd => by simp [hd.inter_eq] at hbc1)) ?_
    rw [show ofStep h₃.isStep ≫ ofStep h₂.symm.isStep = ofStep h₁.isStep from
      ofStep_comp_slide hdis hs hs']
    exact .of_isPassage (.step h₁ hu hv hua hvc fun hd => by simp [hd.inter_eq] at hac1)

/-- Bridges between near curves of which two are disjoint compose. -/
theorem bridgesCompose_of_disjoint (hd : Disjoint a.1.range b.1.range) (hac : a.IsNear c)
    (hbc : b.IsNear c) : BridgesCompose n K a.1.range b.1.range c.1.range := by
  have hkey : ∀ {p q : NonseparatingCurve (⋃₀ K)ᶜ}, p.IsNear q → p.1.range ≠ q.1.range →
      Disjoint p.1.range q.1.range ∨ p.1.IsTransverse q.1 ∧ (p.1.range ∩ q.1.range).ncard = 1 := by
    intro p q h hne
    obtain ⟨ht, hle⟩ := h.resolve_left hne
    exact (Nat.le_one_iff_eq_zero_or_eq_one.1 hle).imp
      (fun h0 => disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o ht)).1 h0))
      fun h1 => ⟨ht, h1⟩
  have ha := range_notMem_of_subset a.2.1
  have hb := range_notMem_of_subset b.2.1
  by_cases eac : a.1.range = c.1.range
  · rw [← eac]
    exact (bridgesCompose_self o hthin ha hb).rotate
  by_cases ebc : b.1.range = c.1.range
  · rw [← ebc]
    exact (bridgesCompose_self o hthin hb ha).rotate.rotate
  rcases hkey hac eac with hac | ⟨hac, hac1⟩ <;> rcases hkey hbc ebc with hbc | ⟨hbc, hbc1⟩
  · exact bridgesCompose_of_three_disjoint o hx hthin hd hac hbc
  · exact (bridgesCompose_of_once (a := b) (b := a) (c := c) o hx hthin hbc hbc1 hd hac).swap
  · exact bridgesCompose_of_once o hx hthin hac hac1 hd.symm hbc
  · exact bridgesCompose_of_chain o hx hthin hd hac hac1 hbc hbc1

end Canon.CutVertex
