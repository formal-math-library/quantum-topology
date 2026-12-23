import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerFrame
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.Crossed

/-!
# A finger between two faces of a region

A finger across a region from an edge of one face to an edge of another makes one face of the two
and adds the tip, so the number of faces does not grow, while that of regions grows. So repeated
fingers leave one face in each region.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.faceCount`: the number of faces.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_fingerChart_faceCount`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem

open Nice
open Examples (E2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

namespace CurveFrame

/-- The number of faces: classes of darts under both edge involutions. -/
def faceCount (F : H.CurveFrame o) : ℕ :=
  Nat.card (Quot fun x y : H.Dart => ∃ a, F.edgeStep a x = y)

variable (F : H.CurveFrame o)

theorem finite_faces : Finite (Quot fun x y : H.Dart => ∃ a, F.edgeStep a x = y) :=
  have : Finite H.crossings := F.finite_crossings.to_subtype
  Finite.of_surjective _ Quot.mk_surjective

/-- The two ends of an edge are joined round their face without that edge. -/
theorem edgeStep_mem_of_closed {b : Bool} {x : H.Dart} {T : Set H.Dart} (hx : x ∈ T)
    (hother : ∀ z ∈ T, F.SameFace x z → F.edgeStep (!b) z ∈ T)
    (hsame : ∀ z ∈ T, F.SameFace x z → z ≠ x → z ≠ F.edgeStep b x → F.edgeStep b z ∈ T) :
    F.edgeStep b x ∈ T := by
  have : Finite H.crossings := F.finite_crossings.to_subtype
  set r : H.Dart → H.Dart := F.edgeStep b ∘ F.edgeStep (!b)
  have hr : Injective r :=
    (F.involutive_edgeStep b).injective.comp (F.involutive_edgeStep (!b)).injective
  have hp : 0 < minimalPeriod r x :=
    minimalPeriod_pos_of_mem_periodicPts (hr.mem_periodicPts x)
  obtain ⟨p, hpeq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hpar : ∀ q, (r^[q] x).2.val % 2 = x.2.val % 2 := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [iterate_succ_apply', ← ih]
      have h1 := F.edgeStep_mod_two b (F.edgeStep (!b) (r^[q] x))
      have h2 := F.edgeStep_mod_two (!b) (r^[q] x)
      show (F.edgeStep b (F.edgeStep (!b) (r^[q] x))).2.val % 2 = _
      omega
  have hall : ∀ q ≤ p, r^[q] x ∈ T ∧ F.SameFace x (r^[q] x) := by
    intro q hq
    induction q with
    | zero => exact ⟨hx, Relation.EqvGen.refl x⟩
    | succ q ih =>
      obtain ⟨hz, hface⟩ := ih (by omega)
      rw [iterate_succ_apply']
      have hy := hother _ hz hface
      have hyface : F.SameFace x (F.edgeStep (!b) (r^[q] x)) :=
        hface.trans (sameFace_edgeStep _ _)
      refine ⟨hsame _ hy hyface (fun he => ?_) (fun he => ?_),
        hyface.trans (sameFace_edgeStep _ _)⟩
      · have := F.edgeStep_mod_two (!b) (r^[q] x)
        rw [he] at this
        exact this (hpar q).symm
      · have hfix : r^[q + 1] x = x := by
          rw [iterate_succ_apply']
          show F.edgeStep b (F.edgeStep (!b) (r^[q] x)) = x
          rw [he, F.involutive_edgeStep b x]
        exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod q.succ_ne_zero (by omega) hfix
  obtain ⟨hz, hface⟩ := hall p le_rfl
  have hlast : F.edgeStep (!b) (r^[p] x) = F.edgeStep b x := by
    have hfix : r^[p + 1] x = x := by
      rw [← Nat.succ_eq_add_one, ← hpeq]
      exact iterate_minimalPeriod
    rw [iterate_succ_apply'] at hfix
    exact (F.involutive_edgeStep b).eq_iff.1 hfix |>.symm ▸ rfl
  exact hlast ▸ hother _ hz hface

/-- Every region has a dart, if all circles are crossed. -/
theorem exists_dartRegion_eq_of_crossed [PreconnectedSpace S] (hm : 0 < m)
    (hne : ∀ a i, (F.times a i).Nonempty) (R : H.Region) :
    ∃ d, dartRegion F.isTransverse d = R := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨⟨z₀, hz₀c⟩, hz₀R⟩ := ConnectedComponents.surjective_coe R
  have hz₀ : z₀ ∈ H.regionSet R := mem_regionSet.2 ⟨hz₀c, hz₀R⟩
  obtain ⟨y, hy, hyR⟩ : ∃ y ∈ closure (H.regionSet R), y ∉ H.regionSet R := by
    by_contra! hsub
    have hopen : IsOpen (H.regionSet R) := by
      rw [regionSet_eq_connectedComponentIn hz₀]
      exact F.isOpen_complement.connectedComponentIn
    have huniv := IsClopen.eq_univ ⟨isClosed_of_closure_subset hsub, hopen⟩ ⟨z₀, hz₀⟩
    exact ((mem_complement_iff true).1 (regionSet_subset_complement R
      (huniv ▸ mem_univ (F.core true ⟨0, hm⟩ 0)))).1 (F.core_mem_circleUnion true _ 0)
  have hyc : y ∉ H.complement := fun h => hyR (F.mem_regionSet_of_mem_closure h hy)
  obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hyc
  obtain ⟨i, u, v, hu, hv⟩ := F.exists_sideMem_of_closure hy ha
  obtain ⟨d, hd⟩ := F.exists_onEdge hu (hne a i) v
  exact ⟨d, F.sideMem_unique hd.dartRegion hv⟩

/-- There are at least as many faces as regions. -/
theorem card_region_le_faceCount [PreconnectedSpace S] (hm : 0 < m)
    (hne : ∀ a i, (F.times a i).Nonempty) : Nat.card H.Region ≤ F.faceCount := by
  have := F.finite_faces
  refine Nat.card_le_card_of_surjective
    (Quot.lift (dartRegion F.isTransverse) fun x y ⟨a, h⟩ => h ▸ (dartRegion_edgeStep a x).symm)
    fun R => ?_
  obtain ⟨d, hd⟩ := F.exists_dartRegion_eq_of_crossed hm hne R
  exact ⟨Quot.mk _ d, hd⟩

end CurveFrame

namespace FingerChart.FingerFrame

variable {c : H.FingerChart o} {F : H.CurveFrame o} {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
  (FF : c.FingerFrame F H' i j u₁ u₂ v v')

/-- The ends of an edge which is not cut on the side of the finger stay in one face. -/
theorem sameFace_old_edgeStep (b : Bool) (x : H.Dart)
    (h : ¬(if b then F.OnEdge true j u₂ v' x else F.OnEdge false i u₁ v x)) :
    FF.frame.SameFace (FF.old x) (FF.old (F.edgeStep b x)) := by
  cases b
  · by_cases hon : ∃ w, F.OnEdge false i u₁ w x
    · obtain ⟨w, hw⟩ := hon
      obtain rfl : w = (true == !v) := by
        cases w <;> cases v <;> first | rfl | exact absurd hw h
      have h1 := FF.edgeStep_false_old hw
      have h2 := FF.edgeStep_false_old hw.edgeStep
      have hpar := F.edgeStep_mod_two false x
      rw [show decide ((F.edgeStep false x).2.val % 2 = 0) = !decide (x.2.val % 2 = 0) by
        rw [← decide_not, decide_eq_decide]; omega] at h2
      have hA := FF.edgeStep_true_new (xor true (decide (x.2.val % 2 = 0))) false
      refine ((CurveFrame.sameFace_edgeStep false _).trans ?_).trans
        (CurveFrame.sameFace_edgeStep false (FF.old (F.edgeStep false x))).symm
      rw [h1, h2, Bool.xor_not]
      exact hA ▸ CurveFrame.sameFace_edgeStep true _
    · rw [not_exists] at hon
      exact FF.insertion_beta.edgeStep_of_not_onEdge hon ▸ CurveFrame.sameFace_edgeStep false _
  · by_cases hon : ∃ w, F.OnEdge true j u₂ w x
    · obtain ⟨w, hw⟩ := hon
      obtain rfl : w = (true == !v') := by
        cases w <;> cases v' <;> first | rfl | exact absurd hw h
      have h1 := FF.edgeStep_true_old hw
      have h2 := FF.edgeStep_true_old hw.edgeStep
      have hpar := F.edgeStep_mod_two true x
      rw [show decide ((F.edgeStep true x).2.val % 2 = 0) = !decide (x.2.val % 2 = 0) by
        rw [← decide_not, decide_eq_decide]; omega] at h2
      have hB := FF.edgeStep_false_new (xor true (decide (x.2.val % 2 = 0))) false
      refine ((CurveFrame.sameFace_edgeStep true _).trans ?_).trans
        (CurveFrame.sameFace_edgeStep true (FF.old (F.edgeStep true x))).symm
      rw [h1, h2, Bool.xor_not]
      exact hB ▸ CurveFrame.sameFace_edgeStep false _
    · rw [not_exists] at hon
      exact FF.insertion_alpha.edgeStep_of_not_onEdge hon ▸ CurveFrame.sameFace_edgeStep true _

variable {t a : H.Dart}

/-- Old darts of one face stay in one face, if the two cut edges lie in different faces. -/
theorem sameFace_old (ht : F.OnEdge false i u₁ v t) (ha : F.OnEdge true j u₂ v' a)
    (hta : ¬F.SameFace t a) {x y : H.Dart} (hxy : F.SameFace x y) :
    FF.frame.SameFace (FF.old x) (FF.old y) := by
  have hcycle : ∀ b z, (if b then F.OnEdge true j u₂ v' z else F.OnEdge false i u₁ v z) →
      FF.frame.SameFace (FF.old z) (FF.old (F.edgeStep b z)) := by
    intro b z hz
    refine F.edgeStep_mem_of_closed (T := {w | FF.frame.SameFace (FF.old z) (FF.old w)})
      (Relation.EqvGen.refl _)
      (fun w hw hzw => hw.trans (FF.sameFace_old_edgeStep _ w fun he => ?_))
      fun w hw _ hne hne' => hw.trans (FF.sameFace_old_edgeStep b w fun he => ?_)
    · cases b <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true] at hz he
      · rcases ha.eq_or_eq_edgeStep he with rfl | rfl <;>
          rcases ht.eq_or_eq_edgeStep hz with rfl | rfl
        exacts [hta hzw, hta ((CurveFrame.sameFace_edgeStep false t).trans hzw),
          hta (hzw.trans (CurveFrame.sameFace_edgeStep true a).symm),
          hta (((CurveFrame.sameFace_edgeStep false t).trans hzw).trans
            (CurveFrame.sameFace_edgeStep true a).symm)]
      · rcases ha.eq_or_eq_edgeStep hz with rfl | rfl <;>
          rcases ht.eq_or_eq_edgeStep he with rfl | rfl
        exacts [hta hzw.symm, hta ((CurveFrame.sameFace_edgeStep false t).trans hzw.symm),
          hta (hzw.symm.trans (CurveFrame.sameFace_edgeStep true a).symm),
          hta (((CurveFrame.sameFace_edgeStep false t).trans hzw.symm).trans
            (CurveFrame.sameFace_edgeStep true a).symm)]
    · cases b <;> simp only [if_true, if_false, Bool.false_eq_true] at hz he <;>
        rcases hz.eq_or_eq_edgeStep he with rfl | rfl <;> contradiction
  induction hxy with
  | rel x y hxy =>
    obtain ⟨b, rfl⟩ := hxy
    by_cases h : if b then F.OnEdge true j u₂ v' x else F.OnEdge false i u₁ v x
    exacts [hcycle b x h, FF.sameFace_old_edgeStep b x h]
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A finger between two faces of a system does not raise the number of faces. -/
theorem faceCount_le (ht : F.OnEdge false i u₁ v t) (ha : F.OnEdge true j u₂ v' a)
    (hta : ¬F.SameFace t a) : FF.frame.faceCount ≤ F.faceCount := by
  classical
  have := F.finite_faces
  have := FF.frame.finite_faces
  let ψ : (Quot fun x y : H.Dart => ∃ b, F.edgeStep b x = y) ⊕ Unit →
      Quot fun x y : H'.Dart => ∃ b, FF.frame.edgeStep b x = y :=
    Sum.elim (Quot.lift (fun x => Quot.mk _ (FF.old x)) fun x y hxy =>
        Quot.eqvGen_sound (FF.sameFace_old ht ha hta (Relation.EqvGen.rel x y hxy)))
      fun _ => Quot.mk _ (FF.new (true, true, true))
  have hstep : ∀ b z, Quot.mk (fun x y : H'.Dart => ∃ b, FF.frame.edgeStep b x = y) z =
      Quot.mk _ (FF.frame.edgeStep b z) := fun b z => Quot.sound ⟨b, rfl⟩
  have ht' : F.OnEdge false i u₁ (false == !v) t := by cases v <;> exact ht
  have ha' : F.OnEdge true j u₂ (false == !v') a := by cases v' <;> exact ha
  have hsurj : Surjective ψ := by
    rintro ⟨z⟩
    obtain ⟨d | ⟨r, f, l⟩, rfl⟩ := FF.bijective.2 z
    · exact ⟨Sum.inl (Quot.mk _ d), rfl⟩
    cases l
    · -- outside the finger: an end of the alpha edge
      obtain ⟨d, hd, hr⟩ : ∃ d, F.OnEdge true j u₂ (f == !v') d ∧
          xor f (decide (d.2.val % 2 = 0)) = r := by
        obtain ⟨d, hd⟩ : ∃ d, F.OnEdge true j u₂ (f == !v') d := by
          by_cases e : (f == !v') = v'
          · exact ⟨a, e.symm ▸ ha⟩
          · exact ⟨_, (show (f == !v') = !v' by cases f <;> cases v' <;> simp_all) ▸ ha.flip_side⟩
        by_cases hr : xor f (decide (d.2.val % 2 = 0)) = r
        · exact ⟨d, hd, hr⟩
        · refine ⟨_, hd.edgeStep, ?_⟩
          have hpar := F.edgeStep_mod_two true d
          rw [show decide ((F.edgeStep true d).2.val % 2 = 0) = !decide (d.2.val % 2 = 0) by
            rw [← decide_not, decide_eq_decide]; omega]
          revert hr; cases r <;> cases f <;> cases decide (d.2.val % 2 = 0) <;> simp
      refine ⟨Sum.inl (Quot.mk _ d), (hstep true _).trans ?_⟩
      rw [FF.edgeStep_true_old hd, hr]
      rfl
    cases f
    · -- the strip inside: an end of the beta edge
      obtain ⟨d, hd, hr⟩ : ∃ d, F.OnEdge false i u₁ (true == !v) d ∧
          xor true (decide (d.2.val % 2 = 0)) = r := by
        obtain ⟨d, hd⟩ : ∃ d, F.OnEdge false i u₁ (true == !v) d :=
          ⟨_, (show (true == !v) = !v by cases v <;> rfl) ▸ ht.flip_side⟩
        by_cases hr : xor true (decide (d.2.val % 2 = 0)) = r
        · exact ⟨d, hd, hr⟩
        · refine ⟨_, hd.edgeStep, ?_⟩
          have hpar := F.edgeStep_mod_two false d
          rw [show decide ((F.edgeStep false d).2.val % 2 = 0) = !decide (d.2.val % 2 = 0) by
            rw [← decide_not, decide_eq_decide]; omega]
          revert hr; cases r <;> cases decide (d.2.val % 2 = 0) <;> simp
      refine ⟨Sum.inl (Quot.mk _ d), (hstep false _).trans ?_⟩
      rw [FF.edgeStep_false_old hd, hr]
      rfl
    · -- the tip
      refine ⟨Sum.inr (), ?_⟩
      cases r
      · exact (hstep true _).trans (by rw [FF.edgeStep_true_new]; rfl)
      · rfl
  have hninj : ¬Injective ψ := by
    intro hinj
    obtain ⟨d, hd, hr⟩ : ∃ d, F.OnEdge true j u₂ (false == !v') d ∧
        decide (d.2.val % 2 = 0) = decide (t.2.val % 2 = 0) := by
      by_cases hr : decide (a.2.val % 2 = 0) = decide (t.2.val % 2 = 0)
      · exact ⟨a, ha', hr⟩
      · refine ⟨_, ha'.edgeStep, ?_⟩
        have hpar := F.edgeStep_mod_two true a
        rw [decide_eq_decide] at hr ⊢
        omega
    have h : ψ (Sum.inl (Quot.mk _ t)) = ψ (Sum.inl (Quot.mk _ d)) := by
      refine (hstep false _).trans (Eq.trans ?_ (hstep true _).symm)
      rw [FF.edgeStep_false_old ht', FF.edgeStep_true_old hd, hr]
    have htd : F.SameFace t d := Quot.eqvGen_exact (Sum.inl_injective (hinj h))
    refine hta (htd.trans ?_)
    rcases ha'.eq_or_eq_edgeStep hd with rfl | rfl
    exacts [Relation.EqvGen.refl _, (CurveFrame.sameFace_edgeStep true a).symm]
  have := Fintype.ofFinite (Quot fun x y : H.Dart => ∃ b, F.edgeStep b x = y)
  have := Fintype.ofFinite (Quot fun x y : H'.Dart => ∃ b, FF.frame.edgeStep b x = y)
  have hlt := Fintype.card_lt_of_surjective_not_injective ψ hsurj hninj
  simp only [Fintype.card_sum, Fintype.card_unit] at hlt
  simp only [CurveFrame.faceCount, Nat.card_eq_fintype_card]
  omega

include FF in
/-- A finger adds a region, the tip, to those left of the old ones. -/
theorem card_region_lt [Finite H'.Region] (hf : c.IsFingered H') :
    Nat.card H.Region < Nat.card H'.Region := by
  classical
  have ho := F.isOpen_complement
  have ho' := FF.frame.isOpen_complement
  obtain ⟨E, hEs, hEt, -, -⟩ := hf.exists_regionsHomeomorph ho ho'
  have hpt : ∀ R : H.Region, ∃ z ∈ H.regionSet R, z ∉ c.cut := fun R => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    by_cases hzc : z ∈ c.cut
    · refine ⟨c.chart.symm !₂[1, 1 / 2], ?_, ?_⟩
      · rw [eq_of_mem_regionSet (mem_regionSet.2 ⟨hz, rfl⟩) (c.cut_subset_stripRegion hzc)]
        exact c.symm_mem_stripRegion (by norm_num)
      · rintro ⟨w, ⟨hw, -⟩, he⟩
        have := congrArg (fun z => c.chart z 0) he
        simp [c.apply_symm, hw] at this
    · exact ⟨z, mem_regionSet.2 ⟨hz, rfl⟩, hzc⟩
  choose p hp hpc using hpt
  have hps : ∀ R, p R ∈ E.source := fun R =>
    hEs.symm ▸ ⟨regionSet_subset_complement R (hp R), hpc R⟩
  have himg : ∀ R, E (p R) ∈ H'.complement \ c.tip := fun R => hEt ▸ E.map_source (hps R)
  set q : E2 := !₂[0, 3 / 2]
  have hq : c.chart.symm q ∈ c.tip := by
    refine ⟨q, ⟨by norm_num [q], ?_⟩, rfl⟩
    show q 1 < fingerProfile (q 0)
    rw [show q 0 = 0 by simp [q], fingerProfile_eq (by norm_num)]
    norm_num [q]
  let Φ : H.Region ⊕ Unit → H'.Region := Sum.elim
    (fun R => ConnectedComponents.mk ⟨E (p R), (himg R).1⟩)
    fun _ => ConnectedComponents.mk ⟨c.chart.symm q, hf.tip_subset_complement hq⟩
  have hmem : ∀ R, E (p R) ∈ H'.regionSet (Φ (Sum.inl R)) := fun R =>
    mem_regionSet.2 ⟨(himg R).1, rfl⟩
  have hoff : ∀ R, H'.regionSet (Φ (Sum.inl R)) ⊆ E.target := fun R y hy => hEt.symm ▸
    ⟨regionSet_subset_complement _ hy, fun hyt =>
      (himg R).2 (hf.regionSet_subset_tip ho ho' hy hyt (hmem R))⟩
  have hinj : Injective Φ := by
    rintro (R | ⟨⟩) (R' | ⟨⟩) h
    · congr 1
      have hcon : IsPreconnected (E.symm '' H'.regionSet (Φ (Sum.inl R))) := by
        refine IsPreconnected.image ?_ _ (E.continuousOn_symm.mono (hoff R))
        rw [regionSet_eq_connectedComponentIn (hmem R)]
        exact isPreconnected_connectedComponentIn
      refine eq_of_mem_regionSet
        (subset_regionSet_of_isPreconnected hcon ?_ ⟨_, hmem R, E.left_inv (hps R)⟩ (hp R)
          ⟨_, h ▸ hmem R', E.left_inv (hps R')⟩) (hp R')
      rintro _ ⟨y, hy, rfl⟩
      have := E.map_target (hoff R hy)
      rw [hEs] at this
      exact this.1
    · exact absurd hq ((hEt.subset (hoff R (h ▸ mem_regionSet.2 ⟨_, rfl⟩))).2)
    · exact absurd hq ((hEt.subset (hoff R' (h ▸ mem_regionSet.2 ⟨_, rfl⟩))).2)
    · rfl
  have : Finite H.Region := Finite.of_injective _ (hinj.comp Sum.inl_injective)
  have h := Nat.card_le_card_of_injective Φ hinj
  simp [Nat.card_sum] at h
  omega

end FingerChart.FingerFrame

namespace CurveFrame

variable [CompactSpace S] (F : H.CurveFrame o)

include F in
/-- A finger between two faces of one region keeps all circles crossed and lowers the excess of
faces over regions. -/
theorem exists_fingerChart_faceCount (hw : ∀ l, H.base l ∈ H.complement)
    (hne : ∀ a i, (F.times a i).Nonempty) {t a : H.Dart}
    (hR : dartRegion F.isTransverse t = dartRegion F.isTransverse a) (hta : ¬F.SameFace t a) :
    ∃ c : H.FingerChart o, ∀ H' (_ : CurveFrame H' o), c.IsFingered H' → Finite H'.Region →
      ∃ F' : CurveFrame H' o, (∀ b l, (F'.times b l).Nonempty) ∧
        F'.faceCount + Nat.card H.Region < F.faceCount + Nat.card H'.Region := by
  have key : ∀ b d, ∃ i u v, F.OnEdge b i u v d := fun b d => by
    obtain ⟨i, t₀, σ, v, hd⟩ := F.exists_dartAt b d
    obtain ⟨w, hw', hpos⟩ :=
      (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and
        (eventually_sgn_mul_pos σ)).exists
    exact ⟨i, _, v, hw' hpos⟩
  obtain ⟨i, u, v, ht⟩ := key false t
  obtain ⟨j, u', v', ha⟩ := key true a
  obtain ⟨c, u₁, u₂, -, hu₁, hu₂, h0, h1, hn, hn'⟩ :=
    F.exists_fingerChart ht.1 ha.1 ht.dartRegion (hR ▸ ha.dartRegion) hw
  refine ⟨c, fun H' F' hf hfin => ?_⟩
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame F F' h0 h1 hn hn'
  refine ⟨FF.frame, fun b l => (hne b l).mono fun x hx => ?_, ?_⟩
  · cases b
    exacts [(FF.insertion_beta.mem_times_iff l x).2 (Or.inl hx),
      (FF.insertion_alpha.mem_times_iff l x).2 (Or.inl hx)]
  · have := FF.faceCount_le (ht.congr hu₁) (ha.congr hu₂) hta
    have := FF.card_region_lt hf
    omega

end CurveFrame

end Canon.Floer.Heegaard.CurveSystem

end
