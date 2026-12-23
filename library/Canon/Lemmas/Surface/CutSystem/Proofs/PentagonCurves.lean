/-
Two more curves beside the five curves of a pentagon of cut systems.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Pairs
import Canon.Lemmas.Links2.Proofs.Surface.MinimalPosition
import Canon.Lemmas.Surface.CutSystem.Proofs.BesideChain
import Canon.Lemmas.Surface.CutSystemPaths

/-!
# Two curves beside a pentagon

The five curves of a pentagon of cut systems, and the curves common to all of the systems, have
representatives which cross as seldom as possible.  The curve beside a chain of three of the five
crosses the two others once.

## Main results

* `Canon.exists_minimal_curves`
* `Canon.CutVertex.exists_curves_beside_pentagon`
-/

open Set Function Surface
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]

/-- Finitely many curves, none separating, have curves of the same classes any two of which are
transverse and cross as often as the intersection number says. -/
theorem exists_minimal_curves (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    (c : ι → SimpleClosedCurve (𝓡 2) F) (hc : ∀ i, IsPreconnected (c i).rangeᶜ) :
    ∃ d : ι → SimpleClosedCurve (𝓡 2) F, (∀ i, (d i).curveClass = (c i).curveClass) ∧
      Pairwise fun i j => (d i).IsTransverse (d j) ∧
        (((d i).range ∩ (d j).range).ncard : ℕ∞) =
          (c i).curveClass.intersection (c j).curveClass := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨d, hd, hdc⟩ := SimpleClosedCurve.exists_isMinimalFamily o (fun k => c (e.symm k))
    fun k => (c (e.symm k)).not_loopHomotopic_const o (hc _)
  have hcl : ∀ k, (d k).curveClass = (c (e.symm k)).curveClass := fun k =>
    (SimpleClosedCurve.curveClass_eq_of_loopHomotopic o (hc _) (hdc k).symm).symm
  refine ⟨fun i => d (e i), fun i => by rw [hcl, e.symm_apply_apply], fun i j hij => ?_⟩
  have ht := hd.transverse (e.injective.ne hij)
  have hf := finite_inter_range o ht
  refine ⟨ht, ?_⟩
  rw [hf.cast_ncard_eq, (Published2.Links.CurvePosition.inMinimalPosition_of_isMinimalWith hf
    (hd.minimal (e.injective.ne hij))).encard_inter]
  have h := congrArg₂ CurveClass.intersection (hcl (e i)) (hcl (e j))
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  exact h

namespace CutVertex

variable {n : ℕ}

/-- The curves of a vertex and further curves, none separating, have representatives any two of
which cross as often as the intersection number says. -/
theorem exists_minimal (o : ManifoldOrientation (𝓡 2) F) (v : CutVertex n F) {m : ℕ}
    (c : Fin m → SimpleClosedCurve (𝓡 2) F) (hc : ∀ k, IsPreconnected (c k).rangeᶜ) :
    ∃ (x : CutVertex n F) (d : Fin m → SimpleClosedCurve (𝓡 2) F),
      (∀ k, (x.curve k).curveClass = (v.curve k).curveClass) ∧
      (∀ k, (d k).curveClass = (c k).curveClass) ∧
      Pairwise fun s t => (Sum.elim x.curve d s).IsTransverse (Sum.elim x.curve d t) ∧
        (((Sum.elim x.curve d s).range ∩ (Sum.elim x.curve d t).range).ncard : ℕ∞) =
          (Sum.elim v.curve c s).curveClass.intersection (Sum.elim v.curve c t).curveClass := by
  obtain ⟨d, hd, hp⟩ := exists_minimal_curves o (Sum.elim v.curve c)
    (Sum.rec v.isPreconnected_compl_curve hc)
  have hdisj : Pairwise fun k l => Disjoint (d (.inl k)).range (d (.inl l)).range := by
    intro k l hkl
    obtain ⟨ht, h⟩ := hp (Sum.inl_injective.ne hkl)
    rw [Sum.elim_inl, Sum.elim_inl, intersection_curveClass_eq_zero (v.isCutSystem.1 hkl)] at h
    exact disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o ht)).1
      (by simpa using h))
  obtain ⟨f, hf, him⟩ := exists_isCompactlyIsotopicToId_forall_image_eq o (x := v.curve)
    (y := fun k => d (.inl k)) v.isCutSystem.1 v.isPreconnected_compl_curve hdisj
    (fun k l h => v.injective_curveClass o ((hd (.inl k)).symm.trans (h.trans (hd (.inl l)))))
    fun k => (hd (.inl k)).symm
  have hT : IsTwistGenerated (𝓡 2) f := .of_isotopy hf
  obtain ⟨x, hx⟩ := exists_curve_eq o v (c := fun k => d (.inl k)) ⟨hdisj, by
    rw [← iUnion_congr him, ← image_iUnion, ← image_compl_eq hT.bijective]
    exact v.isCutSystem.2.image f hT.contMDiff.continuous.continuousOn⟩
  have hxd : Sum.elim x.curve (fun k => d (.inr k)) = d := by
    rw [hx]
    exact Sum.elim_comp_inl_inr d
  refine ⟨x, fun k => d (.inr k), fun k => ?_, fun k => hd (.inr k), ?_⟩
  · rw [hx]
    exact hd (.inl k)
  · rw [hxd]
    exact hp

/-- **Two curves beside a pentagon.**  One crosses the last two curves of a pentagon and one the
last and the first, each of them once; they cross one another once, and each gives cut systems with
curves of the pentagon which it misses. -/
theorem exists_curves_beside_pentagon (o : ManifoldOrientation (𝓡 2) F) (v₀ : CutVertex n F)
    {w : Fin 5 → CutSystem F n} {A : Set (CurveClass F)} {y : Fin 5 → CurveClass F}
    (hA : A.ncard + 2 = n) (k₀ : (w 0).curves = insert (y 0) (insert (y 2) A))
    (k₁ : (w 1).curves = insert (y 0) (insert (y 3) A))
    (k₂ : (w 2).curves = insert (y 1) (insert (y 3) A))
    (k₃ : (w 3).curves = insert (y 1) (insert (y 4) A))
    (h1 : ∀ j, (y j).intersection (y (j + 1)) = 1) (h0 : ∀ j, (y j).intersection (y (j + 2)) = 0) :
    ∃ (b f : CurveClass F) (S : Fin 4 → CutSystem F n),
      (∀ k, (y k).intersection b = ![0, 0, 0, 1, 1] k) ∧
      (∀ k, (y k).intersection f = ![1, 0, 0, 0, 1] k) ∧ b.intersection f = 1 ∧
      (S 0).curves = insert (y 0) (insert b A) ∧ (S 1).curves = insert (y 1) (insert b A) ∧
      (S 2).curves = insert (y 2) (insert b A) ∧ (S 3).curves = insert (y 2) (insert f A) := by
  have hrep : ∀ (S : CutSystem F n), ∀ a ∈ S.curves, ∃ c : SimpleClosedCurve (𝓡 2) F,
      c.curveClass = a ∧ IsPreconnected c.rangeᶜ := fun S a ha => by
    obtain ⟨u, rfl⟩ := exists_toCutSystem_eq o v₀ S
    obtain ⟨k, hk⟩ := ha
    exact ⟨u.curve k, hk, u.isPreconnected_compl_curve k⟩
  obtain ⟨v, hv⟩ := exists_toCutSystem_eq o v₀ (w 0)
  have hv' : (Set.range fun k => (v.curve k).curveClass) = insert (y 0) (insert (y 2) A) :=
    (congrArg CutSystem.curves hv).trans k₀
  obtain ⟨c₁, hc₁, hn₁⟩ := hrep (w 2) (y 1) (k₂ ▸ .inl rfl)
  obtain ⟨c₃, hc₃, hn₃⟩ := hrep (w 1) (y 3) (k₁ ▸ .inr (.inl rfl))
  obtain ⟨c₄, hc₄, hn₄⟩ := hrep (w 3) (y 4) (k₃ ▸ .inr (.inl rfl))
  obtain ⟨i, hi⟩ := hv'.symm.subset (mem_insert (y 0) _)
  obtain ⟨j, hj⟩ := hv'.symm.subset (mem_insert_of_mem _ (mem_insert (y 2) A))
  obtain ⟨x, d, hx, hd, hp⟩ := exists_minimal o v ![c₁, c₃, c₄] (by
    intro k
    fin_cases k
    exacts [hn₁, hn₃, hn₄])
  -- each curve of the pentagon is in a system with the common ones
  have hyA : ∀ k, ∃ (S : CutSystem F n) (c : CurveClass F),
      S.curves = insert (y k) (insert c A) := by
    intro k
    fin_cases k
    exacts [⟨w 0, y 2, k₀⟩, ⟨w 2, y 3, k₂⟩, ⟨w 0, y 0, k₀.trans (insert_comm _ _ _)⟩,
      ⟨w 1, y 0, k₁.trans (insert_comm _ _ _)⟩, ⟨w 3, y 1, k₃.trans (insert_comm _ _ _)⟩]
  have hyn : ∀ k, y k ∉ A := fun k h => by
    obtain ⟨S, c, hS⟩ := hyA k
    have := S.ncard_curves
    rw [hS, insert_eq_of_mem (mem_insert_of_mem _ h)] at this
    have := ncard_insert_le c A
    omega
  have hy0 : ∀ k, ∀ a ∈ A, (y k).intersection a = 0 := fun k a ha => by
    obtain ⟨S, c, hS⟩ := hyA k
    exact S.intersection_eq_zero (hS ▸ .inl rfl) (hS ▸ .inr (.inr ha)) fun h => hyn k (h ▸ ha)
  have hij : i ≠ j := fun h => by
    have hy : y 0 = y 2 := hi.symm.trans (h ▸ hj)
    have := (w 0).ncard_curves
    rw [k₀, hy, insert_eq_of_mem (mem_insert _ _)] at this
    have := ncard_insert_le (y 2) A
    omega
  -- the curves in the other places
  have hoff : ∀ l, l ≠ i → l ≠ j → (v.curve l).curveClass ∈ A := fun l hli hlj => by
    rcases hv'.subset ⟨l, rfl⟩ with h | h | h
    · exact absurd (v.injective_curveClass o (h.trans hi.symm)) hli
    · exact absurd (v.injective_curveClass o (h.trans hj.symm)) hlj
    · exact h
  have hxA : x.classesPair i j = A := by
    refine subset_antisymm ?_ fun a ha => ?_
    · rintro _ ⟨l, hl, rfl⟩
      exact mem_of_eq_of_mem (hx l) (hoff l hl.1 hl.2)
    · obtain ⟨l, hl⟩ := hv'.symm.subset (mem_insert_of_mem _ (mem_insert_of_mem _ ha))
      exact ⟨l, ⟨fun h => hyn 0 (hi ▸ h ▸ hl ▸ ha), fun h => hyn 2 (hj ▸ h ▸ hl ▸ ha)⟩,
        (hx l).trans hl⟩
  -- the five curves
  set e : Fin 5 → Fin n ⊕ Fin 3 := ![.inl i, .inr 0, .inl j, .inr 1, .inr 2]
  have he : Injective e := by
    intro k l h
    fin_cases k <;> fin_cases l <;> first | rfl | exact absurd h (by simp [e, hij, hij.symm])
  set p : Fin 5 → SimpleClosedCurve (𝓡 2) F := fun k => Sum.elim x.curve d (e k)
  have hcl : ∀ k, (Sum.elim v.curve ![c₁, c₃, c₄] (e k)).curveClass = y k := by
    intro k
    fin_cases k
    exacts [hi, hc₁, hj, hc₃, hc₄]
  have hpcl : ∀ k, (p k).curveClass = y k := by
    intro k
    fin_cases k
    exacts [(hx i).trans hi, (hd 0).trans hc₁, (hx j).trans hj, (hd 1).trans hc₃,
      (hd 2).trans hc₄]
  have hcross : ∀ k l, k ≠ l → (p k).IsTransverse (p l) ∧
      (((p k).range ∩ (p l).range).ncard : ℕ∞) = (y k).intersection (y l) := fun k l hkl => by
    rw [← hcl k, ← hcl l]
    exact hp (he.ne hkl)
  have hm : ∀ k, (p k).MeetsOnce (p (k + 1)) := fun k => by
    obtain ⟨ht, h⟩ := hcross k (k + 1) (by fin_cases k <;> decide)
    rw [h1] at h
    exact ⟨ht, by exact_mod_cast h⟩
  have hdis : ∀ k, Disjoint (p k).range (p (k + 2)).range := fun k => by
    obtain ⟨ht, h⟩ := hcross k (k + 2) (by fin_cases k <;> decide)
    rw [h0] at h
    exact disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o ht)).1
      (by exact_mod_cast h))
  have hU : ∀ k, (p k).range ⊆ x.offPair i j := fun k z hz => mem_offPair.2 fun l hli hlj hzl => by
    obtain ⟨ht, h⟩ := hp (i := e k) (j := .inl l) (by
      fin_cases k <;> simp [e, hli.symm, hlj.symm])
    rw [hcl, Sum.elim_inl, Sum.elim_inl, hy0 k _ (hoff l hli hlj)] at h
    have h' := (ncard_eq_zero (finite_inter_range o ht)).1 (by exact_mod_cast h)
    exact (eq_empty_iff_forall_notMem.1 h') z ⟨hz, hzl⟩
  have hz : ∀ {a c : SimpleClosedCurve (𝓡 2) F}, Disjoint a.range c.range →
      (a.range ∩ c.range).ncard = 0 := fun h => by rw [h.inter_eq, ncard_empty]
  -- the first new curve
  obtain ⟨b, hbU, hb₀, hb₁, hb₂, hb⟩ := exists_beside_chain o isOpen_offPair (hU 0) (hU 1) (hU 2)
    (hm 0) (hm 1).symm (hdis 0) (g := ![p 3, p 4])
    (Fin.forall_fin_two.2 ⟨(hcross 0 3 (by decide)).1, (hcross 0 4 (by decide)).1⟩)
    (Fin.forall_fin_two.2 ⟨(hcross 2 3 (by decide)).1, (hcross 2 4 (by decide)).1⟩)
    (Fin.forall_fin_two.2 ⟨hdis 1, (hdis 4).symm⟩)
  have hb₃ : b.MeetsOnce (p 3) :=
    ⟨(hb 0).1, (hb 0).2.trans (congrArg₂ (· + ·) (hm 2).2 (hz (hdis 3).symm))⟩
  have hb₄ : b.MeetsOnce (p 4) :=
    ⟨(hb 1).1, (hb 1).2.trans (congrArg₂ (· + ·) (hz (hdis 2)) (hm 4).symm.2)⟩
  -- the second new curve
  obtain ⟨f, hfU, hf₁, hf₂, hf₃, hf⟩ := exists_beside_chain o isOpen_offPair (hU 1) (hU 2) (hU 3)
    (hm 1) (hm 2).symm (hdis 1) (g := ![p 0, b, p 4])
    (by
      intro k
      fin_cases k
      exacts [(hcross 1 0 (by decide)).1, SimpleClosedCurve.isTransverse_of_disjoint hb₁,
        (hcross 1 4 (by decide)).1])
    (by
      intro k
      fin_cases k
      exacts [(hcross 3 0 (by decide)).1, hb₃.symm.1, (hcross 3 4 (by decide)).1])
    (by
      intro k
      fin_cases k
      exacts [(hdis 0).symm, hb₂, hdis 2])
  have hf₀ : f.MeetsOnce (p 0) :=
    ⟨(hf 0).1, (hf 0).2.trans (congrArg₂ (· + ·) (hz (hdis 3)) (hm 0).symm.2)⟩
  have hfb : f.MeetsOnce b :=
    ⟨(hf 1).1, (hf 1).2.trans (congrArg₂ (· + ·) hb₃.symm.2 (hz hb₁))⟩
  have hf₄ : f.MeetsOnce (p 4) :=
    ⟨(hf 2).1, (hf 2).2.trans (congrArg₂ (· + ·) (hm 3).2 (hz (hdis 4).symm))⟩
  -- the systems
  obtain ⟨S₀, hS₀⟩ := exists_isPair o x hij (hU 0) hbU hb₀ (hU 1) (hm 0) hb₁ (hU 3) hb₃
  obtain ⟨S₁, hS₁⟩ := exists_isPair o x hij (hU 1) hbU hb₁ (hU 0) (hm 0).symm hb₀ (hU 3) hb₃
  obtain ⟨S₂, hS₂⟩ := exists_isPair o x hij (hU 2) hbU hb₂ (hU 1) (hm 1).symm hb₁ (hU 3) hb₃
  obtain ⟨S₃, hS₃⟩ := exists_isPair o x hij (hU 2) hfU hf₂ (hU 1) (hm 1).symm hf₁ (hU 0) hf₀
  have hone : ∀ {a c : SimpleClosedCurve (𝓡 2) F}, a.MeetsOnce c →
      a.curveClass.intersection c.curveClass = 1 := fun {a c} h => by
    refine intersection_curveClass_eq_one o h.1 h.2 ?_
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_diff_of_odd o isOpen_univ isPreconnected_univ (subset_univ _)
      (subset_univ _) h.1 (by rw [h.2]; exact odd_one)
  refine ⟨b.curveClass, f.curveClass, ![S₀, S₁, S₂, S₃], fun k => ?_, fun k => ?_,
    hone hfb.symm, ?_, ?_, ?_, ?_⟩
  · rw [← hpcl]
    fin_cases k
    exacts [intersection_curveClass_eq_zero hb₀, intersection_curveClass_eq_zero hb₁,
      intersection_curveClass_eq_zero hb₂, hone hb₃.symm, hone hb₄.symm]
  · rw [← hpcl]
    fin_cases k
    exacts [hone hf₀.symm, intersection_curveClass_eq_zero hf₁, intersection_curveClass_eq_zero hf₂,
      intersection_curveClass_eq_zero hf₃, hone hf₄.symm]
  · rw [← hpcl, ← hxA]
    exact hS₀.curves_eq
  · rw [← hpcl, ← hxA]
    exact hS₁.curves_eq
  · rw [← hpcl, ← hxA]
    exact hS₂.curves_eq
  · rw [← hpcl, ← hxA]
    exact hS₃.curves_eq

end CutVertex

end Canon
