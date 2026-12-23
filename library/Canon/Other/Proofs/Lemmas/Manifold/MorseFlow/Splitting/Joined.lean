import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenericPath
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenusStability
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode

/-!
# Middle surfaces joined by flows and stabilisations

Every Morse function has nodes, all joined by edges, and they stay joined along a family of
functions which changes the splittings by at most one stabilisation at each time at which it is not
Morse.

## Main definitions

* `IsMiddleOf f P`: a node to whose lower side a splitting set of `f` is moved;
* `IsSplittingStep f g`: splitting sets differing by flows or one stabilisation;
* `AreSplittingsJoined f g`: all nodes of `f` and `g` are joined.

## Main results

* `IsMorseFunction.exists_isMiddleOf`: every Morse function has a node;
* `areSplittingsJoined_of_family`: families join the nodes of their ends;
* `eqvGen_isEdge_of_forall_isBirthPoint`: so any two nodes are joined once births are steps.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : ClosedOrientedManifold 3}

/-- A splitting set of `f` is moved to the lower side of the node, whose genus is that of the
splittings of `f`. -/
def IsMiddleOf (f : M.carrier → ℝ) (P : SplittingNode M) : Prop :=
  ∃ U, IsSplittingSet f U ∧ IsFlowMovable 3 U P.middle.lowSide ∧
    (P.genus : ℤ) = splittingGenus f

/-- Splitting sets of the two functions are moved into one another by flows, or the first into a
set and the second into a stabilisation of it, with the genus accordingly. -/
def IsSplittingStep (f g : M.carrier → ℝ) : Prop :=
  ∃ U V, IsSplittingSet f U ∧ IsSplittingSet g V ∧
    ((IsFlowMovable 3 U V ∧ splittingGenus g = splittingGenus f) ∨
      ∃ U' V', IsFlowMovable 3 U U' ∧ IsFlowMovable 3 V V' ∧ IsStabilisationSet U' V' ∧
        splittingGenus g = splittingGenus f + 1)

/-- The nodes of `f` are joined to those of `g` by edges in either direction. -/
def AreSplittingsJoined (f g : M.carrier → ℝ) : Prop :=
  ∀ P Q, IsMiddleOf f P → IsMiddleOf g Q → Relation.EqvGen SplittingNode.IsEdge P Q

/-- Every Morse function on a connected manifold has a node. -/
theorem IsMorseFunction.exists_isMiddleOf [ConnectedSpace M.carrier] {f : M.carrier → ℝ}
    (hf : IsMorseFunction (𝓡 3) f) : ∃ P, IsMiddleOf f P := by
  obtain ⟨U, hU⟩ := hf.exists_isSplittingSet
  obtain ⟨H, m, hm, hg⟩ := hU.exists_middleSurface hf
  exact ⟨⟨H, m⟩, U, hU, hm, (SplittingNode.coe_genus _).trans hg⟩

/-- A node is one of some Morse function. -/
theorem SplittingNode.exists_isMiddleOf (P : SplittingNode M) :
    ∃ f, IsMorseFunction (𝓡 3) f ∧ IsMiddleOf f P := by
  obtain ⟨f, hf, hU, hg⟩ := P.middle.exists_isMorseFunction_isSplittingSet
  exact ⟨f, hf, _, hU, .refl, P.coe_genus.trans hg.symm⟩

namespace AreSplittingsJoined

variable {f g k : M.carrier → ℝ}

/-- Being joined is symmetric. -/
theorem symm (h : AreSplittingsJoined f g) : AreSplittingsJoined g f := fun P Q hP hQ =>
  (h Q P hQ hP).symm

/-- Being joined is transitive through a Morse function. -/
theorem trans [ConnectedSpace M.carrier] (h : AreSplittingsJoined f g)
    (hg : IsMorseFunction (𝓡 3) g) (h' : AreSplittingsJoined g k) : AreSplittingsJoined f k :=
  fun P Q hP hQ => by
    obtain ⟨R, hR⟩ := hg.exists_isMiddleOf
    exact (h P R hP hR).trans _ _ _ (h' R Q hR hQ)

/-- Functions differing by one step are joined. -/
theorem of_isSplittingStep (hf : IsMorseFunction (𝓡 3) f) (hg : IsMorseFunction (𝓡 3) g)
    (h : IsSplittingStep f g) : AreSplittingsJoined f g := by
  obtain ⟨U, V, hU, hV, h⟩ := h
  rintro P Q ⟨U₀, hU₀, hP, hPg⟩ ⟨V₀, hV₀, hQ, hQg⟩
  have hPU : IsFlowMovable 3 P.middle.lowSide U :=
    hP.symm.trans (hf.isFlowMovable_of_isSplittingSet hU₀ hU)
  have hVQ : IsFlowMovable 3 V Q.middle.lowSide :=
    (hg.isFlowMovable_of_isSplittingSet hV hV₀).trans hQ
  refine .rel _ _ ?_
  rcases h with ⟨hm, hgen⟩ | ⟨U', V', hUU, hVV, hs, hgen⟩
  · exact .inl ⟨by omega, (hPU.trans hm).trans hVQ⟩
  · obtain ⟨W, hW, hmove⟩ := hs.exists_of_isFlowMovable
      (IsFlowMovable.symm (hPU.trans hUU))
    exact .inr ⟨by omega, W, hW, hmove.symm.trans (hVV.symm.trans hVQ)⟩

/-- The members of a family at two times of a connected set of Morse times are joined. -/
theorem of_path {F : ℝ → M.carrier → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hm : ∀ t ∈ s, IsMorseFunction (𝓡 3) (F t)) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    AreSplittingsJoined (F a) (F b) := by
  obtain ⟨U, hU⟩ := (hm a ha).exists_isSplittingSet
  obtain ⟨V, hV⟩ := (hm b hb).exists_isSplittingSet
  obtain ⟨h₁, h₂⟩ := isFlowMovable_of_isSplittingSet_path hs hF hm ha hb hU hV
  exact of_isSplittingStep (hm a ha) (hm b hb) ⟨U, V, hU, hV, .inl ⟨h₁, h₂.symm⟩⟩

end AreSplittingsJoined

/-- If the members of a family are Morse off a finite set of times, at each of which the family
crosses by one step, the ends are joined. -/
theorem areSplittingsJoined_of_family [ConnectedSpace M.carrier] {F : ℝ → M.carrier → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {B : Set ℝ} (hB : B.Finite)
    {a b : ℝ} (hm : ∀ t ∈ Icc a b, t ∉ B → IsMorseFunction (𝓡 3) (F t))
    (hstep : ∀ c ∈ B, c ∈ Ioo a b → ∀ ε > 0, ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε),
      IsSplittingStep (F s) (F t) ∨ IsSplittingStep (F t) (F s))
    (hab : a ≤ b) (ha : a ∉ B) (hb : b ∉ B) : AreSplittingsJoined (F a) (F b) := by
  induction hn : (B ∩ Icc a b).ncard using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  by_cases he : B ∩ Icc a b = ∅
  · exact .of_path isPreconnected_Icc hF
      (fun t ht => hm t ht fun htB => (he ▸ ⟨htB, ht⟩ : t ∈ (∅ : Set ℝ)))
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  obtain ⟨c, hcB, hc⟩ := nonempty_iff_ne_empty.2 he
  have hca : a < c := lt_of_le_of_ne hc.1 fun e => ha (e ▸ hcB)
  have hcb : c < b := lt_of_le_of_ne hc.2 fun e => hb (e.symm ▸ hcB)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1
    (inter_mem ((hB.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl) (Ioo_mem_nhds hca hcb))
  have hgood : ∀ u ∈ Ioo (c - ε) (c + ε), u ≠ c → u ∉ B ∧ u ∈ Ioo a b := fun u hu hne => by
    have := hεB (show u ∈ Metric.ball c ε by
      rw [Real.ball_eq_Ioo]; exact hu)
    exact ⟨fun h => this.1 ⟨h, hne⟩, this.2⟩
  obtain ⟨s, hs, t, ht, hst⟩ := hstep c hcB ⟨hca, hcb⟩ ε hε
  obtain ⟨hsB, hsI⟩ := hgood s ⟨hs.1, by linarith [hs.2]⟩ hs.2.ne
  obtain ⟨htB, htI⟩ := hgood t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
  have hfin : (B ∩ Icc a b).Finite := hB.inter_of_left _
  have hless : ∀ u v, Icc u v ⊆ Icc a b → c ∉ Icc u v →
      (B ∩ Icc u v).ncard < n := fun u v huv hcuv => hn ▸
    ncard_lt_ncard ⟨inter_subset_inter_right _ huv, fun h => hcuv (h ⟨hcB, hc⟩).2⟩ hfin
  have h₁ : AreSplittingsJoined (F a) (F s) := ih _ (hless a s
    (Icc_subset_Icc le_rfl hsI.2.le) fun h => by linarith [h.2, hs.2])
    (fun u hu => hm u ⟨hu.1, hu.2.trans hsI.2.le⟩)
    (fun u hu huI => hstep u hu ⟨huI.1, huI.2.trans hsI.2⟩) hsI.1.le ha hsB rfl
  have h₂ : AreSplittingsJoined (F t) (F b) := ih _ (hless t b
    (Icc_subset_Icc htI.1.le le_rfl) fun h => by linarith [h.1, ht.1])
    (fun u hu => hm u ⟨htI.1.le.trans hu.1, hu.2⟩)
    (fun u hu huI => hstep u hu ⟨htI.1.trans huI.1, huI.2⟩) htI.2.le htB hb rfl
  have hms := hm s (Ioo_subset_Icc_self hsI) hsB
  have hmt := hm t (Ioo_subset_Icc_self htI) htB
  have h₃ : AreSplittingsJoined (F s) (F t) := hst.elim
    (AreSplittingsJoined.of_isSplittingStep hms hmt)
    fun h => (AreSplittingsJoined.of_isSplittingStep hmt hms h).symm
  exact (h₁.trans hms h₃).trans hmt h₂

/-- If a family crosses each birth by one step, any two nodes of a connected manifold are
joined. -/
theorem eqvGen_isEdge_of_forall_isBirthPoint [ConnectedSpace M.carrier]
    (hbirth : ∀ (F : ℝ → M.carrier → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F) → ∀ (c : ℝ) (z : M.carrier),
      IsBirthPoint 3 F c z → (∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F c) x →
        IsNondegenerateCriticalPoint (𝓡 3) (F c) x) →
      ∀ ε > 0, ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε),
        IsSplittingStep (F s) (F t) ∨ IsSplittingStep (F t) (F s))
    (N N' : SplittingNode M) : Relation.EqvGen SplittingNode.IsEdge N N' := by
  obtain ⟨f, hf, hN⟩ := N.exists_isMiddleOf
  obtain ⟨g, hg, hN'⟩ := N'.exists_isMiddleOf
  obtain ⟨F, hF, h0, h1, T, hT, hTm, hTb⟩ := exists_generic_path hf hg
  have := areSplittingsJoined_of_family hF T.finite_toSet (a := 0) (b := 1)
    (fun t ht htT => hTm t ht htT)
    (fun c hc _ ε hε => by
      obtain ⟨z, hz, hne⟩ := hTb c hc
      exact hbirth F hF c z hz hne ε hε)
    zero_le_one (fun h => (hT h).1.false) fun h => (hT h).2.false
  rw [h0, h1] at this
  exact this N N' hN hN'

end Canon

end
