/-
Presented curves cut at a pair.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Presented

/-!
# Cutting presented curves

A presented curve cut at a pair is the gluing of one curve in the same part of the surface, when
the other pairs still connect it, and otherwise of two curves in complementary parts, which the
pair determines.

## Main definitions

* `StableMappingClass.Recon.IsSplitAt`: two curves presented as the sides of a pair.

## Main results

* `IsPresentedIn.exists_glueNonsep_eq`, `IsPresentedIn.exists_isSplitAt`: the cuts.
* `IsSplitAt.presentedIn`, `IsGluingHomeomorph.exists_isSplitAt_of_labelGlue`: splits and gluings.
* `IsSplitAt.side_eq`: the sides are unique.
-/

open Function Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  {g n g₁ n₁ g₂ n₂ : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

variable (M e) in
/-- The two curves are presented on the sides `V` and `U \ V` of the pair `s(a, b)` of `P`, with
the marks given by `l` and then `a` or `b`. -/
structure IsSplitAt (x₁ : M.space g₁ (n₁ + 1)) (x₂ : M.space g₂ (n₂ + 1))
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (P : Set (Sym2 X)) (m : Fin n → X) (U : Set X) (a b : X)
    (V : Set X) : Prop where
  subset : V ⊆ U
  mem_fst : a ∈ V
  mem_snd : b ∈ U \ V
  pair_mem : s(a, b) ∈ P
  cover : P \ {s(a, b)} ⊆ V.sym2 ∪ (U \ V).sym2
  fst : IsPresentedIn M e x₁ ((P \ {s(a, b)}) ∩ V.sym2)
    (Fin.snoc (fun i => m (l (Sum.inl i))) a) V
  snd : IsPresentedIn M e x₂ ((P \ {s(a, b)}) ∩ (U \ V).sym2)
    (Fin.snoc (fun i => m (l (Sum.inr i))) b) (U \ V)

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- Pairs in the two parts and the pair joining them. -/
theorem eq_inter_sym2 {P P₁ P₂ : Set (Sym2 X)} {V W : Set X} {a b : X} (hd : Disjoint V W)
    (h₁ : P₁ ⊆ V.sym2) (h₂ : P₂ ⊆ W.sym2) (ha : a ∈ V) (hb : b ∈ W)
    (hP : P₁ ∪ P₂ ∪ {s(a, b)} = P) :
    (P \ {s(a, b)}) ∩ V.sym2 = P₁ ∧ (P \ {s(a, b)}) ∩ W.sym2 = P₂ ∧
      P \ {s(a, b)} ⊆ V.sym2 ∪ W.sym2 := by
  subst hP
  have hno : ∀ z : Sym2 X, z ∈ V.sym2 → z ∈ W.sym2 → False := fun z => by
    induction z using Sym2.ind with
    | h u v => exact fun hu hv => disjoint_left.1 hd hu.1 hv.1
  have hab₁ : s(a, b) ∉ V.sym2 := fun h => disjoint_left.1 hd h.2 hb
  have hab₂ : s(a, b) ∉ W.sym2 := fun h => disjoint_left.1 hd ha h.1
  refine ⟨Subset.antisymm ?_ fun z hz => ⟨⟨.inl (.inl hz), ?_⟩, h₁ hz⟩,
    Subset.antisymm ?_ fun z hz => ⟨⟨.inl (.inr hz), ?_⟩, h₂ hz⟩, ?_⟩
  · rintro z ⟨⟨(hz | hz) | hz, hne⟩, hzV⟩
    exacts [hz, (hno z hzV (h₂ hz)).elim, (hne hz).elim]
  · rintro (rfl : z = _)
    exact hab₁ (h₁ hz)
  · rintro z ⟨⟨(hz | hz) | hz, hne⟩, hzW⟩
    exacts [(hno z (h₁ hz) hzW).elim, hz, (hne hz).elim]
  · rintro (rfl : z = _)
    exact hab₂ (h₂ hz)
  · rintro z ⟨(hz | hz) | hz, hne⟩
    exacts [.inl (h₁ hz), .inr (h₂ hz), (hne hz).elim]

namespace IsSplitAt

variable {x₁ : M.space g₁ (n₁ + 1)} {x₂ : M.space g₂ (n₂ + 1)} {l : Fin n₁ ⊕ Fin n₂ ≃ Fin n}
  {P : Set (Sym2 X)} {m : Fin n → X} {U : Set X} {a b : X} {V : Set X}

/-- The other pairs do not cross. -/
theorem mem_iff_mem (h : IsSplitAt M e x₁ x₂ l P m U a b V) {u v : X}
    (hz : s(u, v) ∈ P \ {s(a, b)}) : u ∈ V ↔ v ∈ V := by
  rcases h.cover hz with hz | hz
  · exact iff_of_true hz.1 hz.2
  · exact iff_of_false hz.1.2 hz.2.2

/-- The sides glue to the curve. -/
theorem presentedIn (he : IsGluingHomeomorph M e) (h : IsSplitAt M e x₁ x₂ l P m U a b V)
    (hg : g₁ + g₂ = g) : IsPresentedIn M e (labelGlue M hg l (x₁, x₂)) P m U := by
  refine (he.presentedIn_labelGlue h.fst h.snd disjoint_sdiff_right hg l).congr ?_ (fun j => ?_)
    (union_sdiff_cancel h.subset)
  · rw [Fin.snoc_last, Fin.snoc_last, ← inter_union_distrib_left,
      inter_eq_left.2 h.cover, sdiff_union_self,
      union_eq_left.2 (singleton_subset_iff.2 h.pair_mem)]
  · obtain ⟨t | t, rfl⟩ := l.surjective j <;> simp

/-- The sides exchanged. -/
theorem symm (h : IsSplitAt M e x₁ x₂ l P m U a b V) :
    IsSplitAt M e x₂ x₁ ((Equiv.sumComm _ _).trans l) P m U b a (U \ V) := by
  have hV : U \ (U \ V) = V := sdiff_sdiff_cancel_left h.subset
  refine ⟨sdiff_subset, h.mem_snd, hV.symm ▸ h.mem_fst, Sym2.eq_swap ▸ h.pair_mem, ?_, ?_, ?_⟩
  · rw [hV, Sym2.eq_swap, union_comm]
    exact h.cover
  · rw [Sym2.eq_swap (a := b)]
    exact h.snd
  · rw [hV, Sym2.eq_swap (a := b)]
    exact h.fst

/-- **The sides of a pair are unique.** -/
theorem side_eq (he : IsGluingHomeomorph M e) {g₁' n₁' g₂' n₂' : ℕ}
    {y₁ : M.space g₁' (n₁' + 1)} {y₂ : M.space g₂' (n₂' + 1)}
    {l' : Fin n₁' ⊕ Fin n₂' ≃ Fin n} {W : Set X} (h : IsSplitAt M e x₁ x₂ l P m U a b V)
    (h' : IsSplitAt M e y₁ y₂ l' P m U a b W) : V = W := by
  have hV := h.fst.isOpen
  have hV' := h.snd.isOpen
  have hW := h'.fst.isOpen
  have hW' := h'.snd.isOpen
  -- the points on the same sides in both are all
  have key : ∀ u ∈ U, u ∈ (V ∩ W) ∪ ((U \ V) ∩ (U \ W)) := fun u hu => by
    refine (h.presentedIn he (g := g₁ + g₂) rfl).mem_of_mem ((hV.inter hW).union (hV'.inter hW'))
      ?_ (fun p q hpq => ?_) (h.subset h.mem_fst) (.inl ⟨h.mem_fst, h'.mem_fst⟩) hu
    · convert (hV.inter hW').union (hV'.inter hW) using 1
      ext u
      have := @h.subset u
      have := @h'.subset u
      simp only [mem_sdiff, mem_union, mem_inter_iff]
      tauto
    · have hU := (h.presentedIn he (g := g₁ + g₂) rfl).subset_sym2 hpq
      rcases eq_or_ne s(p, q) s(a, b) with hz | hz
      · rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact iff_of_true (.inl ⟨h.mem_fst, h'.mem_fst⟩) (.inr ⟨h.mem_snd, h'.mem_snd⟩)
        · exact iff_of_true (.inr ⟨h.mem_snd, h'.mem_snd⟩) (.inl ⟨h.mem_fst, h'.mem_fst⟩)
      · have e₁ := h.mem_iff_mem ⟨hpq, hz⟩
        have e₂ := h'.mem_iff_mem ⟨hpq, hz⟩
        simp only [mem_sdiff, mem_union, mem_inter_iff, e₁, e₂, hU.1, hU.2]
  ext u
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · rcases key u (h.subset hu) with hk | hk
    exacts [hk.2, (hk.1.2 hu).elim]
  · rcases key u (h'.subset hu) with hk | hk
    exacts [hk.1, (hk.2.2 hu).elim]

end IsSplitAt

/-- The gluing of two curves splits at the new pair. -/
theorem IsGluingHomeomorph.exists_isSplitAt_of_labelGlue (he : IsGluingHomeomorph M e)
    {x₁ : M.space g₁ (n₁ + 1)} {x₂ : M.space g₂ (n₂ + 1)} {hg : g₁ + g₂ = g}
    {l : Fin n₁ ⊕ Fin n₂ ≃ Fin n} {P : Set (Sym2 X)} {m : Fin n → X} {U : Set X}
    (hx : IsPresentedIn M e (labelGlue M hg l (x₁, x₂)) P m U) :
    ∃ a b V, IsSplitAt M e x₁ x₂ l P m U a b V := by
  obtain ⟨a, b, V, W, P₁, P₂, hd, rfl, hP, h₁, h₂⟩ := he.exists_presentedIn_of_labelGlue hx
  have ha : a ∈ V := by simpa using h₁.mark_mem (Fin.last _)
  have hb : b ∈ W := by simpa using h₂.mark_mem (Fin.last _)
  have hW : (V ∪ W) \ V = W := union_sdiff_cancel_left (disjoint_iff_inter_eq_empty.1 hd).subset
  obtain ⟨e₁, e₂, hc⟩ := eq_inter_sym2 hd h₁.subset_sym2 h₂.subset_sym2 ha hb hP
  refine ⟨a, b, V, subset_union_left, ha, hW.symm ▸ hb, hP ▸ Or.inr rfl, ?_, ?_, ?_⟩
  · rwa [hW]
  · exact h₁.congr e₁.symm (fun _ => rfl) rfl
  · exact h₂.congr (hW.symm ▸ e₂.symm) (fun _ => rfl) hW.symm

namespace IsPresentedIn

variable [RiemannSurface X] {x : M.space g n} {P : Set (Sym2 X)} {m : Fin n → X} {U : Set X}
  {a b : X}

/-- **Cutting at a pair the others connect.** -/
theorem exists_glueNonsep_eq (he : IsGluingHomeomorph M e) (hx : IsPresentedIn M e x P m U)
    (hab : s(a, b) ∈ P)
    (hconn : ∀ V, IsOpen V → IsOpen (U \ V) →
      (∀ u v, s(u, v) ∈ P \ {s(a, b)} → (u ∈ V ↔ v ∈ V)) → a ∈ V → b ∈ V) :
    ∃ g', ∃ h : g' + 1 = g, ∃ w : M.space g' (n + 2),
      IsPresentedIn M e w (P \ {s(a, b)})
        (Fin.snoc (Fin.snoc m a : Fin (n + 1) → X) b) U ∧
      M.glueNonsep (n := n) h w = x := by
  have hx₀ := hx
  obtain ⟨C, hC, i, hi, hio, rfl, rfl, him⟩ := hx
  obtain ⟨z, hz, hzab⟩ := hab
  obtain ⟨a', ha', rfl⟩ := Sym2.mem_map.1 (hzab ▸ Sym2.mem_mk_left a b)
  obtain ⟨b', hb', rfl⟩ := Sym2.mem_map.1 (hzab ▸ Sym2.mem_mk_right (i a') b)
  have hne : a' ≠ b' := fun h => hx₀.ne_of_mem ⟨z, hz, hzab⟩ (congrArg i h)
  obtain rfl := (Sym2.mem_and_mem_iff hne).1 ⟨ha', hb'⟩
  obtain ⟨g', h, C₀, j, hj, hjo, hjb, hjP, hja, hjb', hjm⟩ :=
    exists_gluingMaps_nonseparating C hz fun F hF hFP => by
      have hFab : F a' = F b' := by
        obtain ⟨v, hv, hvb⟩ := hconn (i '' (F ⁻¹' {F a'}))
          (hio.isOpenMap _ ((isOpen_discrete _).preimage hF)) (by
            rw [← image_univ, ← image_sdiff hio.injective]
            exact hio.isOpenMap _ (isOpen_univ.sdiff ((isClosed_discrete _).preimage hF)))
          (fun u v huv => by
            obtain ⟨⟨w, hw, hwuv⟩, hwne⟩ := huv
            obtain ⟨u', hu', rfl⟩ := Sym2.mem_map.1 (hwuv ▸ Sym2.mem_mk_left u v)
            obtain ⟨v', hv', rfl⟩ := Sym2.mem_map.1 (hwuv ▸ Sym2.mem_mk_right (i u') v)
            have := hFP w ⟨hw, fun h => hwne (by
              rw [mem_singleton_iff.1 h] at hwuv
              exact mem_singleton_iff.2 (hwuv.symm.trans (Sym2.map_mk i a' b')))⟩
              u' hu' v' hv'
            simp only [hio.injective.mem_set_image, mem_preimage, mem_singleton_iff, this])
          ⟨a', rfl, rfl⟩
        exact (hio.injective hvb ▸ hv : F b' = F a').symm
      refine constant_of_eq_on_nodePairs C hF fun w hw u hu v hv => ?_
      by_cases hwab : w = s(a', b')
      · subst hwab
        rcases Sym2.mem_iff.1 hu with rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
          simp [hFab]
      · exact hFP w ⟨hw, hwab⟩ u hu v hv
  have hw : IsPresentedIn M e ((e g' (n + 2)).symm (.mk C₀)) (Sym2.map (i ∘ j) '' C₀.nodePairs)
      (Fin.snoc (Fin.snoc m (i a') : Fin (n + 1) → X) (i b')) (range i) := by
    refine ⟨C₀, (e _ _).apply_symm_apply _, i ∘ j, hi.comp hj, hio.comp hjo,
      hjb.2.range_comp i, rfl, fun k => ?_⟩
    induction k using Fin.lastCases with
    | last => simp [hjb']
    | cast k =>
      induction k using Fin.lastCases with
      | last => simp [hja]
      | cast k => simp [hjm, him]
  have hP : Sym2.map i '' C.nodePairs = Sym2.map (i ∘ j) '' C₀.nodePairs ∪ {s(i a', i b')} := by
    rw [hjP, image_union, image_singleton, Sym2.map_mk, ← image_comp, ← Sym2.map_comp]
  refine ⟨g', h, _, hw.congr ?_ (fun _ => rfl) rfl, ?_⟩
  · rw [hP, union_sdiff_right, sdiff_singleton_eq_self]
    exact fun hmem => hw.mark_notMem hmem (Fin.last _) (by simp)
  · refine ((he.presentedIn_glueNonsep hw h).congr ?_ (fun k => ?_) rfl).eq hx₀
    · rw [hP]; simp
    · simp

/-- **Cutting at a pair that separates**, with the labels `l` of the sides. -/
theorem exists_isSplitAt (he : IsGluingHomeomorph M e) (hx : IsPresentedIn M e x P m U)
    (hab : s(a, b) ∈ P) {V : Set X} (hVU : V ⊆ U) (hV : IsOpen V) (hV' : IsOpen (U \ V))
    (ha : a ∈ V) (hb : b ∉ V) (hP : ∀ u v, s(u, v) ∈ P \ {s(a, b)} → (u ∈ V ↔ v ∈ V))
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (hl₁ : ∀ i, m (l (Sum.inl i)) ∈ V)
    (hl₂ : ∀ i, m (l (Sum.inr i)) ∉ V) :
    ∃ g₁ g₂, ∃ hg : g₁ + g₂ = g, ∃ (x₁ : M.space g₁ (n₁ + 1)) (x₂ : M.space g₂ (n₂ + 1)),
      IsSplitAt M e x₁ x₂ l P m U a b V ∧ labelGlue M hg l (x₁, x₂) = x := by
  classical
  have hx' := he.presentedIn_relabel hx (labelPerm l)⁻¹
  obtain ⟨C, -, i, hi, hio, hr, hiP, him₀⟩ := hx'
  have him : ∀ j, i (C.mark j) = m (labelPerm l j) := him₀
  subst hr
  have hxP := hx.subset_sym2
  subst hiP
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ : a ∈ range i ∧ b ∈ range i := hxP hab
  have hab' : s(a', b') ∈ C.nodePairs := by
    obtain ⟨z, hz, hzab⟩ := hab
    exact Sym2.map.injective hio.injective (hzab.trans (Sym2.map_mk i a' b').symm) ▸ hz
  let F : C.carrier → Bool := (i ⁻¹' V)ᶜ.boolIndicator
  have hF : Continuous F := (continuous_boolIndicator_iff_isClopen _).2
    ⟨(hV.preimage hio.continuous).isClosed_compl, by
      convert hV'.preimage hio.continuous using 1
      ext y
      simp⟩
  have hFv : ∀ u, F u = false ↔ i u ∈ V := fun u => by
    rw [← Set.notMem_iff_boolIndicator, mem_compl_iff, not_not, mem_preimage]
  have hFt : ∀ u, F u = true ↔ i u ∉ V := fun u => by
    rw [← Set.mem_iff_boolIndicator, mem_compl_iff, mem_preimage]
  let ns : Bool → ℕ := fun v => cond v n₂ n₁
  obtain ⟨gs, hgs, Cs, k, hk, hkP, hkl, hkm⟩ := exists_gluingMaps_of_separated C hab' F hF
    (fun z hz u hu v hv => by
      rcases eq_or_ne u v with rfl | huv
      · rfl
      obtain rfl := (Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩
      have := hP (i u) (i v) ⟨⟨_, hz.1, rfl⟩, fun h => hz.2
        (mem_singleton_iff.2 (Sym2.map.injective hio.injective h))⟩
      by_cases huV : i u ∈ V
      · rw [(hFv u).2 huV, (hFv v).2 (this.1 huV)]
      · rw [(hFt u).2 huV, (hFt v).2 fun h => huV (this.2 h)])
    (fun v => by cases v; exacts [(hFv a').2 ha, (hFt b').2 hb])
    (ns := ns) (card_labels l) fun j => by
      obtain ⟨t | t, rfl⟩ := (finSumFinEquiv.trans (finCongr (card_labels l))).surjective j
      · refine ((hFv _).2 ?_).trans (by simp [sepLeg, ns])
        rw [him]
        simpa [labelPerm] using hl₁ t
      · refine ((hFt _).2 ?_).trans (by simp [sepLeg, ns])
        rw [him]
        simpa [labelPerm] using hl₂ t
  have hrange : range (i ∘ k false) = V ∧ range (i ∘ k true) = range i \ V := by
    refine ⟨?_, ?_⟩ <;> rw [range_comp, (hk _).2.2] <;> ext u
    · exact ⟨fun ⟨u', hu, hu'⟩ => hu' ▸ (hFv u').1 hu,
        fun hu => (hVU hu).elim fun u' h => ⟨u', (hFv u').2 (h.symm ▸ hu), h⟩⟩
    · exact ⟨fun ⟨u', hu, hu'⟩ => hu' ▸ ⟨mem_range_self u', (hFt u').1 hu⟩,
        fun ⟨⟨u', h⟩, hu⟩ => ⟨u', (hFt u').2 (h.symm ▸ hu), h⟩⟩
  have h₁ : IsPresentedIn M e ((e (gs false) (n₁ + 1)).symm (.mk (Cs false)))
      (Sym2.map (i ∘ k false) '' (Cs false).nodePairs)
      (Fin.snoc (fun t => m (l (Sum.inl t))) (i a')) V :=
    ⟨Cs false, (e _ _).apply_symm_apply _, _, hi.comp (hk _).1, hio.comp (hk _).2.1, hrange.1, rfl,
      fun t => by
        induction t using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          exact congrArg i (hkl false)
        | cast t =>
          rw [Fin.snoc_castSucc]
          have hj : sepLeg ns (card_labels l)
              (finCongr (card_labels l) (finSumFinEquiv (Sum.inl t))) =
                ⟨false, t.castSucc⟩ := by simp [sepLeg, ns]
          refine (congrArg i ((hkm _).trans (congrArg
            (fun p : Σ v, Fin (ns v + 1) => k p.1 ((Cs p.1).mark p.2)) hj)).symm).trans ?_
          rw [him]
          simp [labelPerm]⟩
  have h₂ : IsPresentedIn M e ((e (gs true) (n₂ + 1)).symm (.mk (Cs true)))
      (Sym2.map (i ∘ k true) '' (Cs true).nodePairs)
      (Fin.snoc (fun t => m (l (Sum.inr t))) (i b')) (range i \ V) :=
    ⟨Cs true, (e _ _).apply_symm_apply _, _, hi.comp (hk _).1, hio.comp (hk _).2.1, hrange.2, rfl,
      fun t => by
        induction t using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          exact congrArg i (hkl true)
        | cast t =>
          rw [Fin.snoc_castSucc]
          have hj : sepLeg ns (card_labels l)
              (finCongr (card_labels l) (finSumFinEquiv (Sum.inr t))) =
                ⟨true, t.castSucc⟩ := by simp [sepLeg, ns]
          refine (congrArg i ((hkm _).trans (congrArg
            (fun p : Σ v, Fin (ns v + 1) => k p.1 ((Cs p.1).mark p.2)) hj)).symm).trans ?_
          rw [him]
          simp [labelPerm]⟩
  have hPu : Sym2.map (i ∘ k false) '' (Cs false).nodePairs ∪
      Sym2.map (i ∘ k true) '' (Cs true).nodePairs ∪ {s(i a', i b')} =
        Sym2.map i '' C.nodePairs := by
    rw [hkP, image_union, image_iUnion, image_singleton, Sym2.map_mk]
    congr 1
    ext z
    simp [Bool.exists_bool, Sym2.map_map]
  obtain ⟨e₁, e₂, hc⟩ := eq_inter_sym2 disjoint_sdiff_right h₁.subset_sym2 h₂.subset_sym2 ha
    ⟨mem_range_self b', hb⟩ hPu
  have hs : IsSplitAt M e _ _ l (Sym2.map i '' C.nodePairs) m (range i) (i a') (i b') V :=
    ⟨hVU, ha, ⟨mem_range_self b', hb⟩, hab, hc, h₁.congr e₁.symm (fun _ => rfl) rfl,
      h₂.congr e₂.symm (fun _ => rfl) rfl⟩
  exact ⟨_, _, hgs, _, _, hs, (hs.presentedIn he hgs).eq hx⟩

end IsPresentedIn

end StableMappingClass.Recon
