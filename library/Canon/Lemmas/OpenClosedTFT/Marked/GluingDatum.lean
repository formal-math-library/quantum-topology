/-
The datum of a gluing of open-closed cobordisms.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.ExistsDatum
import Canon.Lemmas.OpenClosedTFT.Marked.GluingParts

/-!
# The datum of a gluing

If two cobordisms with a common end have data, then a contraction of the disjoint union of the
data along the pieces of the common end is a datum of their gluing: the components merge along
the pieces, the free arcs concatenate, and the Euler characteristics add, less one for every
interval of the common end.

## Main results

* `OpenClosedTFT.MarkedSurface.hasDatum_of_isGluing`: the datum of a gluing.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

/-- A sum over a set of a disjoint union is the sum over its two parts. -/
theorem finsum_mem_sum_type {A B M : Type*} [Finite A] [Finite B] [AddCommMonoid M] (f : A ⊕ B → M)
    (s : Set (A ⊕ B)) : ∑ᶠ x ∈ s, f x =
      ∑ᶠ x ∈ Sum.inl ⁻¹' s, f (Sum.inl x) + ∑ᶠ x ∈ Sum.inr ⁻¹' s, f (Sum.inr x) := by
  conv_lhs => rw [show s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) from
    Set.ext fun x => by cases x <;> simp]
  rw [finsum_mem_union (disjoint_left.2 (by rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩; simp at hy))
      (toFinite _) (toFinite _), finsum_mem_image Sum.inl_injective.injOn,
    finsum_mem_image Sum.inr_injective.injOn]

namespace OpenClosedTFT

/-- The label of a window among the components of an arc system is the window. -/
theorem BoundaryArcs.arcLabel_window {F I : Type*} [TopologicalSpace F] (A : BoundaryArcs F I)
    (w : A.Window) : A.arcLabel w.1 = Sum.inr w := by
  rw [BoundaryArcs.arcLabel, Equiv.trans_apply, ← A.componentsEquiv_inr, Equiv.symm_apply_apply]
  rfl

variable {X Y Z : CompactOrientedCurve} {γX αX γY αY γZ αZ : Type}
  {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z} {V : OpenClosedBordism X Z}
  {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
  {P : CurvePieces X.orientation γX αX} {Q : CurvePieces Y.orientation γY αY}
  {R : CurvePieces (-Z.orientation) γZ αZ}
  {d₁ : SurfaceDatum.{0, 0, 0} (γX ⊕ γY) (αX ⊕ αY)}
  {d₂ : SurfaceDatum.{0, 0, 0} (γY ⊕ γZ) (αY ⊕ αZ)}
  {e : SurfaceDatum.{0, 0, 0} (γX ⊕ γZ) (αX ⊕ αZ)}

open SurfaceDatum (middleSwap cycleCount)

/-- **The datum of a gluing**: a contraction, along the pieces of the common end, of the data of
two cobordisms is a datum of their gluing. -/
theorem MarkedSurface.hasDatum_of_isGluing [Finite γX] [Finite γY] [Finite γZ] [Finite αX]
    [Finite αY] [Finite αZ]
    (h : OpenClosedBordism.IsGluing W₁ W₂ V j₁ j₂)
    (h₁ : (MarkedSurface.ofBordism W₁ P Q.reverse).HasDatum d₁)
    (h₂ : (MarkedSurface.ofBordism W₂ Q R).HasDatum d₂)
    (he : (d₁.disjointUnion d₂).IsContraction e (middleSwap γX γY γZ) (middleSwap αX αY αZ)
      (Sum.map Sum.inl Sum.inr) (Sum.map Sum.inl Sum.inr)) :
    (MarkedSurface.ofBordism V P R).HasDatum e := by
  obtain ⟨e₁, A₁, hs₁, hf₁, hσ₁, hc₁, ha₁, hp₁⟩ := h₁
  obtain ⟨e₂, A₂, hs₂, hf₂, hσ₂, hc₂, ha₂, hp₂⟩ := h₂
  obtain ⟨Ψ, hΨs, hΨ, hl, hr⟩ := exists_components h e₁ hc₁ ha₁ e₂ hc₂ ha₂
  obtain ⟨-, -, -, hia, -, hra, hret, q, hq, hqc, hqa, hqq, hqp⟩ := he
  set g := middleSwap αX αY αZ with hg
  let ia : αX ⊕ αZ → (αX ⊕ αY) ⊕ (αY ⊕ αZ) := Sum.map Sum.inl Sum.inr
  -- the components
  let Φ : e.Comp ≃ ConnectedComponents V.carrier :=
    Equiv.ofBijective (fun p => Ψ (surjInv hq p))
      ⟨fun p p' hpp => (surjInv_eq hq p).symm.trans
        (((hqq _ _).2 ((hΨ _ _).1 hpp)).trans (surjInv_eq hq p')),
      fun v => by
        obtain ⟨x, rfl⟩ := hΨs v
        exact ⟨q x, (hΨ _ _).2 ((hqq _ _).1 (surjInv_eq hq _))⟩⟩
  have hΦ : ∀ x, Φ (q x) = Ψ x := fun x => (hΨ _ _).2 ((hqq _ _).1 (surjInv_eq hq _))
  have hmk₁ : ∀ w, ConnectedComponents.mk (j₁ w) =
      Φ (q (Sum.inl (e₁.symm (ConnectedComponents.mk w)))) := fun w =>
    ((hΦ (Sum.inl _)).trans (hl w)).symm
  have hmk₂ : ∀ w, ConnectedComponents.mk (j₂ w) =
      Φ (q (Sum.inr (e₂.symm (ConnectedComponents.mk w)))) := fun w =>
    ((hΦ (Sum.inr _)).trans (hr w)).symm
  -- the free boundary
  have := (MarkedSurface.ofBordism W₁ P Q.reverse).finite_connectedComponents_free
  have := (MarkedSurface.ofBordism W₂ Q R).finite_connectedComponents_free
  have : CompactSpace (MarkedSurface.ofBordism W₁ P Q.reverse).free :=
    MarkedSurface.compactSpace_free_ofBordism W₁ P Q.reverse
  have : CompactSpace (MarkedSurface.ofBordism W₂ Q R).free :=
    MarkedSurface.compactSpace_free_ofBordism W₂ Q R
  have : Finite (ConnectedComponents ((MarkedSurface.ofBordism W₁ P Q.reverse).free ⊕
      (MarkedSurface.ofBordism W₂ Q R).free)) :=
    Finite.of_equiv _ (ConnectedComponents.equivSum _ _).symm
  have hG := isGlued_gluedFree h hs₁ hf₁ hs₂ hf₂
  set A := A₁.sum A₂ with hA
  have hsucc : A.succ = (d₁.disjointUnion d₂).succ := by
    rw [hA, BoundaryArcs.sum_succ, hσ₁, hσ₂]; rfl
  let σ : range ia ≃ αX ⊕ αZ := (Equiv.ofInjective ia hia).symm
  let B := hG.boundaryArcs.map (Homeomorph.refl _) σ
  have hhomeo : ∀ c : ConnectedComponents (MarkedSurface.ofBordism V P R).free,
      (Homeomorph.refl _).connectedComponentsEquiv c = c := fun c => by
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c
    exact Homeomorph.connectedComponentsEquiv_mk _ _
  have hBs : B.succ = e.succ := by
    have hψ : (A.succ * g).IsFirstReturn (range ia) (σ.symm.permCongr e.succ) := by
      rintro ⟨_, b, rfl⟩
      obtain ⟨k, hk, hk', hmin⟩ := hret b
      refine ⟨k, hk, ?_, fun j hj hjk => ?_⟩
      · rw [hsucc, hk']
        simp [σ, ia, Equiv.permCongr_apply]
      · rw [hsucc]
        exact hmin j hj hjk
    have hψ' := hψ.eq_returnPerm
    rw [BoundaryArcs.map_succ, hG.glue_succ]
    ext b
    refine (congrArg σ (congrFun hψ' (σ.symm b))).symm.trans ?_
    show σ (σ.symm (e.succ (σ (σ.symm b)))) = e.succ b
    rw [σ.apply_symm_apply, σ.apply_symm_apply]
  refine ⟨Φ, B, ?_, ?_, hBs, ?_, ?_, fun p => ?_⟩
  · rintro (a | a)
    · exact ((congrArg j₁ ((hs₁ (Sum.inl a)).trans (intervalEnd_ofBordism_inl _ _ _ a 0))).trans
        (h.2.1 _)).trans (intervalEnd_ofBordism_inl V P R a 0).symm
    · exact ((congrArg j₂ ((hs₂ (Sum.inr a)).trans (intervalEnd_ofBordism_inr _ _ _ a 0))).trans
        (h.2.2 _)).trans (intervalEnd_ofBordism_inr V P R a 0).symm
  · rintro (a | a)
    · exact ((congrArg j₁ ((hf₁ (Sum.inl a)).trans (intervalEnd_ofBordism_inl _ _ _ a 1))).trans
        (h.2.1 _)).trans (intervalEnd_ofBordism_inl V P R a 1).symm
    · exact ((congrArg j₂ ((hf₂ (Sum.inr a)).trans (intervalEnd_ofBordism_inr _ _ _ a 1))).trans
        (h.2.2 _)).trans (intervalEnd_ofBordism_inr V P R a 1).symm
  · rintro (c | c) z
    · rw [← hqc, circleEnd_ofBordism_inl]
      refine (congrArg ConnectedComponents.mk (h.2.1 _).symm).trans ((hmk₁ _).trans ?_)
      refine congrArg (fun x => Φ (q (Sum.inl x))) (e₁.symm_apply_eq.2 ?_)
      rw [← circleEnd_ofBordism_inl W₁ P Q.reverse c z]
      exact hc₁ (Sum.inl c) z
    · rw [← hqc, circleEnd_ofBordism_inr]
      refine (congrArg ConnectedComponents.mk (h.2.2 _).symm).trans ((hmk₂ _).trans ?_)
      refine congrArg (fun x => Φ (q (Sum.inr x))) (e₂.symm_apply_eq.2 ?_)
      rw [← circleEnd_ofBordism_inr W₂ Q R c z]
      exact hc₂ (Sum.inr c) z
  · rintro (a | a) s
    · rw [← hqa, intervalEnd_ofBordism_inl]
      refine (congrArg ConnectedComponents.mk (h.2.1 _).symm).trans ((hmk₁ _).trans ?_)
      refine congrArg (fun x => Φ (q (Sum.inl x))) (e₁.symm_apply_eq.2 ?_)
      rw [← intervalEnd_ofBordism_inl W₁ P Q.reverse a s]
      exact ha₁ (Sum.inl a) s
    · rw [← hqa, intervalEnd_ofBordism_inr]
      refine (congrArg ConnectedComponents.mk (h.2.2 _).symm).trans ((hmk₂ _).trans ?_)
      refine congrArg (fun x => Φ (q (Sum.inr x))) (e₂.symm_apply_eq.2 ?_)
      rw [← intervalEnd_ofBordism_inr W₂ Q R a s]
      exact ha₂ (Sum.inr a) s
  obtain ⟨hwin, hchi⟩ := hqp p
  refine ⟨?_, ?_⟩
  · -- the windows
    rw [hwin, ← hsucc]
    set f₁ : A₁.Window → d₁.Comp := fun w =>
      e₁.symm (Continuous.connectedComponentsMap continuous_subtype_val w.1)
    set f₂ : A₂.Window → d₂.Comp := fun w =>
      e₂.symm (Continuous.connectedComponentsMap continuous_subtype_val w.1)
    let E : (A₁.Window ⊕ A₂.Window) ⊕ (A.succ * g).InnerCycle (range ia) ≃ B.Window :=
      ((BoundaryArcs.sumWindowEquiv A₁ A₂).symm.sumCongr (Equiv.refl _)).trans
        (hG.windowEquiv.trans (hG.boundaryArcs.windowCongr B (Homeomorph.refl _) σ fun i =>
          (congrArg (fun t => hG.boundaryArcs.finish t) (σ.symm_apply_apply i)).symm))
    let compOf : (A₁.Window ⊕ A₂.Window) ⊕ (A.succ * g).InnerCycle (range ia) → e.Comp :=
      Sum.elim (Sum.elim (fun w => q (Sum.inl (f₁ w))) fun w => q (Sum.inr (f₂ w)))
        fun c => q ((d₁.disjointUnion d₂).intv c.1.out)
    have hkey : ∀ k,
        Continuous.connectedComponentsMap continuous_subtype_val (E k).1 = Φ (compOf k) := by
      intro k
      show Continuous.connectedComponentsMap continuous_subtype_val
        ((Homeomorph.refl _).connectedComponentsEquiv (hG.componentsEquiv (Sum.inr _))) = _
      rw [hhomeo]
      rcases k with (w | w) | c
      · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe w.1
        have hw : ((BoundaryArcs.sumWindowEquiv A₁ A₂).symm (Sum.inl w)).1 =
            ConnectedComponents.mk (Sum.inl x) := by
          refine ((ConnectedComponents.equivSum _ _).symm_apply_eq).2 ?_
          simp [hx]
          rfl
        have hlab : A.gluedLabel g (range ia) (ConnectedComponents.mk (Sum.inl x)) =
            Sum.inr (Sum.inl ((BoundaryArcs.sumWindowEquiv A₁ A₂).symm (Sum.inl w))) := by
          rw [BoundaryArcs.gluedLabel, ← hw, BoundaryArcs.arcLabel_window]
          rfl
        show Continuous.connectedComponentsMap continuous_subtype_val (hG.componentsEquiv
          (Sum.inr (Sum.inl ((BoundaryArcs.sumWindowEquiv A₁ A₂).symm (Sum.inl w))))) = _
        rw [← hlab, hG.componentsEquiv_gluedLabel]
        show ConnectedComponents.mk (j₁ x.1) =
          Φ (q (Sum.inl (e₁.symm (Continuous.connectedComponentsMap continuous_subtype_val w.1))))
        exact (hmk₁ x.1).trans (congrArg (fun t => Φ (q (Sum.inl (e₁.symm t))))
          (congrArg (Continuous.connectedComponentsMap continuous_subtype_val) hx))
      · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe w.1
        have hw : ((BoundaryArcs.sumWindowEquiv A₁ A₂).symm (Sum.inr w)).1 =
            ConnectedComponents.mk (Sum.inr x) := by
          refine ((ConnectedComponents.equivSum _ _).symm_apply_eq).2 ?_
          simp [hx]
          rfl
        have hlab : A.gluedLabel g (range ia) (ConnectedComponents.mk (Sum.inr x)) =
            Sum.inr (Sum.inl ((BoundaryArcs.sumWindowEquiv A₁ A₂).symm (Sum.inr w))) := by
          rw [BoundaryArcs.gluedLabel, ← hw, BoundaryArcs.arcLabel_window]
          rfl
        show Continuous.connectedComponentsMap continuous_subtype_val (hG.componentsEquiv
          (Sum.inr (Sum.inl ((BoundaryArcs.sumWindowEquiv A₁ A₂).symm (Sum.inr w))))) = _
        rw [← hlab, hG.componentsEquiv_gluedLabel]
        show ConnectedComponents.mk (j₂ x.1) =
          Φ (q (Sum.inr (e₂.symm (Continuous.connectedComponentsMap continuous_subtype_val w.1))))
        exact (hmk₂ x.1).trans (congrArg (fun t => Φ (q (Sum.inr (e₂.symm t))))
          (congrArg (Continuous.connectedComponentsMap continuous_subtype_val) hx))
      · have hno : ¬ ∃ n, ((A.succ * g) ^ n) c.1.out ∈ range ia := fun ⟨n, hn⟩ => c.2 _ hn
          ((Quotient.sound (Equiv.Perm.sameCycle_pow_left.2 (.refl _ c.1.out))).trans c.1.out_eq)
        have hlab : A.gluedLabel g (range ia) (ConnectedComponents.mk (A.start c.1.out)) =
            Sum.inr (Sum.inr c) := by
          rw [BoundaryArcs.gluedLabel_mk_start, Equiv.Perm.arrival, dif_neg hno]
          exact congrArg (fun t => Sum.inr (Sum.inr t)) (Subtype.ext c.1.out_eq)
        show Continuous.connectedComponentsMap continuous_subtype_val
          (hG.componentsEquiv (Sum.inr (Sum.inr c))) = Φ (q ((d₁.disjointUnion d₂).intv c.1.out))
        rw [← hlab, hG.componentsEquiv_gluedLabel]
        rcases c.1.out with a | a
        · refine (hmk₁ _).trans (congrArg (fun x => Φ (q (Sum.inl x))) ?_)
          exact e₁.symm_apply_eq.2
            ((congrArg ConnectedComponents.mk (hs₁ a)).trans (ha₁ a _))
        · refine (hmk₂ _).trans (congrArg (fun x => Φ (q (Sum.inr x))) ?_)
          exact e₂.symm_apply_eq.2
            ((congrArg ConnectedComponents.mk (hs₂ a)).trans (ha₂ a _))
    have : Finite A₁.Window := A₁.finite_window
    have : Finite A₂.Window := A₂.finite_window
    have : Finite ((A.succ * g).InnerCycle (range ia)) := Subtype.finite
    have hcard : Nat.card {w : B.Window //
          Continuous.connectedComponentsMap continuous_subtype_val w.1 = Φ p} =
        Nat.card {k // compOf k = p} :=
      Nat.card_congr (E.subtypeEquiv fun k => by rw [hkey]; exact Φ.injective.eq_iff.symm).symm
    refine Eq.trans ?_ hcard.symm
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
      refine (finsum_mem_sum_type (A := d₁.Comp) (B := d₂.Comp) (Sum.elim d₁.windows d₂.windows)
        (q ⁻¹' {p})).trans ?_
      refine congrArg₂ (· + ·) ?_ ?_
      · refine (Eq.trans ?_ (Nat.card_subtype_mem_eq_finsum f₁ {x | q (Sum.inl x) = p}).symm)
        exact finsum_mem_congr rfl fun x _ => (hp₁ x).1.trans
          (Nat.card_congr (Equiv.subtypeEquivRight fun w => e₁.symm_apply_eq.symm))
      · refine (Eq.trans ?_ (Nat.card_subtype_mem_eq_finsum f₂ {x | q (Sum.inr x) = p}).symm)
        exact finsum_mem_congr rfl fun x _ => (hp₂ x).1.trans
          (Nat.card_congr (Equiv.subtypeEquivRight fun w => e₂.symm_apply_eq.symm))
    · have hinv : ∀ x, (A.succ * g) x ∈ {a | q ((d₁.disjointUnion d₂).intv a) = p} ↔
          x ∈ {a | q ((d₁.disjointUnion d₂).intv a) = p} := fun x => by
        simp only [mem_ofPred_eq, Equiv.Perm.mul_apply, hsucc,
          (d₁.disjointUnion d₂).intv_succ]
        rw [show q ((d₁.disjointUnion d₂).intv (g x)) = q ((d₁.disjointUnion d₂).intv x) from
          ((hqq _ _).2 (.rel _ _ (Or.inr ⟨x, rfl, rfl⟩))).symm]
      set ρ := A.succ * g with hρ
      set T := {a | q ((d₁.disjointUnion d₂).intv a) = p ∧ ∀ b, ρ.SameCycle a b → g b ≠ b} with hT
      have hout : ∀ c : ρ.InnerCycle (range ia), q ((d₁.disjointUnion d₂).intv c.1.out) = p →
          c.1 ∈ Quotient.mk (Equiv.Perm.SameCycle.setoid ρ) '' T := fun c hc =>
        ⟨c.1.out, ⟨hc, fun b hb hgb =>
          c.2 b (hra.symm ▸ hgb) ((Quotient.sound hb.symm).trans c.1.out_eq)⟩, c.1.out_eq⟩
      let ψ : {c : ρ.InnerCycle (range ia) // q ((d₁.disjointUnion d₂).intv c.1.out) = p} →
          ↥(Quotient.mk (Equiv.Perm.SameCycle.setoid ρ) '' T) :=
        fun c => ⟨c.1.1, hout c.1 c.2⟩
      have hψ : Bijective ψ := by
        refine ⟨fun c c' hcc => Subtype.ext (Subtype.ext (congrArg Subtype.val hcc :)), ?_⟩
        rintro ⟨_, x, ⟨hx, hav⟩, rfl⟩
        let c : ρ.InnerCycle (range ia) := ⟨Quotient.mk _ x, fun t ht htx =>
          hav t (Quotient.exact htx.symm) (hra ▸ ht : t ∈ {a | g a = a})⟩
        refine ⟨⟨c, ?_⟩, rfl⟩
        have hs : ρ.SameCycle c.1.out x := Quotient.exact c.1.out_eq
        exact (SurfaceDatum.mem_of_sameCycle hinv hs).2 hx
      rw [cycleCount, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr (Equiv.ofBijective ψ hψ)).symm
  · -- the Euler characteristic
    have : Finite (ConnectedComponents V.carrier) := Finite.of_equiv _ Φ
    have hZ : IsClopen ((MarkedSurface.ofBordism V P R).component (Φ p)) :=
      ConnectedComponents.isClopen_preimage_mk {Φ p}
    obtain ⟨⟨c₁, c₂, hd₁, hd₂, hsg⟩, -, -⟩ := h
    have hem₁ : Topology.IsOpenEmbedding c₁ :=
      hd₁.1.isLocalHomeomorph.isOpenEmbedding_of_injective hd₁.2.1
    have hem₂ : Topology.IsOpenEmbedding c₂ :=
      hd₂.1.isLocalHomeomorph.isOpenEmbedding_of_injective hd₂.2.1
    have hadd := AlgebraicTopology.eulerCharacteristic_clopen_add_of_collars
      Manifold.quarterPlane Manifold.quarterPlane (𝓡∂ 1) hem₁ hem₂ hsg.1.1 hsg.1.2 hsg.2.1.1
      hsg.2.1.2 hsg.2.2.1.1 hsg.2.2.1.2 hZ
    set S₁ := {x : d₁.Comp | q (Sum.inl x) = p}
    set S₂ := {x : d₂.Comp | q (Sum.inr x) = p}
    have hpre₁ : j₁ ⁻¹' (MarkedSurface.ofBordism V P R).component (Φ p) =
        ConnectedComponents.mk ⁻¹' (e₁ '' S₁) := by
      ext w
      show ConnectedComponents.mk (j₁ w) = Φ p ↔ ConnectedComponents.mk w ∈ e₁ '' S₁
      rw [hmk₁, Φ.injective.eq_iff, e₁.image_eq_preimage_symm]
      rfl
    have hpre₂ : j₂ ⁻¹' (MarkedSurface.ofBordism V P R).component (Φ p) =
        ConnectedComponents.mk ⁻¹' (e₂ '' S₂) := by
      ext w
      show ConnectedComponents.mk (j₂ w) = Φ p ↔ ConnectedComponents.mk w ∈ e₂ '' S₂
      rw [hmk₂, Φ.injective.eq_iff, e₂.image_eq_preimage_symm]
      rfl
    have hsum : ∑ᶠ x ∈ q ⁻¹' {p}, (d₁.disjointUnion d₂).eulerChar x =
        ∑ᶠ x ∈ S₁, d₁.eulerChar x + ∑ᶠ x ∈ S₂, d₂.eulerChar x := by
      refine (finsum_mem_sum_type (A := d₁.Comp) (B := d₂.Comp)
        (d₁.disjointUnion d₂).eulerChar (q ⁻¹' {p})).trans (congrArg₂ (· + ·) ?_ ?_)
      · exact finsum_mem_congr rfl fun x _ => SurfaceDatum.eulerChar_disjointUnion_inl d₁ d₂ x
      · exact finsum_mem_congr rfl fun x _ => SurfaceDatum.eulerChar_disjointUnion_inr d₁ d₂ x
    have hχ₁ : AlgebraicTopology.eulerCharacteristic
        ↥(j₁ ⁻¹' (MarkedSurface.ofBordism V P R).component (Φ p)) = ∑ᶠ x ∈ S₁, d₁.eulerChar x :=
      (congrArg (fun t : Set W₁.carrier => AlgebraicTopology.eulerCharacteristic ↥t) hpre₁).trans
        ((AlgebraicTopology.eulerCharacteristic_preimage_mk_image Manifold.quarterPlane e₁ S₁).trans
          (finsum_mem_congr rfl fun x _ => (hp₁ x).2))
    have hχ₂ : AlgebraicTopology.eulerCharacteristic
        ↥(j₂ ⁻¹' (MarkedSurface.ofBordism V P R).component (Φ p)) = ∑ᶠ x ∈ S₂, d₂.eulerChar x :=
      (congrArg (fun t : Set W₂.carrier => AlgebraicTopology.eulerCharacteristic ↥t) hpre₂).trans
        ((AlgebraicTopology.eulerCharacteristic_preimage_mk_image Manifold.quarterPlane e₂ S₂).trans
          (finsum_mem_congr rfl fun x _ => (hp₂ x).2))
    -- the glued face: the circles and intervals of the common end in the component
    let κI := {a : αY // q (Sum.inl (d₁.intv (Sum.inr a))) = p}
    let κC := {c : γY // q (Sum.inl (d₁.circ (Sum.inr c))) = p}
    let : TopologicalSpace κI := ⊥
    have : DiscreteTopology κI := ⟨rfl⟩
    let : TopologicalSpace κC := ⊥
    have : DiscreteTopology κC := ⟨rfl⟩
    cases nonempty_fintype κI
    cases nonempty_fintype κC
    set face := {y : Y.carrier | j₁ (c₁ (Manifold.halfLineMk 0, y)) ∈
      (MarkedSurface.ofBordism V P R).component (Φ p)}
    have hfaceI : ∀ a s, Q.interval a s ∈ face ↔ q (Sum.inl (d₁.intv (Sum.inr a))) = p := by
      intro a s
      show ConnectedComponents.mk (j₁ (c₁ (Manifold.halfLineMk 0, Q.interval a s))) = Φ p ↔ _
      rw [hd₁.2.2]
      rw [hmk₁, Φ.injective.eq_iff,
        show e₁.symm (ConnectedComponents.mk (W₁.outEnd (Q.interval a s))) =
          d₁.intv (Sum.inr a) from by
          rw [Equiv.symm_apply_eq, ← ha₁ (Sum.inr a) (BordismB.intervalFlip s),
            intervalEnd_ofBordism_inr]
          exact congrArg (fun t => ConnectedComponents.mk (W₁.outEnd (Q.interval a t)))
            (Subtype.ext (by simp [BordismB.coe_intervalFlip]))]
    have hfaceC : ∀ c z, Q.circle c z ∈ face ↔ q (Sum.inl (d₁.circ (Sum.inr c))) = p := by
      intro c z
      show ConnectedComponents.mk (j₁ (c₁ (Manifold.halfLineMk 0, Q.circle c z))) = Φ p ↔ _
      rw [hd₁.2.2]
      rw [hmk₁, Φ.injective.eq_iff,
        show e₁.symm (ConnectedComponents.mk (W₁.outEnd (Q.circle c z))) =
          d₁.circ (Sum.inr c) from by
          rw [Equiv.symm_apply_eq, ← hc₁ (Sum.inr c) (circleFlip z), circleEnd_ofBordism_inr]
          exact congrArg (fun t => ConnectedComponents.mk (W₁.outEnd (Q.circle c t)))
            (circleFlip_circleFlip z).symm]
    let D := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞
    let F : (κI × Icc (0 : ℝ) 1) ⊕ (κC × Circle) → face :=
      Sum.elim (fun t => ⟨Q.interval t.1.1 t.2, (hfaceI _ _).2 t.1.2⟩)
        fun t => ⟨Q.circle t.1.1 (D t.2), (hfaceC _ _).2 t.1.2⟩
    have hFc : Continuous F :=
      ((continuous_prod_of_discrete_left.2 fun a =>
          (Q.isLocalDiffeomorph_interval a.1).contMDiff.continuous).subtype_mk _).sumElim
        ((continuous_prod_of_discrete_left.2 fun c =>
          (Q.isLocalDiffeomorph_circle c.1).contMDiff.continuous.comp D.continuous).subtype_mk _)
    have hFi : Injective F := by
      rintro (⟨a, s⟩ | ⟨c, z⟩) (⟨a', s'⟩ | ⟨c', z'⟩) hxx <;>
        replace hxx := congrArg Subtype.val hxx
      · obtain rfl : a = a' := Subtype.ext (not_not.1 fun hne =>
          Set.disjoint_left.1 (Q.disjoint_interval hne) ⟨s, rfl⟩ ⟨s', hxx.symm⟩)
        exact congrArg (fun t => Sum.inl (a, t)) (Q.injective_interval a.1 hxx)
      · exact absurd ⟨s, hxx⟩ (Set.disjoint_left.1 (Q.disjoint_circle_interval c'.1 a.1) ⟨_, rfl⟩)
      · exact absurd ⟨s', hxx.symm⟩
          (Set.disjoint_left.1 (Q.disjoint_circle_interval c.1 a'.1) ⟨_, rfl⟩)
      · obtain rfl : c = c' := Subtype.ext (not_not.1 fun hne =>
          Set.disjoint_left.1 (Q.disjoint_circle hne) ⟨_, rfl⟩ ⟨_, hxx.symm⟩)
        exact congrArg (fun t => Sum.inr (c, t)) (D.injective (Q.injective_circle c.1 hxx))
    have hFs : Surjective F := by
      rintro ⟨y, hy⟩
      rcases Q.cover y with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
      · obtain ⟨z, rfl⟩ := D.surjective z
        exact ⟨Sum.inr (⟨c, (hfaceC _ _).1 hy⟩, z), rfl⟩
      · exact ⟨Sum.inl (⟨a, (hfaceI _ _).1 hy⟩, s), rfl⟩
    have hface : AlgebraicTopology.eulerCharacteristic ↥face = Fintype.card κI :=
      (AlgebraicTopology.eulerCharacteristic_eq_card_of_intervals_circles
        (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩) hFc).symm).2
    -- the glued intervals of the component
    have hmid : {a | q ((d₁.disjointUnion d₂).intv a) = p ∧ g a ≠ a}.ncard =
        2 * Fintype.card κI := by
      set T := {a : αY | q (Sum.inl (d₁.intv (Sum.inr a))) = p} with hT
      have heq : {a | q ((d₁.disjointUnion d₂).intv a) = p ∧ g a ≠ a} =
          (fun a => Sum.inl (Sum.inr a)) '' T ∪ (fun a => Sum.inr (Sum.inl a)) '' T := by
        ext ((a | a) | (a | a))
        · simp [hg, middleSwap]
        · simp [hg, middleSwap, T, SurfaceDatum.disjointUnion]
        · have := (hqq (Sum.inl (d₁.intv (Sum.inr a))) (Sum.inr (d₂.intv (Sum.inl a)))).2
            (.rel _ _ (Or.inr ⟨Sum.inl (Sum.inr a), rfl, rfl⟩))
          simp [hg, middleSwap, T, SurfaceDatum.disjointUnion, this]
        · simp [hg, middleSwap]
      rw [heq, ncard_union_eq (disjoint_left.2 (by rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩; simp at hy))
        (toFinite _) (toFinite _), ncard_image_of_injective _ fun a b hab => by simpa using hab,
        ncard_image_of_injective _ fun a b hab => by simpa using hab,
        ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
      show Nat.card T + Nat.card T = 2 * Nat.card T
      ring
    rw [hsum, hmid] at hchi
    push_cast at hchi
    show AlgebraicTopology.eulerCharacteristic
      ↥((MarkedSurface.ofBordism V P R).component (Φ p)) = _
    have hadd' : AlgebraicTopology.eulerCharacteristic
        ↥((MarkedSurface.ofBordism V P R).component (Φ p)) + (Fintype.card κI : ℤ) =
        ∑ᶠ x ∈ S₁, d₁.eulerChar x + ∑ᶠ x ∈ S₂, d₂.eulerChar x := by
      rw [← hface, ← hχ₁, ← hχ₂]
      exact hadd
    linarith [hadd']

end OpenClosedTFT
