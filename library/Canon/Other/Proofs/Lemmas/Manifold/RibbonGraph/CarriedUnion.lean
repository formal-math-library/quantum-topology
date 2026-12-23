import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# Images and unions of carried ribbon graphs

A graph carried by an injective immersion has its image carried by the identity, and graphs carried
by one map have carried unions.

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.map_id`, `Canon.EmbeddedRibbonGraph.IsCarriedBy.union`
* `Canon.EmbeddedRibbonGraph.map_union`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {T A B : EmbeddedRibbonGraph κ Coupon I M} {T' A' B' : EmbeddedRibbonGraph κ Coupon J N}

/-- Carrying a strand depends only on the strands. -/
lemma CarriesStrand.congr {f : M → N} {e : T.Strand} {e' : T'.Strand} {e₁ : A.Strand}
    {e₁' : A'.Strand} {h : ℝ → ℝ} {S : Set ℝ} {F : ℝ × ℝ → TangentBundle J N}
    (hb : A.band e₁ = T.band e) (hd : A.domain e₁ = T.domain e) (hb' : A'.band e₁' = T'.band e')
    (hd' : A'.domain e₁' = T'.domain e') (H : CarriesStrand f T T' e e' h S F) :
    CarriesStrand f A A' e₁ e₁' h S F := by
  have hc : A.curve e₁ = T.curve e := funext fun t => by simp only [curve, hb]
  have hc' : A'.curve e₁' = T'.curve e' := funext fun t => by simp only [curve, hb']
  have hv : A'.velocity e₁' = T'.velocity e' := funext fun t => by rw [velocity, velocity, hd', hc']
  obtain ⟨c, s, i, b, a⟩ := H
  refine ⟨?_, by rwa [hd], ?_, ?_, a⟩
  · rwa [hd, hc, hc']
  · rwa [hd, hc', hv]
  · intro t ht
    rw [hd] at ht
    rw [hc, hb, hb']
    exact b t ht

/-- A graph carried by an injective immersion has its image carried by the identity. -/
theorem IsCarriedBy.map_id {f : M → N} (h : IsCarriedBy f T T') (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x)) :
    IsCarriedBy id (T.map hf hinj himm) T' := by
  obtain ⟨eL, eE, eC, hL, hE, hC, hc, hl, he⟩ := h
  have key : ∀ (e : T.Strand) (e' : T'.Strand) (g : ℝ → ℝ) (S : Set ℝ)
      (F : ℝ × ℝ → TangentBundle J N), CarriesStrand f T T' e e' g S F →
        CarriesStrand id (T.map hf hinj himm) T' e e' g S F := by
    rintro e e' g S F ⟨c, s, i, b, a⟩
    refine ⟨fun t ht => ?_, s, i, fun t ht => ⟨?_, (b t ht).2⟩, a⟩
    · exact (T.curve_map hf hinj himm e t).trans (c t ht)
    · refine (b t ht).1.trans ?_
      rw [differential, differential, mfderiv_id]
      rcases e with j | j <;> rfl
  refine ⟨eL, eE, eC, hL, hE, hC, hc, fun i => ?_, fun i => ?_⟩
  · obtain ⟨g, F, H, hper⟩ := hl i
    exact ⟨g, F, key _ _ _ _ _ H, hper⟩
  · obtain ⟨g, F, H⟩ := he i
    exact ⟨g, F, key _ _ _ _ _ H⟩

/-- Graphs carried by one map have carried unions. -/
theorem IsCarriedBy.union {f : M → N} (h₁ : IsCarriedBy f A A') (h₂ : IsCarriedBy f B B')
    (hd : Disjoint A.image B.image) (hd' : Disjoint A'.image B'.image) :
    IsCarriedBy f (A.union B hd) (A'.union B' hd') := by
  obtain ⟨eL, eE, eC, hL, hE, hC, hc, hl, he⟩ := h₁
  obtain ⟨fL, fE, fC, hL', hE', hC', hc', hl', he'⟩ := h₂
  refine ⟨finSumFinEquiv.symm.trans ((eL.sumCongr fL).trans finSumFinEquiv),
    finSumFinEquiv.symm.trans ((eE.sumCongr fE).trans finSumFinEquiv),
    finSumFinEquiv.symm.trans ((eC.sumCongr fC).trans finSumFinEquiv),
    append_sumCongr eL fL hL hL', fun i => ?_, fun c => ?_, fun c => ?_, fun i => ?_,
    fun i => ?_⟩
  · exact (sumElim_symm_eq_append _ _ _).trans ((append_sumCongr eE fE hE hE' i).trans
      (sumElim_symm_eq_append _ _ _).symm)
  · exact (sumElim_symm_eq_append _ _ _).trans ((append_sumCongr eC fC hC hC' c).trans
      (sumElim_symm_eq_append _ _ _).symm)
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective c
    rcases i with i | i
    · obtain ⟨ρ, hρ, hb, hfix, hp⟩ := hc i
      refine ⟨ρ, hρ, hb, ?_, fun p hpm => ?_⟩
      · show EqOn ρ id (_ ∪ range (Sum.elim A.label B.label
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))).portPoint)
        rw [Equiv.symm_apply_apply]
        exact hfix
      · show f (Sum.elim A.coupon B.coupon (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) p) =
          Sum.elim A'.coupon B'.coupon (finSumFinEquiv.symm (finSumFinEquiv (Sum.map eC fC
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))))) (ρ p)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hp p hpm
    · obtain ⟨ρ, hρ, hb, hfix, hp⟩ := hc' i
      refine ⟨ρ, hρ, hb, ?_, fun p hpm => ?_⟩
      · show EqOn ρ id (_ ∪ range (Sum.elim A.label B.label
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))).portPoint)
        rw [Equiv.symm_apply_apply]
        exact hfix
      · show f (Sum.elim A.coupon B.coupon (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) p) =
          Sum.elim A'.coupon B'.coupon (finSumFinEquiv.symm (finSumFinEquiv (Sum.map eC fC
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))))) (ρ p)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hp p hpm
  · induction i using Fin.addCases with
    | left i =>
      obtain ⟨g, F, H, hper⟩ := hl i
      refine ⟨g, F, ?_, hper⟩
      refine CarriesStrand.congr (T := A) (T' := A') (e := .inl i) (e' := .inl (eL i))
        ?_ rfl ?_ rfl H
      · exact Fin.append_left _ _ i
      · exact append_sumCongr eL fL (u := fun j => A'.loop (eL j)) (v := fun j => B'.loop (fL j))
          (fun _ => rfl) (fun _ => rfl) _ |>.trans (Fin.append_left _ _ i)
    | right i =>
      obtain ⟨g, F, H, hper⟩ := hl' i
      refine ⟨g, F, ?_, hper⟩
      refine CarriesStrand.congr (T := B) (T' := B') (e := .inl i) (e' := .inl (fL i))
        ?_ rfl ?_ rfl H
      · exact Fin.append_right _ _ i
      · exact append_sumCongr eL fL (u := fun j => A'.loop (eL j)) (v := fun j => B'.loop (fL j))
          (fun _ => rfl) (fun _ => rfl) _ |>.trans (Fin.append_right _ _ i)
  · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rcases j with i | i
    · obtain ⟨g, F, H⟩ := he i
      refine ⟨g, F, ?_⟩
      refine CarriesStrand.congr (T := A) (T' := A') (e := .inr i) (e' := .inr (eE i))
        ?_ rfl ?_ rfl H
      · show Sum.elim A.edge B.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
        rw [Equiv.symm_apply_apply]
        rfl
      · show Sum.elim A'.edge B'.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.map eE fE
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))))) = _
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rfl
    · obtain ⟨g, F, H⟩ := he' i
      refine ⟨g, F, ?_⟩
      refine CarriesStrand.congr (T := B) (T' := B') (e := .inr i) (e' := .inr (fE i))
        ?_ rfl ?_ rfl H
      · show Sum.elim A.edge B.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
        rw [Equiv.symm_apply_apply]
        rfl
      · show Sum.elim A'.edge B'.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.map eE fE
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))))) = _
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rfl

/-- The image of a union is the union of the images. -/
theorem map_union (A B : EmbeddedRibbonGraph κ Coupon I M) (hd : Disjoint A.image B.image)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x))
    (hd' : Disjoint (A.map hf hinj himm).image (B.map hf hinj himm).image) :
    (A.union B hd).map hf hinj himm =
      (A.map hf hinj himm).union (B.map hf hinj himm) hd' := by
  simp only [EmbeddedRibbonGraph.map, EmbeddedRibbonGraph.union]
  congr 1
  · funext i t
    induction i using Fin.addCases <;> simp
  · funext i t
    rcases finSumFinEquiv.symm i with j | j <;> rfl
  · funext c
    rcases finSumFinEquiv.symm c with j | j <;> rfl

end Canon.EmbeddedRibbonGraph

end
