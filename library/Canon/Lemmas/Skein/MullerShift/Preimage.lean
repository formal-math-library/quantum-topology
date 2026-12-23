/-
Boundary tangles in the image of an embedding of surfaces come from the embedded surface.
-/
import Canon.Lemmas.Skein.TangleParamOpens

/-!
# The preimage of a system of rectangles under an embedding

Let `j : S → S'` be a smooth map of surfaces with a left inverse which is smooth on the range of
`j`, with boundary points exactly over boundary points.  A boundary tangle of `S'` without closed
bands all whose rectangles lie over the range of `j` is the image of a boundary tangle of `S`.

## Main statement

* `Skein.IsTangleParam.exists_preimage_of_range`: the tangle of `S`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']

/-- A boundary tangle of `S'` without closed bands, all whose rectangles lie over the range of an
embedding `j : S → S'` with a smooth left inverse there, is the image of a boundary tangle of
`S`. -/
theorem IsTangleParam.exists_preimage_of_range {j : S → S'} (hj : ContMDiff I I' ∞ j)
    {inv : S' → S} (hinv : ContMDiffOn I' I ∞ inv (range j)) (hleft : ∀ x, inv (j x) = x)
    (hbd : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) {m : ℕ}
    {a : Fin m → ℝ × ℝ → S' × ℝ}
    (h : IsTangleParam I' (I'.boundary S') (fun i : Fin 0 => i.elim0) a)
    (hrange : ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ range j) :
    ∃ a' : Fin m → ℝ × ℝ → S × ℝ,
      IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) a' ∧
      ∀ k, ∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (a' k p) = a k p := by
  obtain ⟨⟨-, hsm, hder, hemb, hb, -⟩, hends, hmono, hheight⟩ := h
  let a' : Fin m → ℝ × ℝ → S × ℝ := fun k p => (inv (a k p).1, (a k p).2)
  have ha' : ∀ k, ∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (a' k p) = a k p := by
    intro k p hp
    obtain ⟨x, hx⟩ := hrange k p hp
    refine Prod.ext ?_ rfl
    show j (inv (a k p).1) = (a k p).1
    rw [← hx, hleft]
  have hsm' : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a' k) bandRect := fun k =>
    (hinv.comp (contMDiff_fst.comp_contMDiffOn (hsm k)) fun p hp => hrange k p hp).prodMk
      (contMDiff_snd.comp_contMDiffOn (hsm k))
  have hbd' : ∀ q : S × ℝ, Prod.map j (id : ℝ → ℝ) q ∈ (I'.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ) ↔
      q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun q => by
    rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
    exact hbd q.1
  have hmem : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (t, s) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  refine ⟨a', ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, hsm', fun k p hp => ?_, fun k k' p hp p' hp' he => ?_,
    fun k p hp => ?_, ?_⟩, fun k t ht s hs => ?_, fun k t ht => hmono k t ht, ?_⟩, ha'⟩
  · have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ))
        (a' k p) := (hj.prodMap contMDiff_id).mdifferentiableAt (by simp)
    have h1 := hder k p hp
    rw [← mfderivWithin_congr (ha' k) (ha' k p hp),
      show (fun q => Prod.map j (id : ℝ → ℝ) (a' k q)) = Prod.map j (id : ℝ → ℝ) ∘ a' k from rfl,
      mfderiv_comp_mfderivWithin p hd (((hsm' k).mdifferentiableOn (by simp)) p hp)
        (TangleStack.uniqueMDiffOn_bandRect p hp)] at h1
    exact Function.Injective.of_comp h1
  · refine hemb k k' p hp p' hp' ?_
    rw [← ha' k p hp, ← ha' k' p' hp', he]
  · rw [← hbd', ha' k p hp]
    exact hb k p hp
  · exact disjoint_left.2 fun x hx => by obtain ⟨i, -⟩ := hx; exact i.elim0
  · have h0 := hmem t ht 0 ⟨by norm_num, zero_le_one⟩
    refine ⟨(hbd _).1 ?_, congrArg inv (hends k t ht s hs).2⟩
    have e := congrArg Prod.fst (ha' k _ (hmem t ht s hs))
    rw [show j (a' k (t, s)).1 = (a k (t, s)).1 from e]
    exact (hends k t ht s hs).1
  · have key : ∀ q ∈ bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) a',
        Prod.map j (id : ℝ → ℝ) q ∈
          bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S' × ℝ)) a := by
      rintro q (⟨i, -⟩ | hq)
      · exact i.elim0
      · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact Or.inr (mem_iUnion.2 ⟨k, p, hp, (ha' k p hp).symm⟩)
    intro p hp q hq hpb hqb hpq hh
    have hcont : ContinuousOn j (connectedComponentIn (I.boundary S) p.1) :=
      hj.continuous.continuousOn
    have hcomp : connectedComponentIn (I'.boundary S') (j p.1) =
        connectedComponentIn (I'.boundary S') (j q.1) := by
      refine connectedComponentIn_eq ?_
      refine (isPreconnected_connectedComponentIn.image _ hcont).subset_connectedComponentIn
        ⟨p.1, mem_connectedComponentIn (TangleStack.mem_boundary_prod_real_iff.1 hpb), rfl⟩ ?_
        ⟨q.1, ?_, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact (hbd y).2 (connectedComponentIn_subset _ _ hy)
      · rw [hpq]
        exact mem_connectedComponentIn (TangleStack.mem_boundary_prod_real_iff.1 hqb)
    have e := hheight _ (key p hp) _ (key q hq) ((hbd' p).2 hpb) ((hbd' q).2 hqb) hcomp hh
    exact Prod.ext ((hleft p.1).symm.trans ((congrArg (inv ∘ Prod.fst) e).trans (hleft q.1))) hh

end Skein

end
