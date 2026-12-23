import Canon.Other.Proofs.Lemmas.Manifold.Surgery.RibbonCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BarycentreRegions
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChainSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleWeights
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCurve
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonShareSegments
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonWalk

/-!
# The crossings of the segments between middle flags with ribbons

A flag from a subcomplex to a face off it is a simplex of the subdivision, whose barycentre has a
weight off the subcomplex between a quarter and three quarters. Where that band is read in space,
chains of ribbons, completed off the band, sweep on the segments between these barycentres the
combination of the crossings with each ribbon. Such a crossing vanishes unless one end alone has
its faces off the subcomplex on the side of the ribbon.

## Main results

* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_middle_crossings`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M]
  {T T' : SmoothTriangulation 3 M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)}

namespace IsFlagSubdivision

variable (h : T.IsFlagSubdivision T' F)
include h

theorem simplexOf_mem_faces (r : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
    (fun s => ¬s.1 ⊆ C) 3)) : EndingFlag.simplexOf F r ∈ T'.complex.faces := by
  have : IsTrans {s // s ∈ T.complex.faces} fun r s => r.1 ⊂ s.1 :=
    ⟨fun _ _ _ h h' => h.trans h'⟩
  refine h.mem_faces_iff.2 ⟨Finset.card_pos.1 (by
    rw [EndingFlag.card_simplexOf (fun r => h.exists_vertex r.2) h.injective]; omega),
    fun u hu w hw => ?_⟩
  obtain ⟨a, ha⟩ := EndingFlag.mem_simplexOf.1 hu
  obtain ⟨b, hb⟩ := EndingFlag.mem_simplexOf.1 hw
  have hmono := isFlagFor_iff_liftFun.1 (r.isFlagFor_seq rfl)
  rw [ha, hb]
  rcases le_total a b with hab | hab
  · exact .inl ((EndingFlag.eq_or_lt_of_le hmono hab).elim (fun e => e ▸ subset_rfl) (·.subset))
  · exact .inr ((EndingFlag.eq_or_lt_of_le hmono hab).elim (fun e => e ▸ subset_rfl) (·.subset))

omit h in
theorem simplexOf_subset_of_incidence {r s : (EndingFlag
    (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3)}
        (hrs : EndingFlag.incidence r s ≠ 0) :
    EndingFlag.simplexOf F r ⊆ EndingFlag.simplexOf F s := fun u hu => by
  obtain ⟨l, hl⟩ := EndingFlag.mem_simplexOf.1 hu
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 (EndingFlag.mem_image_seq_of_incidence hrs
    (Finset.mem_image_of_mem (r.seq rfl) (Finset.mem_univ l)))
  exact EndingFlag.mem_simplexOf.2 ⟨l', e.symm ▸ hl⟩

/-- A flag from the subcomplex has one to three vertices off it, and not all. -/
theorem card_simplexOf_off {r : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
    (fun s => ¬s.1 ⊆ C) 3)} (hr : r.first.1 ⊆ C) :
    (EndingFlag.simplexOf F r ∩ (Finset.univ.filter fun v => ¬F v ⊆ C)).Nonempty ∧
      (EndingFlag.simplexOf F r ∩ (Finset.univ.filter fun v => ¬F v ⊆ C)).card <
          (EndingFlag.simplexOf F r).card ∧
      (EndingFlag.simplexOf F r ∩ (Finset.univ.filter fun v => ¬F v ⊆ C)).card ≤ 3 ∧
          (EndingFlag.simplexOf F r).card ≤ 4 := by
  obtain ⟨v, hv⟩ := h.exists_vertex r.last.2
  obtain ⟨w, hw⟩ := h.exists_vertex r.first.2
  have hlt : (EndingFlag.simplexOf F r ∩ (Finset.univ.filter fun v => ¬F v ⊆ C)).card <
      (EndingFlag.simplexOf F r).card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsub => by
      have hw' := hsub (EndingFlag.mem_simplexOf.2 ⟨0, by rw [r.seq_zero]; exact hw⟩)
      simp only [Finset.mem_inter, Finset.mem_filter, hw] at hw'
      exact hw'.2.2 hr⟩
  have h4 : (EndingFlag.simplexOf F r).card ≤ 4 := by
    rw [EndingFlag.card_simplexOf (fun r => h.exists_vertex r.2) h.injective]
    have := r.deg_le
    omega
  refine ⟨⟨v, Finset.mem_inter.2 ⟨EndingFlag.mem_simplexOf.2 ⟨Fin.last _, ?_⟩, ?_⟩⟩, hlt,
    by omega, h4⟩
  · rw [r.seq_last]; exact hv
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv]
    exact r.mem_last

/-- The vertices below the side of a ribbon miss a flag from the subcomplex exactly when its
faces off it are on the chain of the ribbon. -/
theorem inter_lower_eq_empty_iff {δ : ℝ} (R : RibbonCycle F C δ) {k : ℕ}
    {τ : ℕ → Finset (Fin T.numVertices)} (hτ : IsDualCycle T.complex.faces C k τ)
    (hR : R.side = Finset.univ.filter fun v => F v ∈ dualCycleSide k τ)
    {b t : ℕ → {s // s ∈ T.complex.faces}} (hb : ∀ i, (b i).1 = τ i ∩ τ (i + 1))
    (ht : ∀ i, (t i).1 = τ i) {r : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
        (fun s => ¬s.1 ⊆ C) 3)} (hr : r.first.1 ⊆ C) :
    EndingFlag.simplexOf F r ∩ R.lower = ∅ ↔
      EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1) b t r := by
  have hon : ∀ g : {s // s ∈ T.complex.faces},
      g.1 ∈ dualCycleSide k τ ↔ EndingFlag.IsOnCycle b t g := fun g => by
    refine ⟨fun hg => ?_, ?_⟩
    · rcases (hτ.middle_of_mem_side hg).2 with ⟨-, i, e⟩ | ⟨-, i, e⟩
      exacts [.inr ⟨i, Subtype.ext (e.trans (ht i).symm)⟩,
        .inl ⟨i, Subtype.ext (e.trans (hb i).symm)⟩]
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [hb i ▸ hτ.mem_side_wall i, ht i ▸ hτ.mem_side_tet i]
  refine ⟨fun he => ⟨hr, fun l hl => ?_⟩, fun hs => Finset.eq_empty_of_forall_notMem fun u hu => ?_⟩
  · obtain ⟨u, hu⟩ := h.exists_vertex (r.seq rfl l).2
    by_contra hn
    have hmem : u ∈ EndingFlag.simplexOf F r ∩ R.lower := by
      refine Finset.mem_inter.2 ⟨EndingFlag.mem_simplexOf.2 ⟨l, hu⟩, Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
      · simp only [middleVertices, Finset.mem_filter, Finset.mem_univ, true_and, hu]
        obtain ⟨x, hx⟩ := (T.complex.isRelLowerSet_faces r.first.2).1
        exact ⟨hl, x, Finset.mem_inter.2 ⟨EndingFlag.first_subset_seq
          (face := fun s : {s // s ∈ T.complex.faces} => s.1) r rfl l hx, hr hx⟩⟩
      · rw [hR, Finset.mem_filter, hu]
        exact fun h' => hn ((hon _).1 h'.2)
    rw [he] at hmem
    exact Finset.notMem_empty u hmem
  · obtain ⟨hu₁, hu₂⟩ := Finset.mem_inter.1 hu
    obtain ⟨l, hl⟩ := EndingFlag.mem_simplexOf.1 hu₁
    obtain ⟨hmid, hside⟩ := Finset.mem_sdiff.1 hu₂
    refine hside (hR ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [hl]
    refine (hon _).2 (hs.2 l fun hC => ?_)
    simp only [middleVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hmid
    exact hmid.1 (hl.symm ▸ hC)

end IsFlagSubdivision

variable [Nonempty M]

/-- An affine simplex of weights in a face and in the band is read by one simplex in the space
that the band is embedded in. -/
theorem exists_simplex_of_weights {Z : Set (EuclideanSpace ℝ (Fin 3))} {rd : C(↥Z, M)}
    (hrd : IsEmbedding rd)
    (hrange : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ) (3 / 4)) ⊆
        range rd) {A : Finset (Fin T'.numVertices)} (hA : A ∈ T'.complex.faces)
    {k : ℕ} (w : Fin (k + 1) → Fin T'.numVertices → ℝ) (hw : ∀ j, w j ∈ closedSimplex A)
    (hband : ∀ j, ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), w j v ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ γ : SingularSimplex ↥Z k, ∀ x, rd (γ x) = T'.extend (∑ j, x.1 j • w j) ∧
      ((∑ j, x.1 j • w j) ∈ closedSimplex A) ∧ rd (γ x) ∈
          (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ) (3 / 4)) := by
  have hconv : Convex ℝ (closedSimplex A) := fun p hp q hq a b ha hb hab =>
    ⟨convex_stdSimplex ℝ _ hp.1 hq.1 ha hb hab, fun v hv => by simp [hp.2 v hv, hq.2 v hv]⟩
  have hmem : ∀ x : stdSimplex ℝ (Fin (k + 1)), (∑ j, x.1 j • w j) ∈ closedSimplex A := fun x =>
    hconv.sum_mem (fun j _ => x.2.1 j) x.2.2 fun j _ => hw j
  have hreal : ∀ x : stdSimplex ℝ (Fin (k + 1)),
      (∑ j, x.1 j • w j) ∈ geometricRealization T'.complex := fun x =>
    mem_iUnion₂.2 ⟨A, hA, hmem x⟩
  let q : C(stdSimplex ℝ (Fin (k + 1)), M) :=
    ⟨fun x => T'.homeo ⟨∑ j, x.1 j • w j, hreal x⟩, T'.homeo.continuous.comp
      ((continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).smul continuous_const).subtype_mk _)⟩
  have hq : ∀ x, q x = T'.extend (∑ j, x.1 j • w j) := fun x =>
    (T'.toTriangulation.extend_apply ⟨_, hreal x⟩).symm
  have hqband : ∀ x, q x ∈ (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ)
      (3 / 4)) := fun x => by
    show ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), (T'.homeo.symm (T'.homeo ⟨_, hreal x⟩)).1 v
        ∈ Icc (1 / 4 : ℝ) (3 / 4)
    rw [T'.homeo.symm_apply_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact (convex_Icc _ _).sum_mem (fun j _ => x.2.1 j) x.2.2 fun j _ => hband j
  let γ : SingularSimplex ↥Z k :=
    ⟨fun x => hrd.toHomeomorph.symm ⟨q x, hrange (hqband x)⟩,
      hrd.toHomeomorph.symm.continuous.comp (q.continuous.subtype_mk _)⟩
  have hγ : ∀ x, rd (γ x) = q x := fun x =>
    congrArg Subtype.val (hrd.toHomeomorph.apply_symm_apply ⟨q x, hrange (hqband x)⟩)
  exact ⟨γ, fun x => ⟨(hγ x).trans (hq x), hmem x, hγ x ▸ hqband x⟩⟩

open Classical in
/-- The segments between the barycentres of incident flags from the subcomplex are read in the
band, miss every ribbon unless one end alone is on its side, and bound the triangles of pairs of
incidences. -/
theorem IsFlagSubdivision.exists_middle_segments (h : T.IsFlagSubdivision T' F) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3)) {κ : Type} (R : κ → RibbonCycle F C δ)
    {k : κ → ℕ} {τ : κ → ℕ → Finset (Fin T.numVertices)}
    (hR : ∀ l, IsDualCycle T.complex.faces C (k l) (τ l) ∧
      (R l).side = Finset.univ.filter fun v => F v ∈ dualCycleSide (k l) (τ l))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} {rd : C(↥Z, M)} (hrd : IsEmbedding rd)
        (hrange : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ)
          (3 / 4)) ⊆ range rd)
    {b t : κ → ℕ → {s // s ∈ T.complex.faces}} (hb : ∀ l i, (b l i).1 = τ l i ∩ τ l (i + 1))
    (ht : ∀ l i, (t l i).1 = τ l i) :
    ∃ e : {s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C)
        3) // s.first.1 ⊆ C} → {s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
          (fun s => ¬s.1 ⊆ C) 3) // s.first.1 ⊆ C} → SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ r s, EndingFlag.incidence r.1 s.1 ≠ 0 → (∀ x, e r s x ∉
          (Subtype.val '' (rd ⁻¹' (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc
            (1 / 4 : ℝ) (3 / 4))))ᶜ) ∧
        ∀ l, e r s (stdSimplex.vertex 0) ∉
            Subtype.val '' (rd ⁻¹' image2 (R l).loop (Icc 0 1) (Icc 0 1)) ∧
          e r s (stdSimplex.vertex 1) ∉
            Subtype.val '' (rd ⁻¹' image2 (R l).loop (Icc 0 1) (Icc 0 1))) ∧
      (∀ l r s, EndingFlag.incidence r.1 s.1 ≠ 0 →
        (EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1)
            (b l) (t l) r.1 ↔
          EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1)
            (b l) (t l) s.1) →
        ∀ x, e r s x ∉ Subtype.val '' (rd ⁻¹' image2 (R l).loop (Icc 0 1) (Icc 0 1))) ∧
      (∀ r u s, EndingFlag.incidence r.1 u.1 ≠ 0 → EndingFlag.incidence u.1 s.1 ≠ 0 →
        ∃ T₂ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 2, T₂.face 2 = e r u ∧ T₂.face 0 = e u s
            ∧ T₂.face 1 = e r s ∧
          (∀ j l, T₂ (stdSimplex.vertex j) ∉
            Subtype.val '' (rd ⁻¹' image2 (R l).loop (Icc 0 1) (Icc 0 1))) ∧
          ∀ x, T₂ x ∉ (Subtype.val '' (rd ⁻¹' (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
              ⁻¹' Icc (1 / 4 : ℝ) (3 / 4))))ᶜ) ∧
      ∀ r s, EndingFlag.incidence r.1 s.1 ≠ 0 → ∃ γ : SingularSimplex ↥Z 1,
        e r s = (subtypeInclusion Z).comp γ ∧
          ∀ x, rd (γ x) = T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r.1) +
            x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s.1)) := by
  let σ := {s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C)
      3) // s.first.1 ⊆ C}
  let w : σ → Fin T'.numVertices → ℝ := fun r => simplexBarycentre (EndingFlag.simplexOf F r.1)
  have hne : ∀ r : σ, (EndingFlag.simplexOf F r.1).Nonempty := fun r =>
    (h.card_simplexOf_off r.2).1.mono Finset.inter_subset_left
  have hwA : ∀ {r s : σ}, EndingFlag.simplexOf F r.1 ⊆ EndingFlag.simplexOf F s.1 →
      w r ∈ closedSimplex (EndingFlag.simplexOf F s.1) := fun {r s} hrs =>
    closedSimplex_mono hrs (simplexBarycentre_mem_closedSimplex (hne r))
  have hsum : ∀ (r : σ) (S : Finset (Fin T'.numVertices)),
      ∑ v ∈ S, w r v = ((EndingFlag.simplexOf F r.1 ∩ S).card : ℝ) *
        ((EndingFlag.simplexOf F r.1).card : ℝ)⁻¹ :=
    fun r S => by
    simp only [w, simplexBarycentre]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.inter_comm]
  have hwband : ∀ r : σ, ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), w r v ∈ Icc (1 / 4 : ℝ)
      (3 / 4) := fun r => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.card_simplexOf_off r.2
    have a₁ : (1 : ℝ) ≤ (EndingFlag.simplexOf F r.1 ∩ (Finset.univ.filter fun v => ¬F v ⊆ C)).card
        := by exact_mod_cast h₁.card_pos
    have a₂ : ((EndingFlag.simplexOf F r.1 ∩ (Finset.univ.filter fun v => ¬F v ⊆ C)).card : ℝ) + 1 ≤
        (EndingFlag.simplexOf F r.1).card := by
      exact_mod_cast h₂
    have a₄ : ((EndingFlag.simplexOf F r.1).card : ℝ) ≤ 4 := by exact_mod_cast h₄
    rw [hsum, ← div_eq_mul_inv, mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith
  -- the segments and their lifts
  have hseg : ∀ {m : ℕ} (v : Fin (m + 1) → σ) (s : σ),
      (∀ j, EndingFlag.simplexOf F (v j).1 ⊆ EndingFlag.simplexOf F s.1) →
      ∃ γ : SingularSimplex ↥Z m, ∀ x, rd (γ x) = T'.extend (∑ j, x.1 j • w (v j)) ∧
        ((∑ j, x.1 j • w (v j)) ∈ closedSimplex (EndingFlag.simplexOf F s.1)) ∧ rd (γ x) ∈
            (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ) (3 / 4)) :=
    fun v s hv => exists_simplex_of_weights hrd hrange (h.simplexOf_mem_faces s.1) _
      (fun j => hwA (hv j)) fun j => hwband (v j)
  have hseg₁ : ∀ p : {p : σ × σ // EndingFlag.simplexOf F p.1.1 ⊆ EndingFlag.simplexOf F p.2.1},
      ∃ γ : SingularSimplex ↥Z 1, ∀ x,
        rd (γ x) = T'.extend (x.1 0 • w p.1.1 + x.1 1 • w p.1.2) ∧
          x.1 0 • w p.1.1 + x.1 1 • w p.1.2 ∈ closedSimplex (EndingFlag.simplexOf F p.1.2.1) ∧
          rd (γ x) ∈ (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ)
              (3 / 4)) := fun p => by
    obtain ⟨γ, hγ⟩ := hseg ![p.1.1, p.1.2] p.1.2 fun j => by
      fin_cases j
      exacts [p.2, subset_rfl]
    exact ⟨γ, fun x => by simpa using hγ x⟩
  choose γ hγ using hseg₁
  let e : σ → σ → SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 := fun r s =>
    if hrs : EndingFlag.simplexOf F r.1 ⊆ EndingFlag.simplexOf F s.1 then
      (subtypeInclusion Z).comp (γ ⟨(r, s), hrs⟩) else ContinuousMap.const _ 0
  let A : κ → Set (EuclideanSpace ℝ (Fin 3)) := fun l => Subtype.val ''
      (rd ⁻¹' image2 (R l).loop (Icc 0 1) (Icc 0 1))
  set V : Set (EuclideanSpace ℝ (Fin 3)) := (Subtype.val ''
      (rd ⁻¹' (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ)
        (3 / 4))))ᶜ with hV
  -- a point read at weights of share other than `δ` is on no ribbon
  have hmissA : ∀ l {z : ↥Z} {y : Fin T'.numVertices → ℝ},
      y ∈ geometricRealization T'.complex → rd z = T'.extend y →
      ∑ v ∈ (R l).lower, y v ≠ δ * ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), y v →
          (z : (EuclideanSpace ℝ (Fin 3))) ∉ A l := by
    rintro l z y hy hz hne' ⟨z', ⟨l', hl', t', -, e'⟩, hzz⟩
    rw [Subtype.ext hzz, hz] at e'
    have hc := congrArg (fun q => (T'.homeo.symm q).1) e'
    simp only [(R l).homeo_symm_loop hl', T'.toTriangulation.extend_apply ⟨y, hy⟩,
      Homeomorph.symm_apply_apply] at hc
    rw [← hc, (R l).sum_lower_curve, (R l).sum_off_curve] at hne'
    exact hne' (mul_comm _ _)
  have hshare : ∀ l (r s : σ),
      (EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1) (b l) (t l) r.1 ↔
        EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1)
          (b l) (t l) s.1) →
      ∀ {θ : ℝ}, θ ∈ Icc (0 : ℝ) 1 →
        ∑ v ∈ (R l).lower, ((1 - θ) • w r + θ • w s) v ≠
          δ * ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), ((1 - θ) • w r + θ • w s) v := fun l r
              s hrs θ hθ => by
    refine sum_segment_ne_share_of_card (fun v => rfl) (fun v => rfl)
      (h.card_simplexOf_off r.2).1 (h.card_simplexOf_off s.2).1
      (h.card_simplexOf_off r.2).2.2.1 (h.card_simplexOf_off s.2).2.2.1 ?_ hδ.1 hδ.2 hθ
    rw [h.inter_lower_eq_empty_iff (R l) (hR l).1 (hR l).2 (hb l) (ht l) r.2,
      h.inter_lower_eq_empty_iff (R l) (hR l).1 (hR l).2 (hb l) (ht l) s.2, hrs]
  have hvert : ∀ l (r : σ) {z : ↥Z}, rd z = T'.extend (w r) → (z : (EuclideanSpace ℝ (Fin 3))) ∉ A
      l := fun l r z hz =>
    hmissA l (mem_iUnion₂.2 ⟨_, h.simplexOf_mem_faces r.1, hwA subset_rfl⟩) hz
      (by simpa using hshare l r r Iff.rfl (θ := 0) (left_mem_Icc.2 zero_le_one))
  have hnotV : ∀ {z : ↥Z}, rd z ∈ (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc
      (1 / 4 : ℝ) (3 / 4)) → (z : (EuclideanSpace ℝ (Fin 3))) ∉ V := fun {z} hz hv =>
    hv ⟨z, hz, rfl⟩
  have hsub : ∀ {r s : σ}, EndingFlag.incidence r.1 s.1 ≠ 0 →
      EndingFlag.simplexOf F r.1 ⊆ EndingFlag.simplexOf F s.1 := simplexOf_subset_of_incidence
  have hδe : ∀ {r s : σ} (hrs : EndingFlag.simplexOf F r.1 ⊆ EndingFlag.simplexOf F s.1) x,
      e r s x = ((γ ⟨(r, s), hrs⟩ x : ↥Z) : (EuclideanSpace ℝ (Fin 3))) := fun {r s} hrs x => by
    simp only [e, dif_pos hrs]
    rfl
  have he : ∀ r s : σ, EndingFlag.incidence r.1 s.1 ≠ 0 → (∀ x, e r s x ∉ V) ∧
      ∀ l, e r s (stdSimplex.vertex 0) ∉ A l ∧ e r s (stdSimplex.vertex 1) ∉ A l :=
      fun r s hrs => by
    refine ⟨fun x => ?_, fun l => ⟨?_, ?_⟩⟩
    all_goals rw [hδe (hsub hrs)]
    · exact hnotV (hγ _ x).2.2
    · exact hvert l r (((hγ _ _).1).trans (by simp))
    · exact hvert l s (((hγ _ _).1).trans (by simp))
  have hmiss : ∀ l (r s : σ), EndingFlag.incidence r.1 s.1 ≠ 0 →
      (EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1) (b l) (t l) r.1 ↔
        EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1)
          (b l) (t l) s.1) →
      ∀ x, e r s x ∉ A l := fun l r s hrs hp x => by
    rw [hδe (hsub hrs)]
    obtain ⟨hq, hmem, -⟩ := hγ ⟨(r, s), hsub hrs⟩ x
    refine hmissA l (mem_iUnion₂.2 ⟨_, h.simplexOf_mem_faces s.1, hmem⟩) hq ?_
    have hx : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    rw [show x.1 0 = 1 - x.1 1 by linarith]
    exact hshare l r s hp ⟨x.2.1 1, by linarith [x.2.1 0]⟩
  have htri : ∀ r u s : σ, EndingFlag.incidence r.1 u.1 ≠ 0 → EndingFlag.incidence u.1 s.1 ≠ 0 →
      ∃ T₂ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 2, T₂.face 2 = e r u ∧ T₂.face 0 = e u s ∧
          T₂.face 1 = e r s ∧
        (∀ j l, T₂ (stdSimplex.vertex j) ∉ A l) ∧ ∀ x, T₂ x ∉ V := fun r u s hru hus => by
    have hru' := hsub hru
    have hus' := hsub hus
    obtain ⟨T₂, hT₂⟩ := hseg ![r, u, s] s fun j => by
      fin_cases j
      exacts [hru'.trans hus', hus', subset_rfl]
    have hface : ∀ (j : Fin 3) (p q : σ)
        (hpq : EndingFlag.simplexOf F p.1 ⊆ EndingFlag.simplexOf F q.1),
        (∀ x : stdSimplex ℝ (Fin 2), ∑ a, (stdSimplex.map j.succAbove x).1 a • w (![r, u, s] a) =
          x.1 0 • w p + x.1 1 • w q) →
        SingularSimplex.face ((subtypeInclusion Z).comp T₂) j = e p q := fun j p q hpq hx => by
      ext1 x
      rw [hδe hpq]
      exact congrArg Subtype.val (hrd.injective (((hT₂ _).1).trans
        ((congrArg _ (hx x)).trans (hγ ⟨(p, q), hpq⟩ x).1.symm)))
    have hmap : ∀ (f : Fin 2 → Fin 3) (x : stdSimplex ℝ (Fin 2)),
        ∑ a, (stdSimplex.map f x).1 a • w (![r, u, s] a) =
          x.1 0 • w (![r, u, s] (f 0)) + x.1 1 • w (![r, u, s] (f 1)) := fun f x => by
      rw [show (stdSimplex.map f x).1 = FunOnFinite.linearMap ℝ ℝ f x.1 from rfl]
      simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Finset.sum_smul, ite_smul,
        zero_smul]
      rw [Finset.sum_comm]
      simp [Fin.sum_univ_two]
    refine ⟨(subtypeInclusion Z).comp T₂,
      hface 2 r u hru' fun x => (hmap _ x).trans rfl,
      hface 0 u s hus' fun x => (hmap _ x).trans rfl,
      hface 1 r s (hru'.trans hus') fun x => (hmap _ x).trans rfl, fun j l => ?_, fun x => ?_⟩
    · exact hvert l (![r, u, s] j) (((hT₂ _).1).trans (by
        congr 1
        simp [Pi.single_apply, ite_smul]))
    · exact hnotV (hT₂ x).2.2
  refine ⟨e, he, hmiss, htri, fun r s hrs => ⟨γ ⟨(r, s), hsub hrs⟩, ContinuousMap.ext fun x =>
    hδe (hsub hrs) x, fun x => (hγ _ x).1⟩⟩

open Classical in
/-- Ribbons completed off the middle band sweep on the segments between the barycentres of
incident flags from the subcomplex the combination of their crossings, and these vanish unless
one flag alone has its faces off the subcomplex on the side. -/
theorem IsFlagSubdivision.exists_middle_crossings (h : T.IsFlagSubdivision T' F) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3)) {κ : Type} [Fintype κ] (R : κ → RibbonCycle F C δ)
    {k : κ → ℕ} {τ : κ → ℕ → Finset (Fin T.numVertices)}
    (hR : ∀ l, IsDualCycle T.complex.faces C (k l) (τ l) ∧
      (R l).side = Finset.univ.filter fun v => F v ∈ dualCycleSide (k l) (τ l))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} {rd : C(↥Z, M)} (hrd : IsEmbedding rd)
        (hrange : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ)
          (3 / 4)) ⊆ range rd)
    {Rb : κ → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hRb : ∀ l, Rb l ∈ chainsWithin
      (Subtype.val '' (rd ⁻¹' image2 (R l).loop (Icc 0 1) (Icc 0 1))) 2)
    (hRbV : ∀ l, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Rb l) ∈
      chainsWithin (Subtype.val '' (rd ⁻¹' (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹'
          Icc (1 / 4 : ℝ) (3 / 4))))ᶜ 1)
    {N : ℕ} {S₀ : Fin N → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS₀ : ∀ i, S₀ i ∈ chainsWithin (Subtype.val ''
        (rd ⁻¹' (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ) (3 / 4))))ᶜ
          2) (n : κ → Fin N → ℤ)
    (G : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) →
        (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3)
          → Fin N → ℤ)
    (hG : ∀ r s, r.first.1 ⊆ C → EndingFlag.incidence r s ≠ 0 → ∀ γ : SingularSimplex ↥Z 1,
      (∀ x, rd (γ x) = T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
        x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s))) →
      ∀ i, G r s i = FieldDegree.sweepDegree (∑ l, n l i • Rb l + S₀ i)
        (SingularSimplex.toChain ((subtypeInclusion Z).comp γ)))
    {b t : κ → ℕ → {s // s ∈ T.complex.faces}} (hb : ∀ l i, (b l i).1 = τ l i ∩ τ l (i + 1))
    (ht : ∀ l i, (t l i).1 = τ l i) :
    ∃ χ : κ → (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C)
        3) → (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
          (fun s => ¬s.1 ⊆ C) 3) → ℤ,
      (∀ l r u u' s, r.first.1 ⊆ C → EndingFlag.incidence r u ≠ 0 →
        EndingFlag.incidence u s ≠ 0 → EndingFlag.incidence r u' ≠ 0 →
        EndingFlag.incidence u' s ≠ 0 → χ l r u + χ l u s = χ l r u' + χ l u' s) ∧
      (∀ l r s, r.first.1 ⊆ C → EndingFlag.incidence r s ≠ 0 →
        (EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1)
            (b l) (t l) r ↔
          EndingFlag.IsSideFlag (face := fun s : {s // s ∈ T.complex.faces} => s.1)
            (b l) (t l) s) → χ l r s = 0) ∧
      ∀ r s, r.first.1 ⊆ C → EndingFlag.incidence r s ≠ 0 → G r s = ∑ l, χ l r s • n l := by
  let σ := {s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C)
      3) // s.first.1 ⊆ C}
  obtain ⟨e, he, hmiss, htri, hlift⟩ := h.exists_middle_segments hδ R hR hrd hrange hb ht
  obtain ⟨χ, hχ, hoff, hsweep⟩ := FieldDegree.exists_crossings
    (fun r s : σ => EndingFlag.incidence r.1 s.1)
    (fun l (r : σ) => EndingFlag.IsSideFlag
      (face := fun s : {s // s ∈ T.complex.faces} => s.1) (b l) (t l) r.1)
    e hRb hRbV hS₀ (fun i => singularBoundary_mem_chainsWithin (hS₀ i))
    (fun r s hrs => ⟨(he r s hrs).1, (he r s hrs).2, fun _ => (he r s hrs).1⟩) hmiss htri n
  -- read on all flags
  let χ' : κ → (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C)
      3) → (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) →
        ℤ := fun l r s =>
    if hrs : r.first.1 ⊆ C ∧ s.first.1 ⊆ C then χ l ⟨r, hrs.1⟩ ⟨s, hrs.2⟩ else 0
  have hfirst : ∀ {r s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3)}, EndingFlag.incidence r s ≠ 0 → r.first.1 ⊆ C → s.first.1 ⊆ C :=
    fun hrs hr => (EndingFlag.first_subset_of_incidence
      (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrs).trans hr
  have hval : ∀ l {r s : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3)} (hr : r.first.1 ⊆ C) (hrs : EndingFlag.incidence r s ≠ 0),
      χ' l r s = χ l ⟨r, hr⟩ ⟨s, hfirst hrs hr⟩ := fun l r s hr hrs =>
    dif_pos ⟨hr, hfirst hrs hr⟩
  refine ⟨χ', fun l r u u' s hr h₁ h₂ h₃ h₄ => ?_, fun l r s hr hrs hp => ?_,
    fun r s hr hrs => funext fun i => ?_⟩
  · rw [hval l hr h₁, hval l (hfirst h₁ hr) h₂, hval l hr h₃, hval l (hfirst h₃ hr) h₄]
    exact hχ l _ _ _ _ h₁ h₂ h₃ h₄
  · rw [hval l hr hrs]
    exact hoff l _ _ hrs hp
  · have key := hsweep ⟨r, hr⟩ ⟨s, hfirst hrs hr⟩ hrs i
    obtain ⟨γ, hγe, hγ⟩ := hlift ⟨r, hr⟩ ⟨s, hfirst hrs hr⟩ hrs
    rw [hγe] at key
    rw [hG r s hr hrs γ hγ i, key, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hval l hr hrs]

end Canon.SmoothTriangulation

end
