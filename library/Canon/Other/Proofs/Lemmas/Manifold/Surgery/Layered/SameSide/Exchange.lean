import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.BandWalls
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Potentials under the replacement of a curve by a disjoint one

The word which a map reads on the cores of bands about a maximal cut system has its class in the
free group on the curves. Replacing a curve by a disjoint one changes the words by a
homomorphism, so a map with a potential for one system has one for the other.

## Main results

* `CutVertex.IsDisjointStepAt.hasPotential`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {i : Fin n} {x y : CutVertex n F}

omit [T2Space F] in
/-- The curve put in is off all curves of the first system. -/
theorem IsDisjointStepAt.disjoint (h : IsDisjointStepAt i x y) (l : Fin n) :
    Disjoint (x.curve l).range (y.curve i).range := by
  rcases eq_or_ne l i with rfl | hl
  · exact h.1
  · exact h.2 l hl ▸ y.isCutSystem.1 hl

/-- A map with a potential for the bands of a system has one for the bands of the system with a
curve replaced by a disjoint one, the labels being free generators. -/
theorem IsDisjointStepAt.hasPotential (h : IsDisjointStepAt i x y)
    {e : Fin n → ℝ × ℝ → F} {he : ∀ l, IsAnnularBand (𝓡 2) (e l)}
    {hd : Pairwise fun j l => Disjoint ((he j).parallel 0).range ((he l).parallel 0).range}
    (hex : ∀ l, ((he l).parallel 0).range = (x.curve l).range)
    {e' : Fin n → ℝ × ℝ → F} {he' : ∀ l, IsAnnularBand (𝓡 2) (e' l)}
    {hd' : Pairwise fun j l => Disjoint ((he' j).parallel 0).range ((he' l).parallel 0).range}
    (hey : ∀ l, ((he' l).parallel 0).range = (y.curve l).range)
    {Z : Type} [TopologicalSpace Z] {f : Z → F} (hf : Continuous f)
    (hp : (bandWalls he hd).HasPotential FreeGroup.of f) :
    (bandWalls he' hd').HasPotential FreeGroup.of f := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  -- the bands of all the curves together
  let E : Option (Fin n) → ℝ × ℝ → F := fun k => k.elim (e' i) e
  let E' : Option (Fin n) → ℝ × ℝ → F :=
    fun k => k.elim (e' i) fun l => if l = i then e i else e' l
  have hE : ∀ k, IsAnnularBand (𝓡 2) (E k) := by rintro (_ | l); exacts [he' i, he l]
  have hE' : ∀ k, IsAnnularBand (𝓡 2) (E' k) := by
    rintro (_ | l)
    · exact he' i
    · simp only [E', Option.elim_some]
      split_ifs
      exacts [he i, he' l]
  have hnone : ∀ l, Disjoint ((he l).parallel 0).range ((he' i).parallel 0).range := fun l => by
    rw [hex, hey]
    exact h.disjoint l
  have hsame : ∀ k, ((hE' k).parallel 0).range = ((hE k).parallel 0).range := by
    rintro (_ | l)
    · rfl
    · show range (fun t => (if l = i then e i else e' l) (t, 0)) = ((he l).parallel 0).range
      split_ifs with hl
      · subst hl; rfl
      · exact (hey l).trans ((h.2 l hl).symm.trans (hex l).symm)
  have hdE : Pairwise fun j k => Disjoint ((hE j).parallel 0).range ((hE k).parallel 0).range := by
    rintro (_ | j) (_ | k) hjk
    exacts [absurd rfl hjk, (hnone k).symm, hnone j, hd fun e => hjk (congrArg some e)]
  have hdE' : Pairwise fun j k => Disjoint ((hE' j).parallel 0).range ((hE' k).parallel 0).range :=
    fun j k hjk => by simpa only [hsame] using hdE hjk
  -- the two parts of the complement
  set Ω := (⋃ l, (x.curve l).range)ᶜ with hΩ
  set γ := (he' i).parallel 0
  set W := Ω \ γ.range with hW
  have hΩo : IsOpen Ω :=
    (isClosed_iUnion_of_finite fun l => (x.curve l).isCompact_range.isClosed).isOpen_compl
  have hWo : IsOpen W := hΩo.sdiff γ.isCompact_range.isClosed
  have hγΩ : ∀ t, e' i (t, 0) ∈ Ω := fun t hm => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hnone l) (hex l ▸ hl) ⟨t, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := (he' i).exists_image_prod_subset hΩo hγΩ
  set P := e' i '' (univ ×ˢ Ioo 0 δ)
  set N := e' i '' (univ ×ˢ Ioo (-δ) 0)
  have hPW : P ⊆ W := subset_inter
    ((image_mono (prod_mono subset_rfl (Ioo_subset_Ioo (by linarith) le_rfl))).trans hsub)
    ((he' i).image_prod_subset_compl (γ := γ) (fun _ => rfl) (by simp))
  have hNW : N ⊆ W := subset_inter
    ((image_mono (prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hδ.le))).trans hsub)
    ((he' i).image_prod_subset_compl (γ := γ) (fun _ => rfl) (by simp))
  set p₀ := e' i (0, δ / 2)
  have hp₀ : p₀ ∈ P := ⟨(0, δ / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩
  set A := connectedComponentIn W p₀
  have hPA : P ⊆ A := ((he' i).isConnected_image_prod
    (isConnected_Ioo hδ)).isPreconnected.subset_connectedComponentIn hp₀ hPW
  have hNA : Disjoint N A := by
    by_contra hmeet
    obtain ⟨z, hzN, hzA⟩ := not_disjoint_iff.1 hmeet
    have hNA' : N ⊆ A := fun v hv => by
      show v ∈ connectedComponentIn W p₀
      rw [connectedComponentIn_eq hzA]
      exact ((he' i).isConnected_image_prod
        (isConnected_Ioo (by linarith : -δ < 0))).isPreconnected.subset_connectedComponentIn
          hzN hNW hv
    set T := e' i '' (univ ×ˢ Ioo (-δ) δ)
    have hT : T ⊆ A ∪ γ.range := by
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      rcases lt_trichotomy q.2 0 with h0 | h0 | h0
      · exact .inl (hNA' ⟨q, ⟨trivial, hq.1, h0⟩, rfl⟩)
      · exact .inr ⟨q.1, congrArg (e' i) (Prod.ext rfl h0.symm : ((q.1, 0) : ℝ × ℝ) = q)⟩
      · exact .inl (hPA ⟨q, ⟨trivial, h0, hq.2⟩, rfl⟩)
    have hrest : IsOpen (W \ A) := isOpen_iff_forall_mem_open.2 fun v hv =>
      ⟨connectedComponentIn W v, fun w hw => ⟨connectedComponentIn_subset _ _ hw, fun hwA => by
        refine hv.2 ?_
        show v ∈ connectedComponentIn W p₀
        rw [connectedComponentIn_eq hwA, ← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn hv.1⟩, hWo.connectedComponentIn,
        mem_connectedComponentIn hv.1⟩
    have hWA : W ⊆ A := fun v hv => by_contra fun hvA => by
      obtain ⟨w, -, hw, hw'⟩ := x.isCutSystem.2.isPreconnected (W \ A) (A ∪ T) hrest
        (hWo.connectedComponentIn.union
          ((he' i).isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)))
        (fun w hw => by
          by_cases hwγ : w ∈ γ.range
          · obtain ⟨t, rfl⟩ := hwγ
            exact .inr (.inr ⟨(t, 0), ⟨trivial, neg_lt_zero.2 hδ, hδ⟩, rfl⟩)
          · by_cases hwA : w ∈ A
            exacts [.inr (.inl hwA), .inl ⟨⟨hw, hwγ⟩, hwA⟩])
        ⟨v, hv.1, hv, hvA⟩ ⟨p₀, (hPW hp₀).1, .inl (hPA hp₀)⟩
      rcases hw' with hw' | hw'
      · exact hw.2 hw'
      · exact (hT hw').elim hw.2 hw.1.2
    have hWA' : W = A := Subset.antisymm hWA (connectedComponentIn_subset _ _)
    refine x.maximal γ (fun l => by rw [← hex]; exact hnone l) ?_
    show IsPreconnected W
    rw [hWA']
    exact isPreconnected_connectedComponentIn
  -- the factor
  let u : F → FreeGroup (Fin n) := fun v => if v ∈ A then 1 else FreeGroup.of i
  have hu : ∀ v, (∀ k, v ∉ ((hE k).parallel 0).range) → ∀ᶠ v' in 𝓝 v, u v' = u v := fun v hv => by
    have hvW : v ∈ W := ⟨fun hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact hv (some l) (by show v ∈ ((he l).parallel 0).range; rwa [hex]), hv none⟩
    by_cases hvA : v ∈ A
    · filter_upwards [hWo.connectedComponentIn.mem_nhds hvA] with v' hv'
      simp [u, show v' ∈ A from hv', hvA]
    · filter_upwards [hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hvW)] with v' hv'
      have : v' ∉ A := fun hA => hvA (by
        show v ∈ connectedComponentIn W p₀
        rw [connectedComponentIn_eq hA, ← connectedComponentIn_eq hv']
        exact mem_connectedComponentIn hvW)
      simp [u, this, hvA]
  obtain ⟨a, ha, htr⟩ := exists_bandWalls_transfer (hd := hdE) (hd' := hdE') hsame
    (fun k => k.elim (FreeGroup.of i) fun l => if l = i then 1 else FreeGroup.of l) hu
  have hanone : a none = 1 := ha none rfl fun v hv => by
    obtain ⟨t, rfl⟩ := hv
    filter_upwards [((he' i).isLocalDiffeomorph.isOpenMap _
      (isOpen_univ.prod isOpen_Ioo)).mem_nhds
        (⟨(t, 0), ⟨trivial, neg_lt_zero.2 hδ, hδ⟩, rfl⟩ :
          γ t ∈ e' i '' (univ ×ˢ Ioo (-δ) δ))] with v' hv'
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hv'
    constructor
    · intro hm
      have hm' : q.2 ∈ Ioi 0 := (he' i).apply_mem_image_prod_iff.1 hm
      exact if_pos (hPA ⟨q, ⟨trivial, hm', hq.2⟩, rfl⟩)
    · intro hm hm0
      have hle : q.2 ≤ 0 := not_lt.1 fun hh => hm ((he' i).apply_mem_image_prod_iff.2 hh)
      have hne : q.2 ≠ 0 := fun h0 =>
        hm0 ⟨q.1, congrArg (e' i) (Prod.ext rfl h0.symm : ((q.1, 0) : ℝ × ℝ) = q)⟩
      exact if_neg (disjoint_left.1 hNA ⟨q, ⟨trivial, hq.1, lt_of_le_of_ne hle hne⟩, rfl⟩)
  -- the three steps
  obtain ⟨s, hs⟩ := hp
  have h₁ : (bandWalls hE hdE).IsPotential (fun k => k.elim 1 FreeGroup.of) f s :=
    (WallSystem.isPotential_reindex_iff (w := bandWalls he hd) (r := some) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) fun k hk => by
        rcases k with _ | l
        exacts [rfl, absurd rfl (hk l)]).2 hs
  have h₂ := h₁.map (FreeGroup.lift fun l => a (some l))
  have hcomp : (FreeGroup.lift fun l => a (some l)) ∘
      (fun k : Option (Fin n) => k.elim 1 FreeGroup.of) = a := by
    funext k
    rcases k with _ | l
    · simpa using hanone.symm
    · simp
  rw [hcomp] at h₂
  obtain ⟨s', hs'⟩ := htr hf ⟨_, h₂⟩
  have hr : ∀ l, E' (if l = i then none else some l) = e' l := fun l => by
    by_cases hl : l = i
    · subst hl; simp [E']
    · simp [E', hl]
  refine ⟨s', (WallSystem.isPotential_reindex_iff (w := bandWalls he' hd')
    (r := fun l => if l = i then none else some l) (fun l => ?_) (fun l => ?_) (fun l => ?_)
      fun k hk => ?_).1 hs'⟩
  · show range (fun t => E' _ (t, 0)) = range fun t => e' l (t, 0)
    rw [hr]
  · show E' _ '' _ = e' l '' _
    rw [hr]
  · by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  · rcases k with _ | l
    · exact absurd (if_pos rfl) (hk i)
    · by_cases hl : l = i
      · simp [hl]
      · exact absurd (if_neg hl) (hk l)

end Canon.CutVertex
