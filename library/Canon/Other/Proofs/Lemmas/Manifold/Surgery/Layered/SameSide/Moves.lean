import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Compare
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PathClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.Return
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Maximal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Crossing

/-!
# Systems of curves with potentials are joined to the given one by neutral steps

For a system with bands about it, the curves with a potential in the free group on its curves and
the words which carry the system into its chain of neutral steps have the moves of
`CutVertex.HasDiscMoves`. So systems of such curves are joined to it by neutral steps.

## Main results

* `CutVertex.hasDiscMoves`;
* `CutVertex.isNeutralChain_of_hasPotential`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {ι G : Type*}
  [Group G]

omit [Group G] in
/-- An isotopy to the identity is a homotopy from any map to its composite. -/
theorem IsCompactlyIsotopicToId.exists_homotopy {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) {Z : Type} [TopologicalSpace Z] {f : Z → F}
    (hf : Continuous f) :
    ∃ K : I × Z → F, Continuous K ∧ (∀ z, K (0, z) = f z) ∧ ∀ z, K (1, z) = h (f z) := by
  obtain ⟨Φ, hΦ, -, h0, h1, -⟩ := hh
  exact ⟨fun p => Φ p.1 (f p.2), hΦ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (hf.comp continuous_snd)),
    fun z => by simp [h0], fun z => by simp [h1]⟩

/-- Isotopies keep potentials. -/
theorem WallSystem.hasPotential_isotopy_iff [Finite ι] (w : WallSystem ι F) (a : ι → G) {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) {Z : Type} [TopologicalSpace Z] {f : Z → F}
    (hf : Continuous f) : w.HasPotential a (h ∘ f) ↔ w.HasPotential a f := by
  obtain ⟨K, hK, h0, h1⟩ := hh.exists_homotopy hf
  constructor
  · intro hp
    have := WallSystem.HasPotential.of_homotopy (w := w) (a := a)
      (K := fun p => K (unitInterval.symm p.1, p.2))
      (hK.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
      (by simpa [Function.comp_def, h1] using hp)
    simpa [h0] using this
  · intro hp
    have := WallSystem.HasPotential.of_homotopy (w := w) (a := a) hK (by simpa [h0] using hp)
    simpa [Function.comp_def, h1] using this

/-- Potentials of a curve and of the composite with a diffeomorphism onto it. -/
theorem WallSystem.hasPotential_range_iff (w : WallSystem ι F) (a : ι → G)
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {γ δ : SimpleClosedCurve (𝓡 2) F} (h : φ '' γ.range = δ.range) :
    w.HasPotential a (φ ∘ Subtype.val : γ.range → F) ↔
      w.HasPotential a (Subtype.val : δ.range → F) := by
  have hm : ∀ z : δ.range, φ.symm z ∈ γ.range := fun z => by
    obtain ⟨v, hv, e⟩ : (z : F) ∈ φ '' γ.range := h.symm ▸ z.2
    rw [← e, φ.symm_apply_apply]
    exact hv
  constructor
  · intro hp
    have := hp.comp (g := fun z : δ.range => (⟨φ.symm z, hm z⟩ : γ.range))
      ((φ.symm.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _)
    simpa [Function.comp_def] using this
  · intro hp
    exact hp.comp (g := fun z : γ.range => (⟨φ z, h ▸ mem_image_of_mem φ z.2⟩ : δ.range))
      ((φ.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _)

namespace CutVertex

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {n : ℕ} {x : CutVertex n F}
  {e : Fin n → ℝ × ℝ → F} {he : ∀ l, IsAnnularBand (𝓡 2) (e l)}
  {hd : Pairwise fun j l => Disjoint ((he j).parallel 0).range ((he l).parallel 0).range}

/-- The curves with a potential and the words carrying a system into its chain have the moves
which replace its curves. -/
theorem hasDiscMoves [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (hex : ∀ l, ((he l).parallel 0).range = (x.curve l).range) :
    x.HasDiscMoves
      (fun γ => (bandWalls he hd).HasPotential FreeGroup.of (Subtype.val : γ.range → F))
      (fun s => (x.map (TwistWord.toDiffeomorph s)).IsNeutralChain x) where
  nil := isNeutralChain_map_id x fun p => rfl
  append {s t} hs ht :=
    ((isNeutralChain_map_map x fun p => (TwistWord.toDiffeomorph_append s t p).symm).symm.trans
      (hs.map (TwistWord.toDiffeomorph t))).trans ht
  of_isotopy {h γ δ} hh hγδ hγ := by
    obtain ⟨φ, rfl⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
    exact (WallSystem.hasPotential_range_iff _ _ φ hγδ).1
      ((WallSystem.hasPotential_isotopy_iff _ _ hh continuous_subtype_val).2 hγ)
  exists_return {γ} hγ ht hmeet := x.exists_return_of_hasPotential o hex hγ ht hmeet
  exists_slide i γ hγ hpre := by
    classical
    set c : Fin n → SimpleClosedCurve (𝓡 2) F := fun l => if l = i then γ else x.curve l
    have hci : c i = γ := if_pos rfl
    have hcl : ∀ l, l ≠ i → c l = x.curve l := fun l hl => if_neg hl
    have hcompl : (⋃ l, (c l).range)ᶜ = x.complExcept i \ γ.range := by
      ext p
      constructor
      · refine fun h => ⟨fun hm => ?_, fun hp => h (mem_iUnion.2 ⟨i, hci.symm ▸ hp⟩)⟩
        obtain ⟨l, hl, hp⟩ := mem_iUnion₂.1 hm
        exact h (mem_iUnion.2 ⟨l, (hcl l hl).symm ▸ hp⟩)
      · intro h hm
        obtain ⟨l, hp⟩ := mem_iUnion.1 hm
        rcases eq_or_ne l i with rfl | hl
        · exact h.2 (hci ▸ hp)
        · exact h.1 (mem_iUnion₂.2 ⟨l, hl, hcl l hl ▸ hp⟩)
    have hcut : IsCutSystem c := by
      refine ⟨fun j l hjl => ?_, ?_⟩
      · rcases eq_or_ne j i with rfl | hj
        · rw [hci, hcl l hjl.symm]
          exact (hγ l).symm
        · rcases eq_or_ne l i with rfl | hl
          · rw [hci, hcl j hj]
            exact hγ j
          · rw [hcl j hj, hcl l hl]
            exact x.isCutSystem.1 hjl
      · rw [hcompl]
        refine ⟨?_, hpre⟩
        by_contra hemp
        refine x.maximal γ hγ ?_
        rw [not_nonempty_iff_eq_empty] at hemp
        have : (⋃ l, (x.curve l).range)ᶜ \ γ.range = ∅ := subset_empty_iff.1 (hemp ▸
          sdiff_subset_sdiff_left (x.complExcept_diff_range i ▸ sdiff_subset))
        rw [this]
        exact isPreconnected_empty
    set y := CutVertex.ofCutSystem o x hcut
    have hstep : IsDisjointStepAt i x y :=
      ⟨show Disjoint _ (c i).range from hci ▸ hγ i,
        fun j hj => show _ = (c j).range from (hcl j hj).symm ▸ rfl⟩
    obtain ⟨v, h, -, hh, hv⟩ := exists_word_image_eq o x.isCutSystem y.isCutSystem
    set T := TwistWord.toDiffeomorph v
    refine ⟨v, ?_, fun δ => ?_, h, hh, (hv i).trans (congrArg _ hci), fun l hl =>
      (hv l).trans (congrArg _ (hcl l hl))⟩
    · refine (IsNeutralChain.of_isotopyStep ⟨h, Equiv.refl _, hh, fun l => ?_⟩ :
        (x.map T).IsNeutralChain y).trans (Relation.ReflTransGen.single
          (.inr ⟨i, Equiv.refl _, hstep.symm.1, hstep.symm.2⟩))
      rw [range_map_curve, Equiv.refl_apply]
      exact hv l
    obtain ⟨φ, rfl⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
    set ψ := T.trans φ
    have hb' : ∀ l, IsAnnularBand (𝓡 2) (ψ ∘ e l) := fun l => (he l).diffeomorph_comp ψ
    have hey : ∀ l, ((hb' l).parallel 0).range = (y.curve l).range := fun l => by
      rw [← hv l, image_image, ← hex l]
      exact range_comp ψ (fun t => e l (t, 0))
    have hd' : Pairwise fun j l => Disjoint ((hb' j).parallel 0).range ((hb' l).parallel 0).range :=
      fun j l hjl => by simpa only [hey] using y.isCutSystem.1 hjl
    rw [← WallSystem.hasPotential_range_iff (bandWalls he hd) FreeGroup.of T
        (γ := δ) (δ := δ.mapDiffeomorph T) (δ.range_mapDiffeomorph T).symm,
      ← WallSystem.hasPotential_isotopy_iff _ _ hh
        (T.contMDiff.continuous.comp continuous_subtype_val)]
    have hc : Continuous (ψ ∘ Subtype.val : δ.range → F) :=
      ψ.contMDiff.continuous.comp continuous_subtype_val
    refine Iff.trans ?_
      (bandWalls_hasPotential_comp_iff (hd := hd) (he' := hb') (hd' := hd')
        continuous_subtype_val ψ fun l => rfl)
    exact ⟨hstep.hasPotential hex hey hc, hstep.symm.hasPotential hey hex hc⟩

/-- A system whose curves have potentials for bands about another is joined to it by neutral
steps. -/
theorem isNeutralChain_of_hasPotential [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (hex : ∀ l, ((he l).parallel 0).range = (x.curve l).range) (y : CutVertex n F)
    (hy : ∀ k, (bandWalls he hd).HasPotential FreeGroup.of
      (Subtype.val : (y.curve k).range → F)) : x.IsNeutralChain y := by
  obtain ⟨s, hs, hsy⟩ := (hasDiscMoves o hex).exists_word o y hy
  exact (IsNeutralChain.symm hs).trans (IsNeutralChain.of_isotopyStep hsy)

end CutVertex

end Canon
