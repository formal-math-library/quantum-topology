/-
The meridian of the innermost piece stays outside the rational derived series.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Ambient
import Canon.Lemmas.TopologicalTheories.Rank.Cut.Piece
import Canon.Lemmas.TopologicalTheories.Rank.InfectionModule.Loops
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Topology.CircleClass

/-!
# The depth of the base of a chain

In a space `Y` the innermost piece of a chain of height `n` lies `n` terms deeper in the rational
derived series than the chain, and if one step never lets the curve of a piece fall too deep, its
meridian lies no deeper than that.

## Main results

* `FarTopology.Rank.loopIn_iff_of_homotopic`: freely homotopic loops lie equally deep.
* `FarTopology.Rank.IsPiece.comp`, `FarTopology.Rank.Agrees.comp`: pieces of pieces.
* `FarTopology.Rank.exists_base_of_chain`: the base piece and its depth.
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite TopologicalFour
open TopologicalFour.InfiniteRank TopManifold

noncomputable section

namespace FarTopology.Rank

variable {Y P Q : Type} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]

/-- A change of base point keeps the terms of the rational derived series. -/
theorem fundamentalGroupMulEquivOfPath_mem_iff {x y : Y} (δ : Path x y) (t : ℕ)
    (g : FundamentalGroup Y x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath δ g ∈
        rationalDerivedSeries (FundamentalGroup Y y) t ↔
      g ∈ rationalDerivedSeries (FundamentalGroup Y x) t := by
  set Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath δ
  refine ⟨fun h => ?_, fun h => map_rationalDerivedSeries_le Φ.toMonoidHom t ⟨g, h, rfl⟩⟩
  exact map_rationalDerivedSeries_le Φ.symm.toMonoidHom t ⟨_, h, Φ.symm_apply_apply g⟩

/-- Freely homotopic loops lie in the same terms of the rational derived series. -/
theorem loopIn_iff_of_homotopic {β β' : C(Circle, Y)} (h : β.Homotopic β') (t : ℕ) :
    LoopIn t β ↔ LoopIn t β' := by
  obtain ⟨F⟩ := h
  have e : loopClass β' =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (F.evalAt 1) (loopClass β) :=
    FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F 1 (loopClass (.id Circle))
  rw [LoopIn, LoopIn, e, fundamentalGroupMulEquivOfPath_mem_iff]

/-- A piece of a piece is a piece. -/
theorem IsPiece.comp {e : C(P, Y)} (he : IsPiece e) {e' : C(Q, P)} (he' : IsPiece e') :
    IsPiece (e.comp e') := by
  refine ⟨he.1.comp he'.1, fun q hq => he.2.1 (he'.2.1 hq), ?_⟩
  have h := he'.2.2.isOpen_range
  have : Topology.IsOpenEmbedding (Set.MapsTo.restrict e' _ _ he'.2.1) := by
    refine .of_isEmbedding_isOpenMap ?_ fun U hU => ?_
    · exact (he'.1.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
    · refine isOpen_induced_iff.2 ⟨_, he'.2.2.isOpenMap U hU, ?_⟩
      ext p
      simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Subtype.ext_iff,
        Set.mem_compl_iff, Set.domRestrict_apply]
      constructor
      · rintro ⟨a, h, hU, he⟩
        exact ⟨a, h, hU, he⟩
      · rintro ⟨a, h, hU, he⟩
        exact ⟨a, h, hU, he⟩
  exact he.2.2.comp this

/-- The signs of agreement of pieces of pieces multiply. -/
theorem Agrees.comp {e : C(P, Y)} (he : IsPiece e) {e' : C(Q, P)} (he' : IsPiece e') {s s' : ℤ}
    {z : singularChain Y 4} {z₁ : singularChain P 4} {z₂ : singularChain Q 4}
    (h : Agrees e s z₁ z) (h' : Agrees e' s' z₂ z₁) : Agrees (e.comp e') (s * s') z₂ z := by
  obtain ⟨u, w, hu, rfl⟩ := h
  obtain ⟨u', w', hu', rfl⟩ := h'
  refine ⟨s • singularChainPush 4 e u' + u, s • singularChainPush 5 e w' + w, ?_, ?_⟩
  · refine add_mem (Submodule.smul_mem _ _ (singularChainsIn_mono ?_ 4
      (map_mem_singularChainsIn_image e hu'))) (singularChainsIn_mono ?_ 4 hu)
    · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      exact hp ⟨q, hq, he.1.injective hqp⟩
    · rintro p hp ⟨q, hq, rfl⟩
      exact hp ⟨e' q, he'.2.1 hq, rfl⟩
  · have hc : ((TopCat.toSSet.map (TopCat.ofHom (e.comp e'))).app (op ⦋4⦌) : _ → _) =
        (TopCat.toSSet.map (TopCat.ofHom e)).app (op ⦋4⦌) ∘
          (TopCat.toSSet.map (TopCat.ofHom e')).app (op ⦋4⦌) := rfl
    rw [map_add (singularChainBoundary Y 5), map_smul, singularChainBoundary_singularChainPush, hc,
      Finsupp.mapDomain_comp]
    show s • singularChainPush 4 e (s' • Finsupp.mapDomain _ z₂ + u' +
      singularChainBoundary P 5 w') + u + singularChainBoundary Y 5 w = _
    rw [map_add, map_add, map_zsmul, smul_add, smul_add, smul_smul]
    show (s * s') • singularChainPush 4 e _ + _ + _ + _ + _ =
      (s * s') • singularChainPush 4 e _ + _ + _
    abel

/-- A piece that is trivial on first homology lies one term deeper. -/
theorem map_mem_rationalDerivedSeries_succ {e : C(P, Y)} {e' : C(Q, P)} (hk : KillsAbelian e')
    {t : ℕ}
    (hdeep : ∀ p g, FundamentalGroup.map e p g ∈ rationalDerivedSeries (FundamentalGroup Y (e p)) t)
    (q : Q) (g : FundamentalGroup Q q) :
    FundamentalGroup.map (e.comp e') q g ∈
      rationalDerivedSeries (FundamentalGroup Y (e (e' q))) (t + 1) := by
  have hg : FundamentalGroup.map e' q g ∈ commutator (FundamentalGroup P (e' q)) := by
    rw [← Abelianization.ker_of]
    exact DFunLike.congr_fun (hk q _ Abelianization.of) g
  rw [FundamentalGroup.map_comp_apply]
  refine commutator_le_rationalDerivedSeries_succ t ?_
  have h := Subgroup.mem_map_of_mem (FundamentalGroup.map e (e' q)) hg
  rw [commutator_def, Subgroup.map_commutator] at h
  have hle : (⊤ : Subgroup (FundamentalGroup P (e' q))).map (FundamentalGroup.map e (e' q)) ≤
      rationalDerivedSeries (FundamentalGroup Y (e (e' q))) t := by
    rintro _ ⟨y, -, rfl⟩
    exact hdeep _ y
  exact Subgroup.commutator_mono hle hle h

/-- **The depth step** holds in `Y` with the cycle `z` for the classes that `F` grants to a piece:
a piece with a cyclic root module whose generator survives keeps its curve one term further. -/
def HasDepthStep (z : singularChain Y 4) (d : ℕ)
    (F : ∀ {P : Type} [TopologicalSpace P], C(P, Y) → Prop) : Prop :=
  ∀ {M P : Type} [TopologicalSpace M] [TopologicalSpace P] {i : C(M, P)},
    TopManifold.IsH1Bordism i → ∀ {zP : singularChain P 4},
    TopManifold.IsRhoInvariant.IsRelativeFundamentalCycle zP → ∀ {α μ : C(Circle, M)},
    HasCyclicRootModule M α → Generates μ → ∀ {e : C(P, Y)}, IsPiece e → ∀ {s : ℤ}, s ≠ 0 →
    Agrees e s zP z → ∀ {t : ℕ}, t < d → F e →
    (∀ p g, FundamentalGroup.map e p g ∈ rationalDerivedSeries (FundamentalGroup Y (e p)) t) →
    ¬ LoopIn (t + 1) ((e.comp i).comp μ) → ¬ LoopIn (t + 2) ((e.comp i).comp α)

/-- **The base of a chain.** A chain of height `j` in `Y` has a base piece inside it, with the
sign of the chain; it lies `j` terms deeper than the chain. If also the generator of the chain
is no deeper and every piece between the base and the chain has the classes for the depth step,
the meridian of the base is no deeper. -/
theorem exists_base_of_chain {z : singularChain Y 4} {d : ℕ}
    {F : ∀ {P : Type} [TopologicalSpace P], C(P, Y) → Prop} (hstep : HasDepthStep z d F)
    (m j : ℕ) {M P : Type} [TopologicalSpace M] [TopologicalSpace P] {i : C(M, P)}
    {zP : singularChain P 4} (hc : IsChain m j i zP) {e : C(P, Y)} (he : IsPiece e) {s : ℤ}
    (hs : s ≠ 0) (hag : Agrees e s zP z) {μ : C(Circle, M)} (hμ : Generates μ) :
    ∃ (M₀ P₀ : Type) (_ : TopologicalSpace M₀) (_ : TopologicalSpace P₀) (i₀ : C(M₀, P₀))
      (z₀ : singularChain P₀ 4) (e₀ : C(P₀, Y)) (μ₀ : C(Circle, M₀)),
      IsBase m i₀ z₀ ∧ IsPiece e₀ ∧ Agrees e₀ s z₀ z ∧ Generates μ₀ ∧
      Set.range e₀ ⊆ Set.range e ∧ e₀ '' (boundary 4 P₀)ᶜ ⊆ e '' (boundary 4 P)ᶜ ∧
      ∀ t, (∀ p g,
          FundamentalGroup.map e p g ∈ rationalDerivedSeries (FundamentalGroup Y (e p)) t) →
        (∀ p g, FundamentalGroup.map e₀ p g ∈
          rationalDerivedSeries (FundamentalGroup Y (e₀ p)) (t + j)) ∧
        (t + j ≤ d →
          (∀ {P' : Type} [TopologicalSpace P'] (e' : C(P', Y)), IsPiece e' →
            e₀ '' (boundary 4 P₀)ᶜ ⊆ e' '' (boundary 4 P')ᶜ → Set.range e' ⊆ Set.range e → F e') →
          ¬ LoopIn (t + 1) ((e.comp i).comp μ) →
            ¬ LoopIn (t + j + 1) ((e₀.comp i₀).comp μ₀)) := by
  induction j generalizing M P s with
  | zero =>
    exact ⟨M, P, _, _, i, zP, e, μ, hc, he, hag, hμ, subset_rfl, subset_rfl,
      fun t hdeep => ⟨hdeep, fun _ _ hout => hout⟩⟩
  | succ j ih =>
    obtain ⟨hsol, hzP, -, α, hα, M', P', tM', tP', i', z', e', μ', hc', he', hk, hμ', hag',
      hhom⟩ := hc
    obtain ⟨M₀, P₀, tM₀, tP₀, i₀, z₀, e₀, μ₀, hb, he₀, hag₀, hμ₀, hr, hint, hrec⟩ :=
      ih hc' (he.comp he') hs (by simpa using hag.comp he he' hag') hμ'
    have hint' : (e.comp e') '' (boundary 4 P')ᶜ ⊆ e '' (boundary 4 P)ᶜ := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨e' p, he'.2.1 hp, rfl⟩
    have hr' : Set.range (e.comp e') ⊆ Set.range e := by
      rintro _ ⟨p, rfl⟩
      exact ⟨e' p, rfl⟩
    refine ⟨M₀, P₀, tM₀, tP₀, i₀, z₀, e₀, μ₀, hb, he₀, hag₀, hμ₀, hr.trans hr',
      hint.trans hint', fun t hdeep => ?_⟩
    have hadd : t + 1 + j = t + (j + 1) := by omega
    obtain ⟨h₁, h₂⟩ := hrec (t + 1) (map_mem_rationalDerivedSeries_succ hk hdeep)
    rw [hadd] at h₁ h₂
    refine ⟨h₁, fun ht hF hout => h₂ ht (fun e'' he'' h h' => hF e'' he'' h (h'.trans hr')) ?_⟩
    refine mt (loopIn_iff_of_homotopic ((ContinuousMap.Homotopic.refl e).comp hhom) (t + 2)).2 ?_
    exact hstep hsol.isH1Bordism hzP hα hμ he hs hag (by omega)
      (hF e he (hint.trans hint') subset_rfl) hdeep hout

end FarTopology.Rank

end
