/-
The decorated points as representations of the fundamental group.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroupExists
import Canon.Lemmas.Skein.RogerYang.Independence.DecoratedFraming
import Canon.Lemmas.Skein.RogerYang.Independence.DeckLoops
import Canon.Lemmas.Skein.RogerYang.Independence.PeripheralSlice
import Canon.Lemmas.Surface.SpaceImmersion

/-!
# Decorated Teichmüller space inside the relative character variety

For a punctured surface with an ideal triangulation, every decorated point gives a representation
of the fundamental group with trace minus two around the punctures.  Along a closed curve the
trace is twice the hyperbolic cosine of half the length up to a constant sign, and one invariant
function that is nonzero at all these representations turns every invariant function vanishing at
them into zero on all representations with trace minus two around the punctures.

## Main statements

* `Skein.RogerYang.exists_decoratedMap`: the representations, their traces and the vanishing.
* `Skein.RogerYang.isParabolicAtPunctures_iff`: one loop around every puncture suffices.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Filter Topology Set Matrix FareySet FareySet.IdealTriangulation Teichmuller
  FundamentalGroup

noncomputable section

namespace Skein.RogerYang

open RelativeVariety (trace_map_inv trace_map_eq_of_isConj)

/-- The trace of `r` at every loop around one puncture is minus two. -/
def IsParabolicAtPunctures {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    (ι : S → Sbar) {x₀ : S} (r : FundamentalGroup S x₀ →* SL(2, ℂ)) : Prop :=
  ∀ (E : ℂ → Sbar) (c : C(Circle, S)) (w : FundamentalGroup S x₀), IsOpenEmbedding E →
    E 0 ∉ range ι → (∀ z ≠ 0, E z ∈ range ι) → (∀ z : Circle, ι (c z) = E z) →
    RepresentsLoop w c → (r w).1.trace = -2

section Group

variable {G H : Type*} [Group G] [Group H]

/-- An invariant regular function pulled back along a homomorphism is invariant regular. -/
theorem comp_mem_invariantRing (φ : H →* G) {f : (H →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ CharacterVariety.invariantRing H) :
    (fun r : G →* SL(2, ℂ) => f (r.comp φ)) ∈ CharacterVariety.invariantRing G := by
  rw [CharacterVariety.invariantRing_eq_adjoin_character] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    exact CharacterVariety.character_apply_mem_invariantRing (φ a)
  | algebraMap z => exact Subalgebra.algebraMap_mem _ z
  | add f f' _ _ hf hf' => exact add_mem hf hf'
  | mul f f' _ _ hf hf' => exact mul_mem hf hf'

end Group

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]

/-- **The map from decorated Teichmüller space.** -/
theorem exists_decoratedMap (o : Manifold.Orientation (𝓡 2) Sbar) {S : Type*} [TopologicalSpace S]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {F K : Type*} [Fintype K]
    (lam : Surface.IdealTriangulation S F K) (x₀ : S) :
    ∃ ρ : DecoratedSpace ι → FundamentalGroup S x₀ →* SL(2, ℂ),
      Nonempty (DecoratedSpace ι) ∧
      (∀ (c : C(Circle, S)) (w : FundamentalGroup S x₀), RepresentsLoop w c →
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ x : DecoratedSpace ι, (ρ x w).1.trace =
          σ * ((2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) : ℝ) : ℂ)) ∧
      (∀ x, IsParabolicAtPunctures ι (ρ x)) ∧
      ∃ Gd ∈ CharacterVariety.invariantRing (FundamentalGroup S x₀), (∀ x, Gd (ρ x) ≠ 0) ∧
        (∀ r r' : FundamentalGroup S x₀ →* SL(2, ℂ), IsParabolicAtPunctures ι r →
          IsParabolicAtPunctures ι r' → (∀ a, r' a = r a ∨ r' a = -r a) → Gd r' = Gd r) ∧
        ∀ f ∈ CharacterVariety.invariantRing (FundamentalGroup S x₀), (∀ x, f (ρ x) = 0) →
          ∀ r, IsParabolicAtPunctures ι r → f r * Gd r = 0 := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, m, T₀, π, -, hπ, hL, -⟩ :=
    exists_isLiftOfSide_hasFaceLifts lam
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  -- the signs of one point
  obtain ⟨Φ, xb, hm, -⟩ := exists_isVectorModel_pennerVec (j := ι) hS T hπ hL B
    (lam := fun _ => 1) fun _ => one_pos
  obtain ⟨hpA, -⟩ := hm.forget_eq
  obtain ⟨jj, N, hj, hN, hinj, htr⟩ := hS.1.exists_immersion_transverse o
  obtain ⟨D, Ψ, -, -, hsg⟩ := Classical.exists_isSpinGroup hS hpA hj hN hinj htr
  obtain ⟨M, ε, -, hε1, hM, hpar⟩ := hm.exists_baseSign hsg.isUniformization hsg.neg_one_notMem
    hsg.neg_shear_mem
  have hε : ∀ a c, ε a c * ε a c = 1 := fun a c => mul_self_eq_one_iff.2 (hε1 a c)
  have hu : ∀ c, pennerVec T (fun _ => 1) B c ≠ 0 := fun c h => by
    obtain ⟨c₁, c₂, -, h12, -, -⟩ := T.exists_three
    obtain ⟨d, hd⟩ : ∃ d, c ≠ d := by
      by_cases hc : c = c₁
      exacts [⟨c₂, hc ▸ h12⟩, ⟨c₁, hc⟩]
    refine vecDet_pennerVec_ne_zero T (fun _ => one_pos) B hd ?_
    simp [h, vecDet]
  have hcoc : ∀ a b c, ε (a * b) c = ε a (b • c) * ε b c := fun a b c => by
    refine smul_left_injective ℝ (hu ((a * b) • c)) ?_
    show ε (a * b) c • _ = (ε a (b • c) * ε b c) • _
    rw [← hM, map_mul, mobVec_mul, hM b c, mul_comm, ← smul_smul, mul_smul, ← hM a (b • c)]
    simp only [mobVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, Prod.mk.injEq]
    constructor <;> ring
  obtain ⟨ρ, hρpar, hρlen, Gd, hGd, hGd0, heven, hvan⟩ := exists_decoratedRep hS T hπ hL B hε hcoc
    hpar (z₀ := fun _ => 1) (fun _ => one_pos) fun a => ⟨M a, hM a⟩
  obtain ⟨e, he⟩ := T.isQuotientCoveringMap.toIsQuotientMap.surjective x₀
  set ψ := T.isQuotientCoveringMap.deckEquiv (⟨e, he⟩ : p ⁻¹' {x₀})
  -- a parabolic representation has trace minus two at the generators of the stabilisers
  have hstab : ∀ r : FundamentalGroup S x₀ →* SL(2, ℂ), IsParabolicAtPunctures ι r →
      ∀ (c : C) (t : G), MulAction.stabilizer G c = Subgroup.zpowers t →
        ((r.comp ψ.symm.toMonoidHom) t).1.trace = -2 := by
    intro r hr c t ht
    obtain ⟨E, cv, hE, h0, -, hmem, hcv, h | h⟩ :=
      hm.exists_punctureCircle_of_stabilizer hS (⟨e, he⟩ : p ⁻¹' {x₀}) ht
    · exact hr E cv _ hE h0 hmem hcv h
    · rw [← trace_map_inv]
      exact hr E cv _ hE h0 hmem hcv h
  have hinv : ∀ r : FundamentalGroup S x₀ →* SL(2, ℂ),
      (r.comp ψ.symm.toMonoidHom).comp ψ.toMonoidHom = r := fun r => by
    ext1 w
    exact congrArg r (ψ.symm_apply_apply w)
  refine ⟨fun x => (ρ x).comp ψ.toMonoidHom, ⟨xb⟩, fun c w hw => ?_, fun x E c w hE h0 hmem hc hw =>
    ?_, fun r => Gd (r.comp ψ.symm.toMonoidHom), comp_mem_invariantRing _ hGd, fun x => ?_,
    fun r r' hr hr' h => ?_, fun f hf h0 r hr => ?_⟩
  · obtain ⟨l, a, hl, ha⟩ := T.isQuotientCoveringMap.exists_deck_of_closedCurve c
    obtain ⟨σ, hσ, h⟩ := hρlen c l a hl ha
    refine ⟨σ, hσ, fun x => ?_⟩
    rw [← h x, ← trace_map_inv (ρ x) a]
    exact trace_map_eq_of_isConj (ρ x)
      (T.isQuotientCoveringMap.isConj_deckEquiv (⟨e, he⟩ : p ⁻¹' {x₀}) hw hl ha)
  · obtain ⟨d, t, ht, -, h | h⟩ :=
      hm.exists_stabilizer_of_punctureCircle hS (⟨e, he⟩ : p ⁻¹' {x₀}) hw hE h0 hmem hc
    · exact (trace_map_eq_of_isConj (ρ x) h).trans (hρpar x d t ht)
    · exact ((trace_map_eq_of_isConj (ρ x) h).trans (trace_map_inv _ _)).trans (hρpar x d t ht)
  · convert hGd0 x using 2
    ext1 a
    exact congrArg (ρ x) (ψ.apply_symm_apply a)
  · exact heven _ _ (fun c t ht => ⟨hstab r hr c t ht, hstab r' hr' c t ht⟩) fun a => h _
  · have := hvan _ (comp_mem_invariantRing ψ.toMonoidHom hf) h0 _ (hstab r hr)
    rwa [hinv] at this

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- **One loop around every puncture suffices.**  A representation has trace minus two around the
punctures as soon as it has it at one circle around each. -/
theorem isParabolicAtPunctures_iff {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) {F K : Type*} [Fintype K]
    (lam : Surface.IdealTriangulation S F K) {x₀ : S} {r : FundamentalGroup S x₀ →* SL(2, ℂ)} :
    IsParabolicAtPunctures ι r ↔ ∀ q ∉ range ι, ∃ (E : ℂ → Sbar) (c : C(Circle, S))
      (w : FundamentalGroup S x₀), IsOpenEmbedding E ∧ E 0 = q ∧ (∀ z ≠ 0, E z ∈ range ι) ∧
        (∀ z : Circle, ι (c z) = E z) ∧ RepresentsLoop w c ∧ (r w).1.trace = -2 := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, m, T₀, π, -, hπ, hL, -⟩ :=
    exists_isLiftOfSide_hasFaceLifts lam
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨Φ, xb, hm, -⟩ := exists_isVectorModel_pennerVec (j := ι) hS T hπ hL B
    (lam := fun _ => 1) fun _ => one_pos
  have : PathConnectedSpace S :=
    T.isQuotientCoveringMap.surjective.pathConnectedSpace T.isQuotientCoveringMap.continuous
  refine ⟨fun hr q hq => ?_, fun h E c w hE h0 hmem hc hw => ?_⟩
  · obtain ⟨pt, hpt, hrange, -⟩ := T.exists_punctureMap hS
    obtain ⟨d, rfl⟩ : q ∈ range pt := by rwa [hrange]
    obtain ⟨e, he⟩ := T.isQuotientCoveringMap.toIsQuotientMap.surjective x₀
    obtain ⟨k, T₁, π₁, hpat⟩ := T.exists_isPatternUnder hS.isOfType
    obtain ⟨t, ht, -⟩ := hpat.exists_stabilizer_eq_zpowers d
    have := T.cusp_neBot d
    have := t2Space_of_isPuncturedSurface hS
    obtain ⟨E, c, hE, hE0, hlim, hmem, hc, -⟩ :=
      hm.exists_punctureCircle_of_stabilizer hS (⟨e, he⟩ : p ⁻¹' {x₀}) ht
    obtain ⟨w, hw⟩ := exists_representsLoop x₀ c
    exact ⟨E, c, w, hE, tendsto_nhds_unique hlim (hpt d), hmem, hc, hw,
      hr E c w hE hE0 hmem hc hw⟩
  · obtain ⟨E', c', w', hE', hE0, hmem', hc', hw', htr⟩ := h (E 0) h0
    obtain ⟨e, he⟩ := T.isQuotientCoveringMap.toIsQuotientMap.surjective x₀
    set ψ := T.isQuotientCoveringMap.deckEquiv (⟨e, he⟩ : p ⁻¹' {x₀})
    obtain ⟨d, t, ht, hd, hwt⟩ :=
      hm.exists_stabilizer_of_punctureCircle hS (⟨e, he⟩ : p ⁻¹' {x₀}) hw hE h0 hmem hc
    obtain ⟨d', t', ht', hd', hwt'⟩ := hm.exists_stabilizer_of_punctureCircle hS
      (⟨e, he⟩ : p ⁻¹' {x₀}) hw' hE' (hE0 ▸ h0) hmem' hc'
    obtain ⟨pt, hpt, -, horb⟩ := T.exists_punctureMap hS
    have := T.cusp_neBot d
    have := T.cusp_neBot d'
    have := t2Space_of_isPuncturedSurface hS
    obtain ⟨b, rfl⟩ := (horb d d').1 (by
      rw [tendsto_nhds_unique (hpt d) hd, tendsto_nhds_unique (hpt d') hd', hE0])
    obtain ⟨u, rfl⟩ : ∃ u : G, t' = b * u * b⁻¹ := ⟨b⁻¹ * t' * b, by group⟩
    have hiff : ∀ x : G, x ∈ MulAction.stabilizer G (b • d) ↔
        b⁻¹ * x * b ∈ MulAction.stabilizer G d := fun x => by
      simp [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (ht ▸ (hiff (b * u * b⁻¹)).1
      (ht'.symm ▸ Subgroup.mem_zpowers _))
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (show b * t * b⁻¹ ∈ Subgroup.zpowers (b * u * b⁻¹)
      from ht' ▸ (hiff (b * t * b⁻¹)).2 (by
        rw [show b⁻¹ * (b * t * b⁻¹) * b = t by group, ht]
        exact Subgroup.mem_zpowers t))
    replace hi : t ^ i = u := hi.trans (by group)
    replace hl : u ^ l = t := by
      rw [conj_zpow] at hl
      simpa using hl
    have ht1 : t ≠ 1 := fun h => by
      obtain ⟨k, T₁, π₁, hpat⟩ := T.exists_isPatternUnder hS.isOfType
      obtain ⟨a, ha, ha'⟩ := hpat.exists_stabilizer_eq_zpowers d
      rw [ha, h, Subgroup.zpowers_one_eq_bot, Subgroup.zpowers_eq_bot] at ht
      exact one_ne_zero (ha' 1 (by rw [_root_.zpow_one, ht]))
    have hil : i * l = 1 := by
      by_contra hne
      have h1 : t ^ (i * l - 1) = 1 := by
        rw [_root_.zpow_sub_one, _root_.zpow_mul, hi, hl, mul_inv_cancel]
      refine ht1 (T.eq_one_of_pow_eq_one t (i * l - 1).natAbs (by omega) ?_)
      rcases Int.natAbs_eq (i * l - 1) with h | h <;> rw [h] at h1 <;> simpa using h1
    have hu : (r (ψ.symm u)).1.trace = (r (ψ.symm t)).1.trace := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hil with rfl | rfl
      · rw [← hi, _root_.zpow_one]
      · rw [← hi, _root_.zpow_neg_one, map_inv, trace_map_inv]
    have key : ∀ {w : FundamentalGroup S x₀} {t : G}, IsConj (ψ w) t ∨ IsConj (ψ w) t⁻¹ →
        (r w).1.trace = (r (ψ.symm t)).1.trace := fun {w t} h => by
      have hr' := fun {a b : G} (h : IsConj a b) =>
        trace_map_eq_of_isConj (r.comp ψ.symm.toMonoidHom) h
      have e : (r (ψ.symm (ψ w))).1.trace = (r w).1.trace := by rw [ψ.symm_apply_apply]
      rcases h with h | h
      · exact e.symm.trans (hr' h)
      · exact e.symm.trans ((hr' h).trans (trace_map_inv (r.comp ψ.symm.toMonoidHom) t))
    rw [key hwt, ← hu, ← htr, key hwt']
    exact (trace_map_eq_of_isConj (r.comp ψ.symm.toMonoidHom)
      (isConj_iff.2 ⟨b, rfl⟩ : IsConj u (b * u * b⁻¹)))

end Skein.RogerYang
