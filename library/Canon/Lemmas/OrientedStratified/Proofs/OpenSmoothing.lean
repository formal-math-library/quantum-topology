/-
Topological models of stratified manifolds become smooth along the strata.
-/
import Canon.Lemmas.OrientedStratified.OrientationInterior
import Canon.Lemmas.OrientedStratified.Proofs.StrataSmoothing

/-!
# Smoothing of stratified charts

An open embedding of a stratified Euclidean space of dimension at most three into a stratified
manifold that keeps the strata and their orientations becomes an isomorphism onto its image after an
isotopy of the Euclidean space that keeps the strata.  Labels that are constant along the strata
stay as they are.

## Main result

* `OrientedStratified.Stratification.exists_isOrientedIsoAt_of_isTopIsoAt`
-/

open Set Filter Topology SignedModel DecompositionSpace OrientedStratified

noncomputable section

universe u

/-- Isotopies keep the orientation of a topological manifold with only interior points. -/
theorem MaximalAtlas.isIsoAt_slice {j : ℕ} {M : Type*} [TopologicalSpace M] {C : Set (Fin j → ℝ)}
    (hC : C = fullSpace j ∨ C = halfSpace j) {a : MaximalAtlas (degreeGroupoid C) M}
    (ha : ∀ x, x ∈ interiorPoints a) {O : Set M} (Φ : SupportedIsotopy M O) (s : unitInterval)
    (x : M) : a.IsIsoAt a (Φ.slice s) x := by
  have h {b : MaximalAtlas (degreeGroupoid (fullSpace j)) M} : b.IsIsoAt b (Φ.slice s) x :=
    b.isIsoAt_isotopy (T := fun s => Φ.slice s) Φ.track.continuous.snd
      (fun s => (Φ.slice s).injective) Φ.slice_zero s x
  obtain rfl | rfl := hC
  · exact h
  · obtain ⟨b, rfl⟩ := exists_push_interiorChange_eq_of_degree a ha
    exact h.push _ _ _

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ}

/-- A map into an open part keeps the strata and their orientations if the map into the whole
manifold does. -/
theorem IsTopIsoAt.comap {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {S : Stratification C n X} {T : Stratification C n Z} {i : Y → X}
    (hi : IsOpenEmbedding i) {f : Z → Y} {z : Z} (h : T.IsTopIsoAt S (i ∘ f) z) :
    T.IsTopIsoAt (S.comap i hi) f z := by
  classical
  refine ⟨h.1, fun j hz => ?_⟩
  obtain ⟨φ, hφ, hφi⟩ := h.2 j hz
  let ι : (S.comap i hi).stratum j → S.stratum j := fun y => ⟨i y, y.2⟩
  have hι : IsOpenEmbedding ι := hi.restrictPreimage (S.stratum j)
  have hz' : i (f z) ∈ S.stratum j := (mem_stratum_iff h.1.self_of_nhds j).2 hz
  let ψ (y : T.stratum j) : (S.comap i hi).stratum j :=
    if hy : i (f y) ∈ S.stratum j then ⟨f y, hy⟩ else ⟨f z, hz'⟩
  have hψ : ∀ᶠ y : T.stratum j in 𝓝 ⟨z, hz⟩, (ψ y : Y) = f y :=
    (continuous_subtype_val.continuousAt.eventually h.1).mono fun y hy =>
      congrArg Subtype.val (dif_pos ((mem_stratum_iff hy j).2 y.2))
  have hψ' : ι ∘ ψ =ᶠ[𝓝 ⟨z, hz⟩] φ := by
    filter_upwards [hψ, hφ] with y h1 h2
    exact Subtype.ext ((congrArg i h1).trans h2.symm)
  have hψz : ψ ⟨z, hz⟩ = ⟨f z, hz'⟩ := dif_pos hz'
  refine ⟨ψ, hψ, ((MaximalAtlas.isIsoAt_comap (S.strataAtlas j) ι hι.isLocalHomeomorph
    _).topological).of_comp_left (hφi.congr hψ') ?_⟩
  exact hι.isInducing.continuousAt_iff.2 (hφi.continuousAt.congr hψ'.symm)

variable {X : Type} [TopologicalSpace X] {S : Stratification C n X} {T : Stratification C n (Euc n)}
  {f : Euc n → X}

/-- **Smoothing of stratified charts.**  Let an open embedding of a stratified Euclidean space of
dimension at most three, a product along its strata, keep the strata and all orientations.  Then it
becomes an isomorphism of oriented stratified manifolds onto its image after an isotopy, and labels
that are constant along the strata do not change. -/
theorem exists_isOrientedIsoAt_of_isTopIsoAt (hn : n ≤ 3) (hf : IsOpenEmbedding f)
    (hfo : ∀ y, T.orientation.IsIsoAt S.orientation f y) (hfT : ∀ y, T.IsTopIsoAt S f y)
    (hp : ∀ y, T.IsProductAt y) (hi : ∀ y, y ∈ T.interior) {Λ : Type*} {k : X → Λ}
    (hk : ∀ j, IsLocallyConstant fun y : T.stratum j => k (f y)) :
    ∃ g : Euc n → X, IsOpenEmbedding g ∧ range g = range f ∧
      ∀ y, T.IsOrientedIsoAt S g y ∧ k (g y) = k (f y) := by
  obtain ⟨Φ, hΦ, -, h⟩ := exists_isotopy_isIsoAt_of_isClosedEmbedding (S' := S.comap f hf) hn
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding (Homeomorph.refl _)
    (fun y => IsTopIsoAt.comap hf (f := id) (hfT y)) isClosed_empty (fun _ h => h.elim)
    fun y _ => hp y
  refine ⟨f ∘ Φ.slice 1, hf.comp (Φ.slice 1).isOpenEmbedding, (Φ.slice 1).surjective.range_comp f,
    fun y => ⟨⟨(MaximalAtlas.isIsoAt_slice (S.isModel.imp (congrFun · n) (congrFun · n)) hi Φ 1
      y).comp (hfo _), (h y).comp (Φ.slice 1).continuous.continuousAt
        (isOrientedIsoAt_comap S f hf _).2⟩, ?_⟩⟩
  obtain ⟨j, hj⟩ := T.exists_mem_stratum y
  have hc : Continuous fun s => stratumMap hΦ j s ⟨y, hj⟩ :=
    (Φ.track.continuous.comp (Continuous.prodMk_left y)).snd.subtype_mk _
  refine (((hk j).comp_continuous hc).apply_eq_of_preconnectedSpace 1 0).trans ?_
  exact congrArg (k ∘ f) (Φ.slice_zero y)

end OrientedStratified.Stratification
