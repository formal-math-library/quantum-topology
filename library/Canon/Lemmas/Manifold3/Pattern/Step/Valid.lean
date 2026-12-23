/-
The gluing data of a tree of pieces with tiled children are valid.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.Radial
import Canon.Lemmas.Kleinian.Gluing.DomainArea
import Canon.Lemmas.Kleinian.Gluing.TileValid
import Canon.Lemmas.Manifold3.Pattern.Step.Tiles

/-!
# Validity of the gluing data of a tree of pieces

The children of a tree of pieces being realised, almost every point at infinity is conical for
each of their groups.  So when the discs at each representative vertex come from a tile of the
child's planes, the gluing data satisfy every condition on groups and discs that does not ask for
more than the tiles know; what is left is that the discs are Jordan discs of finite area and the
conditions on the maps.

## Main results

* `Manifold3.Pattern.Realisation.ae_isConical`: conical almost everywhere.
* `Manifold3.Pattern.TreeOfPieces.Representatives.exists_piece_eq`: every vertex has an edge.
* `Manifold3.Pattern.TreeOfPieces.Representatives.isValid`: validity.
-/

open MeasureTheory Set Hyperbolic Kleinian Kleinian.Gluing
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern

/-- **Almost every point at infinity is conical** for the group of a realisation. -/
theorem Realisation.ae_isConical {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
    {σ : F → F → F → SignType} (R : Realisation G D σ) :
    ∀ᵐ z : ℂ, Kleinian.IsConical (R.group.comap moebius) z := by
  have := R.discreteTopology_comap (le_refl R.group)
  have hcount : {x : OnePoint ℂ | ∃ τ ∈ R.group.comap moebius,
      (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity τ x = x}.Countable := by
    refine Countable.mono (s₂ := ⋃ τ ∈ (R.group.comap moebius : Set SL(2, ℂ)),
      {x | (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity τ x = x})
      (fun x ⟨τ, hτ, h⟩ => mem_iUnion₂.2 ⟨τ, hτ, h⟩)
      ((Kleinian.countable_of_discrete _).biUnion fun τ _ => Set.Subsingleton.countable ?_)
    intro p hp q hq
    exact ((Matrix.GeneralLinearGroup.IsParabolic.smul_eq_self_iff hp.1).1 hp.2).trans
      ((Matrix.GeneralLinearGroup.IsParabolic.smul_eq_self_iff hp.1).1 hq.2).symm
  filter_upwards [(hcount.preimage OnePoint.coe_injective).ae_notMem volume] with z hz
  refine (R.conical_or_cusp z).elim Kleinian.isConical_iff_isRadialPoint.2 fun h => ?_
  exact absurd h.1 hz

namespace TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N}

/-- In a tree with an edge every representative vertex has one. -/
theorem Representatives.exists_piece_eq {I J : Type} (r : 𝒯.Representatives I J) (j₀ : J)
    (i : I) : ∃ j, r.piece j = i := by
  obtain ⟨y, hy⟩ : ∃ y, 𝒯.T.Adj (r.vert i) y := by
    have : Nontrivial V := ⟨_, _, (r.adj j₀).ne⟩
    exact 𝒯.isTree.connected.preconnected.exists_adj_of_nontrivial _
  obtain ⟨j, g, hg⟩ := r.exists_edge _ _ hy
  refine ⟨j, r.eq_of_smul_vert _ _ g ?_⟩
  rw [← r.edge_fst]
  exact congrArg Prod.fst hg

variable (hD : CoxeterExtension.IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
  {I J : Type} (r : 𝒯.Representatives I J) (U : J → Set (OnePoint ℂ))
  (f : J → OnePoint ℂ → OnePoint ℂ)

/-- **Validity.** If at each representative vertex the discs come from a tile of the planes of the
child, and they are Jordan discs of finite area, with maps as asked, the data are valid. -/
theorem Representatives.isValid
    (keep : ∀ i, Set (𝒯.Child (r.vert i)))
    (A : ∀ i, {j // (r.gluingData R U f).piece j = i} → Set (𝒯.Child (r.vert i)))
    (πA : ∀ i, {j // (r.gluingData R U f).piece j = i} →
      Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
    (htile : ∀ i, (r.gluingData R U f).IsTiledBy i (R (r.vert i)).walls
      (R (r.vert i)).φ.range (keep i) (A i) (πA i))
    (j₀ : J) (hjordan : ∀ j, IsJordanDisc (U j))
    (harea : ∀ j, HasFiniteArea ((r.gluingData R U f).G (r.piece j)) (U j))
    (hmaps : ∀ j, MapsTo (f j) (U j) (U (r.τ j)))
    (hinv : ∀ j, ∀ x ∈ U j, f (r.τ j) (f j x) = x)
    (hcont : ∀ j, ContinuousOn (f j) (U j))
    (hqc : ∀ j, IsReversingQuasiconformalOn (f j) (U j))
    (hcarries : ∀ j, ∀ h ∈ (r.gluingData R U f).stab j,
      ∃ h' ∈ (r.gluingData R U f).stab (r.τ j), (r.gluingData R U f).Carries j h h') :
    (r.gluingData R U f).IsValid :=
  have hfr : ∀ j, frontier (U j) ⊆ ((r.gluingData R U f).domain (r.piece j))ᶜ := fun _ =>
    (htile _).frontier_subset rfl
  { discrete := fun i => (R (r.vert i)).discreteTopology_comap (𝒯.keptGroup_le R _)
    virtuallyTorsionFree := fun i =>
      𝒯.exists_normal_finiteIndex_child (R (r.vert i)) (𝒯.keptGroup_le R _)
    isJordanDisc := hjordan
    precise := fun _ _ hjk _ hg hne => (htile _).precise rfl hjk hg hne
    frontier_subset := hfr
    null := fun i => by
      obtain ⟨j, hj⟩ := r.exists_piece_eq j₀ i
      exact (htile i).null (R (r.vert i)).ae_isConical hj
    connected := fun i => GluingData.isConnected_compl_domain _ hjordan hfr i
    finiteArea := harea
    τ_τ := r.τ_τ
    τ_ne := r.τ_ne
    mapsTo := hmaps
    leftInv := hinv
    continuousOn := hcont
    quasiconformal := hqc
    exists_carries := hcarries }

end TreeOfPieces

end Manifold3.Pattern
