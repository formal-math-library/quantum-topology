/-
The values of composites of discs with outgoing boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Cells
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Reached

/-!
# Chains of surfaces with outgoing boundaries

The system of discs sends composites of discs with outgoing boundaries to chains of surfaces each
component of which has an outgoing boundary.  The degrees of their determinant lines add up.

## Main definitions

* `StatementNotions.OpenModuli.reachedChains`: chains of such surfaces.

## Main results

* `StatementNotions.OpenModuli.functor_map_comp_mem`: composites.
* `StatementNotions.OpenModuli.functor_map_discHom_mem`: discs with outgoing boundaries.
-/

open CategoryTheory Simplicial ChainFactorization Set

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily TheoryCalabiYau DGSymmetricMonoidalCategory

variable {L : Type u} {α β γ α' β' : OpenBoundary L} {K : Type u} [Field K] {d m m' : ℤ}

variable (K d) in
/-- The chains of surfaces of degree `m` each component of which has an outgoing boundary. -/
def reachedChains (T : OrientationTheory L) (α β : OpenBoundary L) (m : ℤ) :
    Submodule K (((fillingFlags T).hom α β).Chains K d) :=
  partChains K d (surfacePart T (Q := fun X => X.IsReached ∧ T.degree X = m) fun X h =>
    ⟨(isReached_comap_iff X id).2 h.1, (T.degree_comap id X).trans h.2⟩)

variable {T : OrientationTheory L}

theorem chain_mem_reachedChains {n : ℕ} {x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))}
    (hx : x.surface.IsReached) :
    chain K d (flagClass x) ∈ reachedChains K d T α β (T.degree x.surface) :=
  chain_mem_partChains ⟨x, ⟨hx, rfl⟩, rfl⟩

theorem cross_comp_mem_reachedChains {x : ((fillingFlags T).hom α β).Chains K d}
    {y : ((fillingFlags T).hom β γ).Chains K d} (hx : x ∈ reachedChains K d T α β m)
    (hy : y ∈ reachedChains K d T β γ m') :
    ((fillingFlags T).comp α β γ).cross K d y x ∈ reachedChains K d T α γ (m' + m) := by
  refine OrientedPairing.cross_mem_partChains _ ?_ hy hx
  rintro n _ _ ⟨y, ⟨hy', rfl⟩, rfl⟩ ⟨x, ⟨hx', rfl⟩, rfl⟩
  obtain ⟨z, i, j, hz⟩ := FlaggedFamily.exists_isComposite x y
  exact ⟨z, ⟨hz.1.isReached hx' hy', T.degree_isComposite hz.1 x.orientation y.orientation⟩,
    (comp_flagClass hz).symm⟩

theorem cross_union_mem_reachedChains {x : ((fillingFlags T).hom α β).Chains K d}
    {y : ((fillingFlags T).hom α' β').Chains K d} (hx : x ∈ reachedChains K d T α β m)
    (hy : y ∈ reachedChains K d T α' β' m') : ((fillingFlags T).union α β α' β').cross K d x y ∈
      reachedChains K d T (α.union α') (β.union β') (m + m') := by
  refine OrientedPairing.cross_mem_partChains _ ?_ hx hy
  rintro n _ _ ⟨x, ⟨hx', rfl⟩, rfl⟩ ⟨y, ⟨hy', rfl⟩, rfl⟩
  obtain ⟨z, i, j, hz⟩ := FlaggedFamily.exists_isUnion x y
  exact ⟨z, ⟨hz.1.isReached hx' hy', T.degree_isUnion hz.1 x.orientation y.orientation⟩,
    (union_flagClass hz).symm⟩

/-- **The values of generating discs** with outgoing boundaries. -/
theorem disc_mem_reachedChains {g : Disc L} (hg : g.target ≠ []) :
    (Universal.contraction L K d).disc g ∈ reachedChains K d (orientationTheory L)
      (Universal.seqBoundary g.source) (Universal.seqBoundary g.target) (1 - g.target.length) := by
  have h {n : ℕ} {x : FlaggedFamily (orientationTheory L) (openBoundary g.source)
      (openBoundary g.target) 0 (Fin (n + 1))} (hx : SimplyConnectedSpace x.surface.carrier) :
      chain K d (flagClass (α := Universal.seqBoundary g.source)
        (β := Universal.seqBoundary g.target) x) ∈ reachedChains K d _ _ _ (1 - g.target.length) :=
    x.surface.degree_of_simplyConnected ▸ chain_mem_reachedChains
      (isReached_of_preconnectedSpace ⟨0, List.length_pos_iff.2 hg⟩)
  have h' (hg : Universal.IsSmall g) : Universal.smallDisc K d g ∈ reachedChains K d
      (orientationTheory L) (Universal.seqBoundary g.source) (Universal.seqBoundary g.target)
        (1 - g.target.length) := by
    obtain ⟨x, hx, e⟩ := Universal.exists_smallDisc_eq (K := K) (d := d) hg
    exact (congrArg (· ∈ reachedChains K d _ _ _ _) e).mpr (h hx)
  rcases g with ⟨P, hP⟩ | p | ⟨p, q⟩ | ⟨p, q⟩
  · refine (Submodule.span_le (p := reachedChains K d _ _ _ _)).2 ?_
      ((Universal.contraction L K d).mult_mem P hP)
    rintro _ ⟨n, _, ⟨x, hx, -, rfl⟩, rfl⟩
    exact h hx.simplyConnectedSpace
  all_goals exact h' trivial

variable [CharZero K] (D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d)
  {X Y Z : Open K d L}

/-- The values of strips. -/
theorem functor_map_relabelHom_mem_reachedChains
    (e : BoundaryIso X.obj.boundary Y.obj.boundary) : D.functor.map (relabelHom e : X ⟶ Y) ∈
      reachedChains K d (orientationTheory L) (boundaryType X) (boundaryType Y) 0 := by
  obtain ⟨s, hs, es⟩ := Universal.exists_strips_eq_vertex (T := orientationTheory L) (K := K)
    (d := d) (X := Universal.baseObj X) (Y := Universal.baseObj Y) e
  exact (congrArg (· ∈ reachedChains K d _ _ _ _) ((D.value_relabelHom e).trans es)).mpr
    ((orientationTheory L).degree_isStrip hs.1 ▸ chain_mem_reachedChains hs.1.isReached)

variable {D}

/-- **The values of composites.** -/
theorem functor_map_comp_mem {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    (hφ : D.functor.map φ ∈
      reachedChains K d (orientationTheory L) (boundaryType X) (boundaryType Y) m)
    (hψ : D.functor.map ψ ∈
      reachedChains K d (orientationTheory L) (boundaryType Y) (boundaryType Z) m') :
    D.functor.map (φ ≫ ψ) ∈
      reachedChains K d (orientationTheory L) (boundaryType X) (boundaryType Z) (m' + m) :=
  (congrArg (· ∈ reachedChains K d _ _ _ _) (D.value_comp φ ψ)).mpr
    (cross_comp_mem_reachedChains hφ hψ)

/-- **The values of discs** with outgoing boundaries beside intervals. -/
theorem functor_map_discHom_mem {g : Disc L} (hg : D.disc g ∈ reachedChains K d
      (orientationTheory L) (Universal.seqBoundary g.source) (Universal.seqBoundary g.target) m)
    (a : List (L × L)) : D.functor.map (discHom g a) ∈ reachedChains K d (orientationTheory L)
      (Universal.seqBoundary (a ++ g.source)) (Universal.seqBoundary (a ++ g.target)) m := by
  let φ : (openObject a : Open K d L) ⟶ openObject a := relabelHom (.refl _)
  have h : discHom g a = appendInv a g.source ≫ tensorHom φ (discCell g) ≫
      appendHom a g.target := by
    rw [show φ = 𝟙 _ from relabelHom_refl _, ← appendHom_discHom, ← Category.assoc,
      appendInv_appendHom, Category.id_comp]
  have h1 := cross_union_mem_reachedChains
    (functor_map_relabelHom_mem_reachedChains D (X := openObject a) (Y := openObject a) (.refl _))
    ((congrArg (· ∈ reachedChains K d _ _ _ _) (D.functor_map_discCell g)).mpr
      (Submodule.smul_mem _ (g.weight : K) hg))
  have h2 : D.functor.map (tensorHom φ (discCell g)) ∈ _ :=
    (congrArg (· ∈ reachedChains K d _ _ _ _) (D.value_tensorHom φ (discCell g))).mpr h1
  have h3 := functor_map_relabelHom_mem_reachedChains D (X := openObject (a ++ g.source))
    (Y := tensorObj (openObject a) (openObject g.source)) (appendIso a g.source).symm
  have h4 := functor_map_relabelHom_mem_reachedChains D (Y := openObject (a ++ g.target))
    (X := tensorObj (openObject a) (openObject g.target)) (appendIso a g.target)
  have h5 := functor_map_comp_mem (φ := appendInv a g.source) h3
    (functor_map_comp_mem (ψ := appendHom a g.target) h2 h4)
  rw [zero_add, zero_add, add_zero] at h5
  exact h ▸ h5

end StatementNotions.OpenModuli

end
