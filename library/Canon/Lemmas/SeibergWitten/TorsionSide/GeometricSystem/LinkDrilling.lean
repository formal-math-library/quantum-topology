/-
Link complements as drillings of closed manifolds.
-/
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Drilling

/-!
# Links as tubes of closed pieces

A tube of a link in a closed oriented three-manifold gives solid tori in the closed piece, and
the complement of the link is that piece drilled along them.

## Main definitions

* `SeibergWitten.TorsionSide.closedPiece`: a closed manifold as a piece without ends.
* `SeibergWitten.TorsionSide.TorusTubes.ofTube`: the solid tori of a tube.
* `SeibergWitten.TorsionSide.Drilling.linkPiece`: the complement of a link is drilled.

## Main results

* `SeibergWitten.TorsionSide.pathConnectedSpace_linkPiece`: it is path connected when the
  manifold is.
-/

open scoped Manifold ContDiff Topology
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]

/-- A closed oriented three-manifold, as a piece without ends. -/
def closedPiece (o : Manifold.Orientation (𝓡 3) M) : TorusManifold where
  carrier := M
  orientation := o
  numEnds := 0
  torusEnd := Fin.elim0
  isOpenEmbedding_torusEnd := fun i => i.elim0
  isLocalDiffeomorph_torusEnd := fun i => i.elim0
  disjoint_torusEnd := fun i => i.elim0
  isClosed_image_torusEnd := fun i => i.elim0
  isCompact_compl := by simp [isCompact_univ]

variable {n : ℕ} {L : Link (𝓡 3) M n}

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M] in
/-- A solid torus of a tube, read on the circle times the plane, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_apply_arg (T : Tube L) (i : Fin n) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      fun q : Circle × ℂ => T i (Complex.arg (q.1 : ℂ), q.2) := by
  rintro ⟨z, w⟩
  obtain ⟨t, rfl⟩ := (⟨Complex.arg z, Circle.exp_arg z⟩ : ∃ t, Circle.exp t = z)
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (j := Prod.map Circle.exp (id : ℂ → ℂ)) (w := (t, w))
    ((Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) _) ?_
  simp only [← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod]
  have h : (fun q : Circle × ℂ => T i (Complex.arg (q.1 : ℂ), q.2)) ∘ Prod.map Circle.exp id =
      T i := funext fun x => T.apply_arg_exp i x.1 x.2
  rw [h]
  exact T.isLocalDiffeomorphAt_self i _

/-- The solid tori of a tube, in the closed piece. -/
def TorusTubes.ofTube (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    TorusTubes (closedPiece o) n where
  tube i := ⟨fun q => T i (Complex.arg (q.1 : ℂ), q.2),
    (isLocalDiffeomorph_apply_arg T i).contMDiff.continuous⟩
  isOpenEmbedding_tube i := by
    refine (isLocalDiffeomorph_apply_arg T i).isOpenEmbedding' fun p q h => ?_
    obtain ⟨-, hw, m, hm⟩ := T.injective h
    refine Prod.ext ?_ hw
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  isLocalDiffeomorph_tube := isLocalDiffeomorph_apply_arg T
  disjoint_tube _ _ h := disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
    h (T.injective (hp.trans hq.symm)).1
  disjoint_tube_torusEnd _ j := j.elim0

/-- The cores of the solid tori of a tube are the link. -/
theorem TorusTubes.coreSet_ofTube (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    (TorusTubes.ofTube T o).coreSet = L.carrier := by
  refine Subset.antisymm ?_ ?_
  · rintro x hx
    obtain ⟨i, ⟨z, w⟩, hw, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : w = 0 := hw
    exact mem_iUnion.2 ⟨i, Complex.arg z, (T.core i _).symm⟩
  · rintro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, (Circle.exp t, 0), rfl, (T.apply_arg_exp i t 0).trans (T.core i t)⟩

/-- **The complement of a link is drilled.** -/
def Drilling.linkPiece (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    Drilling (TorusTubes.ofTube T o) (SeibergWitten.TorsionSide.linkPiece T o) where
  incl := ⟨Subtype.val, continuous_subtype_val⟩
  isOpenEmbedding_incl := L.complement.2.isOpenEmbedding_subtypeVal
  isLocalDiffeomorph_incl := Manifold.isLocalDiffeomorph_subtype_val L.complement
  preserves_incl := o.restrictOpens_preserves L.complement
  range_incl := Subtype.range_val.trans
    (congrArg compl (TorusTubes.coreSet_ofTube T o).symm)
  endEquiv := Equiv.sumEmpty (Fin n) (Fin 0)
  incl_torusEnd
    | Sum.inl _, _ => rfl

/-- The complement of a link in a connected closed manifold is connected. -/
theorem pathConnectedSpace_linkPiece [PathConnectedSpace M] (T : Tube L)
    (o : Manifold.Orientation (𝓡 3) M) :
    PathConnectedSpace (SeibergWitten.TorsionSide.linkPiece T o).carrier := by
  have h := T.isPathConnected_complementOf Finset.univ
  rw [L.complementOf_univ] at h
  exact isPathConnected_iff_pathConnectedSpace.1 h

end SeibergWitten.TorsionSide

end
