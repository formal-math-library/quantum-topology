/-
Carrying the stabiliser of an edge disc to that of the disc on the other side.
-/
import Canon.Lemmas.Manifold3.Pattern.Step.Tiles

/-!
# The transfer across an edge

The stabilisers of the discs of the two sides of a representative edge are both the group of the
edge, read in the two children.  Crossing the edge conjugates one into the other; on generators it
moves a symmetry to its conjugate and the reflection in a half of a crossing face to that in the
half on the other side.  A map of discs equivariant for this isomorphism carries elements as the
gluing data ask.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.Representatives.edgeStab`: the group of the tile of an edge.
* `Manifold3.Pattern.TreeOfPieces.Representatives.edgeTransfer`: the isomorphism.

## Main results

* `Manifold3.Pattern.TreeOfPieces.Representatives.edgeTransfer_keptHom`: its characterisation.
* `Manifold3.Pattern.TreeOfPieces.Representatives.carries_of_equivariant`: equivariant maps carry.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Set Hyperbolic Kleinian.Gluing

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N} (hD : IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

namespace Representatives

variable {I J : Type} (r : 𝒯.Representatives I J)

/-- The group of the class of new faces of a representative edge. -/
abbrev edgeStab (j : J) : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (R (r.vert (r.piece j))).walls.tileStab (𝒯.keptFaces _)
    (𝒯.edgeFaces _ (r.edge j).2) (𝒯.edgeSymmetries (R (r.vert (r.piece j))) (r.edge j).2)

/-- The crossing element takes the vertex of the partner to the other end of the edge. -/
theorem move_smul_vert (j : J) : r.move j • r.vert (r.piece (r.τ j)) = (r.edge j).2 := by
  rw [← r.edge_fst]
  exact congrArg Prod.fst (r.move_edge j)

/-- The crossing element takes the other end of the partner to the vertex. -/
theorem move_smul_snd (j : J) : r.move j • (r.edge (r.τ j)).2 = r.vert (r.piece j) :=
  (congrArg Prod.snd (r.move_edge j)).trans (r.edge_fst j)

/-- Crossing carries the group of an edge to that of the partner. -/
theorem map_conj_edgeGroup (j : J) :
    (𝒯.edgeGroup hD (r.vert (r.piece j), (r.edge j).2)).map
        (MulAut.conj (incl hD (r.move j))⁻¹).toMonoidHom =
      𝒯.edgeGroup hD (r.vert (r.piece (r.τ j)), (r.edge (r.τ j)).2) := by
  let := 𝒯.developmentAction hD
  ext z
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv, 𝒯.mem_edgeGroup_iff_treeHom hD,
    𝒯.mem_edgeGroup_iff_treeHom hD]
  simp only [← 𝒯.smul_eq_treeHom hD, mul_smul, ← map_inv (incl hD), 𝒯.incl_smul_cell hD,
    ← r.move_smul_vert j, ← r.move_smul_snd j, inv_smul_smul]
  simp only [← 𝒯.incl_smul_cell hD, smul_left_cancel_iff]
  exact and_comm

/-- The group of the tile of an edge is that of the edge in the parent. -/
def toEdgeGroup (j : J) :
    r.edgeStab R j ≃* 𝒯.edgeGroup hD (r.vert (r.piece j), (r.edge j).2) :=
  ((MulEquiv.subgroupCongr (𝒯.map_keptHom_keptEdgeGroup R (r.adj_vert j)).symm).trans
    (Subgroup.equivMapOfInjective _ _ (𝒯.keptHom_injective R _)).symm).trans
    ((Subgroup.equivMapOfInjective _ _ (𝒯.keptToParent_injective hD _)).trans
      (MulEquiv.subgroupCongr (𝒯.map_keptToParent_keptEdgeGroup hD _ _)))

/-- An element read in the parent. -/
theorem toEdgeGroup_keptHom (j : J) (h : r.edgeStab R j)
    (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j))))
    (hz : 𝒯.keptHom R _ z = (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    (r.toEdgeGroup hD R j h : Ext hD) = 𝒯.keptToParent hD _ z := by
  set u := (Subgroup.equivMapOfInjective _ _ (𝒯.keptHom_injective R (r.vert (r.piece j)))).symm
    (MulEquiv.subgroupCongr (𝒯.map_keptHom_keptEdgeGroup R (r.adj_vert j)).symm h) with hu
  have hu' : 𝒯.keptHom R _ (u : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j)))) = h := by
    rw [← Subgroup.coe_equivMapOfInjective_apply _ _ (𝒯.keptHom_injective R _), hu,
      MulEquiv.apply_symm_apply]
    rfl
  show 𝒯.keptToParent hD _ (u : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j)))) = _
  rw [𝒯.keptHom_injective R _ (hu'.trans hz.symm)]

/-- **The transfer**: the stabiliser of the disc of an edge to that of its partner. -/
def edgeTransfer (j : J) : r.edgeStab R j ≃* r.edgeStab R (r.τ j) :=
  ((r.toEdgeGroup hD R j).trans
    ((Subgroup.equivMapOfInjective _ _
      (MulAut.conj (incl hD (r.move j))⁻¹).injective).trans
      (MulEquiv.subgroupCongr (r.map_conj_edgeGroup hD j)))).trans
    (r.toEdgeGroup hD R (r.τ j)).symm

/-- The transfer in the parent is conjugation by the crossing element. -/
theorem toEdgeGroup_edgeTransfer (j : J) (h : r.edgeStab R j) :
    (r.toEdgeGroup hD R (r.τ j) (r.edgeTransfer hD R j h) : Ext hD) =
      (incl hD (r.move j))⁻¹ * (r.toEdgeGroup hD R j h : Ext hD) * incl hD (r.move j) := by
  rw [edgeTransfer, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  show MulAut.conj (incl hD (r.move j))⁻¹ _ = _
  rw [MulAut.conj_apply, inv_inv]
  rfl

/-- Every element of the group of a tile comes from the kept faces. -/
theorem exists_keptHom_eq (j : J) (h : r.edgeStab R j) :
    ∃ z, 𝒯.keptHom R (r.vert (r.piece j)) z = (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) := by
  have := h.2
  simp only [edgeStab, ← 𝒯.map_keptHom_keptEdgeGroup R (r.adj_vert j)] at this
  obtain ⟨z, -, hz⟩ := this
  exact ⟨z, hz⟩

/-- **The transfer on an element given in the kept faces.** -/
theorem edgeTransfer_keptHom (j : J) (h : r.edgeStab R j)
    (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j))))
    (z' : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece (r.τ j)))))
    (hz : 𝒯.keptHom R _ z = (h : UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hz' : 𝒯.keptToParent hD _ z' =
      (incl hD (r.move j))⁻¹ * 𝒯.keptToParent hD _ z * incl hD (r.move j)) :
    (r.edgeTransfer hD R j h : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 𝒯.keptHom R _ z' := by
  obtain ⟨w, hw⟩ := r.exists_keptHom_eq R (r.τ j) (r.edgeTransfer hD R j h)
  have h₁ := r.toEdgeGroup_keptHom hD R (r.τ j) _ w hw
  rw [r.toEdgeGroup_edgeTransfer hD R, r.toEdgeGroup_keptHom hD R j h z hz, ← hz'] at h₁
  rw [← hw, 𝒯.keptToParent_injective hD _ h₁]

/-- **The transfer of a symmetry of the edge** is its conjugate by the crossing element. -/
theorem edgeTransfer_φ (j : J) (h : r.edgeStab R j)
    (γ : MulAction.stabilizer G (r.vert (r.piece j)))
    (γ' : MulAction.stabilizer G (r.vert (r.piece (r.τ j))))
    (hγ : (R _).φ γ = (h : UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hγ' : (γ' : G) = (r.move j)⁻¹ * γ * r.move j) :
    (r.edgeTransfer hD R j h : UpperHalfSpace ≃ᵢ UpperHalfSpace) = (R _).φ γ' := by
  rw [r.edgeTransfer_keptHom hD R j h (incl _ γ) (incl _ γ') (by simpa using hγ)
    (by simp [hγ']), keptHom_incl]

/-- **The transfer of the reflection in a half of a crossing face** is the reflection in its half
on the other side. -/
theorem edgeTransfer_refl (j : J) (h : r.edgeStab R j) (k : 𝒯.Kept (r.vert (r.piece j)))
    (k' : 𝒯.Kept (r.vert (r.piece (r.τ j))))
    (hk : ((R _).wall (𝒯.keptFace _ k)).refl = (h : UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hk' : 𝒯.old k'.1 = (r.move j)⁻¹ • 𝒯.old k.1) :
    (r.edgeTransfer hD R j h : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      ((R _).wall (𝒯.keptFace _ k')).refl := by
  rw [r.edgeTransfer_keptHom hD R j h (gen _ k) (gen _ k') (by simpa using hk) ?_, keptHom_gen]
  rw [keptToParent_gen, keptToParent_gen, hk', ← incl_mul_gen_mul_inv, map_inv, inv_inv]

/-- The transfer keeps the orientation behaviour. -/
theorem edgeTransfer_mem_orientationPreserving_iff (j : J) (h : r.edgeStab R j) :
    (r.edgeTransfer hD R j h : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving ↔
      (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving := by
  obtain ⟨z, hz⟩ := r.exists_keptHom_eq R j h
  obtain ⟨z', hz'⟩ := r.exists_keptHom_eq R (r.τ j) (r.edgeTransfer hD R j h)
  have he := r.toEdgeGroup_edgeTransfer hD R j h
  rw [r.toEdgeGroup_keptHom hD R j h z hz, r.toEdgeGroup_keptHom hD R _ _ z' hz'] at he
  have key : ∀ (x : V) (w : Ext (𝒯.isInvariant_keptGraph x)),
      𝒯.keptHom R x w ∈ orientationPreserving ↔
        reflectionSign hD (𝒯.keptToParent hD x w) = 1 := fun x w => by
    rw [← 𝒯.toParent_keptHom hD R x w]
    exact 𝒯.mem_orientationPreserving_iff_reflectionSign hD R x ⟨_, ⟨w, rfl⟩⟩
  rw [← hz, ← hz', key, key, he]
  simp

/-- The transfers of the two sides are inverse. -/
theorem edgeTransfer_edgeTransfer (j : J) (h : r.edgeStab R j) :
    (r.edgeTransfer hD R (r.τ j) (r.edgeTransfer hD R j h) : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      h := by
  obtain ⟨z, hz⟩ := r.exists_keptHom_eq R j h
  obtain ⟨z', hz'⟩ := r.exists_keptHom_eq R (r.τ j) (r.edgeTransfer hD R j h)
  have he := r.toEdgeGroup_edgeTransfer hD R j h
  rw [r.toEdgeGroup_keptHom hD R j h z hz, r.toEdgeGroup_keptHom hD R _ _ z' hz'] at he
  suffices H : ∀ k (w : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece k)))), k = j →
      𝒯.keptToParent hD _ w = 𝒯.keptToParent hD _ z → 𝒯.keptHom R _ w = h by
    obtain ⟨w, hw⟩ :=
      r.exists_keptHom_eq R _ (r.edgeTransfer hD R (r.τ j) (r.edgeTransfer hD R j h))
    have h₂ := r.toEdgeGroup_edgeTransfer hD R (r.τ j) (r.edgeTransfer hD R j h)
    rw [r.toEdgeGroup_keptHom hD R _ _ z' hz', r.toEdgeGroup_keptHom hD R _ _ w hw, he,
      r.move_τ] at h₂
    rw [← hw]
    refine H _ w (r.τ_τ j) (h₂.trans ?_)
    simp [mul_assoc]
  rintro k w rfl e
  rw [𝒯.keptToParent_injective hD _ e, hz]

/-- **Equivariant maps carry** as the gluing data ask. -/
theorem carries_of_equivariant (f : J → OnePoint ℂ → OnePoint ℂ)
    (hf : ∀ j (h : r.edgeStab R j), ∀ x ∈ r.discs R j,
      f j (sphereMap (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
        sphereMap (r.edgeTransfer hD R j h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (f j x))
    (j : J) (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j))))
    (z' : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece (r.τ j)))))
    (hz : 𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge j).2) =
      Development.cell 1 (r.edge j).2)
    (hz' : 𝒯.keptToParent hD _ z' =
      (incl hD (r.move j))⁻¹ * 𝒯.keptToParent hD _ z * incl hD (r.move j)) :
    (r.gluingData R (r.discs R) f).Carries j (𝒯.keptHom R _ z) (𝒯.keptHom R _ z') := by
  intro x hx
  have := hf j ⟨_, (𝒯.keptHom_mem_tileStab_iff hD R (r.adj_vert j) z).2 hz⟩ x hx
  rwa [r.edgeTransfer_keptHom hD R j _ z z' rfl hz'] at this

end Representatives

end Manifold3.Pattern.TreeOfPieces

end
