import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInMembers
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.EmbeddingDiscMap

/-!
# Discs in open subsets as discs in members over the point

Finite sets of discs in a tuple of open subsets of a framed manifold in `ℝ^N × ℝ^n` are the same as
discs in the tuple of their members over the point, compatibly with composition and restriction.

## Main definitions

* `Canon.DiscsInOpens.toMembers`: discs in opens as discs in members.
* `Canon.DiscsInOpens.membersEquiv`: the bijection of the two.
-/

open CategoryTheory Set

namespace Canon

variable {n N l l' : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))} {X Y : SegalGamma}
  {U : OpenTuple M.carrier}

/-- The members over the point of a tuple of open subsets. -/
noncomputable def OpenTuple.openMember (U : OpenTuple M.carrier) (j : Fin U.index.card) :
    FramedMember n (SimplexCategory.mk 0) :=
  M.openMember (U.member j)

namespace DiscsInOpens

/-- Discs in open subsets as discs in their members over the point. -/
noncomputable def toMembers (d : DiscsInOpens M X U l) :
    DiscsInMembers U.openMember X l where
  map := d.map
  base := ContinuousMap.const _ Bordism.point₀
  disc i h := (d.disc i h).toDiscMap
  inside i h j hj := (d.disc i h).liesIn_toDiscMap (d.inside i h j hj) _
  disjoint i i' h h' hne he x y s hxy := d.disjoint i i' h h' hne he x y s
    (Subtype.ext (Function.LeftInverse.injective Bordism.projLinear_inclLinear hxy))

theorem toMembers_precomp (d : DiscsInOpens M Y U l) (f : RectilinearFamily n X Y l) :
    (d.precomp f).toMembers = d.toMembers.precomp f :=
  DiscsInMembers.ext rfl rfl fun _ _ _ ↦ FramedEmbeddingFamily.toDiscMap_precomp _ _ _

theorem toMembers_injective :
    Function.Injective (toMembers : DiscsInOpens M X U l → DiscsInMembers U.openMember X l) := by
  intro d d' h
  refine DiscsInOpens.ext (congrArg DiscsInMembers.map h :) fun i h₁ h₂ ↦
    FramedEmbeddingFamily.toDiscMap_injective ?_
  have key : ∀ {D D' : DiscsInMembers U.openMember X l}, D = D' → ∀ i h₁ h₂,
      D.disc i h₁ = D'.disc i h₂ := by
    rintro D _ rfl i h₁ h₂
    rfl
  exact key h i h₁ h₂

/-- A target of a disc of a family in members. -/
theorem exists_target (d : DiscsInMembers U.openMember X l) {i : Fin X.card}
    (h : d.map.toFun i ≠ none) :
    (d.disc i h).LiesIn (M.openMember (U.member ((d.map.toFun i).get
      (Option.isSome_iff_ne_none.2 h)))) d.base :=
  d.inside i h _ (Option.some_get _).symm

/-- Discs in members over the point read in the manifold. -/
noncomputable def ofMembers (d : DiscsInMembers U.openMember X l) : DiscsInOpens M X U l where
  map := d.map
  disc i h := (d.disc i h).toEmbedding (exists_target d h)
  inside i h j hj x s := by
    have he : (exists_target d h).under x s = (d.inside i h j hj).under x s := Subtype.ext rfl
    show (exists_target d h).under x s ∈ U.member j
    exact he ▸ (d.inside i h j hj).under_mem x s
  disjoint i i' h h' hne he x y s hxy := d.disjoint i i' h h' hne he x y s (by
    rw [← (exists_target d h).inclLinear_under, ← (exists_target d h').inclLinear_under]
    exact congrArg (fun v : M.carrier ↦ Bordism.inclLinear n N v.1) hxy)

theorem toMembers_ofMembers (d : DiscsInMembers U.openMember X l) :
    (ofMembers d).toMembers = d :=
  DiscsInMembers.ext rfl (ContinuousMap.ext fun _ ↦ (Bordism.eq_point₀ _).symm) fun _ _ _ ↦
    DiscMap.toDiscMap_toEmbedding _

/-- Discs in open subsets are the discs in their members over the point. -/
noncomputable def membersEquiv :
    DiscsInOpens M X U l ≃ DiscsInMembers U.openMember X l where
  toFun := toMembers
  invFun := ofMembers
  left_inv d := toMembers_injective (toMembers_ofMembers _)
  right_inv := toMembers_ofMembers

end DiscsInOpens

end Canon
