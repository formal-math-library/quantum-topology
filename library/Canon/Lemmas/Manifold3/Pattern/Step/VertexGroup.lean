/-
The groups of the vertices of a tree of pieces are finitely generated.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileConical
import Canon.Lemmas.Kleinian.GeometricallyFinite.FiniteGeneration
import Canon.Lemmas.Manifold3.Pattern.Step.Tiles

/-!
# Finite generation of the groups of the vertices

Every point of the sphere is radial or a cusp of full rank for the group of a realisation, so this
group is finitely generated, and so are its quotient, the group of the piece, and in a tree of
pieces the group of the kept faces at a vertex, which are finitely many up to the stabiliser.

## Main results

* `Manifold3.Pattern.Realisation.fg`: the group of a realised piece.
* `Manifold3.Pattern.TreeOfPieces.fg_comap_keptGroup`: the group of the kept faces.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Hyperbolic MulAction Set
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern

/-- A group of isometries whose matrices are finitely generated is finitely generated. -/
theorem fg_of_fg_comap_moebius
    {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (h : (Γ.comap moebius).FG) : Γ.FG := by
  obtain ⟨T, hT⟩ := h
  have hpos : ∀ g ∈ Γ, g ∈ orientationPreserving → g ∈ Subgroup.closure (moebius '' T) := by
    rintro _ hA ⟨A, rfl⟩
    rw [← MonoidHom.map_closure, hT]
    exact ⟨A, hA, rfl⟩
  have hT' : moebius '' (T : Set SL(2, ℂ)) ⊆ Γ := by
    rintro _ ⟨A, hA, rfl⟩
    exact Subgroup.mem_comap.1 (hT ▸ Subgroup.subset_closure hA)
  by_cases hodd : ∃ g₁ ∈ Γ, g₁ ∉ orientationPreserving
  · obtain ⟨g₁, hg₁, hodd⟩ := hodd
    refine (Subgroup.fg_iff _).2 ⟨insert g₁ (moebius '' T), le_antisymm
      ((Subgroup.closure_le _).2 (insert_subset hg₁ hT')) fun g hg => ?_,
      (T.finite_toSet.image _).insert _⟩
    by_cases heven : g ∈ orientationPreserving
    · exact Subgroup.closure_mono (subset_insert _ _) (hpos g hg heven)
    · rw [← mul_inv_cancel_right g g₁]
      exact mul_mem (Subgroup.closure_mono (subset_insert _ _) (hpos _ (mul_mem hg hg₁)
        (mul_mem_orientationPreserving_iff.2 (iff_of_false heven hodd))))
        (inv_mem (Subgroup.subset_closure (mem_insert _ _)))
  · push Not at hodd
    exact (Subgroup.fg_iff _).2 ⟨_, le_antisymm ((Subgroup.closure_le _).2 hT') fun g hg =>
      hpos g hg (hodd g hg), T.finite_toSet.image _⟩

/-- **A realised piece has a finitely generated group.** -/
theorem Realisation.fg {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
    {σ : F → F → F → SignType} (R : Realisation G D σ) (hD : IsInvariant G D) : Group.FG G := by
  have : DiscreteTopology ((R.φ.range ⊔ R.walls.group).comap moebius) :=
    R.discreteTopology_comap le_rfl
  have hfg : (R.extHom hD).range.FG := by
    rw [R.range_extHom hD]
    exact fg_of_fg_comap_moebius
      (Kleinian.fg_of_forall_radial_or_boundedParabolic
        (Γ := (R.φ.range ⊔ R.walls.group).comap moebius) fun z => R.conical_or_cusp z)
  have : Group.FG (R.extHom hD).range := (Group.fg_iff_subgroup_fg _).2 hfg
  have : Group.FG (Ext hD) := Group.fg_of_surjective
    (f := (MonoidHom.ofInjective (R.extHom_injective hD)).symm.toMonoidHom)
    (MulEquiv.surjective _)
  exact Group.fg_of_surjective (f := (SemidirectProduct.rightHom : Ext hD →* G))
    SemidirectProduct.rightHom_surjective

namespace TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N)
  (R : ∀ x, Realisation (stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- **The group of the kept faces at a vertex is finitely generated.** -/
theorem fg_comap_keptGroup (x : V) : ((𝒯.keptGroup R x).comap moebius).FG := by
  classical
  refine fg_comap_moebius ?_
  have := (R x).fg (𝒯.isInvariant_childGraph x)
  obtain ⟨E, hE⟩ := 𝒯.finite_faces
  have hone : ∀ e : K ⊕ N, ∃ a : Option (𝒯.Child x),
      ∀ b : 𝒯.Child x, b ∈ 𝒯.keptFaces x → ∀ g : G, Sum.map (g • ·) (g • ·) b.1 = e →
        ∃ c, a = some c ∧ c ∈ 𝒯.keptFaces x ∧ ∃ h : stabilizer G x, h • c = b := fun e => by
    by_cases hex : ∃ b : 𝒯.Child x, b ∈ 𝒯.keptFaces x ∧ ∃ g : G, Sum.map (g • ·) (g • ·) b.1 = e
    · obtain ⟨c, hc, g', hg'⟩ := hex
      refine ⟨some c, fun b hb g hg => ⟨c, rfl, hc, ?_⟩⟩
      obtain ⟨k, hk⟩ := hc
      obtain ⟨l, hl⟩ := hb
      rw [hk] at hg'
      rw [hl] at hg
      have hkl : g' • k = g • l := Sum.inl_injective (hg'.trans hg.symm)
      have hkl' : (g⁻¹ * g') • k = l := by rw [mul_smul, hkl, inv_smul_smul]
      have hkx : 𝒯.kv k = x := by have := c.2; rwa [hk] at this
      have hlx : 𝒯.kv l = x := by have := b.2; rwa [hl] at this
      have hgx : (g⁻¹ * g') • x = x := by
        conv_lhs => rw [← hkx]
        rw [← 𝒯.kv_smul, hkl', hlx]
      refine ⟨⟨_, hgx⟩, Subtype.ext ?_⟩
      show Sum.map _ _ c.1 = b.1
      rw [hk, hl, ← hkl']
      rfl
    · exact ⟨none, fun b hb g hg => absurd ⟨b, hb, g, hg⟩ hex⟩
  choose pick hpick using hone
  set S := {c : 𝒯.Child x | ∃ e ∈ E, pick e = some c ∧ c ∈ 𝒯.keptFaces x}
  have hS : S.Finite := ((E.finite_toSet.image pick).preimage
    (Option.some_injective _).injOn).subset fun c ⟨e, he, hc, _⟩ => ⟨e, he, hc⟩
  have hφ : (R x).φ.range.FG := (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective
    (R x).φ.rangeRestrict_surjective)
  have e : 𝒯.keptGroup R x = (R x).φ.range ⊔
      Subgroup.closure ((fun c => ((R x).walls.wall c).refl) '' S) := by
    rw [𝒯.keptGroup_eq_sup, RightAngledWalls.restrict_group]
    refine le_antisymm (sup_le le_sup_left ((Subgroup.closure_le _).2 ?_))
      (sup_le_sup_left (Subgroup.closure_mono (image_mono fun c hc => hc.choose_spec.2.2)) _)
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨g, hg⟩ := hE b.1
    obtain ⟨c, hc, hck, h, rfl⟩ := hpick _ b hb g rfl
    show ((R x).wall (h • c)).refl ∈ _
    rw [← Wall.conj_refl ((R x).value_smul h c)]
    exact mul_mem (mul_mem (Subgroup.mem_sup_left ⟨h, rfl⟩) (Subgroup.mem_sup_right
      (Subgroup.subset_closure ⟨c, ⟨_, hg, hc, hck⟩, rfl⟩)))
      (inv_mem (Subgroup.mem_sup_left ⟨h, rfl⟩))
  rw [e]
  exact hφ.sup ((Subgroup.fg_iff _).2 ⟨_, rfl, hS.image _⟩)

end TreeOfPieces

end Manifold3.Pattern

end
