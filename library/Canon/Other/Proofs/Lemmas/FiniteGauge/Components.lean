import Canon.Other.Proofs.Lemmas.FiniteGauge.Counting
import Canon.Other.Proofs.Lemmas.FiniteGauge.Finiteness
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents

/-!
# Bundles over compact manifolds with several components

A bundle is given by its restrictions to the components, so over a compact manifold, connected or
not, a finite group has finitely many classes of bundles and every gauge group is finite.
-/

universe u v

open MulOpposite Topology Set TopologicalSpace

namespace Canon.FiniteGauge

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- The action of the structure group on the part of a bundle over an open subset of the base. -/
@[implicit_reducible]
def PrincipalBundle.restrictAction (P : PrincipalBundle G X) (U : Opens X) :
    MulAction Gᵐᵒᵖ (P.proj ⁻¹' (U : Set X)) where
  smul g p := ⟨g • p.1, show P.proj (g • p.1) ∈ U by rw [P.proj_smul]; exact p.2⟩
  one_smul p := Subtype.ext (one_smul Gᵐᵒᵖ p.1)
  mul_smul g h p := Subtype.ext (mul_smul g h p.1)

/-- The restriction of a bundle to an open subset of the base. -/
def PrincipalBundle.restrict (P : PrincipalBundle G X) (U : Opens X) : PrincipalBundle G U where
  TotalSpace := P.proj ⁻¹' (U : Set X)
  mulAction := P.restrictAction U
  proj := (U : Set X).restrictPreimage P.proj
  isQuotientCoveringMap :=
    let _ := P.restrictAction U
    { toIsQuotientMap :=
        P.isQuotientCoveringMap.toIsQuotientMap.restrictPreimage_isOpen U.isOpen
      continuous_const_smul := fun g ↦
        ((P.isQuotientCoveringMap.continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
      apply_eq_iff_mem_orbit := fun {a b} ↦ by
        refine (Subtype.ext_iff.trans P.isQuotientCoveringMap.apply_eq_iff_mem_orbit).trans ?_
        exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩⟩
      disjoint := fun e ↦ by
        obtain ⟨W, hW, hW'⟩ := P.isQuotientCoveringMap.disjoint e.1
        refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW,
          fun g ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ hW' g ⟨_, ⟨a.1, ha, rfl⟩, hy⟩⟩ }

namespace PrincipalBundle

variable {P Q : PrincipalBundle G X}

/-- The restriction of an isomorphism to an open subset of the base. -/
def Iso.restrict (φ : P.Iso Q) (U : Opens X) : (P.restrict U).Iso (Q.restrict U) where
  toHomeomorph := φ.toHomeomorph.subtype fun p ↦ by
    show P.proj p ∈ U ↔ Q.proj (φ p) ∈ U
    rw [φ.proj_apply]
  map_smul' g p := Subtype.ext (φ.map_smul g p.1)
  proj_apply' p := Subtype.ext (φ.proj_apply p.1)

theorem Iso.eq_of_restrict_eq {ι : Type*} {U : ι → Opens X} (hU : ∀ x, ∃ c, x ∈ U c)
    {φ ψ : P.Iso Q} (h : ∀ c, φ.restrict (U c) = ψ.restrict (U c)) : φ = ψ :=
  Iso.ext fun p ↦ by
    obtain ⟨c, hc⟩ := hU (P.proj p)
    exact congrArg Subtype.val
      (congrArg (fun χ : (P.restrict (U c)).Iso (Q.restrict (U c)) ↦ χ ⟨p, hc⟩) (h c))

variable {ι : Type*} {π : X → ι} (hπ : ∀ c, IsOpen (π ⁻¹' {c}))

/-- The map glued from isomorphisms over the parts of a partition into open sets. -/
def glueMap (φ : ∀ c, (P.restrict ⟨_, hπ c⟩).Iso (Q.restrict ⟨_, hπ c⟩)) (p : P.TotalSpace) :
    Q.TotalSpace :=
  (φ (π (P.proj p)) ⟨p, rfl⟩).1

theorem glueMap_eq (φ : ∀ c, (P.restrict ⟨_, hπ c⟩).Iso (Q.restrict ⟨_, hπ c⟩))
    {p : P.TotalSpace} {c : ι} (hc : π (P.proj p) = c) : glueMap hπ φ p = (φ c ⟨p, hc⟩).1 := by
  subst hc
  rfl

theorem proj_glueMap (φ : ∀ c, (P.restrict ⟨_, hπ c⟩).Iso (Q.restrict ⟨_, hπ c⟩))
    (p : P.TotalSpace) : Q.proj (glueMap hπ φ p) = P.proj p :=
  congrArg Subtype.val ((φ (π (P.proj p))).proj_apply ⟨p, rfl⟩)

theorem continuous_glueMap (φ : ∀ c, (P.restrict ⟨_, hπ c⟩).Iso (Q.restrict ⟨_, hπ c⟩)) :
    Continuous (glueMap hπ φ) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have hW := (hπ (π (P.proj p))).preimage P.isCoveringMap.continuous
  refine (hW.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, rfl⟩)).1 ?_
  refine ((continuous_subtype_val.comp (φ (π (P.proj p))).toHomeomorph.continuous).congr
    fun q ↦ (glueMap_eq hπ φ q.2).symm).continuousAt

/-- Bundles isomorphic over every part of a partition into open sets are isomorphic. -/
def glueIso (φ : ∀ c, (P.restrict ⟨_, hπ c⟩).Iso (Q.restrict ⟨_, hπ c⟩)) : P.Iso Q where
  toHomeomorph :=
    { toFun := glueMap hπ φ
      invFun := glueMap hπ fun c ↦ (φ c).symm
      left_inv := fun p ↦ by
        rw [glueMap_eq hπ (fun c ↦ (φ c).symm) (congrArg π (proj_glueMap hπ φ p))]
        exact congrArg Subtype.val ((φ (π (P.proj p))).toHomeomorph.symm_apply_apply ⟨p, rfl⟩)
      right_inv := fun q ↦ by
        rw [glueMap_eq hπ φ (congrArg π (proj_glueMap hπ (fun c ↦ (φ c).symm) q))]
        exact congrArg Subtype.val ((φ (π (Q.proj q))).toHomeomorph.apply_symm_apply ⟨q, rfl⟩)
      continuous_toFun := continuous_glueMap hπ φ
      continuous_invFun := continuous_glueMap hπ _ }
  map_smul' g p := by
    show glueMap hπ φ (g • p) = g • glueMap hπ φ p
    rw [glueMap_eq hπ φ (congrArg π (P.proj_smul g p))]
    exact congrArg Subtype.val ((φ (π (P.proj p))).map_smul g ⟨p, rfl⟩)
  proj_apply' := proj_glueMap hπ φ

end PrincipalBundle

variable [Finite G] [T2Space X] [CompactSpace X]

/-- Over a compact space charted on a model with corners a finite group has finitely many classes
of bundles, each with a finite gauge group. -/
theorem finite_isoClasses_and_aut_of_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] [LocallyPathConnectedSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H X] :
    Finite (IsoClasses G X) ∧ ∀ P : PrincipalBundle G X, Finite P.Aut := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace H X
  have : Finite (ConnectedComponents X) := finite_connectedComponents X
  have hπ : ∀ c : ConnectedComponents X, IsOpen (ConnectedComponents.mk ⁻¹' {c}) := fun c ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  let U : ConnectedComponents X → Opens X := fun c ↦ ⟨_, hπ c⟩
  have hconn : ∀ c, PathConnectedSpace (U c) := fun c ↦ by
    have : LocallyPathConnectedSpace (U c) := ChartedSpace.locallyPathConnectedSpace H (U c)
    have : ConnectedSpace (U c) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      refine isConnected_iff_connectedSpace.1 ?_
      show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hcomp : ∀ c, CompactSpace (U c) := fun c ↦ by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    show IsClosed (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  have hsc : ∀ c (y : U c), ∃ W, IsOpen W ∧ y ∈ W ∧ IsSimplyConnected W := fun c y ↦ by
    obtain ⟨W, h₁, h₂, -, h₄⟩ :=
      PathClass.exists_isSimplyConnected_nhd_of_model I y (Filter.univ_mem (f := nhds y))
    exact ⟨W, h₁, h₂, h₄⟩
  have hlpc : ∀ c, LocallyPathConnectedSpace (U c) := fun c ↦
    ChartedSpace.locallyPathConnectedSpace H (U c)
  have hfin : ∀ c, Finite (IsoClasses G (U c)) ∧
      ∀ P : PrincipalBundle G (U c), Finite P.Aut := fun c ↦ by
    have := hconn c
    have := hcomp c
    have := hlpc c
    obtain ⟨x⟩ := (inferInstance : Nonempty (U c))
    have := finite_monoidHom (G := G) (hsc c) x
    obtain ⟨Φ, -⟩ := exists_equiv_homConjClasses (G := G) (hsc c) x
    have : Finite (HomConjClasses (FundamentalGroup (U c) x) G) :=
      Finite.of_surjective _ Quot.mk_surjective
    refine ⟨Finite.of_equiv _ Φ.symm, fun P ↦ ?_⟩
    obtain ⟨e⟩ := P.exists_mem_fiber x
    refine Nat.finite_of_card_ne_zero ?_
    rw [P.card_aut e]
    exact Nat.card_pos.ne'
  have hcover : ∀ x, ∃ c, x ∈ U c := fun x ↦ ⟨_, rfl⟩
  constructor
  · have := fun c ↦ (hfin c).1
    let r : IsoClasses G X → ∀ c, IsoClasses G (U c) := fun q c ↦
      Quot.lift (fun P : PrincipalBundle G X ↦ (P.restrict (U c)).isoClass)
        (fun _ _ h ↦ Quot.sound (h.map fun φ ↦ φ.restrict (U c))) q
    refine Finite.of_injective r fun a b ↦ Quot.induction_on₂ a b fun P Q h ↦ ?_
    have hc := fun c ↦ (PrincipalBundle.isoClass_eq_iff.1 (congrFun h c)).some
    exact Quot.sound ⟨PrincipalBundle.glueIso hπ hc⟩
  · intro P
    have := fun c ↦ (hfin c).2 (P.restrict (U c))
    exact Finite.of_injective (fun (φ : P.Aut) c ↦ φ.restrict (U c))
      fun φ ψ h ↦ PrincipalBundle.Iso.eq_of_restrict_eq hcover (congrFun h)

/-- Over a compact manifold a finite group has finitely many classes of bundles, each with a
finite gauge group. -/
theorem finite_isoClasses_and_aut (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] :
    Finite (IsoClasses G X) ∧ ∀ P : PrincipalBundle G X, Finite P.Aut :=
  finite_isoClasses_and_aut_of_model (modelWithCornersSelf ℝ E)

end Canon.FiniteGauge
