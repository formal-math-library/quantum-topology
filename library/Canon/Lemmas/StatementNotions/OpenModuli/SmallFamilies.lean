/-
The isomorphism classes of families of surfaces form a small type.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexDescent
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Isomorphisms

/-!
# Small types of families of surfaces

The members of a family of surfaces have countable bases of their topologies.  So every family is
isomorphic to one whose points are sets of natural numbers, and the isomorphism classes form a small
type.

## Main results

* `StatementNotions.OpenModuli.OpenClosedFamily.exists_isIso_of_diffeomorph`: a family can be moved
  along a diffeomorphism.
* `StatementNotions.OpenModuli.OpenClosedFamily.small_of_isIso`,
  `StatementNotions.OpenModuli.SurfaceFamily.small_of_isIso`: the isomorphism classes form a small
  type.
-/

open ChainFactorization Set Filter Topology Function Manifold TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

instance : SecondCountableTopology (EuclideanHalfSpace 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

namespace OpenClosedFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- The surfaces with a given set of points form a small type. -/
instance (C : Type) : Small.{u} {X : OpenClosedFamily α β n // X.carrier = C} := by
  let D : Type → Type u := fun C => Σ (_ : TopologicalSpace C)
    (_ : ChartedSpace (EuclideanHalfSpace 2) C), (ExtendedSimplex n → C → Plane →L[ℝ] Plane) ×
      ((i : Fin α.numClosed ⊕ Fin α.numOpen) → ExtendedSimplex n → collar i → C) ×
        ((j : Fin β.numClosed ⊕ Fin β.numOpen) → ExtendedSimplex n → collar j → C) ×
          ((𝓡∂ 2).boundary C → L)
  let code : ∀ X : OpenClosedFamily α β n, D X.carrier := fun X =>
    ⟨X.topologicalSpace, X.chartedSpace, X.J, X.incoming, X.outgoing, X.label⟩
  refine small_of_injective (β := D C) (f := fun X => X.2 ▸ code X.1) ?_
  rintro ⟨X, rfl⟩ ⟨Y, hY⟩ h
  cases Y
  dsimp only at hY
  subst hY
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq h)
  obtain ⟨rfl, h⟩ := Prod.mk.inj (eq_of_heq h)
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

/-- The members of a family of surfaces have countable bases of their topologies. -/
instance (X : OpenClosedFamily α β n) : SecondCountableTopology X.carrier := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have h : ∀ {U : Opens (EuclideanHalfSpace 2)} {c : ExtendedSimplex n → U → X.carrier} {E},
      IsCollar X.J c E → IsSigmaCompact (range (c b)) := fun {U _ _} hc => by
    have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
    exact isSigmaCompact_range (hc.1.isOpenEmbedding b).continuous
  have hX : SigmaCompactSpace X.carrier := by
    refine isSigmaCompact_univ_iff.1 ((sUnion_eq_univ_iff.2 fun x => ?_) ▸ isSigmaCompact_sUnion
      {((⋃ i, X.incoming i b '' {z | collarRadius i z < 2}) ∪
          ⋃ j, X.outgoing j b '' {z | 4 < collarRadius j z})ᶜ,
        ⋃ k, range (X.incoming k b), ⋃ k, range (X.outgoing k b)} (by simp) ?_)
    · by_cases hx : x ∈ ((⋃ i, X.incoming i b '' {z | collarRadius i z < 2}) ∪
        ⋃ j, X.outgoing j b '' {z | 4 < collarRadius j z})
      · rcases hx with hx | hx <;> obtain ⟨k, z, -, rfl⟩ := mem_iUnion.1 hx
        · exact ⟨_, .inr (.inl rfl), mem_iUnion.2 ⟨k, z, rfl⟩⟩
        · exact ⟨_, .inr (.inr rfl), mem_iUnion.2 ⟨k, z, rfl⟩⟩
      · exact ⟨_, .inl rfl, hx⟩
    · rintro ⟨_, rfl | rfl | rfl⟩
      exacts [(X.isCompact_core b).isSigmaCompact,
        isSigmaCompact_iUnion _ fun k => h (X.isCollar_incoming k),
        isSigmaCompact_iUnion _ fun k => h (X.isCollar_outgoing k)]
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) X.carrier

/-- A family of surfaces can be moved to any space that is diffeomorphic to its members. -/
theorem exists_isIso_of_diffeomorph (X : OpenClosedFamily α β n) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] {f : X.carrier → W}
    (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hb : Bijective f) :
    ∃ Y : OpenClosedFamily α β n, Y.carrier = W ∧ ∃ φ, IsIso X Y φ := by
  have hF : IsEmbeddingFamily fun _ : ExtendedSimplex n => f := .const n hf hb.injective
  let b₀ : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  let E : X.carrier ≃ₜ W := (hF.isOpenEmbedding b₀).toHomeomorphOfSurjective hb.surjective
  have hE : ∀ w : (𝓡∂ 2).boundary W, E.symm w ∈ (𝓡∂ 2).boundary X.carrier := fun w =>
    (hF.mem_boundary_iff b₀).1 ((congrArg (· ∈ _) (E.apply_symm_apply w.1)).mpr w.2)
  obtain ⟨T, hT, hTf, -⟩ := X.isComplexFamily.exists_desc hF hF
    (fun _ w => .inl (hb.surjective w)) X.isComplexFamily fun b x y h v w hvw => by
      obtain rfl := hb.injective h
      rw [(hF.isInvertible_mfderiv b x).injective hvw]
  have hc : ∀ {U : Opens (EuclideanHalfSpace 2)} {c : ExtendedSimplex n → U → X.carrier}
      {S : Set U}, IsCollar X.J c S → IsCollar T (fun b z => f (c b z)) S := fun {_ c _} hc =>
    ⟨hF.comp hc.1, fun b z v => by
      have h := mfderiv_comp z (hF.mdifferentiableAt b _) (hc.1.mdifferentiableAt b z)
      exact (DFunLike.congr_fun h _).trans (((congrArg _ (hc.2.1 b z v)).trans (hTf b _ _)).trans
        (congrArg (T b (f (c b z))) (DFunLike.congr_fun h v)).symm),
      fun b b' z hz => congrArg f (hc.2.2 b b' z hz)⟩
  let Y : OpenClosedFamily α β n :=
    { carrier := W
      J := T
      isComplexFamily := hT
      incoming := fun i b z => f (X.incoming i b z)
      isCollar_incoming := fun i => hc (X.isCollar_incoming i)
      tendsto_incoming := fun i b =>
        E.isClosedEmbedding.tendsto_cocompact.comp (X.tendsto_incoming i b)
      incoming_ne := fun i i' h b z z' => hb.injective.ne (X.incoming_ne i i' h b z z')
      outgoing := fun j b z => f (X.outgoing j b z)
      isCollar_outgoing := fun j => hc (X.isCollar_outgoing j)
      tendsto_outgoing := fun j b =>
        E.isClosedEmbedding.tendsto_cocompact.comp (X.tendsto_outgoing j b)
      outgoing_ne := fun j j' h b z z' => hb.injective.ne (X.outgoing_ne j j' h b z z')
      radius_le_radius := fun i j b z w h => X.radius_le_radius i j b z w (hb.injective h)
      isCompact_core := fun b => by
        convert (X.isCompact_core b).image E.continuous using 1
        simp only [image_compl_eq E.bijective, image_union, image_iUnion, image_image]
        rfl
      nonempty_boundary := fun b w => by
        obtain ⟨x, rfl⟩ := hb.surjective w
        obtain ⟨y, hy, hy'⟩ | ⟨i, z, h⟩ := X.nonempty_boundary b x
        · exact .inl ⟨f y, E.continuous.image_connectedComponent_subset x (mem_image_of_mem _ hy),
            (hF.mem_boundary_iff b₀).2 hy'⟩
        · exact .inr ⟨i, z, E.continuous.image_connectedComponent_subset x (mem_image_of_mem _ h)⟩
      label := fun w => X.label ⟨E.symm w, hE w⟩
      isLocallyConstant_label := X.isLocallyConstant_label.comp_continuous
        ((E.symm.continuous.comp continuous_subtype_val).subtype_mk hE)
      label_incoming := fun i b z w hw => X.label_incoming i b z _
        ((congrArg E.symm hw).trans (E.symm_apply_apply _))
      label_outgoing := fun j b z w hw => X.label_outgoing j b z _
        ((congrArg E.symm hw).trans (E.symm_apply_apply _)) }
  refine ⟨Y, rfl, fun _ => f, ⟨hF, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x w hw => ?_⟩,
    fun _ => hb.surjective, fun b x _ v => hTf b x v, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · rw [zero_smul, one_smul, zero_add]
    exact hTf b x v
  · exact congrArg X.label (Subtype.ext ((congrArg E.symm hw.symm).trans (E.symm_apply_apply _)))

/-- Every family of surfaces is isomorphic to one whose points are sets of natural numbers. -/
theorem exists_isIso_setNat (X : OpenClosedFamily α β n) :
    ∃ (A : Set (Set ℕ)) (Y : OpenClosedFamily α β n), Y.carrier = A ∧ ∃ φ, IsIso X Y φ := by
  obtain ⟨B, hB, -, hB'⟩ := TopologicalSpace.exists_countable_basis X.carrier
  obtain ⟨g, hg⟩ := countable_iff_exists_injOn.1 hB
  let f : X.carrier → Set ℕ := fun x => {k | ∃ U ∈ B, g U = k ∧ x ∈ U}
  have hf' : ∀ x, ∀ U ∈ B, g U ∈ f x ↔ x ∈ U := fun x U hU =>
    ⟨fun ⟨V, hV, e, h⟩ => hg hV hU e ▸ h, fun h => ⟨U, hU, rfl, h⟩⟩
  have hf : Injective f := fun x y h => hB'.eq_iff.2 fun U hU => by
    rw [← hf' x U hU, h, hf' y U hU]
  let e := Equiv.ofInjective f hf
  let _ : TopologicalSpace (range f) := .coinduced e inferInstance
  let E : X.carrier ≃ₜ range f := e.toHomeomorph fun s => isOpen_coinduced.symm
  let _ : ChartedSpace (EuclideanHalfSpace 2) (range f) :=
    E.isLocalHomeomorph.chartedSpace E.surjective
  have h := hasContMDiffTransitions_of_injective (I := 𝓡∂ 2) (n := ∞) E.injective
  have : IsManifold (𝓡∂ 2) ∞ (range f) := isManifold_chartedSpace E.isLocalHomeomorph E.surjective h
  have : T2Space (range f) := E.t2Space
  exact ⟨range f, X.exists_isIso_of_diffeomorph
    (isLocalDiffeomorph_chartedSpace E.isLocalHomeomorph E.surjective h) E.bijective⟩

/-- The isomorphism classes of families of surfaces with further data form a small type. -/
theorem small_of_isIso {O : OpenClosedFamily α β n → Type*} [∀ X, Small.{u} (O X)] {Q : Type*}
    (q : ∀ X, O X → Q) (hq : ∀ p, ∃ X o, q X o = p)
    (h : ∀ {X Y φ}, IsIso X Y φ → ∀ o, ∃ o', q Y o' = q X o) : Small.{u} Q := by
  refine small_of_surjective (α := Σ (A : Set (Set ℕ)) (X : {X : OpenClosedFamily α β n //
    X.carrier = A}), O X.1) (f := fun p => q p.2.1.1 p.2.2) fun p => ?_
  obtain ⟨X, o, rfl⟩ := hq p
  obtain ⟨A, Y, hY, φ, hφ⟩ := X.exists_isIso_setNat
  obtain ⟨o', ho'⟩ := h hφ o
  exact ⟨⟨A, ⟨Y, hY⟩, o'⟩, ho'⟩

end OpenClosedFamily

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

instance (X : SurfaceFamily α β n) : SecondCountableTopology X.carrier :=
  inferInstanceAs (SecondCountableTopology
    (toOpenClosed (α := ⟨α, X.numClosed_in⟩) (β := ⟨β, X.numClosed_out⟩) X).carrier)

/-- The isomorphism classes of families of surfaces without closed boundaries, with further data,
form a small type. -/
theorem small_of_isIso {O : SurfaceFamily α β n → Type*} [∀ X, Small.{u} (O X)] {Q : Type*}
    (q : ∀ X, O X → Q) (hq : ∀ p, ∃ X o, q X o = p)
    (h : ∀ {X Y φ}, IsIso X Y φ → ∀ o, ∃ o', q Y o' = q X o) : Small.{u} Q := by
  by_cases hαβ : α.numClosed = 0 ∧ β.numClosed = 0
  · obtain ⟨α, rfl⟩ : ∃ α' : OpenBoundary L, α'.1 = α := ⟨⟨α, hαβ.1⟩, rfl⟩
    obtain ⟨β, rfl⟩ : ∃ β' : OpenBoundary L, β'.1 = β := ⟨⟨β, hαβ.2⟩, rfl⟩
    exact OpenClosedFamily.small_of_isIso (O := fun X => O X.toOpen) (fun X o => q X.toOpen o)
      (fun p => (hq p).imp' toOpenClosed fun _ h => h)
      fun hφ => h (OpenClosedFamily.isIso_toOpen_iff.2 hφ)
  · have : IsEmpty Q := ⟨fun p => hαβ ⟨(hq p).choose.numClosed_in, (hq p).choose.numClosed_out⟩⟩
    infer_instance

end SurfaceFamily

end StatementNotions.OpenModuli

end
