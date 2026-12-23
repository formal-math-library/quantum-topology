import Canon.Lemmas.QuantumTeichmuller.InnerEdges
import Canon.Lemmas.QuantumTeichmuller.ModularGroupoid

/-!
# The coordinate changes and the symmetries of the Farey set

A symmetry `φ` of the Farey set of a surface, the lift of a mapping class, carries an ideal
triangulation `T` to the triangulation `φ • T` with the same indices. The corners of `φ • T` are
the images of the corners of `T`, so that the two triangulations have the same adjacency matrix
and the same inner edges, and their Chekhov–Fock algebras are identified, generator to
generator. This file proves that the identifications commute with the coordinate changes of the
diagonal exchanges and of the re-indexings, and deduces that a family of coordinate changes that
is determined by its values on them is invariant under the symmetries.

## Main definitions and results

* `FareySet.IdealTriangulation.cornerCount_smul`, `adjacency_smul`, `edgeForm_smul`,
  `isInnerEdge_smul_iff`: the combinatorial data of `φ • T` are those of `T`.
* `FareySet.IdealTriangulation.symmEquiv`, `FareySet.IdealTriangulation.innerSymmEquiv`: the
  identification of the skew fields of fractions of `T` and of `φ • T`.
* `FareySet.IdealTriangulation.flipHom_smul_comp_symmEquiv`,
  `FareySet.IdealTriangulation.reindexHom_smul_comp_symmEquiv` and their versions on the inner
  edges: the identifications commute with the coordinate changes.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

section Invariance

variable (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)

/-- The index of the pair of the images of two cusps in the image of a triangulation under a
symmetry. -/
theorem smul_label_mk_apply (a b : C) :
    (φ • T).label s((φ : Equiv.Perm C) a, (φ : Equiv.Perm C) b) = T.label s(a, b) :=
  smul_label_map φ T s(a, b)

/-- The pair of the images of two cusps is an edge of the image of a triangulation exactly when
the pair is an edge of the triangulation. -/
theorem isEdge_smul_mk_apply_iff (a b : C) :
    (φ • T).IsEdge s((φ : Equiv.Perm C) a, (φ : Equiv.Perm C) b) ↔ T.IsEdge s(a, b) :=
  isEdge_smul_map_iff φ T s(a, b)

/-- The corners of the image of a triangulation under a symmetry are the images of its
corners. -/
theorem smul_mem_cornerSet_smul_iff {i j : ι} {v x y : C} :
    ((φ : Equiv.Perm C) v, (φ : Equiv.Perm C) x, (φ : Equiv.Perm C) y) ∈ (φ • T).cornerSet i j ↔
      (v, x, y) ∈ T.cornerSet i j := by
  simp only [mem_cornerSet_iff, orderNormalizer.sbtw_apply_iff, smul_label_mk_apply,
    isEdge_smul_mk_apply_iff]

/-- The image of a triangulation under a symmetry has the same numbers of corners between its
edges. -/
theorem cornerCount_smul (i j : ι) : (φ • T).cornerCount i j = T.cornerCount i j := by
  have hrel : ∀ ⦃p q : C × C × C⦄, (MulAction.orbitRel G (C × C × C)) p q →
      (MulAction.orbitRel G (C × C × C))
        ((φ : Equiv.Perm C) p.1, (φ : Equiv.Perm C) p.2.1, (φ : Equiv.Perm C) p.2.2)
        ((φ : Equiv.Perm C) q.1, (φ : Equiv.Perm C) q.2.1, (φ : Equiv.Perm C) q.2.2) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h ⊢
    obtain ⟨g, hg⟩ := h
    obtain ⟨g', hg'⟩ := φ.2.2.1 g
    refine ⟨g', ?_⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg ⊢
    rw [← hg.1, ← hg.2.1, ← hg.2.2, hg', hg', hg']
    exact ⟨rfl, rfl, rfl⟩
  have hinj : Function.Injective (Quotient.map (sa := MulAction.orbitRel G (C × C × C))
      (sb := MulAction.orbitRel G (C × C × C)) (fun p : C × C × C =>
        ((φ : Equiv.Perm C) p.1, (φ : Equiv.Perm C) p.2.1, (φ : Equiv.Perm C) p.2.2)) hrel) := by
    intro u w
    induction u using Quotient.inductionOn with
    | _ p =>
      induction w using Quotient.inductionOn with
      | _ p' =>
        obtain ⟨a, b, c⟩ := p
        obtain ⟨a', b', c'⟩ := p'
        intro h
        rw [Quotient.map_mk, Quotient.map_mk, Quotient.eq] at h
        rw [Quotient.eq]
        change (MulAction.orbitRel G (C × C × C)) _ _ at h
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h ⊢
        obtain ⟨g', hg'⟩ := h
        obtain ⟨g, hg⟩ := φ.2.2.2 g'
        refine ⟨g, ?_⟩
        simp only [Prod.smul_mk, Prod.mk.injEq] at hg' ⊢
        rw [← hg, ← hg, ← hg] at hg'
        exact ⟨Equiv.injective _ hg'.1, Equiv.injective _ hg'.2.1, Equiv.injective _ hg'.2.2⟩
  rw [cornerCount_eq, cornerCount_eq,
    ← Set.ncard_image_of_injective (tripleOrbit G '' T.cornerSet i j) hinj]
  congr 1
  ext u
  constructor
  · rintro ⟨⟨v, x, y⟩, hp, rfl⟩
    refine ⟨_, ⟨(((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) v,
      ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) x,
      ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) y), ?_, rfl⟩, ?_⟩
    · rw [← smul_mem_cornerSet_smul_iff φ T]
      simpa using hp
    · unfold tripleOrbit
      rw [Quotient.map_mk]
      simp
  · rintro ⟨_, ⟨⟨v, x, y⟩, hp, rfl⟩, rfl⟩
    exact ⟨_, (smul_mem_cornerSet_smul_iff φ T).2 hp, rfl⟩

/-- The image of a triangulation under a symmetry has the same adjacency matrix. -/
theorem adjacency_smul (i j : ι) : (φ • T).adjacency i j = T.adjacency i j := by
  unfold adjacency
  rw [cornerCount_smul, cornerCount_smul]

/-- The image of a triangulation under a symmetry has the same inner edges. -/
theorem isInnerEdge_smul_iff (i : ι) : (φ • T).IsInnerEdge i ↔ T.IsInnerEdge i := by
  constructor
  · intro h a b hab
    obtain ⟨c, hc⟩ := h ((φ : Equiv.Perm C) a) ((φ : Equiv.Perm C) b)
      ((smul_label_mk_apply φ T a b).trans hab)
    refine ⟨((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) c, ?_⟩
    rw [← orderNormalizer.sbtw_apply_iff φ]
    simpa using hc
  · intro h a b hab
    rw [smul_label] at hab
    obtain ⟨c, hc⟩ := h _ _ hab
    refine ⟨(φ : Equiv.Perm C) c, ?_⟩
    rw [← orderNormalizer.sbtw_apply_iff φ⁻¹]
    simpa using hc

variable [Fintype ι]

/-- The image of a triangulation under a symmetry has the same edge form. -/
theorem edgeForm_smul : (φ • T).edgeForm = T.edgeForm := by
  refine AddMonoidHom.ext fun a => AddMonoidHom.ext fun b => ?_
  simp only [edgeForm_apply, adjacency_smul]

/-- The lattice map of a diagonal exchange is the same for a triangulation and for its image
under a symmetry. -/
theorem flipMap_smul [DecidableEq ι] (i : ι) : (φ • T).flipMap i = T.flipMap i := by
  refine AddMonoidHom.ext fun x => ?_
  simp only [flipMap_apply, cornerCount_smul]

end Invariance

section Lattice

variable (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)

/-- The identification of the weights on the inner edges of a triangulation with the weights on
the inner edges of its image under a symmetry. -/
def innerSymmMap : ({i : ι // T.IsInnerEdge i} → ℤ) ≃+ ({i : ι // (φ • T).IsInnerEdge i} → ℤ) :=
  AddEquiv.arrowCongr (Equiv.subtypeEquivRight fun i => (isInnerEdge_smul_iff φ T i).symm)
    (AddEquiv.refl ℤ)

/-- The value of the identified weight on an inner edge. -/
theorem innerSymmMap_apply (a : {i : ι // T.IsInnerEdge i} → ℤ) (i : ι)
    (hi : (φ • T).IsInnerEdge i) :
    innerSymmMap φ T a ⟨i, hi⟩ = a ⟨i, (isInnerEdge_smul_iff φ T i).1 hi⟩ :=
  rfl

/-- The identification of the weights on the inner edges commutes with the extension by zero. -/
theorem innerExtend_innerSymmMap (a : {i : ι // T.IsInnerEdge i} → ℤ) :
    (φ • T).innerExtend (innerSymmMap φ T a) = T.innerExtend a := by
  ext j
  by_cases hj : T.IsInnerEdge j
  · rw [innerExtend_apply _ _ j hj, innerExtend_apply _ _ j ((isInnerEdge_smul_iff φ T j).2 hj),
      innerSymmMap_apply]
  · rw [innerExtend_apply_of_not _ _ hj,
      innerExtend_apply_of_not _ _ fun h => hj ((isInnerEdge_smul_iff φ T j).1 h)]

/-- The identification of the weights on the inner edges sends the basis weight of an inner edge
to the basis weight of that edge. -/
theorem innerSymmMap_single [DecidableEq ι] (i : ι) (hi : T.IsInnerEdge i) :
    innerSymmMap φ T (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1) =
      Pi.single (⟨i, (isInnerEdge_smul_iff φ T i).2 hi⟩ : {i : ι // (φ • T).IsInnerEdge i}) 1 := by
  funext ⟨j, hj⟩
  rw [innerSymmMap_apply, Pi.single_apply, Pi.single_apply]
  simp only [Subtype.mk.injEq]

/-- The identification of the weights on the inner edges preserves the edge forms on the inner
edges. -/
theorem edgeFormInner_innerSymmMap [Fintype ι] (a b : {i : ι // T.IsInnerEdge i} → ℤ) :
    (φ • T).edgeFormInner (innerSymmMap φ T a) (innerSymmMap φ T b) = T.edgeFormInner a b := by
  rw [edgeFormInner_apply, edgeFormInner_apply, innerExtend_innerSymmMap,
    innerExtend_innerSymmMap, edgeForm_smul]

end Lattice

section Algebra

open Skein Skein.QuantumTorus

variable [Fintype ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
  (φ : orderNormalizer G C)

/-- The identification of the skew field of fractions of the Chekhov–Fock algebra of a
triangulation with that of its image under a symmetry of the Farey set: it sends the monomial of
a weight to the monomial of the same weight. -/
noncomputable def symmEquiv (T : IdealTriangulation G p cusp ι) :
    FractionField R q T.edgeForm ≃ₐ[R] FractionField R q (φ • T).edgeForm :=
  FractionField.monomialEquiv (AddEquiv.refl (ι → ℤ))
    (fun a b => by rw [edgeForm_smul]; rfl)

/-- The identification of the skew fields of fractions sends the monomial of a weight to the
monomial of the same weight. -/
theorem symmEquiv_toFractionField_e (T : IdealTriangulation G p cusp ι) (x : ι → ℤ) :
    symmEquiv q φ T (toFractionField q T.edgeForm (e q T.edgeForm x)) =
      toFractionField q (φ • T).edgeForm (e q (φ • T).edgeForm x) :=
  FractionField.monomialEquiv_e _ _ x

/-- The identification of the skew fields of fractions is monomial along the identity. -/
theorem isMonomial_symmEquiv (T : IdealTriangulation G p cusp ι) :
    FractionField.IsMonomial (AddMonoidHom.id (ι → ℤ))
      (symmEquiv (R := R) q φ T : FractionField R q T.edgeForm →ₐ[R]
        FractionField R q (φ • T).edgeForm) :=
  fun x => symmEquiv_toFractionField_e q φ T x

/-- The identification of the skew field of fractions of the Chekhov–Fock algebra on the inner
edges of a triangulation with that of its image under a symmetry of the Farey set. -/
noncomputable def innerSymmEquiv (T : IdealTriangulation G p cusp ι) :
    FractionField R q T.edgeFormInner ≃ₐ[R] FractionField R q (φ • T).edgeFormInner :=
  FractionField.monomialEquiv (innerSymmMap φ T) (edgeFormInner_innerSymmMap φ T)

/-- The identification on the inner edges sends the monomial of a weight to the monomial of the
identified weight. -/
theorem innerSymmEquiv_toFractionField_e (T : IdealTriangulation G p cusp ι)
    (a : {i : ι // T.IsInnerEdge i} → ℤ) :
    innerSymmEquiv q φ T (toFractionField q T.edgeFormInner (e q T.edgeFormInner a)) =
      toFractionField q (φ • T).edgeFormInner
        (e q (φ • T).edgeFormInner (innerSymmMap φ T a)) :=
  FractionField.monomialEquiv_e _ _ a

/-- The identification on the inner edges sends the generator of an inner edge to the generator
of that edge. -/
theorem innerSymmEquiv_innerFractionGen [DecidableEq ι] (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) (hi' : (φ • T).IsInnerEdge i) :
    innerSymmEquiv q φ T (T.innerFractionGen q i hi) = (φ • T).innerFractionGen q i hi' := by
  unfold innerFractionGen InnerChekhovFock.gen
  rw [innerSymmEquiv_toFractionField_e, innerSymmMap_single]

/-- The identification on the inner edges is the restriction of the identification of the skew
fields of fractions of the Chekhov–Fock algebras. -/
theorem innerHom_innerSymmEquiv (T : IdealTriangulation G p cusp ι)
    (y : FractionField R q T.edgeFormInner) :
    innerHom q (φ • T) (innerSymmEquiv q φ T y) = symmEquiv q φ T (innerHom q T y) := by
  have h : (innerHom q (φ • T)).comp (innerSymmEquiv (R := R) q φ T :
      FractionField R q T.edgeFormInner →ₐ[R] FractionField R q (φ • T).edgeFormInner) =
      (symmEquiv (R := R) q φ T : FractionField R q T.edgeForm →ₐ[R]
        FractionField R q (φ • T).edgeForm).comp (innerHom q T) := by
    refine FractionField.algHom_ext_e' fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    change innerHom q (φ • T) (innerSymmEquiv q φ T _) = symmEquiv q φ T (innerHom q T _)
    rw [innerSymmEquiv_toFractionField_e, innerHom_toFractionField_e, innerHom_toFractionField_e,
      symmEquiv_toFractionField_e, innerExtend_innerSymmMap]
  exact DFunLike.congr_fun h y

end Algebra

section Intertwine

open Skein Skein.QuantumTorus

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
  (φ : orderNormalizer G C)

omit [DecidableEq ι] in
/-- The identifications of the skew fields of fractions under a symmetry commute with the
coordinate changes of the re-indexings. -/
theorem reindexHom_smul_comp_symmEquiv (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    (reindexHom q (φ • T) α).comp
        (symmEquiv (R := R) q φ (T.reindex α) : FractionField R q (T.reindex α).edgeForm →ₐ[R]
          FractionField R q (φ • T.reindex α).edgeForm) =
      (symmEquiv (R := R) q φ T : FractionField R q T.edgeForm →ₐ[R]
        FractionField R q (φ • T).edgeForm).comp (reindexHom q T α) := by
  have h1 := (isMonomial_reindexHom (R := R) q (φ • T) α).comp
    (isMonomial_symmEquiv q φ (T.reindex α))
  have h2 := (isMonomial_symmEquiv (R := R) q φ T).comp (isMonomial_reindexHom q T α)
  rw [AddMonoidHom.comp_id] at h1
  rw [AddMonoidHom.id_comp] at h2
  exact h1.ext h2

variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- The identifications of the skew fields of fractions under a symmetry commute with the
coordinate changes of the diagonal exchanges. -/
theorem flipHom_smul_comp_symmEquiv [IsFareyAction G C] (hf : T.IsFlip T' i) :
    (flipHom q (hf.smul φ)).comp
        (symmEquiv (R := R) q φ T' : FractionField R q T'.edgeForm →ₐ[R]
          FractionField R q (φ • T').edgeForm) =
      (symmEquiv (R := R) q φ T : FractionField R q T.edgeForm →ₐ[R]
        FractionField R q (φ • T).edgeForm).comp (flipHom q hf) := by
  have h1 := FractionField.IsMutation.comp_isMonomial
    (isMutation_flipHom (R := R) q (hf.smul φ)) (isMonomial_symmEquiv q φ T')
  have h2 := FractionField.IsMonomial.comp_isMutation (isMonomial_symmEquiv (R := R) q φ T)
    (fun x y => by rw [edgeForm_smul]; rfl) (isMutation_flipHom q hf)
  rw [flipMap_smul, AddMonoidHom.comp_id] at h1
  rw [AddMonoidHom.id_comp, AddMonoidHom.id_apply] at h2
  exact h1.ext h2

/-- The identifications on the inner edges under a symmetry commute with the coordinate changes
of the diagonal exchanges on the inner edges. -/
theorem innerFlipHom_smul_innerSymmEquiv [IsFareyAction G C] (hf : T.IsFlip T' i)
    (y : FractionField R q T'.edgeFormInner) :
    innerFlipHom q (hf.smul φ) (innerSymmEquiv q φ T' y) =
      innerSymmEquiv q φ T (innerFlipHom q hf y) := by
  apply innerHom_injective q (φ • T)
  rw [innerHom_innerFlipHom, innerHom_innerSymmEquiv, innerHom_innerSymmEquiv,
    innerHom_innerFlipHom]
  exact DFunLike.congr_fun (flipHom_smul_comp_symmEquiv q φ hf) (innerHom q T' y)

omit [DecidableEq ι] in
/-- The identifications on the inner edges under a symmetry commute with the coordinate changes
of the re-indexings on the inner edges. -/
theorem innerReindexHom_smul_innerSymmEquiv (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (y : FractionField R q (T.reindex α).edgeFormInner) :
    innerReindexHom q (φ • T) α (innerSymmEquiv q φ (T.reindex α) y) =
      innerSymmEquiv q φ T (innerReindexHom q T α y) := by
  apply innerHom_injective q (φ • T)
  have e1 := innerHom_innerReindexHom q (φ • T) α (innerSymmEquiv q φ (T.reindex α) y)
  have e2 := congrArg (reindexHom q (φ • T) α) (innerHom_innerSymmEquiv q φ (T.reindex α) y)
  have e3 := DFunLike.congr_fun (reindexHom_smul_comp_symmEquiv q φ T α)
    (innerHom q (T.reindex α) y)
  have e4 := congrArg (symmEquiv q φ T) (innerHom_innerReindexHom q T α y)
  have e5 := innerHom_innerSymmEquiv q φ T (innerReindexHom q T α y)
  exact e1.trans (e2.trans (e3.trans (e4.symm.trans e5.symm)))

/-- **The coordinate changes on the inner edges are invariant under the symmetries of the Farey
set.** A family of isomorphisms between the skew fields of fractions on the inner edges that is
compatible with composition, is given by the coordinate changes on the diagonal exchanges and on
the re-indexings, and is the only such family, commutes with the identifications of the skew
fields of fractions of a triangulation and of its image under a symmetry. -/
theorem innerCoordinateChange_smul [IsFareyAction G C]
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      FractionField R q T'.edgeFormInner ≃ₐ[R] FractionField R q T.edgeFormInner}
    (hcomp : ∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : FractionField R q T''.edgeFormInner),
      Θ T T' (Θ T' T'' x) = Θ T T'' x)
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
      (x : FractionField R q T'.edgeFormInner), Θ T T' x = innerFlipHom q h x)
    (hre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
      (x : FractionField R q (T.reindex α).edgeFormInner),
      Θ T (T.reindex α) x = innerReindexHom q T α x)
    (huniq : ∀ Ψ : ∀ T T' : IdealTriangulation G p cusp ι,
      FractionField R q T'.edgeFormInner ≃ₐ[R] FractionField R q T.edgeFormInner,
      ((∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : FractionField R q T''.edgeFormInner),
        Ψ T T' (Ψ T' T'' x) = Ψ T T'' x) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
        (x : FractionField R q T'.edgeFormInner), Ψ T T' x = innerFlipHom q h x) ∧
      (∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
        (x : FractionField R q (T.reindex α).edgeFormInner),
        Ψ T (T.reindex α) x = innerReindexHom q T α x)) → Ψ = Θ)
    (T₁ T₂ : IdealTriangulation G p cusp ι) (x : FractionField R q T₂.edgeFormInner) :
    Θ (φ • T₁) (φ • T₂) (innerSymmEquiv q φ T₂ x) = innerSymmEquiv q φ T₁ (Θ T₁ T₂ x) := by
  have key := huniq (fun T T' => ((innerSymmEquiv q φ T').trans (Θ (φ • T) (φ • T'))).trans
    (innerSymmEquiv q φ T).symm) ⟨fun T T' T'' y => ?_, fun T T' i h y => ?_, fun T α y => ?_⟩
  · have h := DFunLike.congr_fun (congrFun (congrFun key T₁) T₂) x
    rw [← h, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, hcomp]
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hflip _ _ i (h.smul φ),
      innerFlipHom_smul_innerSymmEquiv, AlgEquiv.symm_apply_apply]
  · have e1 := hre (φ • T) α (innerSymmEquiv q φ (T.reindex α) y)
    have e2 := innerReindexHom_smul_innerSymmEquiv q φ T α y
    have e3 := congrArg (innerSymmEquiv q φ T).symm (e1.trans e2)
    exact e3.trans (AlgEquiv.symm_apply_apply _ _)

end Intertwine

end IdealTriangulation

end FareySet
