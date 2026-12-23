import Canon.QuantumTeichmuller.QuantumTeichmullerSpace
import Canon.Lemmas.QuantumTeichmuller.QuantumTeichmullerSpace
import Canon.Lemmas.QuantumTeichmuller.SymmetryAction

/-!
# The symmetries of the Farey set act on the quantum Teichmüller space

A symmetry `φ` of the Farey set of a surface, the lift of a mapping class, identifies the
fraction algebra of an ideal triangulation `T` with that of `φ • T`, generator to generator
(`FareySet.IdealTriangulation.innerSymmEquiv`).  This file shows that the identification is the
only isomorphism that matches the generators, that the identifications commute with every family
of Chekhov–Fock coordinate changes, and glues them to an automorphism of the quantum Teichmüller
space, with its values in the charts and its behaviour under products of symmetries.

## Main definitions and results

* `FareySet.IdealTriangulation.algEquiv_ext_innerFractionGen`,
  `FareySet.IdealTriangulation.eq_innerFractionSymmEquiv`: an isomorphism of fraction algebras is
  determined by its values on the generators.
* `FareySet.IdealTriangulation.IsCoordinateChange.smul_apply`: the coordinate changes commute
  with the identifications.
* `FareySet.symmAction κ φ`: the automorphism of the quantum Teichmüller space given by `φ`.
* `FareySet.symmAction_apply_smul`: its value in the chart of `φ • T`.
* `FareySet.symmAction_one`, `FareySet.symmAction_mul`: it is an action of the group of
  symmetries.
-/

namespace FareySet

open Skein Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ}

namespace IdealTriangulation

/-! ### Isomorphisms that match the generators -/

/-- Two algebra homomorphisms from the fraction algebra on the inner edges of a triangulation to
a division algebra that agree on the generators of the inner edges are equal. -/
theorem algHom_ext_innerFractionGen {D : Type*} [DivisionRing D] [Algebra R D]
    {T : IdealTriangulation G p cusp ι} {A B : T.InnerFractionAlgebra R κ →ₐ[R] D}
    (h : ∀ (i : ι) (hi : T.IsInnerEdge i),
      A (T.innerFractionGen κ i hi) = B (T.innerFractionGen κ i hi)) : A = B := by
  have : Fintype {i : ι // T.IsInnerEdge i} := Fintype.ofFinite _
  refine Skein.QuantumTorus.FractionField.algHom_ext_single ?_
  rintro ⟨i, hi⟩
  exact h i hi

/-- Two isomorphisms between the fraction algebras on the inner edges of two triangulations that
agree on the generators of the inner edges are equal. -/
theorem algEquiv_ext_innerFractionGen {T T' : IdealTriangulation G p cusp ι}
    {A B : T.InnerFractionAlgebra R κ ≃ₐ[R] T'.InnerFractionAlgebra R κ}
    (h : ∀ (i : ι) (hi : T.IsInnerEdge i),
      A (T.innerFractionGen κ i hi) = B (T.innerFractionGen κ i hi)) : A = B :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext_innerFractionGen h)

/-- The identification of the fraction algebra on the inner edges of a triangulation with that of
its image under a symmetry of the Farey set, generator to generator: the isomorphism
`innerSymmEquiv` between the fraction algebras `InnerFractionAlgebra`. -/
noncomputable def innerFractionSymmEquiv (κ : Rˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) :
    T.InnerFractionAlgebra R κ ≃ₐ[R] (φ • T).InnerFractionAlgebra R κ :=
  innerSymmEquiv κ φ T

/-- The identification of the fraction algebras sends the generator of an inner edge to the
generator of the edge with the same index. -/
theorem innerFractionSymmEquiv_innerFractionGen (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
    (hi' : (φ • T).IsInnerEdge i) :
    innerFractionSymmEquiv κ φ T (T.innerFractionGen κ i hi) =
      (φ • T).innerFractionGen (R := R) κ i hi' :=
  innerSymmEquiv_innerFractionGen κ φ T i hi hi'

/-- The inverse of the identification of the fraction algebras matches the generators. -/
theorem innerFractionSymmEquiv_symm_innerFractionGen (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
    (hi' : (φ • T).IsInnerEdge i) :
    (innerFractionSymmEquiv κ φ T).symm ((φ • T).innerFractionGen κ i hi') =
      T.innerFractionGen (R := R) κ i hi := by
  rw [AlgEquiv.symm_apply_eq, innerFractionSymmEquiv_innerFractionGen φ T i hi hi']

/-- An isomorphism from the fraction algebra of a triangulation to that of its image under a
symmetry of the Farey set that matches the generators is the identification of the two
algebras. -/
theorem eq_innerFractionSymmEquiv (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    {A : T.InnerFractionAlgebra R κ ≃ₐ[R] (φ • T).InnerFractionAlgebra R κ}
    (hA : ∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (φ • T).IsInnerEdge i),
      A (T.innerFractionGen κ i hi) = (φ • T).innerFractionGen κ i hi') :
    A = innerFractionSymmEquiv κ φ T :=
  algEquiv_ext_innerFractionGen fun i hi => by
    have hi' : (φ • T).IsInnerEdge i := (isInnerEdge_smul_iff φ T i).2 hi
    rw [hA i hi hi', innerFractionSymmEquiv_innerFractionGen φ T i hi hi']

/-- An isomorphism between the fraction algebras of two equal triangulations that matches the
generators carries the member of a family at the first to the member at the second. -/
theorem apply_eq_of_eq {T₁ T₂ : IdealTriangulation G p cusp ι} (h : T₁ = T₂)
    (B : T₁.InnerFractionAlgebra R κ ≃ₐ[R] T₂.InnerFractionAlgebra R κ)
    (hB : ∀ (i : ι) (hi : T₁.IsInnerEdge i) (hi' : T₂.IsInnerEdge i),
      B (T₁.innerFractionGen κ i hi) = T₂.innerFractionGen κ i hi')
    (x : ∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) :
    B (x T₁) = x T₂ := by
  subst h
  have hB' : B = AlgEquiv.refl := algEquiv_ext_innerFractionGen fun i hi => hB i hi hi
  rw [hB']
  rfl

/-- The generators of two inner edges in the fraction algebra on the inner edges are equal only
if the edges are the same. -/
theorem innerFractionGen_inj (κ : Rˣ) (T : IdealTriangulation G p cusp ι) {i j : ι}
    (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j)
    (h : T.innerFractionGen (R := R) κ i hi = T.innerFractionGen κ j hj) : i = j := by
  have h1 := e_injective (toFractionField_injective h)
  have h2 := congrFun h1 ⟨i, hi⟩
  rw [Pi.single_eq_same, Pi.single_apply] at h2
  by_contra hij
  rw [if_neg fun h3 => hij (congrArg Subtype.val h3)] at h2
  exact one_ne_zero h2

omit [DecidableEq ι] in
/-- The identification of the fraction algebras of a triangulation and of its image under a
symmetry carries the Chekhov–Fock algebra of the one onto that of the other: an element lies in
the image of the Chekhov–Fock algebra exactly when its image does. -/
theorem innerFractionSymmEquiv_mem_range_iff (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) (y : T.InnerFractionAlgebra R κ) :
    innerFractionSymmEquiv κ φ T y ∈ (toFractionField κ (φ • T).edgeFormInner).range ↔
      y ∈ (toFractionField (R := R) κ T.edgeFormInner).range := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(FractionField.mapEquiv (innerSymmMap φ T) (edgeFormInner_innerSymmMap φ T)).symm b,
      (innerFractionSymmEquiv κ φ T).injective ?_⟩
    rw [← hb]
    exact (FractionField.congr_toFractionField _ _).trans
      (congrArg _ (AlgEquiv.apply_symm_apply _ b))
  · rintro ⟨a, rfl⟩
    exact ⟨FractionField.mapEquiv (innerSymmMap φ T) (edgeFormInner_innerSymmMap φ T) a,
      (FractionField.congr_toFractionField _ a).symm⟩

/-! ### The coordinate changes commute with the identifications -/

/-- **The coordinate changes commute with the symmetries.** For a family `Θ` of Chekhov–Fock
coordinate changes and a symmetry `φ` of the Farey set, the coordinate change from `φ • T₂` to
`φ • T₁` corresponds to the coordinate change from `T₂` to `T₁` under the identifications of the
fraction algebras. -/
theorem IsCoordinateChange.smul_apply
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hΘ : IsCoordinateChange κ Θ) (φ : orderNormalizer G C)
    (T₁ T₂ : IdealTriangulation G p cusp ι) (x : T₂.InnerFractionAlgebra R κ) :
    Θ (φ • T₁) (φ • T₂) (innerFractionSymmEquiv κ φ T₂ x) =
      innerFractionSymmEquiv κ φ T₁ (Θ T₁ T₂ x) := by
  have := T₁.isFareyAction
  obtain ⟨Θ₀, ⟨c1, c2, c3⟩, huniq⟩ :=
    existsUnique_innerCoordinateChange (G := G) (p := p) (cusp := cusp) (ι := ι) (R := R) κ
  have h0 : IsCoordinateChange κ Θ₀ := isCoordinateChange_of_innerFlipHom κ Θ₀ c1 c2 c3
  rw [hΘ.unique h0]
  exact innerCoordinateChange_smul κ φ c1 c2 c3 (fun Ψ hΨ => huniq Ψ hΨ) T₁ T₂ x

end IdealTriangulation

open IdealTriangulation

/-! ### The automorphism of the quantum Teichmüller space -/

/-- The endomorphism of the product of the fraction algebras of all the triangulations given by
a symmetry `φ` of the Farey set: the member at `T` of the image of a family `x` is the member of
`x` at `φ⁻¹ • T`, read in the fraction algebra of `T` through the identification of the
generators. -/
noncomputable def symmActionHom (κ : Rˣ) (φ : orderNormalizer G C) :
    (∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) →ₐ[R]
      (∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) :=
  AlgHom.pi fun T =>
    ((innerFractionSymmEquiv κ φ⁻¹ T).symm :
      (φ⁻¹ • T).InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ).comp
      (Pi.evalAlgHom R (fun T : IdealTriangulation G p cusp ι => T.InnerFractionAlgebra R κ)
        (φ⁻¹ • T))

omit [DecidableEq ι] in
/-- The member at `T` of the image of a family under the endomorphism of a symmetry. -/
theorem symmActionHom_apply (φ : orderNormalizer G C)
    (x : ∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ)
    (T : IdealTriangulation G p cusp ι) :
    symmActionHom κ φ x T = (innerFractionSymmEquiv κ φ⁻¹ T).symm (x (φ⁻¹ • T)) :=
  rfl

/-- The member at `φ • T` of the image of a family under the endomorphism of the symmetry `φ` is
the member of the family at `T`, carried over by the identification of the generators. -/
theorem symmActionHom_apply_smul (φ : orderNormalizer G C)
    (x : ∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ)
    (T : IdealTriangulation G p cusp ι) :
    symmActionHom κ φ x (φ • T) = innerFractionSymmEquiv κ φ T (x T) := by
  rw [symmActionHom_apply, AlgEquiv.symm_apply_eq]
  have hB := apply_eq_of_eq (inv_smul_smul φ T).symm
    ((innerFractionSymmEquiv (R := R) κ φ T).trans (innerFractionSymmEquiv κ φ⁻¹ (φ • T)))
    (fun i hi hi' => by
      have h1 : (φ • T).IsInnerEdge i := (isInnerEdge_smul_iff φ T i).2 hi
      rw [AlgEquiv.trans_apply, innerFractionSymmEquiv_innerFractionGen φ T i hi h1,
        innerFractionSymmEquiv_innerFractionGen φ⁻¹ (φ • T) i h1 hi']) x
  rw [← hB, AlgEquiv.trans_apply]

/-- The endomorphisms of a symmetry and of its inverse are inverse to each other. -/
theorem symmActionHom_symmActionHom_inv (φ : orderNormalizer G C)
    (x : ∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) :
    symmActionHom κ φ (symmActionHom κ φ⁻¹ x) = x := by
  funext T
  rw [symmActionHom_apply, AlgEquiv.symm_apply_eq, symmActionHom_apply, AlgEquiv.symm_apply_eq]
  have hB := apply_eq_of_eq (inv_smul_smul φ⁻¹ T).symm
    ((innerFractionSymmEquiv (R := R) κ φ⁻¹ T).trans
      (innerFractionSymmEquiv κ φ⁻¹⁻¹ (φ⁻¹ • T)))
    (fun i hi hi' => by
      have h1 : (φ⁻¹ • T).IsInnerEdge i := (isInnerEdge_smul_iff φ⁻¹ T i).2 hi
      rw [AlgEquiv.trans_apply, innerFractionSymmEquiv_innerFractionGen φ⁻¹ T i hi h1,
        innerFractionSymmEquiv_innerFractionGen φ⁻¹⁻¹ (φ⁻¹ • T) i h1 hi']) x
  rw [← hB, AlgEquiv.trans_apply]

/-- The endomorphism of a symmetry maps the quantum Teichmüller space into itself: the image of
a family compatible with the coordinate changes is compatible with them. -/
theorem symmActionHom_mem (φ : orderNormalizer G C)
    {x : ∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ}
    (hx : x ∈ quantumTeichmullerSpace G p cusp ι κ) :
    symmActionHom κ φ x ∈ quantumTeichmullerSpace G p cusp ι κ := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  rw [quantumTeichmullerSpace.mem_iff hΘ] at hx ⊢
  intro T₁ T₂
  rw [symmActionHom_apply, symmActionHom_apply, AlgEquiv.symm_apply_eq]
  have h := hΘ.smul_apply φ⁻¹ T₁ T₂ ((innerFractionSymmEquiv κ φ⁻¹ T₂).symm (x (φ⁻¹ • T₂)))
  rw [AlgEquiv.apply_symm_apply] at h
  rw [← h]
  exact hx _ _

/-- The automorphism of the quantum Teichmüller space given by a symmetry `φ` of the Farey set,
the lift of a mapping class: the representative at `φ • T` of the image of an element is its
representative at `T`, carried over by the identification of the generators of `T` and of
`φ • T`. -/
noncomputable def symmAction (κ : Rˣ) (φ : orderNormalizer G C) :
    quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ :=
  AlgEquiv.ofAlgHom
    (((symmActionHom κ φ).comp (quantumTeichmullerSpace G p cusp ι κ).val).codRestrict _
      fun x => symmActionHom_mem φ x.2)
    (((symmActionHom κ φ⁻¹).comp (quantumTeichmullerSpace G p cusp ι κ).val).codRestrict _
      fun x => symmActionHom_mem φ⁻¹ x.2)
    (AlgHom.ext fun x => Subtype.ext (symmActionHom_symmActionHom_inv φ x.1))
    (AlgHom.ext fun x => Subtype.ext (by
      have h := symmActionHom_symmActionHom_inv φ⁻¹ x.1
      rw [inv_inv] at h
      exact h))

/-- **The value of the action in a chart.** The representative at `φ • T` of the image of an
element `x` under the automorphism of the symmetry `φ` is the representative of `x` at `T`,
carried over by the identification of the generators. -/
theorem symmAction_apply_smul (φ : orderNormalizer G C)
    (x : quantumTeichmullerSpace G p cusp ι κ) (T : IdealTriangulation G p cusp ι) :
    (symmAction κ φ x).1 (φ • T) = innerFractionSymmEquiv κ φ T (x.1 T) :=
  symmActionHom_apply_smul φ x.1 T

/-- An automorphism of the quantum Teichmüller space that is given in the charts by the
identifications of the generators under a symmetry is the automorphism of that symmetry. -/
theorem eq_symmAction (φ : orderNormalizer G C)
    {Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ}
    (h : ∀ (x : quantumTeichmullerSpace G p cusp ι κ) (T : IdealTriangulation G p cusp ι),
      (Ψ x).1 (φ • T) = innerFractionSymmEquiv κ φ T (x.1 T)) :
    Ψ = symmAction κ φ := by
  refine AlgEquiv.ext fun x => Subtype.ext (funext fun T => ?_)
  have h1 := (h x (φ⁻¹ • T)).trans (symmAction_apply_smul φ x (φ⁻¹ • T)).symm
  rw [smul_inv_smul] at h1
  exact h1

/-- The automorphism of the inverse of a symmetry is the inverse automorphism. -/
theorem symmAction_inv (φ : orderNormalizer G C) :
    symmAction (p := p) (cusp := cusp) (ι := ι) (R := R) κ φ⁻¹ = (symmAction κ φ).symm :=
  AlgEquiv.ext fun _ => rfl

/-- The automorphism of the trivial symmetry is the identity. -/
theorem symmAction_one :
    symmAction (p := p) (cusp := cusp) (ι := ι) (R := R) κ (1 : orderNormalizer G C) =
      AlgEquiv.refl := by
  refine (eq_symmAction 1 fun x T => ?_).symm
  exact (apply_eq_of_eq (one_smul _ T).symm (innerFractionSymmEquiv κ 1 T)
    (fun i hi hi' => innerFractionSymmEquiv_innerFractionGen 1 T i hi hi') x.1).symm

/-- The automorphism of a product of two symmetries is the composite of their automorphisms:
the symmetries act on the quantum Teichmüller space. -/
theorem symmAction_mul (φ ψ : orderNormalizer G C) :
    symmAction (p := p) (cusp := cusp) (ι := ι) (R := R) κ (φ * ψ) =
      (symmAction κ ψ).trans (symmAction κ φ) := by
  refine (eq_symmAction (φ * ψ) fun x T => ?_).symm
  have hB := apply_eq_of_eq (mul_smul φ ψ T).symm
    (((innerFractionSymmEquiv (R := R) κ ψ T).trans
      (innerFractionSymmEquiv κ φ (ψ • T))).symm.trans (innerFractionSymmEquiv κ (φ * ψ) T))
    (fun i hi hi' => by
      have h1 : T.IsInnerEdge i :=
        (isInnerEdge_smul_iff ψ T i).1 ((isInnerEdge_smul_iff φ (ψ • T) i).1 hi)
      have h2 : (ψ • T).IsInnerEdge i := (isInnerEdge_smul_iff ψ T i).2 h1
      rw [AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply,
        innerFractionSymmEquiv_symm_innerFractionGen φ (ψ • T) i h2 hi,
        innerFractionSymmEquiv_symm_innerFractionGen ψ T i h1 h2,
        innerFractionSymmEquiv_innerFractionGen (φ * ψ) T i h1 hi'])
    ((symmAction κ ψ).trans (symmAction κ φ) x).1
  rw [← hB, AlgEquiv.trans_apply, AlgEquiv.trans_apply, symmAction_apply_smul,
    symmAction_apply_smul, AlgEquiv.symm_trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]

/-- A symmetry that fixes one ideal triangulation, with its indexed edges, acts trivially on the
quantum Teichmüller space. -/
theorem symmAction_eq_refl_of_smul_eq (φ : orderNormalizer G C)
    {T : IdealTriangulation G p cusp ι} (h : φ • T = T) :
    symmAction (p := p) (cusp := cusp) (ι := ι) (R := R) κ φ = AlgEquiv.refl := by
  refine AlgEquiv.ext fun x => quantumTeichmullerSpace.ext_of_apply_eq (φ • T) ?_
  rw [symmAction_apply_smul]
  exact apply_eq_of_eq h.symm (innerFractionSymmEquiv κ φ T)
    (fun i hi hi' => innerFractionSymmEquiv_innerFractionGen φ T i hi hi') x.1

/-- **The action of a symmetry of a triangulation.** If the symmetry `φ` carries the
triangulation `T` to its re-indexing by the permutation `α`, then the automorphism of `φ`
permutes the generators of `T` by `α`: the element represented by the generator `X i` in the
fraction algebra of `T` goes to the element represented by `X (α i)`. -/
theorem symmAction_apply_of_smul_eq_reindex (φ : orderNormalizer G C)
    {T : IdealTriangulation G p cusp ι} {α : Equiv.Perm ι} (h : φ • T = T.reindex α)
    {x : quantumTeichmullerSpace G p cusp ι κ} {i : ι} (hi : T.IsInnerEdge i)
    (hi' : T.IsInnerEdge (α i)) (hx : x.1 T = T.innerFractionGen κ i hi) :
    (symmAction κ φ x).1 T = T.innerFractionGen κ (α i) hi' := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  have key : ∀ T'' : IdealTriangulation G p cusp ι, φ • T = T'' →
      ∀ hi'' : T''.IsInnerEdge i, (symmAction κ φ x).1 T'' = T''.innerFractionGen κ i hi'' := by
    rintro _ rfl hi''
    rw [symmAction_apply_smul, hx, innerFractionSymmEquiv_innerFractionGen φ T i hi hi'']
  have hi'' : (T.reindex α).IsInnerEdge i := (isInnerEdge_reindex_iff T α i).2 hi'
  rw [quantumTeichmullerSpace.apply_eq hΘ _ T (T.reindex α), key _ h hi'']
  exact hΘ.2.2.1 T α i hi' hi''

end FareySet
