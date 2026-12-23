import Canon.Lemmas.Subfactor.SemilinearTransport.Submodule
import Canon.Lemmas.Subfactor.SemilinearTransport.TensorPower
import Canon.Subfactor.PrincipalGraph

/-!
# The principal graphs and conjugate-linear isomorphisms

A ring isomorphism `φ : M ≃+* M'` of complex algebras with `φ (c • x) = conj c • φ x` that carries
`N` onto `N'` carries labels of vertices to labels and keeps irreducibility, isomorphism and the
numbers of edges. So the pairs have the same principal graphs.

* `Subfactor.IsPrincipalGraph.of_conjLinearEquiv`: the statement for principal graphs.
-/

open scoped TensorProduct ComplexConjugate
open MulOpposite

namespace Subfactor

namespace SemilinearTransport

universe u u' v

variable {M : Type u} [Ring M] [Algebra ℂ M] {M' : Type u'} [Ring M'] [Algebra ℂ M']
  (φ : M ≃+* M') (hφ : ∀ (c : ℂ) (x : M), φ (c • x) = conj c • φ x)

/-- A ring isomorphism carries the whole algebra onto the whole algebra. -/
theorem mem_top_iff (x : M) : φ x ∈ (⊤ : Subalgebra ℂ M') ↔ x ∈ (⊤ : Subalgebra ℂ M) :=
  iff_of_true Algebra.mem_top Algebra.mem_top

variable {N P Q : Subalgebra ℂ M} {N' P' Q' : Subalgebra ℂ M'}
  (hN : ∀ x, φ x ∈ N' ↔ x ∈ N) (hP : ∀ x, φ x ∈ P' ↔ x ∈ P) (hQ : ∀ x, φ x ∈ Q' ↔ x ∈ Q)

/-- The image of a sub-bimodule of a tensor power. -/
noncomputable def mapSubBimodule (S : SubBimodule N P Q) : SubBimodule N' P' Q' :=
  ⟨S.1, mapSubmodule (envEquiv φ hφ hP hQ) (powEquiv φ hφ hN S.1.natPred)
    (powEquiv_smul φ hφ hN hP hQ S.1.natPred) S.2⟩

/-- The image of the unit sub-bimodule is the unit sub-bimodule. -/
theorem mapSubBimodule_unit :
    mapSubBimodule φ hφ hN hP hQ (unitSubBimodule N P Q) = unitSubBimodule N' P' Q' := by
  unfold mapSubBimodule unitSubBimodule
  congr 1
  rw [mapSubmodule_span, Set.image_singleton]
  congr 2
  exact powEquiv_mk_one φ hφ hN _

/-- Every sub-bimodule over the image algebras is an image. -/
theorem exists_mapSubBimodule_eq (S' : SubBimodule N' P' Q') :
    ∃ S : SubBimodule N P Q, mapSubBimodule φ hφ hN hP hQ S = S' := by
  obtain ⟨k, S'⟩ := S'
  let o := submoduleOrderIso (envEquiv φ hφ hP hQ) (powEquiv φ hφ hN k.natPred)
    (powEquiv_smul φ hφ hN hP hQ k.natPred)
  refine ⟨⟨k, o.symm S'⟩, ?_⟩
  unfold mapSubBimodule
  congr 1
  exact o.apply_symm_apply S'

/-- The image of a label. -/
noncomputable def mapLabel : Label N P → Label N' P'
  | Sum.inl S => Sum.inl (mapSubBimodule φ hφ hN hP hN S)
  | Sum.inr S => Sum.inr (mapSubBimodule φ hφ hN hP (mem_top_iff φ) S)

/-- Every label over the image algebras is an image. -/
theorem exists_mapLabel_eq (L' : Label N' P') :
    ∃ L : Label N P, mapLabel φ hφ hN hP L = L' := by
  rcases L' with S' | S'
  · obtain ⟨S, rfl⟩ := exists_mapSubBimodule_eq φ hφ hN hP hN S'
    exact ⟨Sum.inl S, rfl⟩
  · obtain ⟨S, rfl⟩ := exists_mapSubBimodule_eq φ hφ hN hP (mem_top_iff φ) S'
    exact ⟨Sum.inr S, rfl⟩

/-- The image of a label is irreducible exactly when the label is. -/
theorem mapLabel_isIrreducible_iff (L : Label N P) :
    (mapLabel φ hφ hN hP L).IsIrreducible ↔ L.IsIrreducible := by
  rcases L with S | S
  · exact isSimpleModule_mapSubmodule_iff (envEquiv φ hφ hP hN) (powEquiv φ hφ hN S.1.natPred)
      (powEquiv_smul φ hφ hN hP hN S.1.natPred) S.2
  · exact isSimpleModule_mapSubmodule_iff (envEquiv φ hφ hP (mem_top_iff φ))
      (powEquiv φ hφ hN S.1.natPred) (powEquiv_smul φ hφ hN hP (mem_top_iff φ) S.1.natPred) S.2

/-- The images of two labels are isomorphic exactly when the labels are. -/
theorem mapLabel_iso_iff (L L' : Label N P) :
    (mapLabel φ hφ hN hP L).Iso (mapLabel φ hφ hN hP L') ↔ L.Iso L' := by
  rcases L with S | S <;> rcases L' with T | T
  · exact nonempty_linearEquiv_mapSubmodule_iff (envEquiv φ hφ hP hN)
      (powEquiv φ hφ hN S.1.natPred) (powEquiv_smul φ hφ hN hP hN S.1.natPred)
      (powEquiv φ hφ hN T.1.natPred) (powEquiv_smul φ hφ hN hP hN T.1.natPred) S.2 T.2
  · exact Iff.rfl
  · exact Iff.rfl
  · exact nonempty_linearEquiv_mapSubmodule_iff (envEquiv φ hφ hP (mem_top_iff φ))
      (powEquiv φ hφ hN S.1.natPred) (powEquiv_smul φ hφ hN hP (mem_top_iff φ) S.1.natPred)
      (powEquiv φ hφ hN T.1.natPred) (powEquiv_smul φ hφ hN hP (mem_top_iff φ) T.1.natPred) S.2 T.2

/-- The dimension of the space of bimodule maps between two images. -/
theorem finrank_hom_mapSubBimodule (S : SubBimodule N P ⊤) (T : SubBimodule N P N) :
    Module.finrank ℂ (restrictRight N' P' (mapSubBimodule φ hφ hN hP (mem_top_iff φ) S).2
        →ₗ[↥P' ⊗[ℂ] (↥N')ᵐᵒᵖ] (mapSubBimodule φ hφ hN hP hN T).2) =
      Module.finrank ℂ (restrictRight N P S.2 →ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] T.2) :=
  finrank_hom_mapSubmodule (envEquiv φ hφ hP hN) (powEquiv φ hφ hN S.1.natPred)
    (powEquiv_smul φ hφ hN hP hN S.1.natPred) (powEquiv φ hφ hN T.1.natPred)
    (powEquiv_smul φ hφ hN hP hN T.1.natPred) (powEquiv_conj_smul φ hφ hN T.1.natPred)
    (restrictRight N P S.2) T.2

/-- The number of edges between the images of two labels. -/
theorem mapLabel_edges (L L' : Label N P) :
    (mapLabel φ hφ hN hP L).edges (mapLabel φ hφ hN hP L') = L.edges L' := by
  rcases L with S | S <;> rcases L' with T | T
  · rfl
  · exact finrank_hom_mapSubBimodule φ hφ hN hP T S
  · exact finrank_hom_mapSubBimodule φ hφ hN hP S T
  · rfl

/-- The images of the labels of a graph of bimodules label the same graph. -/
theorem isLabelling_map {V : Type v} {Γ : PointedGraph V} {X : V → Label N P}
    (h : IsLabelling N P Γ X) : IsLabelling N' P' Γ fun v => mapLabel φ hφ hN hP (X v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun v => (mapLabel_isIrreducible_iff φ hφ hN hP (X v)).2 (h1 v),
    fun v w hvw => h2 v w ((mapLabel_iso_iff φ hφ hN hP (X v) (X w)).1 hvw), fun L' hL' => ?_,
    fun v w => ?_⟩
  · obtain ⟨L, rfl⟩ := exists_mapLabel_eq φ hφ hN hP L'
    obtain ⟨v, hv⟩ := h3 L ((mapLabel_isIrreducible_iff φ hφ hN hP L).1 hL')
    exact ⟨v, (mapLabel_iso_iff φ hφ hN hP L (X v)).2 hv⟩
  · rw [mapLabel_edges]
    exact h4 v w

include hN in
/-- Being finitely generated projective over `N` is kept along a ring isomorphism that carries
`N` onto `N'`. -/
theorem finite_and_projective_of_ringEquiv (h : Module.Finite N M ∧ Module.Projective N M) :
    Module.Finite N' M' ∧ Module.Projective N' M' := by
  obtain ⟨hf, hp⟩ := h
  let σ : N ≃+* N' :=
    { toFun := fun x => ⟨φ x, (hN x).2 x.2⟩
      invFun := fun y => ⟨φ.symm y, (ringEquiv_symm_mem_iff φ hN y).2 y.2⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply (x : M))
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply (y : M'))
      map_mul' := fun x y => Subtype.ext (map_mul φ (x : M) y)
      map_add' := fun x y => Subtype.ext (map_add φ (x : M) y) }
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  let e : M ≃ₛₗ[(σ : N →+* N')] M' :=
    { φ.toAddEquiv with map_smul' := fun c x => map_mul φ (c : M) x }
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Projective.of_equiv e⟩

end SemilinearTransport

open SemilinearTransport

universe u u' v

variable {M : Type u} [Ring M] [Algebra ℂ M] {M' : Type u'} [Ring M'] [Algebra ℂ M']
  (φ : M ≃+* M') (hφ : ∀ (c : ℂ) (x : M), φ (c • x) = conj c • φ x)
  {N : Subalgebra ℂ M} {N' : Subalgebra ℂ M'} (hN : ∀ x, φ x ∈ N' ↔ x ∈ N)
  {V : Type v} {Γ : PointedGraph V}

include hφ hN in
/-- A principal graph of `N` in `M` is one of the image of `N` under a conjugate-linear
isomorphism. -/
theorem IsPrincipalGraph.of_conjLinearEquiv (h : IsPrincipalGraph N Γ) :
    IsPrincipalGraph N' Γ := by
  obtain ⟨hfin, X, hX, hbase⟩ := h
  refine ⟨finite_and_projective_of_ringEquiv φ hN hfin, _, isLabelling_map φ hφ hN hN hX, ?_⟩
  have h1 := (mapLabel_iso_iff φ hφ hN hN (X Γ.base) (Sum.inl (unitSubBimodule N N N))).2 hbase
  have h2 : mapLabel φ hφ hN hN (Sum.inl (unitSubBimodule N N N)) =
      Sum.inl (unitSubBimodule N' N' N') :=
    congrArg Sum.inl (mapSubBimodule_unit φ hφ hN hN hN)
  rwa [h2] at h1

end Subfactor
