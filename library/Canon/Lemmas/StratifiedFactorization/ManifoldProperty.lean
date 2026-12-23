/-
Manifolds with a structure on their basics whose spaces have a topological property.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Lemmas.FurtherTheory.StratifiedCountability.Discrete
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.StratifiedFactorization.ForgetRightFibration
import Canon.Lemmas.StratifiedFactorization.StarBasics
import Canon.Lemmas.Topology.Conical.EmbeddingImage
import Canon.Lemmas.Topology.Conical.NerveEdge

/-!
# `B`-manifolds whose spaces have a topological property

A property `P` of topological spaces, such as second countability, picks the `B`-manifolds whose
spaces have it.  When `P` passes to openly embedded spaces and to finite unions of open subspaces,
forgetting the structure of such a `B`-manifold is a right fibration over all singular manifolds,
and structures extend from the summands of a finite decomposition to its cone.

## Main definitions

* `BManifold.IsManifoldProperty`: the properties in question.

## Main results

* `BManifold.forgetOn_isRightFibration`: forgetting the structure is a right fibration.
* `BManifold.IsDecomposition.isManifoldProperty`: a finite disjoint union has the property when its
  summands do.
* `BManifold.extendsOver_forgetOn_of_isDecomposition`: structures extend to the cone.
* `BManifold.property_of_mem_isDisk`: disks have the property.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set

noncomputable section

namespace BManifold

/-- A property of topological spaces that singular manifolds may be asked to have: it passes to
spaces openly embedded in one that has it and to spaces that finitely many such spaces cover, and
second countable spaces have it. -/
class IsManifoldProperty (P : ∀ (X : Type) [TopologicalSpace X], Prop) : Prop where
  of_isOpenEmbedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsOpenEmbedding f) (hY : P Y) : P X
  of_cover {ι Y : Type} {X : ι → Type} [Finite ι] [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y]
    {f : ∀ i, X i → Y} (hf : ∀ i, IsOpenEmbedding (f i)) (hcov : ⋃ i, range (f i) = univ)
    (hX : ∀ i, P (X i)) : P Y
  of_secondCountableTopology (X : Type) [TopologicalSpace X] [SecondCountableTopology X] : P X

instance : IsManifoldProperty ⊤ where
  of_isOpenEmbedding _ _ := trivial
  of_cover _ _ _ := trivial
  of_secondCountableTopology _ := trivial

instance : IsManifoldProperty @SecondCountableTopology where
  of_isOpenEmbedding hf _ := hf.isEmbedding.secondCountableTopology
  of_cover hf hcov _ := by
    have := fun i => (hf i).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
    exact TopologicalSpace.secondCountableTopology_of_countable_cover
      (fun i => (hf i).isOpen_range) hcov
  of_secondCountableTopology _ := inferInstance

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- The property passes from a vertex of a simplex of `B`-manifolds to those before it. -/
theorem mem_of_le [IsManifoldProperty P] {m : ℕ} (σ : (mfld B) _⦋m⦌) {v w : ⦋0⦌ ⟶ ⦋m⦌}
    (h : v.toOrderHom 0 ≤ w.toOrderHom 0)
    (hw : P (BManifold.space (B := B) ((mfld B).map w.op σ)).carrier) :
    P (BManifold.space (B := B) ((mfld B).map v.op σ)).carrier := by
  unfold BManifold.space at hw ⊢
  rw [NatTrans.naturality_apply] at hw ⊢
  obtain ⟨f⟩ := snglrNerve.nonempty_hom ((forget B).app _ σ) h
  exact IsManifoldProperty.of_isOpenEmbedding (f.2.isOpenEmbedding 0) hw

variable (B P) in
/-- Forgetting the structure is a right fibration also on the `B`-manifolds with a property. -/
theorem forgetOn_isRightFibration [Quasicategory snglrNerve] [IsManifoldProperty P] :
    IsRightFibration (forgetOn B P) := by
  intro n i hi σ₀ τ h
  let D := fullSubcomplex (mfld B) {X : BManifold B | P X.space.carrier}
  obtain ⟨σ, hσ, hσ'⟩ := forget_isRightFibration B n i hi (σ₀ ≫ D.ι) τ
    ((Category.assoc _ _ _).trans h)
  have hmem : Subcomplex.range σ ≤ D := range_le_fullSubcomplex σ fun y => by
    let w : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const _ _ (max (stdSimplex.obj₀Equiv y) i)
    have hw : stdSimplex.objEquiv.symm w ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).obj _ :=
      (mem_horn_iff_notMem_range _ _).2 ⟨0, hi.ne, fun ⟨_, h0⟩ =>
        (hi.trans_le (le_max_right _ _)).ne' h0⟩
    have hval : ∀ z : (Δ[n + 1] : SSet.{1}) _⦋0⦌,
        σ.app _ z = (mfld B).map (stdSimplex.objEquiv z).op (yonedaEquiv σ) := fun z =>
      (congrArg (σ.app _) (stdSimplex.objEquiv.injective (by ext; rfl))).trans
        (NatTrans.naturality_apply σ (stdSimplex.objEquiv z).op (stdSimplex.objEquiv.symm (𝟙 _)))
    have h1 : σ.app _ (stdSimplex.objEquiv.symm w) = (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).1 :=
      ConcreteCategory.congr_hom (congr_app hσ (op ⦋0⦌)) ⟨_, hw⟩
    have h2 : P (BManifold.space (B := B) (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).1).carrier :=
      (vertex_mem_fullSubcomplex_iff _).1 (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).2
    change P (BManifold.space (B := B) (σ.app _ y)).carrier
    rw [hval]
    refine mem_of_le _ (w := w) (le_max_left (stdSimplex.obj₀Equiv y) i) ?_
    rwa [← h1, hval] at h2
  refine ⟨Subcomplex.lift σ hmem, ?_, ?_⟩
  · rw [← cancel_mono D.ι, Category.assoc, Subcomplex.lift_ι, hσ]
  · change Subcomplex.lift σ hmem ≫ D.ι ≫ forget B = τ
    rw [← Category.assoc, Subcomplex.lift_ι, hσ']

/-- A point of a singular manifold lies in the image of an open embedding of a basic. -/
theorem exists_isBasic_mem_range (Y : ConicallySmoothStratifiedSpace) (y : Y.carrier) :
    ∃ (A : SnglrInfty) (f : (Fin 0 → ℝ) × A.space.carrier → Y.carrier),
      A.space.IsBasic ∧ IsOpenEmbeddingFamily (Fin 0 → ℝ) f ∧ ∃ a, f (0, a) = y := by
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, ⟨z, hz⟩, -⟩ :=
    Y.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open (mem_univ y) isOpen_univ
  have := Y.str.compactSpace_link hψ
  have hψe := Y.str.isOpenEmbedding_map hψ
  have := ConicallySmoothStructure.paracompactSpace_range hψe
  let ψ' : BasicChart ConicallySmoothStructure (Y.restrictStratified (range ψ.map)) :=
    ⟨ψ.dim, ψ.link, ψ.str, fun z => ⟨ψ.map z, mem_range_self z⟩⟩
  refine ⟨Y.openSubspace hψe.isOpen_range, fun z => z.2.1,
    ⟨ψ', Y.mem_charts_openSubspace hψe.isOpen_range (φ := ψ') hψ,
      eq_univ_of_forall fun ⟨y, z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩, ?_, ⟨y, z, hz⟩, rfl⟩
  exact isOpenEmbeddingFamily_of_charts (X := Y.openSubspace hψe.isOpen_range) (Y := Y)
    (Fin 0 → ℝ) ⟨⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.id _, fun _ => rfl⟩ rfl
    hψe.isOpen_range.isOpenEmbedding_subtypeVal (fun _ _ h => h) fun x => by
      obtain ⟨φ, hφ, hx, -, hY⟩ :=
        Y.exists_chart_openSubspace hψe.isOpen_range x isOpen_univ trivial
      exact ⟨φ, hφ, hx, hY⟩

section Decomposition

open SetBelowChain CoherentNerve SimplicialCategory

variable {S : Type 1} {Φ : SetBelowChain S 0 ⥤ SnglrInfty}

/-- The composite of a map with the embedding of a summand in the tip, on points. -/
theorem sComp_toTip_apply (s : S) {A : SnglrInfty} (w : (sHom A (Φ.obj (src s))).obj (op ⦋0⦌))
    (z : (Fin 0 → ℝ) × A.space.carrier) :
    (sComp w (constSimplex (toTip Φ (src s)) (op ⦋0⦌))).1 z = (toTip Φ (src s)).1 (0, w.1 z) := by
  have h : constSimplex (toTip Φ (src s)) (op ⦋0⦌) = toTip Φ (src s) :=
    (constSimplex_zero _).trans
      ((SSet.unitHomEquiv (sHom (Φ.obj (src s)) (Φ.obj (level 0)))).apply_symm_apply
        (toTip Φ (src s)))
  refine (congrArg (fun u => (sComp w u).1 z) h).trans ?_
  exact congrArg (fun t => (toTip Φ (src s)).1 (t, w.1 z)) (Subsingleton.elim _ _)

/-- The tip of a decomposition with finitely many summands has the property when they do. -/
theorem IsDecomposition.isManifoldProperty [Finite S] [IsManifoldProperty P]
    (hΦ : IsDecomposition Φ) (h : ∀ s, P (Φ.obj (src s)).space.carrier) :
    P (Φ.obj (level 0)).space.carrier := by
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin S
  refine IsManifoldProperty.of_cover (fun i => (toTip Φ (src (ε.symm i))).2.isOpenEmbedding 0)
    (eq_univ_of_forall fun y => ?_) fun i => h (ε.symm i)
  obtain ⟨A, f, hA, hf, a, ha⟩ := exists_isBasic_mem_range (Φ.obj (level 0)).space y
  obtain ⟨s, w, hw⟩ := hΦ.exists_factor A hA (op ⦋0⦌) ⟨f, hf⟩
  obtain ⟨i, rfl⟩ := ε.symm.surjective s
  exact mem_iUnion.2 ⟨i, w.1 (0, a), (sComp_toTip_apply _ w (0, a)).symm.trans
    ((congrArg (fun u => u.1 (0, a)) hw).trans ha)⟩

variable (B P) in
/-- Structures extend from the summands of a decomposition with finitely many summands to its
cone, relative to any parameters, also for the `B`-manifolds with a property. -/
theorem extendsOver_forgetOn_of_isDecomposition [Finite S] [IsManifoldProperty P]
    (hΦ : IsDecomposition Φ) :
    ExtendsOver (forgetOn B P) (coneMap Φ) := by
  intro Z C a ha
  let D := fullSubcomplex (mfld B) {X : BManifold B | P X.space.carrier}
  obtain ⟨g, hg, hg'⟩ := extendsOver_forget_of_isDecomposition B hΦ Z C (a ≫ D.ι)
    ((Category.assoc _ _ _).trans ha)
  have hspace : ∀ x : (nerve (SetBelowChain S 0) ⊗ Z) _⦋0⦌,
      BManifold.space (B := B) (g.app _ x) = (Φ.obj (x.1.obj 0)).space := fun x => by
    have h := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) x
    exact congrArg snglrNerve.space h
  have hsrc : ∀ (s : S) (z : Z _⦋0⦌), P (Φ.obj (src s)).space.carrier := fun s z => by
    let y : (nerve (SetBelowChain S 0)) _⦋0⦌ := ComposableArrows.mk₀ (src s)
    let x : (nerve (SetBelowChain S 0) ⊗ Z) _⦋0⦌ := (y, z)
    have hx : x ∈ ((chainBoundary S 0).unionProd C).obj (op ⦋0⦌) :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨0, fun _ => src_ne_level _ _⟩)
    have h1 : g.app _ x = (a.app _ ⟨x, hx⟩).1 :=
      ConcreteCategory.congr_hom (congr_app hg' (op ⦋0⦌)) ⟨x, hx⟩
    have h2 : P (BManifold.space (B := B) (a.app _ ⟨x, hx⟩).1).carrier :=
      (vertex_mem_fullSubcomplex_iff _).1 (a.app _ ⟨x, hx⟩).2
    rw [← h1, hspace] at h2
    exact h2
  have hmem : Subcomplex.range g ≤ D := range_le_fullSubcomplex g fun x => by
    change P (BManifold.space (B := B) (g.app _ x)).carrier
    rw [hspace]
    match x.1.obj 0 with
    | Sum.inl s => exact hsrc s x.2
    | Sum.inr ⟨i⟩ =>
      obtain rfl : i = 0 := Fin.ext (by omega)
      exact hΦ.isManifoldProperty fun s => hsrc s x.2
  refine ⟨Subcomplex.lift g hmem, ?_, ?_⟩
  · change Subcomplex.lift g hmem ≫ D.ι ≫ forget B = _
    rw [← Category.assoc, Subcomplex.lift_ι, hg]
  · rw [← cancel_mono D.ι, Category.assoc, Subcomplex.lift_ι, hg']

end Decomposition

/-- A disk has the property. -/
theorem property_of_mem_isDisk [IsManifoldProperty P] {X : BManifold B} (hX : X ∈ IsDisk B) :
    P X.space.carrier :=
  have := FurtherTheory.StratifiedCountability.secondCountableTopology_of_isDisk hX
  IsManifoldProperty.of_secondCountableTopology _

end BManifold
