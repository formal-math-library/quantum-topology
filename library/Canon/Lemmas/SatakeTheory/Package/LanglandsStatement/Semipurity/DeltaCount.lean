import Canon.Lemmas.LanglandsStatement.Semipurity.CriticalPieces
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeltaBound

/-!
# The critical degree for a module that is a delta module near a subset

Let a D-module be, on opens with `n` coordinates covering a locally closed `Z`, the delta module
of the zero locus of at most `s` of them, with `Z` in it. In degree `2 n - s - 2 e` the extensions
by `O` with supports in `Z` form a space of dimension at most the number of points of `Z` whose
closures in `Z` have dimension at least `e`.

## Main results

* `Semipurity.topologicalKrullDim_coordinateSubspace_le`: a prime coordinate subspace.
* `Semipurity.ncard_add_le_of_topologicalKrullDim`: coordinates that vanish on a subset.
* `Semipurity.exists_finrank_ext_le_card_of_delta_cover`: the bound.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology Opposite
  DerivedGeometry ClassicalLanglands LanglandsStatement

open scoped ModuleCat

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

open SatakePackage

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- A coordinate subspace of `n - m` dimensions with prime ideal has dimension at most `n - m`. -/
theorem topologicalKrullDim_coordinateSubspace_le {U : X.left.Opens} (hU : IsAffineOpen U)
    {n m : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (e : Fin m ↪ Fin n)
    (hI : (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime) :
    topologicalKrullDim ↥((U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) ≤
      ((n - m : ℕ) : WithBot ℕ∞) := by
  classical
  have hcard : Fintype.card {i // i ∉ Set.range e} = n - m := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective e.injective, Fintype.card_fin,
      Fintype.card_fin]
  let σ : Fin (n - m) ⊕ Fin m ≃ Fin n :=
    ((Fintype.equivFinOfCardEq hcard).symm.sumCongr (Equiv.ofInjective e e.injective)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range e)))
  let c' := c.reindex σ.symm
  have hsub : c'.subspaceIdeal = Ideal.span (Set.range fun j => c.coord (e j)) := by
    simp [CoordinateSystem.subspaceIdeal, c', σ]
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  have : c'.subspaceIdeal.IsPrime := hsub ▸ hI
  rw [← c'.quotient.ringKrullDim_eq, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  let φ := Ideal.Quotient.mk c'.subspaceIdeal
  let Y := (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))
  have hmem : ∀ y : Y, ∃ q : PrimeSpectrum (Γ(X.left, U) ⧸ c'.subspaceIdeal),
      PrimeSpectrum.comap φ q = hU.primeIdealOf ⟨y.1, y.2.1⟩ := fun y => by
    refine (range_comap_of_surjective _ φ Ideal.Quotient.mk_surjective).ge
      (?_ : _ ∈ PrimeSpectrum.zeroLocus _)
    rw [Ideal.mk_ker, hsub, PrimeSpectrum.zeroLocus_span]
    rintro _ ⟨j, rfl⟩
    exact by_contra fun h => y.2.2 (Set.mem_iUnion.2
      ⟨j, (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨y.1, y.2.1⟩ _).2 h⟩)
  choose ψ hψ using hmem
  have hcomp : hU.fromSpec ∘ PrimeSpectrum.comap φ ∘ ψ = Subtype.val := funext fun y =>
    (congrArg hU.fromSpec (hψ y)).trans (hU.fromSpec_primeIdealOf _)
  have hval : IsInducing ((hU.fromSpec ∘ PrimeSpectrum.comap φ) ∘ ψ) := by
    rw [show (hU.fromSpec ∘ PrimeSpectrum.comap φ) ∘ ψ = Subtype.val from hcomp]
    exact IsInducing.subtypeVal
  exact ((hU.fromSpec.isOpenEmbedding.isInducing.comp
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ φ
      Ideal.Quotient.mk_surjective).isInducing).of_comp_iff.1 hval).topologicalKrullDim_le

/-- Coordinates that vanish on a subset containing a point of which it is the closure near it are at
most as many as its codimension. -/
theorem ncard_add_le_of_topologicalKrullDim {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {η : X.left} (hη : η ∈ U) {Z : Set X.left}
    (hZ : (U : Set X.left) ∩ Z = (U : Set X.left) ∩ closure {η}) (S : Set (Fin n))
    (hS : ∀ i ∈ S, η ∉ X.left.basicOpen (c.coord i)) {d : ℕ}
    (hd : ∀ O : Set X.left, IsOpen O → η ∈ O → (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(O ∩ Z)) :
    S.ncard + d ≤ n := by
  obtain ⟨g, hηg, c', m, e, -, hSe, heq, hI, -⟩ := exists_adapted_piece hU c hη hZ S hS
  have hle : d ≤ n - m := by
    have h := (hd _ (X.left.basicOpen g).isOpen hηg).trans (heq ▸
      topologicalKrullDim_coordinateSubspace_le (hU.basicOpen g) c' e hI)
    exact_mod_cast h
  have hcard : S.ncard ≤ m := by
    refine (Set.ncard_le_ncard hSe).trans ?_
    rw [Set.ncard_range_of_injective e.injective, Nat.card_fin]
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  omega

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **The bound in the critical degree on a subset covered by delta charts.** -/
theorem exists_finrank_ext_le_card_of_delta_cover [IsAlgClosed k] [NoetherianSpace X.left]
    (hM : IsCoherentDModule M) {Z : Set X.left} (hZ : IsLocallyClosed Z) {n s d : ℕ}
    (hcov : ∀ x ∈ Z, ∃ (U : X.left.Opens) (s' : ℕ), x ∈ U ∧ s' ≤ s ∧ HasDeltaChart M Z n s' U)
    (hdim : topologicalKrullDim Z ≤ (d : WithBot ℕ∞)) {q : ℕ} (hq : q + s + 2 * d = 2 * n) :
    ∃ t : Finset X.left,
      (∀ η ∈ t, η ∈ Z ∧ (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(Z ∩ closure {η})) ∧
      Module.Finite k (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) ∧
        Module.finrank k (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) ≤ t.card := by
  refine exists_finrank_ext_le_card M _ hZ fun Z' hsub η hη W hW hηW hWZ => ?_
  obtain ⟨U, s', hηU, hs', hchart⟩ := hcov η (hsub hη)
  obtain ⟨g₀, hg₀W, hηg₀⟩ := hchart.1.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨η, hηW⟩ hηU
  obtain ⟨hU₁, c₁, S, hS, hSZ, ⟨E⟩⟩ := hchart.basicOpen hM.isQuasicoherent g₀
  obtain ⟨g, hηg, c, m, emb, hcoord, hSe, heq, hI, hm⟩ := exists_adapted_piece hU₁ c₁ hηg₀
    (Z := Z') (by
      rw [← Set.inter_eq_left.2 (show (X.left.basicOpen g₀ : Set X.left) ⊆ W from hg₀W),
        Set.inter_assoc, hWZ, ← Set.inter_assoc])
    S fun i hi => Set.disjoint_left.1 (hSZ i hi) (hsub hη)
  refine ⟨_, (X.left.basicOpen g).isOpen, hηg,
    fun x hx => hg₀W (X.left.basicOpen_le g hx), fun hY => ?_⟩
  have hV := hU₁.basicOpen g
  have : Algebra.Smooth k Γ(X.left, X.left.basicOpen g) := smooth_sections (k := k) hV
  have : IsNoetherianRing Γ(X.left, X.left.basicOpen g) :=
    Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨E'⟩ := nonempty_deltaEquiv_basicOpen hU₁ c₁ g S hM.isQuasicoherent E
  have hrel := deltaRelations_eq_of_coord_eq hV (basicOpenCoordinates X hU₁ g c₁) c (S := S)
    fun i hi => hcoord i hi
  have hle : n - m ≤ d := by
    exact_mod_cast hm.trans ((IsEmbedding.inclusion (Set.inter_subset_right.trans hsub)).isInducing
      |>.topologicalKrullDim_le.trans hdim)
  have hMV := isChartModule_of_isCoherentDModule _ hV hM
  have E'' := (Submodule.quotEquivOfEq _ _ hrel.symm).trans E'
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding emb
  by_cases hlt : q + S.ncard < 2 * m
  · have := subsingleton_ext_deltaModule hV c S emb hSe hMV E'' hY heq hlt
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton], .inr inferInstance⟩
  obtain ⟨F⟩ := nonempty_linearEquiv_deltaModule hV c S emb hSe hMV E'' hY heq hI
    (show q + S.ncard = 2 * m by omega)
  refine ⟨Module.Finite.equiv F.symm, le_of_eq (by rw [F.finrank_eq, Module.finrank_self]), .inl ?_⟩
  exact (Nat.cast_le.2 (show d ≤ n - m by omega)).trans hm

end SatakePackage.Semipurity
