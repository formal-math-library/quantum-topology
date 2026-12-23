import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Transversal.SliceBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.BoundaryBound

/-!
# One degree beyond the strict bound on the boundary strata

Near a point of a smaller cell the cell is the zero section of a slice.  If the modules along the
slice of `IC_m` have only split surjections onto them with kernel torsion along the slice, the
extensions of `IC_m` by `O` with supports in `S_l ∩ Gr^ν` vanish one degree beyond the strict
bound: first in the chart at `t^ν`, then, translating by jets, everywhere.

## Main results

* `LanglandsSatake.vanishBelow_boundary_stratum_succ`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Semipurity
  SatakePackage.Semipurity TopologicalSpace Topology LanglandsStatement
  SatakePackage.LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- In every weight frame and every slice chart at `t^ν` whose zero section lies in `C`, the
modules along the slice split. -/
def CellSliceSplits (ν : X →+ ℤ) (C : Set (ρ.latticeAmbient N k).left)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) : Prop :=
  ∀ (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (d p : ℕ)
    (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ((ρ.latticeAmbient N k).left, cellOpen F ν N)),
    (∀ x ∈ cellOpen F ν N,
      (∀ l, x ∉ (ρ.latticeAmbient N k).left.basicOpen (e (MvPolynomial.X (Sum.inr l)))) → x ∈ C) →
    SliceSplits (isAffineOpen_cellOpen F ν N) e A

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))} {ν : X →+ ℤ}

/-- The next degree in the chart at `t^ν`. -/
theorem vanishBelow_cellOpen_succ (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
    (hν : P.IsDominant ν) (hb : ρ.IsBounded N (P.loopPoint ν)) (hA : IsCoherentDModule A)
    (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) A)
    {C : Set (ρ.latticeAmbient N k).left} (hC : IsClosed C) (hCν : ρ.schubertCell P N ν ⊆ C)
    (hfree : ∀ Q, isQuasicoherentDModule (ρ.latticeAmbient N k) Q →
      IsZeroOn Q ⟨Cᶜ, hC.isOpen_compl⟩ → ∀ φ : A ⟶ Q, φ = 0)
    (hsplit : CellSliceSplits P ρ ν C A)
    {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsLocallyClosed Z)
    (hZU : Z ⊆ cellOpen F ν N) (hZν : Z ⊆ ρ.schubertCell P N ν)
    {n e' : ℕ} (hn : Z ⊆ dimensionLocus (ρ.latticeAmbient N k) n)
    (hdim : topologicalKrullDim Z ≤ (e' : ℕ)) {b : ℕ}
    (hbd : (b : ℤ) + 2 * e' ≤ n + ν P.twoRho + 2) :
    VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) b Z := by
  have : Algebra.Smooth k H := hG.1
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  have hbd' : ∀ d : ℕ, (d : ℤ) = ν P.twoRho → b + 2 * e' ≤ n + d + 2 := fun d hd => by omega
  refine (exists_slice_cellFields F ν N hG hν hb).elim fun d h => h.elim fun p h => h.elim
    fun e h => h.elim fun v h => ?_
  have hd := h.1
  have horigin := h.2.1
  have hvσ := h.2.2.1
  have hvz := h.2.2.2.1
  have hvz' := h.2.2.2.2.1
  have hbr := h.2.2.2.2.2.1
  have hnil := h.2.2.2.2.2.2.1 A hA.isQuasicoherent hinv
  have htan := h.2.2.2.2.2.2.2 _ (ρ.preimage_ambientAction_schubertCell hG P hν)
  have hx₀ : ρ.loopClosedPoint N (P.loopPoint ν) ∈ ρ.schubertCell P N ν :=
    ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨_, ⟨hb, 1, by simp⟩, rfl⟩).1
  have hdimν : topologicalKrullDim ↥(closure (ρ.schubertCell P N ν)) ≤ (d : ℕ) := by
    rw [ρ.closure_schubertCell hG P hν]
    exact ρ.topologicalKrullDim_schubertVariety_le hG P hν
      ((ρ.schubertPoints_nonempty_iff P).2 hb) hd
  have hiff := fun {x} (hx : x ∈ cellOpen F ν N) =>
    mem_closure_iff_of_slice (isAffineOpen_cellOpen F ν N) e hvσ hvz hvz' htan
      (loopClosedPoint_mem_cellOpen F ν hb) hx₀ horigin
      (ρ.isIrreducible_schubertCell hG P hν hb) hdimν hx
  exact vanishBelow_of_slice_succ (isAffineOpen_cellOpen F ν N) e hA
    (fun _ _ => NoetherianSpace.isCompact _) hvσ hvz hvz' hbr hnil hC
    (fun x hx hσ => closure_minimal hCν hC ((hiff hx).2 hσ)) hfree
    (hsplit F d p e fun x hx hσ => closure_minimal hCν hC ((hiff hx).2 hσ)) hZ hZU
    (fun x hx => (hiff (hZU hx)).1 (subset_closure (hZν hx))) hn hdim (hbd' d hd)

/-- The next degree in the translates of the chart at `t^ν`. -/
theorem vanishBelow_translate_succ (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
    (hν : P.IsDominant ν) (hb : ρ.IsBounded N (P.loopPoint ν)) (hA : IsCoherentDModule A)
    (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) A)
    {C : Set (ρ.latticeAmbient N k).left} (hC : IsClosed C) (hCν : ρ.schubertCell P N ν ⊆ C)
    (hfree : ∀ Q, isQuasicoherentDModule (ρ.latticeAmbient N k) Q →
      IsZeroOn Q ⟨Cᶜ, hC.isOpen_compl⟩ → ∀ φ : A ⟶ Q, φ = 0)
    (hsplit : CellSliceSplits P ρ ν C A)
    (φ : JetAlgebra k H (2 * N) →ₐ[k] k) {Z : Set (ρ.latticeAmbient N k).left}
    (hZO : Z ⊆ (ρ.jetTranslation N φ).inv.left ⁻¹ᵁ cellOpen F ν N)
    (hZν : Z ⊆ ρ.schubertCell P N ν) {n e' : ℕ}
    (hn : Z ⊆ dimensionLocus (ρ.latticeAmbient N k) n)
    (hdim : topologicalKrullDim Z ≤ (e' : ℕ)) {b : ℕ}
    (hbd : (b : ℤ) + 2 * e' ≤ n + ν P.twoRho + 2) :
    VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) b Z := fun hZ q hq => by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨h₁, h₂, h₃⟩ := preimage_automorphism (ρ.jetTranslation N φ) hZO hn hdim
  have hZ' : IsLocallyClosed ((ρ.jetTranslation N φ).hom.left ⁻¹' Z) :=
    hZ.preimage (ρ.jetTranslation N φ).hom.left.continuous
  have hcell := ρ.preimage_jetTranslation_schubertCell P
    (ρ.preimage_ambientAction_schubertCell hG P hν) φ
  obtain ⟨i⟩ := ρ.nonempty_extEquiv_jetTranslation N φ hinv hA.isQuasicoherent hZ' hZ rfl q
  have := vanishBelow_cellOpen_succ hG P ρ F hν hb hA hinv hC hCν hfree hsplit hZ' h₁
    (fun y hy => hcell.subset (hZν hy)) h₂ h₃ hbd hZ' q hq
  exact i.toEquiv.subsingleton

/-- The next degree on a subset of a smaller cell. -/
theorem vanishBelow_of_subset_schubertCell_succ (hν : P.IsDominant ν) (hA : IsCoherentDModule A)
    (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) A)
    {C : Set (ρ.latticeAmbient N k).left} (hC : IsClosed C) (hCν : ρ.schubertCell P N ν ⊆ C)
    (hfree : ∀ Q, isQuasicoherentDModule (ρ.latticeAmbient N k) Q →
      IsZeroOn Q ⟨Cᶜ, hC.isOpen_compl⟩ → ∀ φ : A ⟶ Q, φ = 0)
    (hsplit : CellSliceSplits P ρ ν C A)
    {Y : Set (ρ.latticeAmbient N k).left} (hY : IsLocallyClosed Y)
    (hYν : Y ⊆ ρ.schubertCell P N ν) {n e' : ℕ}
    (hn : Y ⊆ dimensionLocus (ρ.latticeAmbient N k) n)
    (hdim : topologicalKrullDim Y ≤ (e' : ℕ)) {b : ℕ}
    (hbd : (b : ℤ) + 2 * e' ≤ n + ν P.twoRho + 2) :
    VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) b Y := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact vanishBelow_empty (M := A)
  have : Algebra.Smooth k H := hG.1
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨y₁, hy₁⟩ := nonempty_inter_closedPoints ⟨x₁, hYν hx₁⟩
    (ρ.isLocallyClosed_schubertCell P ν)
  have hb : ρ.IsBounded N (P.loopPoint ν) := (ρ.schubertPoints_nonempty_iff P).1
    ⟨y₁, (ρ.schubertCell_inter_closedPoints hG P hν).subset hy₁⟩
  let F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i) := fun i =>
    (FDComod.exists_weightFrame P.torus (ρ.isComatrix i)).some
  let O : (JetAlgebra k H (2 * N) →ₐ[k] k) → (ρ.latticeAmbient N k).left.Opens := fun φ =>
    (ρ.jetTranslation N φ).inv.left ⁻¹ᵁ cellOpen F ν N
  have hcov : Y ⊆ ⋃ φ, (O φ : Set (ρ.latticeAmbient N k).left) := fun x hx => by
    obtain ⟨y, ⟨hyx, hyν⟩, hy⟩ := nonempty_inter_closedPoints
      (show (closure {x} ∩ ρ.schubertCell P N ν).Nonempty from ⟨x, subset_closure rfl, hYν hx⟩)
      (isClosed_closure.isLocallyClosed.inter (ρ.isLocallyClosed_schubertCell P ν))
    obtain ⟨-, φ, rfl⟩ := ρ.exists_jetTranslation_of_mem_schubertPoints N P
      ((ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨hyν, hy⟩)
    exact Set.mem_iUnion.2 ⟨φ, (specializes_iff_mem_closure.2 hyx).mem_open (O φ).2
      (hom_mem_preimage_inv (ρ.jetTranslation N φ) (loopClosedPoint_mem_cellOpen F ν hb))⟩
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact Y).elim_finite_subcover
    (fun φ => (O φ : Set (ρ.latticeAmbient N k).left)) (fun φ => (O φ).2) hcov
  refine subsingleton_ext_of_openCover (fun i : ↥t => O i) hY
    (fun y hy => by
      obtain ⟨φ, hφt, hyφ⟩ := Set.mem_iUnion₂.1 (ht hy)
      exact Set.mem_iUnion.2 ⟨⟨φ, hφt⟩, hyφ⟩) fun u hu => ?_
  obtain ⟨⟨φ, hφt⟩, hi⟩ := hu
  exact vanishBelow_translate_succ hG P ρ F hν hb hA hinv hC hCν hfree hsplit φ
    (fun y hy => (Finset.inf_le (f := fun i : ↥t => O i) hi) hy.1) (fun y hy => hYν hy.2)
    (fun y hy => hn hy.2)
    (((IsInducing.subtypeVal.codRestrict fun y : ↥((↑(u.inf fun i : ↥t => O i) :
      Set (ρ.latticeAmbient N k).left) ∩ Y) => y.2.2).topologicalKrullDim_le).trans hdim) hbd

/-- **One degree beyond the strict bound on the boundary strata.** On a subset of `S_l ∩ Gr^ν`,
`ν < m`, in the part of dimension `n`, the extensions of `IC_m` by `O` with supports
vanish up to degree `n - ⟨2ρ, l⟩ + 1`. -/
theorem vanishBelow_boundary_stratum_succ {m l : X →+ ℤ} (hm : P.IsDominant m)
    (hA : ρ.IsIntersectionCohomology P N m A) (hν : P.IsDominant ν) (hle : P.DominanceLE ν m)
    (hne : ν ≠ m) {n q : ℕ} (hq : (q : ℤ) = n - l P.twoRho)
    (hsplit : CellSliceSplits P ρ ν
      (closure (closure (ρ.schubertCell P N m) \ ρ.schubertCell P N m)) A)
    {Y : Set (ρ.latticeAmbient N k).left} (hY : IsLocallyClosed Y)
    (hsub : Y ⊆ (dimensionLocus (ρ.latticeAmbient N k) n : Set (ρ.latticeAmbient N k).left) ∩
      (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν)) :
    VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) (q + 2) Y := by
  have : Algebra.Smooth k H := hG.1
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · exact vanishBelow_empty (M := A)
  obtain ⟨e, he, -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hν).2
    (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hν (hYne.mono fun x hx => (hsub hx).2))
  refine vanishBelow_of_subset_schubertCell_succ hG P ρ hν hA.2.isHolonomic.1
    (IsIntersectionCohomology.isSatakeModule hG P ρ hm hA).2.2 isClosed_closure
    (ρ.schubertCell_subset_closure_boundary hG P hm hA.1 hν hle hne)
    (fun Q hQ hQC => (hA.2.eq_zero hQ hQC).2) hsplit hY (fun x hx => (hsub hx).2.2)
    (fun x hx => (hsub hx).1) (e' := e) ?_ ?_
  · exact ((IsInducing.subtypeVal.codRestrict
      (fun y : ↥Y => (hsub y.2).2)).topologicalKrullDim_le).trans
        (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hG P hν he.ge)
  · rw [AddMonoidHom.add_apply] at he
    push_cast
    omega

end SatakePackage.LanglandsSatake

end
