import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.ChartDual
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DualFieldLattices
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.HyperbolicSupport

/-!
# The lower bound on an attracting subspace from strata

On a chart isomorphic to affine space with a one-parameter group of non-zero weights let a
holonomic monodromic module be zero near every point of the repelling subspace outside finitely
many locally closed strata, and have near the points of each stratum independent fields with stable
lattices, as many as the dimension of an orbit. Its dual on the chart has the same support and
fields, so the upper bounds on the strata give by hyperbolic vanishing the lower bound on the
attracting subspace.

## Main results

* `Semipurity.vanishBelow_of_strata`: the upper bound from strata.
* `Semipurity.subsingleton_ext_attractingSubspace_of_strata`: the lower bound.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic SheafOfModules

open scoped ModuleCat

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

open SatakePackage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A module with zero stalks outside strata, which have fields with stable lattices on charts,
has the upper bound given by the dimensions of the strata. -/
theorem vanishBelow_of_strata [NoetherianSpace X.left]
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {ι : Type*} {Z : ι → Set X.left}
    (hZ : ∀ i, IsLocallyClosed (Z i)) {d e : ι → ℕ} {n b : ℕ} {Y : Set X.left}
    (hn : Y ⊆ dimensionLocus X n)
    (hcov : ∀ x ∈ Y, (∃ W : X.left.Opens, x ∈ W ∧
      ∀ y ∈ W, IsZero ((stalkAb (differentialOperatorSheaf X) y).obj N)) ∨ ∃ i, x ∈ Z i)
    (hfields : ∀ i, ∀ x ∈ Z i ∩ Y, ∃ V : X.left.Opens, IsAffineOpen V ∧ x ∈ V ∧
      IsChartModule V N ∧ HasFieldLattices N (d i) V)
    (hdim : ∀ i, topologicalKrullDim ↥(Z i ∩ Y) ≤ (e i : ℕ))
    (hb : ∀ i, b + 2 * e i ≤ n + d i) : VanishBelow N (structureModule X) b Y := by
  intro hY
  refine induction_on_generic_points
    (P := fun Z' => VanishBelow N (structureModule X) b Z')
    vanishBelow_empty (fun Z' O _ hO => VanishBelow.of_open_closed hO)
    (fun Z' hsub η hη W hW hηW hWZ => ?_) hY hY
  rcases hcov η (hsub hη) with ⟨O, hηO, h0⟩ | ⟨i, hi⟩
  · refine ⟨O, O.isOpen, hηO, fun hP q _ => subsingleton_of_forall_eq 0 fun α => ?_⟩
    have h : IsZero ((extendByZero hP).obj N) := isZero_of_stalkAb _ fun x => by
      by_cases hx : x ∈ (O : Set X.left) ∩ Z'
      · exact (h0 x hx.1).of_iso (stalkExtendByZeroIso hP N hx)
      · exact isZero_stalkAb_extendByZero hP N hx
    rw [← Ext.mk₀_id_comp α, h.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
  obtain ⟨A, C, hA, hC, hAC⟩ := hZ i
  rw [hAC] at hi
  refine ⟨W ∩ A, hW.inter hA, ⟨hηW, hi.1⟩, fun hP q hq => ?_⟩
  have hincl : W ∩ A ∩ Z' ⊆ Z i ∩ Y := fun x hx => ⟨hAC ▸ ⟨hx.1.2,
    closure_minimal (Set.singleton_subset_iff.2 hi.2) hC (hWZ.le ⟨hx.1.1, hx.2⟩).2⟩, hsub hx.2⟩
  exact subsingleton_ext_of_chartFields_cover hP
    (fun x hx => let ⟨V, hV, hxV, h⟩ := hfields i x (hincl hx); ⟨V, hV, hxV, h.1, h.2⟩)
    (fun x hx => hn (hincl hx).2)
    ((Topology.IsEmbedding.inclusion hincl).isInducing.topologicalKrullDim_le.trans (hdim i))
    (hb i) hq

variable {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]

include hU c in
omit [CharZero k] [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))] in
/-- A chart with `n` coordinates is in the part of dimension `n`. -/
theorem subset_dimensionLocus : (U : Set X.left) ⊆ dimensionLocus X n := fun x hx => by
  obtain ⟨m, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) (x := x) (U := ⊤) trivial
  exact coordinateSystem_card_eq hU c hx (hV hxV).2 ▸ (hV hxV).2

include hpoly in
/-- **The lower bound on an attracting subspace from strata.** -/
theorem subsingleton_ext_attractingSubspace_of_strata [NoetherianSpace X.left] [Nonempty (Fin n)]
    {w : Fin n → ℤ} (hw : ∀ i, w i ≠ 0) {r s : ℕ} (eneg : Fin s ↪ Fin n) (epos : Fin r ↪ Fin n)
    (heneg : ∀ i, i ∈ Set.range eneg ↔ w i < 0) (hepos : ∀ i, i ∈ Set.range epos ↔ 0 < w i)
    {Yp Ym : Set X.left} (hp : IsLocallyClosed Yp) (hm : IsLocallyClosed Ym)
    (hpeq : Yp = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (eneg j))))
    (hmeq : Ym = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (epos j))))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hmono : IsMonodromic k (Weyl.euler fun i => (w i : k))
      ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
    {ι : Type*} {Z : ι → Set X.left} (hZ : ∀ i, IsLocallyClosed (Z i)) {d e : ι → ℕ}
    (hcov : ∀ x ∈ Ym, (∃ W : X.left.Opens, x ∈ W ∧ IsZeroOn M W) ∨ ∃ i, x ∈ Z i)
    (hfields : ∀ i, ∀ x ∈ Z i ∩ Ym, ∃ V : X.left.Opens, IsAffineOpen V ∧ x ∈ V ∧
      HasFieldLattices M (d i) V)
    (hdim : ∀ i, topologicalKrullDim ↥(Z i ∩ Ym) ≤ (e i : ℕ))
    {p q : ℕ} (hpq : p + q = n) (hdeg : ∀ i, r + q + 2 * e i < n + d i) :
    Subsingleton (Ext.{u} ((extendByZero hp).obj M) (structureModule X) (s + p)) := by
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  have : IsNoetherianRing Γ(X.left, U) := Algebra.FiniteType.isNoetherianRing k _
  have hcoh := (isHolonomicDModule_iff.1 hM).1
  have hqc := (isCoherentDModule_iff_forall_finite.1 hcoh).1
  obtain ⟨N, hN, R, R', θ, hfin, hR, hθ, hzero⟩ := exists_dual_chartModule hU c hpoly hM
  have := hfin
  have hl : 0 < n := Nat.pos_of_ne_zero fun h => isEmptyElim (h ▸ Classical.arbitrary (Fin n))
  have hYU : Ym ⊆ U := hmeq ▸ Set.sdiff_subset
  refine subsingleton_ext_attractingSubspace hU c hpoly hw eneg epos heneg hepos hp hm hpeq hmeq
    hcoh hN hmono R R' θ hθ hzero hpq
    (vanishBelow_of_strata (d := d) (b := r + q + 1) hZ (hYU.trans (subset_dimensionLocus hU c))
      (fun x hx => ?_) (fun i x hx => ?_) hdim (fun i => by have := hdeg i; omega) hm _
      (Nat.lt_succ_self _))
  · refine (hcov x hx).imp_left fun ⟨W, hxW, hW⟩ => ?_
    refine ⟨W ⊓ U, ⟨hxW, hYU hx⟩, fun y hy => ?_⟩
    refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 fun t => ?_)
    obtain ⟨T, hT, s, rfl⟩ := exists_stalkGerm_eq t
    obtain ⟨g, hg, hyg⟩ := hU.exists_basicOpen_le (V := T ⊓ W) ⟨y, hT, hy.1⟩ hy.2
    have h0 := subsingleton_dual_basicOpen hU c hpoly hqc hN R R' θ hθ hR hl g
      (hW _ (hg.trans inf_le_right))
    refine (TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE (hg.trans inf_le_left)) y
      hyg s).symm.trans ?_
    exact (congrArg _ (h0.elim _ _)).trans (map_zero _)
  · obtain ⟨V, hV, hxV, h⟩ := hfields i x hx
    obtain ⟨g, g', e', hxg⟩ := exists_basicOpen_le_affine_inter hU hV x ⟨hYU hx.2, hxV⟩
    have h' : HasFieldLattices M (d i) (X.left.basicOpen g) :=
      e' ▸ h.basicOpen (isChartModule_of_isCoherentDModule V hV hcoh) hV g'
    exact ⟨_, hU.basicOpen g, hxg, hN.basicOpen hU g,
      hasFieldLattices_dual hU c hpoly hqc hN R R' θ hθ hR hl g h'⟩

end SatakePackage.Semipurity
