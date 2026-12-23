import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.LanglandsStatement.Semipurity.CoverVanishing
import Canon.Lemmas.LanglandsStatement.Semipurity.Stratification
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.ChartBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.FieldRestriction

/-!
# The upper bound on a subset of an orbit

Let a coherent D-module have, on affine opens covering a locally closed `Z`, lattices stable under
`d` bracket-closed vector fields which some functions show to be independent, as near an orbit of
dimension `d` of a group it is equivariant for. If `Z` has dimension at most `e` in the part of
dimension `n`, the module has no extensions by `O` with supports in `Z` in degrees
`q < n + d - 2 e`: its compactly supported cohomology on `Z` lives in degrees at most `2 e - d`.

## Main results

* `Semipurity.vanishBelow_coordinateSubspace`: the bound on a coordinate subspace.
* `Semipurity.subsingleton_ext_of_chartFields_cover`, `Semipurity.subsingleton_ext_of_fields_cover`:
  the bound.
-/

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

open SatakePackage

attribute [local instance] sectionsAlgebra

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {d : ℕ}

/-- Vector fields on an open independent by functions, closed under brackets, with stable lattices
of sections. -/
def HasFieldLattices (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (d : ℕ)
    (U : X.left.Opens) : Prop :=
  ∃ (v : Fin d → vectorFields X U) (f : Fin d → Γ(X.left, U)),
    (∀ a b, (v a).1 * (v b).1 - (v b).1 * (v a).1 ∈
      (combination (functionOperators X U)
        fun a => (show (differentialOperatorSheaf X).obj.obj (op U) from (v a).1)).range) ∧
    IsUnit (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det ∧
    IsLatticeModule (functionOperators X U) (fun a => (v a).1) ((sectionsAt U).obj M)

omit [CharZero k] [Smooth X.hom]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Closure of vector fields under brackets passes to smaller opens. -/
theorem bracket_mem_range_restrict {U W : X.left.Opens} (hWU : W ≤ U) (v : Fin d → vectorFields X U)
    {a b : Fin d} (h : (v a).1 * (v b).1 - (v b).1 * (v a).1 ∈ (combination (functionOperators X U)
      fun a => (show (differentialOperatorSheaf X).obj.obj (op U) from (v a).1)).range) :
    restrictOperators X hWU (v a).1 * restrictOperators X hWU (v b).1 -
        restrictOperators X hWU (v b).1 * restrictOperators X hWU (v a).1 ∈
      (combination (functionOperators X W) fun a =>
        (show (differentialOperatorSheaf X).obj.obj (op W) from
          (restrictVectorField hWU (v a)).1)).range := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun l => restrictSections X hWU (c l), ?_⟩
  have h : restrictOperators X hWU (∑ l, mulOn X U (c l) * (v l).1) =
      restrictOperators X hWU ((v a).1 * (v b).1 - (v b).1 * (v a).1) :=
    congrArg (restrictOperators X hWU) hc
  rw [map_sum] at h
  replace h := h.trans ((map_sub (restrictOperators X hWU) _ _).trans
    (congrArg₂ (· - ·) (map_mul (restrictOperators X hWU) _ _)
      (map_mul (restrictOperators X hWU) _ _)))
  refine (combination_apply _ _ _).trans ((Finset.sum_congr rfl fun l _ => ?_).trans h)
  exact (congrArg (· * restrictOperators X hWU (v l).1)
    (restrictOperators_mulOn hWU (c l)).symm).trans
      (map_mul (restrictOperators X hWU) _ _).symm

omit [CharZero k] [Smooth X.hom]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Independent fields with stable lattices pass to basic opens. -/
theorem HasFieldLattices.basicOpen {U : X.left.Opens} (hM : IsChartModule U M)
    (hU : IsAffineOpen U) (h : HasFieldLattices M d U) (g : Γ(X.left, U)) :
    HasFieldLattices M d (X.left.basicOpen g) := by
  obtain ⟨v, f, hbr, hdet, hlat⟩ := h
  let hg := X.left.basicOpen_le g
  refine ⟨fun a => restrictVectorField hg (v a), fun b => restrictSections X hg (f b),
    fun a b => bracket_mem_range_restrict hg v (hbr a b), ?_,
    isLatticeModule_basicOpen hM hU hlat g rfl hg⟩
  have h := hdet.map (restrictSections X hg)
  rw [AlgHom.map_det] at h
  convert h using 2
  ext a b
  exact vectorFieldDerivation_restrict hg (v a) (f b)

/-- **The bound on a coordinate subspace.** -/
theorem vanishBelow_coordinateSubspace {U : X.left.Opens} (hM : IsChartModule U M)
    (hU : IsAffineOpen U) (h : HasFieldLattices M d U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {m : ℕ} (e : Fin m ↪ Fin n) {Y : Set X.left}
    (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))
    {b : ℕ} (hb : b + n ≤ 2 * m + d) : VanishBelow M (structureModule X) b Y := zeta% clean% by
  classical
  obtain ⟨v, f, hbr, hdet, hlat⟩ := h
  let θ : Matrix (Fin d) (Fin n) Γ(X.left, U) :=
    Matrix.of fun a l => vectorFieldDerivation (v a) (c.coord l)
  let J : Matrix (Fin n) (Fin d) Γ(X.left, U) := Matrix.of fun l b => c.deriv l (f b)
  have hθJ : θ * J = Matrix.of fun a b => vectorFieldDerivation (v a) (f b) := by
    ext a b
    conv_rhs => rw [Matrix.of_apply, c.derivation_eq_sum (vectorFieldDerivation (v a))]
    change ∑ l, θ a l * J l b =
      Derivation.coeFnAddMonoidHom (∑ l, vectorFieldDerivation (v a) (c.coord l) • c.deriv l) (f b)
    rw [map_sum, Finset.sum_apply]
    rfl
  have hspan := span_minors_eq_top θ J (hθJ ▸ hdet)
  let O : (Fin d ↪ Fin n) → X.left.Opens := fun S => X.left.basicOpen (θ.submatrix id S).det
  refine subsingleton_ext_of_openCover O hY (fun y hy => ?_) fun t ht => ?_
  · have hyU : y ∈ U := (hYeq ▸ hy).1
    have := (hU.iSup_basicOpen_eq_self_iff).2 hspan
    obtain ⟨g, hg⟩ := Opens.mem_iSup.1 (this.ge hyU)
    obtain ⟨_, S, rfl⟩ := g
    exact Set.mem_iUnion.2 ⟨S, hg⟩
  let g := ∏ S ∈ t, (θ.submatrix id S).det
  have hgle : ∀ S ∈ t, X.left.basicOpen g ≤ O S := fun S hS => by
    obtain ⟨r, hr⟩ :=
      Finset.dvd_prod_of_mem (fun S : Fin d ↪ Fin n => (θ.submatrix id S).det) hS
    rw [show g = (θ.submatrix id S).det * r from hr, Scheme.basicOpen_mul]
    exact inf_le_left
  let W := X.left.basicOpen g
  have hW : IsAffineOpen W := hU.basicOpen g
  have hWU : W ≤ U := X.left.basicOpen_le g
  have hinf : ∀ s : Finset (Fin d ↪ Fin n),
      X.left.basicOpen (∏ S ∈ s, (θ.submatrix id S).det) = U ⊓ s.inf O := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.inf_empty, inf_top_eq]
      exact Scheme.basicOpen_of_isUnit _ isUnit_one
    | insert S s hS ih =>
      rw [Finset.prod_insert hS, Scheme.basicOpen_mul, ih, Finset.inf_insert]
      exact inf_left_comm _ _ _
  let := restrictionAlgebra X hWU
  have := isScalarTower_restriction X hWU
  have : IsLocalization.Away g Γ(X.left, W) := hU.isLocalization_basicOpen g
  let c' := c.localization (Submonoid.powers g) Γ(X.left, W)
  let v' := fun a => restrictVectorField hWU (v a)
  have hYW : (↑(t.inf O) : Set X.left) ∩ Y =
      (W : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c'.coord (e j))) := by
    have hW' : (W : Set X.left) = (U : Set X.left) ∩ ↑(t.inf O) :=
      (congrArg (fun V : X.left.Opens => (V : Set X.left)) (hinf t)).trans (Opens.coe_inf _ _)
    have hres : ∀ j, X.left.basicOpen (c'.coord (e j)) = W ⊓ X.left.basicOpen (c.coord (e j)) :=
      fun j => Scheme.basicOpen_res _ _ _
    ext y
    simp only [hres, hW', Opens.coe_inf, hYeq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion]
    constructor
    · rintro ⟨ht, hU', hn⟩
      exact ⟨⟨hU', ht⟩, fun ⟨j, hj⟩ => hn ⟨j, hj.2⟩⟩
    · rintro ⟨⟨hU', ht⟩, hn⟩
      exact ⟨ht, hU', fun ⟨j, hj⟩ => hn ⟨j, ⟨hU', ht⟩, hj⟩⟩
  intro hZ q hq
  obtain ⟨S, hS⟩ := ht
  have hminor : IsUnit (restrictSections X hWU (θ.submatrix id S).det) := by
    have h1 : IsUnit (restrictSections X (X.left.basicOpen_le (θ.submatrix id S).det)
        (θ.submatrix id S).det) := X.left.toRingedSpace.isUnit_res_basicOpen _
    rw [← restrictSections_restrictSections X (X.left.basicOpen_le (θ.submatrix id S).det)
      (hgle S hS)]
    exact h1.map _
  have : Algebra.Smooth k Γ(X.left, W) := smooth_sections (k := k) hW
  have : IsNoetherianRing Γ(X.left, W) := Algebra.FiniteType.isNoetherianRing k _
  have hMW : IsChartModule W M := hM.basicOpen hU g
  refine subsingleton_ext_of_vectorFields hW c' (v := fun a => (v' a).1)
    (θ := fun a => (vectorFieldDerivation (v' a)).restrictScalars ℤ)
    (fun a x => (vectorField_mul_mulOn (v' a) x).trans (add_comm _ _))
    (fun a => vectorField_mem_orderLT hW c' (v' a))
    (fun a b => bracket_mem_range_restrict hWU v (hbr a b)) S ?_ hMW
    (isLatticeModule_basicOpen hM hU hlat g rfl hWU) e hZ hYW (by omega)
  rw [AlgHom.map_det] at hminor
  convert hminor using 2
  ext a i
  exact vectorFieldDerivation_restrict hWU (v a) (c.coord (S i))

/-- **The bound on a subset covered by charts with independent fields and stable lattices.** -/
theorem subsingleton_ext_of_chartFields_cover [NoetherianSpace X.left] {Z : Set X.left}
    (hZ : IsLocallyClosed Z)
    (hcov : ∀ x ∈ Z, ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ IsChartModule U M ∧
      HasFieldLattices M d U)
    {n e : ℕ} (hn : Z ⊆ dimensionLocus X n) (hdim : topologicalKrullDim Z ≤ (e : ℕ)) {b : ℕ}
    (hb : b + 2 * e ≤ n + d) {q : ℕ} (hq : q < b) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) := by
  refine subsingleton_ext_of_pieces (k := k)
    (Q := fun V => IsAffineOpen V ∧ IsChartModule V M ∧ HasFieldLattices M d V)
    (fun x hx _ W hxW => ?_)
    (fun V hV hQ g => ⟨hV.basicOpen g, hQ.2.1.basicOpen hV g, hQ.2.2.basicOpen hQ.2.1 hV g⟩)
    M (structureModule X) hZ
    (fun V hV n' c m emb Y hY hQ hYeq hYZ _ hkrull q' hq' => ?_) hq
  · obtain ⟨U, hU, hxU, hMU, hQ⟩ := hcov x hx
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hxU
    exact ⟨_, hU.basicOpen g, hxg, hgW, hU.basicOpen g, hMU.basicOpen hU g,
      hQ.basicOpen hMU hU g⟩
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact vanishBelow_empty hY q' hq'
  have hn' : n' = n := coordinateSystem_card_eq hV c (hYeq ▸ hy).1 (hn (hYZ hy))
  have hle : n' - m ≤ e := by
    have h := hkrull.trans hdim
    exact_mod_cast h
  exact vanishBelow_coordinateSubspace hQ.2.1 hV hQ.2.2 c emb hY hYeq (by omega) hY q' hq'

/-- **The bound on a subset covered by opens with independent fields and stable lattices.** -/
theorem subsingleton_ext_of_fields_cover [NoetherianSpace X.left] (hM : IsCoherentDModule M)
    {Z : Set X.left} (hZ : IsLocallyClosed Z)
    (hcov : ∀ x ∈ Z, ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ HasFieldLattices M d U)
    {n e : ℕ} (hn : Z ⊆ dimensionLocus X n) (hdim : topologicalKrullDim Z ≤ (e : ℕ)) {b : ℕ}
    (hb : b + 2 * e ≤ n + d) {q : ℕ} (hq : q < b) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) :=
  subsingleton_ext_of_chartFields_cover hZ (fun x hx =>
    let ⟨U, hU, hxU, h⟩ := hcov x hx
    ⟨U, hU, hxU, isChartModule_of_isCoherentDModule U hU hM, h⟩) hn hdim hb hq

end SatakePackage.Semipurity
