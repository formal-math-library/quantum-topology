import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.CellSections
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaRestriction
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriPaving
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriTrace

/-!
# A class of lowest degree on the Iwahori cells of the open orbit

Let `A` be the intersection cohomology module of the orbit of a dominant `μ` and `v` a class of
degree `s`, the codimension of the orbit, seen on the big cell at one translation of the orbit.
Then on every Iwahori cell of the orbit the restriction of `v` reaches every class, and `A` has
classes there in one degree.

## Main results

* `SatakeTheory.exists_orbitChart`: the delta charts of the orbit.
* `SatakeTheory.exists_reaches_iwahoriCell`: the cells.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra MvPolynomial Opposite

namespace SatakePackage.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra operatorsRing SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}
  (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
  {ι : Type u} [Finite ι] {D : HopfAlgebra.CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base}
  [D.P.IsReduced] (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  (hsurj : Function.Surjective D.torus)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
  (F : RootDecomposition P.torus D.P) (hroot : D.root = F.rootCurve)
  {μ : X →+ ℤ} (hμ : P.IsDominant μ)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsIntersectionCohomology P N μ A)

include hG hev htor hsurj hpos F hroot hμ hA in
/-- **The chart of a translation of the orbit**: in it `A` is the delta module of a coordinate
subspace of codimension `dim - ⟨2ρ, μ⟩` through the translation, and the Iwahori cell of the
translation is a smaller coordinate subspace, not a point if some positive affine root moves it. -/
theorem exists_orbitChart {l : X →+ ℤ} (hl : P.grassmannianPoint l ∈ P.arcOrbit μ)
    (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ (n : ℕ) (c : CoordinateSystem k Γ((ρ.latticeAmbient N k).left, cellOpen Fw l N) (Fin n))
      (_ : Function.Bijective (MvPolynomial.aeval c.coord :
        MvPolynomial (Fin n) k →ₐ[k] Γ((ρ.latticeAmbient N k).left, cellOpen Fw l N)))
      (S : Set (Fin n)) (m : ℕ) (e : Fin m ↪ Fin n),
      cellOpen Fw l N ≤ dimensionLocus (ρ.latticeAmbient N k) n ∧
      (S.ncard : ℤ) + μ P.twoRho = n ∧ S ⊆ Set.range e ∧
      IsDeltaOn A (isAffineOpen_cellOpen Fw l N) c S ∧
      (∀ x ∈ cellOpen Fw l N, x ∈ ρ.schubertCell P N μ ↔
        ∀ i ∈ S, x ∉ (ρ.latticeAmbient N k).left.basicOpen (c.coord i)) ∧
      (∀ C : Set (ρ.latticeAmbient N k).left, IsLocallyClosed C →
        C ∩ closedPoints (ρ.latticeAmbient N k).left =
          ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
            (D.iwahoriDatum b).cell l) →
        C = (cellOpen Fw l N : Set (ρ.latticeAmbient N k).left) \
          ⋃ j, ↑((ρ.latticeAmbient N k).left.basicOpen (c.coord (e j)))) ∧
      ((∃ q : ι × ℕ, (q.2 : ℤ) < l (D.P.root q.1) ∧ D.IsPosAffine b q.1 q.2) → m < n) := by
  classical
  have := hG.1
  have := LanglandsStatement.jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨d, p, r, φ, hd, -, hinj, hrange, hW, hcl, hclosed⟩ :=
    exists_iwahoriTraceChart hG Fw hev htor hsurj hpos F hroot hμ hl hb
  let ψ := φ.trans (cellEquiv Fw l N)
  let c := cellCoordinates ψ
  have hc : ∀ i, c.coord (finSumFinEquiv i) = cellEquiv Fw l N (φ (MvPolynomial.X i)) := fun i => by
    simp [c, ψ, CoordinateSystem.ofMvPolynomial_coord]
  let T := cellEquations D b r (p := p)
  let σ := (Finite.equivFin T).symm
  let e : Fin (Nat.card T) ↪ Fin (d + p) :=
    σ.toEmbedding.trans ((Function.Embedding.subtype _).trans finSumFinEquiv.toEmbedding)
  have hUY : (cellOpen Fw l N : Set (ρ.latticeAmbient N k).left) ⊆
      coborder (ρ.schubertCell P N μ) := fun x hx hxb =>
    hxb.2 ((hcl.subset ⟨hxb.1, hx⟩).1)
  have hS : ∀ x ∈ cellOpen Fw l N, x ∈ ρ.schubertCell P N μ ↔ ∀ i ∈ Set.range (Fin.natAdd d),
      x ∉ (ρ.latticeAmbient N k).left.basicOpen (c.coord i) := fun x hx => by
    have h : ∀ j : Fin p, c.coord (Fin.natAdd d j) =
        cellEquiv Fw l N (φ (MvPolynomial.X (Sum.inr j))) := fun j => by
      rw [← finSumFinEquiv_apply_right, hc]
    constructor
    · rintro hY _ ⟨j, rfl⟩ hj
      exact (hW.subset ⟨hY, hx⟩).2 (Set.mem_biUnion ⟨j, rfl⟩ (h j ▸ hj))
    · intro hall
      refine (hW.superset ⟨hx, fun hu => ?_⟩).1
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Set.mem_iUnion₂.1 hu
      exact hall _ ⟨j, rfl⟩ ((h j).symm ▸ hj)
  refine ⟨d + p, c, ?_, Set.range (Fin.natAdd d), Nat.card T, e, ?_, ?_, ?_,
    nonempty_deltaEquiv_of_subset_coborder (isAffineOpen_cellOpen Fw l N) c
      (ρ.isLocallyClosed_schubertCell P μ) (ρ.isIrreducible_schubertCell hG P hμ hA.1) hA.2 hUY hS,
    hS, fun C hC hCp => ?_, fun hex => ?_⟩
  · have h : (MvPolynomial.aeval c.coord : MvPolynomial (Fin (d + p)) k →ₐ[k] _) =
        ((renameEquiv k finSumFinEquiv.symm).trans ψ).toAlgHom :=
      MvPolynomial.algHom_ext fun i => by
        obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
        simp [hc, ψ]
    rw [h]
    exact ((renameEquiv k finSumFinEquiv.symm).trans ψ).bijective
  · have : Algebra.Smooth k Γ((ρ.latticeAmbient N k).left, cellOpen Fw l N) :=
      smooth_sections (k := k) (isAffineOpen_cellOpen Fw l N)
    exact DerivedGeometry.le_dimensionLocus_of_coordinateSystem (isAffineOpen_cellOpen Fw l N) c
  · rw [Set.ncard_range_of_injective (Fin.natAdd_injective p d), Nat.card_fin, ← hd]
    push_cast
    ring
  · rintro _ ⟨j, rfl⟩
    refine ⟨σ.symm ⟨Sum.inr j, Or.inr ⟨j, rfl⟩⟩, ?_⟩
    change finSumFinEquiv (σ (σ.symm ⟨Sum.inr j, _⟩)).1 = _
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
  · have hloc := isLocallyClosed_coordinateLocus Fw l N φ T
    have hsub : ∀ {Z Z' : Set (ρ.latticeAmbient N k).left}, IsLocallyClosed Z →
        IsLocallyClosed Z' → Z ∩ closedPoints _ = Z' ∩ closedPoints _ → Z ⊆ Z' :=
      fun {Z Z'} hZ hZ' h =>
        fun x hx => (Set.mem_iUnion₂.1 (subset_biUnion_of_closedPoints (fun _ : Unit => Z')
          (fun _ => hZ') {()} hZ (fun y hy => Set.mem_biUnion (Finset.mem_singleton_self ())
            (h.subset hy).1) hx)).choose_spec.2
    have hpts : C ∩ closedPoints _ = coordinateLocus Fw l N φ T ∩ closedPoints _ := by
      rw [hCp, hclosed, image_cell_eq_image_iwahori P hev htor]
    rw [subset_antisymm (hsub hC hloc hpts) (hsub hloc hC hpts.symm), coordinateLocus,
      Set.biUnion_eq_iUnion, ← σ.surjective.iUnion_comp]
    refine congrArg _ (Set.iUnion_congr fun j => ?_)
    rw [show e j = finSumFinEquiv (σ j).1 from rfl, hc]
  · obtain ⟨q, hq, hqpos⟩ := hex
    obtain ⟨a, rfl⟩ := (hrange q).2 hq
    have hmem : Sum.inl a ∉ T := by
      rintro (⟨a', ha', he⟩ | ⟨j, hj⟩)
      · exact ha' (Sum.inl_injective he ▸ hqpos)
      · exact Sum.inr_ne_inl hj
    have := Finite.card_subtype_lt (α := Fin d ⊕ Fin p) (p := (· ∈ T)) hmem
    simpa using this

/-- If a module is the delta module of a coordinate subspace on two charts with a common point of
the subspaces, then a class of lowest degree seen on the chart `V` reaches every class on a cell
inside the subspace of the chart `U`. -/
theorem exists_reaches_of_isDeltaOn {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    {A : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hA : IsHolonomicDModule A)
    {U V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) {n s m : ℕ}
    {c : CoordinateSystem k Γ(Y.left, U) (Fin n)} {c' : CoordinateSystem k Γ(Y.left, V) (Fin n)}
    (hc : Function.Bijective
      (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(Y.left, U)))
    (hc' : Function.Bijective
      (MvPolynomial.aeval c'.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(Y.left, V)))
    {S S' : Set (Fin n)} (hS : S.ncard = s) (hS' : S'.ncard = s) (hE : IsDeltaOn A hU c S)
    (hE' : IsDeltaOn A hV c' S') (hUn : U ≤ dimensionLocus Y n) (hVn : V ≤ dimensionLocus Y n)
    {x : Y.left} (hxU : x ∈ U) (hxV : x ∈ V)
    (hx : ∀ i ∈ S', x ∉ Y.left.basicOpen (c'.coord i))
    (v : Ext.{u} (structureModuleOfDim Y n) A s)
    (hv : (Ext.mk₀ (sectionsSupportedInOfLE (structureModule Y) hVn)).comp v (zero_add s) ≠ 0)
    {e : Fin m ↪ Fin n} (he : S ⊆ Set.range e) {C : Set Y.left} (hC : IsLocallyClosed C)
    (hCU : C = (U : Set Y.left) \ ⋃ j, ↑(Y.left.basicOpen (c.coord (e j)))) {p : Prop}
    (hp : p → m < n) :
    ∃ m : ℕ, IsCellChart Y C m ∧ C ⊆ dimensionLocus Y n ∧ (p → m < n) ∧
      Reaches hC v (structureModuleOfDim Y n) ∧
      ∀ q, (q + s ≠ 2 * m →
          Subsingleton (Ext.{u} ((extendByZero hC).obj A) (structureModuleOfDim Y n) q)) ∧
        Module.Finite k (Ext.{u} ((extendByZero hC).obj A) (structureModuleOfDim Y n) q) ∧
        Module.finrank k (Ext.{u} ((extendByZero hC).obj A) (structureModuleOfDim Y n) q) ≤ 1 := by
  let v' := (Ext.mk₀ (structureModuleRetraction Y n)).comp v (zero_add s)
  have hv' : ∀ {W : Y.left.Opens} (hW : W ≤ dimensionLocus Y n),
      (Ext.mk₀ (sectionsSupportedInι (structureModule Y) W)).comp v' (zero_add s) =
        (Ext.mk₀ (sectionsSupportedInOfLE (structureModule Y) hW)).comp v (zero_add s) :=
    fun hW => by
      rw [← sectionsSupportedInOfLE_ι (structureModule Y) hW, Ext.mk₀_comp_mk₀_assoc,
        Category.assoc, sectionsSupportedInι_retraction_self, Category.comp_id]
  have hvU : (Ext.mk₀ (sectionsSupportedInOfLE (structureModule Y) hUn)).comp v
      (zero_add s) ≠ 0 := by
    rw [← hv' hUn]
    exact restriction_ne_zero_of_delta hV c' hc' S' (isQuasicoherent_of_isHolonomic hA) hE' hS' v'
      (by rw [hv' hVn]; exact hv) hxV hxU hx
  exact ⟨m, ⟨U, hU, n, c, hc, e, hCU⟩, (hCU ▸ Set.sdiff_subset : C ⊆ U).trans hUn, hp,
    reaches_deltaCell_of_part hU c hc S hE e he hC hCU n hS v hA.1 hUn hvU, fun q =>
      ⟨fun hq => subsingleton_ext_deltaCell_part hU c hc S hE e he hC hCU n hA.1 (hS ▸ hq),
        finrank_ext_deltaCell_part_le hU c hc S hE e he hC hCU n hA.1 q⟩⟩

include hG hev htor hsurj hpos F hroot hμ hA in
/-- **The restriction of a class of lowest degree to a cell of the open orbit reaches every
class.** -/
theorem exists_reaches_iwahoriCell {n s : ℕ} (hsn : (s : ℤ) + μ P.twoRho = n)
    (v : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A s)
    {y : X →+ ℤ} (hy : P.grassmannianPoint y ∈ P.arcOrbit μ) (hby : ρ.IsBounded N (P.loopPoint y))
    (hyn : cellOpen Fw y N ≤ dimensionLocus (ρ.latticeAmbient N k) n)
    (hv : (Ext.mk₀ (sectionsSupportedInOfLE (structureModule (ρ.latticeAmbient N k)) hyn)).comp v
      (zero_add s) ≠ 0)
    {l : X →+ ℤ} (hl : P.grassmannianPoint l ∈ P.arcOrbit μ) (hbl : ρ.IsBounded N (P.loopPoint l))
    {C : Set (ρ.latticeAmbient N k).left} (hC : IsLocallyClosed C)
    (hCp : C ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
        (D.iwahoriDatum b).cell l)) :
    ∃ m : ℕ, IsCellChart (ρ.latticeAmbient N k) C m ∧
      C ⊆ dimensionLocus (ρ.latticeAmbient N k) n ∧
      ((∃ q : ι × ℕ, (q.2 : ℤ) < l (D.P.root q.1) ∧ D.IsPosAffine b q.1 q.2) → m < n) ∧
      Reaches hC v (structureModuleOfDim (ρ.latticeAmbient N k) n) ∧
      ∀ q, (q + s ≠ 2 * m → Subsingleton (Ext.{u} ((extendByZero hC).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q)) ∧
        Module.Finite k (Ext.{u} ((extendByZero hC).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q) ∧
        Module.finrank k (Ext.{u} ((extendByZero hC).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q) ≤ 1 := by
  obtain ⟨ny, cy, hpy, Sy, -, -, hny, hsy, -, Ey, hYy, -, -⟩ :=
    exists_orbitChart hG P ρ Fw hev htor hsurj hpos F hroot hμ hA hy hby
  obtain ⟨nl, cl, hpl, Sl, m, e, hnl, hsl, hSe, El, -, hCl, hlt⟩ :=
    exists_orbitChart hG P ρ Fw hev htor hsurj hpos F hroot hμ hA hl hbl
  -- the two charts share a point of the orbit
  have hmem : ∀ {l' : X →+ ℤ}, P.grassmannianPoint l' ∈ P.arcOrbit μ →
      ρ.IsBounded N (P.loopPoint l') →
      ρ.loopClosedPoint N (P.loopPoint l') ∈ ρ.schubertCell P N μ := fun hl' hb' =>
    ((ρ.schubertCell_inter_closedPoints hG P hμ).superset ⟨_, ⟨hb', hl'⟩, rfl⟩).1
  obtain ⟨x, hxY, hxy, hxl⟩ := (ρ.isIrreducible_schubertCell hG P hμ hA.1).2 _ _
    (cellOpen Fw y N).2 (cellOpen Fw l N).2
    ⟨_, hmem hy hby, loopClosedPoint_mem_cellOpen Fw y hby⟩
    ⟨_, hmem hl hbl, loopClosedPoint_mem_cellOpen Fw l hbl⟩
  obtain rfl : ny = n := dimensionLocus_unique (hny hxy) (hyn hxy)
  obtain rfl : nl = ny := dimensionLocus_unique (hnl hxl) (hny hxy)
  have hSy : Sy.ncard = s := by omega
  have hSl : Sl.ncard = s := by omega
  exact exists_reaches_of_isDeltaOn (isIntermediateExtensionOfStructure_iff.1 hA.2).1
    (isAffineOpen_cellOpen Fw l N) (isAffineOpen_cellOpen Fw y N) hpl hpy hSl hSy El Ey hnl hyn
    hxl hxy ((hYy x hxy).1 hxY) v hv hSe hC (hCl C hC hCp) hlt

end SatakePackage.SatakeTheory

end
