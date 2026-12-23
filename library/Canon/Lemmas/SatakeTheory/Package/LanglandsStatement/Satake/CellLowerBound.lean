import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.CategoryTheory.ResolutionExtBound
import Canon.Lemmas.LanglandsStatement.Satake.CellFields
import Canon.Lemmas.LanglandsStatement.Semipurity.SupportTrace
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellAttractor
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellUpperBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.RotationMonodromic
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.StrataLowerBound

/-!
# The cohomology of a Satake module on a cell lives in degrees at least `⟨2ρ, l⟩`

In the chart of `t^l` in weight bases the semi-infinite cell is, on the support of a Satake
module, the attracting locus of a regular cocharacter and rotation, and the repelling locus meets
the cell of a dominant `ν` in dimension at most half of `⟨2ρ, ν - l⟩`. For a module invariant
along rotation hyperbolic vanishing turns the upper bounds for the dual on these strata into the
vanishing of the compactly supported cohomology on the cell below degree `⟨2ρ, l⟩`.

## Main results

* `LanglandsStatement.MatrixRealisation.exists_nat_of_repelling_inter_nonempty`: the strata.
* `LanglandsStatement.MatrixRealisation.subsingleton_ext_semiInfiniteCell_of_gt`: the lower
  bound, for extensions with supports.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Semipurity
  SatakePackage.Semipurity HopfAlgebra TopologicalSpace Topology Opposite Abelian

open scoped ModuleCat

universe u

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

open SatakePackage

section

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} {n m : ℕ}

/-- Extensions by `O` with supports in the zero locus of `m` coordinates vanish below degree `m`. -/
theorem subsingleton_ext_of_lt_coordinates [IsNoetherianRing Γ(X.left, U)] (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (e : Fin m ↪ Fin n) {Y : Set X.left}
    (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : IsCoherentDModule A) {q : ℕ}
    (hq : q < m) : Subsingleton (Ext.{u} ((LanglandsStatement.extendByZero hY).obj A)
        (structureModule X) q) := by
  have := isNoetherianRing_differentialOperatorsOn U hU c
  exact subsingleton_chart_lt U hY _ m hU (hYeq ▸ Set.sdiff_subset)
    (exists_coordinateSocle_structureModule _ hU c e hY hYeq).1.subsingleton hA hq

end

namespace MatrixRealisation

open _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt sectionsAlgebra

open _root_.Grassmannian (ProductVariables)
open SatakePackage.Grassmannian (variableWeight)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ρ : MatrixRealisation k H}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N : ℕ} {l : X →+ ℤ}
  {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (hJl : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot l (F j).weight N p) (hG : IsReductive k H)
  (hl : ρ.IsBounded N (P.loopPoint l)) {M : ℤ} (hM : 2 * (N : ℤ) ≤ M) {γ : X →+ ℤ}
  (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α) (hχ : ∀ j, Set.InjOn γ (Set.range (F j).weight))

include hJ hJl hG hl hM hγ hχ

/-- A cell of `ν` meeting the repelling locus has `⟨2ρ, ν - l⟩` twice a natural number. -/
theorem exists_nat_of_repelling_inter_nonempty {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hne : (ρ.frameZeroLocus N hJ (weightSlotFrame F N)
      {i | 0 < variableWeight J (fun j => slotWeight γ M (F j).weight) i} ∩
        ρ.schubertCell P N ν).Nonempty) :
    ∃ e : ℕ, (ν - l) P.twoRho = 2 * e := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨a, μ, hμ, hsub⟩ := exists_repellingLocus_subset F hJ hJl hG hl hM hγ hχ
  obtain ⟨z, ⟨hz, hzν⟩, hc⟩ := nonempty_inter_closedPoints hne
    ((ρ.isLocallyClosed_frameZeroLocus N hJ _ _).inter (ρ.isLocallyClosed_schubertCell P ν))
  obtain ⟨g, ⟨hg, b, hb⟩, rfl⟩ := (ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨hzν, hc⟩
  have hμν : (ρ.semiInfiniteCell P N μ ∩ ρ.schubertCell P N ν).Nonempty := by
    refine ⟨_, hsub ⟨hz, subset_closure ⟨g, ⟨hg, trivial⟩, rfl⟩⟩, ?_⟩
    rw [ρ.jetTranslation_loopClosedPoint N a fun j => ((ρ.isBounded_iff N).1 hg j).1]
    obtain ⟨c, hc'⟩ := loopQuotientPoint_ground_eq_iff.1 hb
    exact ((ρ.schubertCell_inter_closedPoints hG P hν).superset
      ⟨_, ⟨ρ.isBounded_toLoopGroup_mul hg a, a * b, loopQuotientPoint_ground_eq_iff.2
        ⟨c, by rw [map_mul, hc']; group⟩⟩, rfl⟩).1
  obtain ⟨e, he, -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG μ hν).2
    (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hν hμν)
  exact ⟨e, by rw [AddMonoidHom.add_apply, hμ] at he; rw [AddMonoidHom.sub_apply]; omega⟩

omit hJ hγ hχ hM in
/-- A chart of dimension zero only carries cocharacters of non-positive degree. -/
theorem twoRho_nonpos_of_isEmpty [IsEmpty (ProductVariables J)] : l P.twoRho ≤ 0 := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨deg, e, he, -⟩ := P.exists_rootLines hG
  rw [BorelTorus.twoRho, l.map_finsum_mem _ P.finite_positiveRoots,
    finsum_mem_eq_finite_toFinset_sum _ P.finite_positiveRoots]
  refine Finset.sum_nonpos fun α hα => not_lt.1 fun hlt => ?_
  obtain ⟨-, hne, hwt, -⟩ := he α (P.finite_positiveRoots.mem_toFinset.1 hα)
  have hli := linearIndependent_cellBlock F l hl (d := 1) (α := fun _ => α) (s := fun _ => 0)
    (ξ := fun _ => e α) (Function.injective_of_subsingleton _) (fun _ => hwt) (fun _ => hne)
    fun _ => by simpa using hlt
  refine hli.ne_zero 0 (funext fun ⟨j, p, q⟩ => ?_)
  obtain ⟨a, ha⟩ := (hJl j p.1).2 p.2
  exact isEmptyElim (⟨j, a, ⟨q.1, fun hq => q.2 ((hJl j q.1).1 hq)⟩⟩ : ProductVariables J)

omit hJ hJl hl hM hγ hχ in
variable (P ρ N) in
/-- **The lower bound on a cell, for extensions.** For a Satake module invariant along rotation,
with fields with stable lattices along every Schubert cell, as many as its dimension, the
extensions by `O` with supports in `S_l` vanish above degree `m - ⟨2ρ, l⟩` in dimension `m`. -/
theorem subsingleton_ext_semiInfiniteCell_of_gt
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A)
    (hrot : IsInvariantAlong (ρ.rotationAction N)
      (ρ.ambientProjection N (LaurentPolynomial k)) A)
    (hfields : ∀ ν, P.IsDominant ν → ∀ x ∈ ρ.schubertCell P N ν, ∃ (d : ℕ)
      (U : (ρ.latticeAmbient N k).left.Opens),
        (d : ℤ) = ν P.twoRho ∧ IsAffineOpen U ∧ x ∈ U ∧ HasFieldLattices A d U)
    (l : X →+ ℤ) {m q : ℕ} (hq : (m : ℤ) - l P.twoRho < q) :
    Subsingleton (Ext.{u} ((LanglandsStatement.extendByZero ((dimensionLocus (ρ.latticeAmbient N k)
      m).isOpen.isLocallyClosed.inter (ρ.isLocallyClosed_semiInfiniteCell P N l))).obj A)
      (structureModule (ρ.latticeAmbient N k)) q) := by
  classical
  have : Algebra.Smooth k H := hG.1
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  let F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i) := fun i =>
    (FDComod.exists_weightFrame P.torus (ρ.isComatrix i)).some
  obtain ⟨γ, hγ, hinj⟩ := P.exists_separating_cocharacter hG
    (S := ⋃ i, Set.range (F i).weight) (Set.finite_iUnion fun i => Set.finite_range _)
  have hχ := fun i => hinj.mono (Set.subset_iUnion (fun i => Set.range (F i).weight) i)
  have hcell := (dimensionLocus (ρ.latticeAmbient N k) m).isOpen.isLocallyClosed.inter
    (ρ.isLocallyClosed_semiInfiniteCell P N l)
  have hzero : (dimensionLocus (ρ.latticeAmbient N k) m : Set (ρ.latticeAmbient N k).left) ∩
      ρ.semiInfiniteCell P N l = ∅ → Subsingleton (Ext.{u} ((LanglandsStatement.extendByZero
          hcell).obj A)
        (structureModule (ρ.latticeAmbient N k)) q) := fun h =>
    subsingleton_of_forall_eq 0 fun α => by
      rw [← Ext.mk₀_id_comp α,
        (isZero_extendByZero_of_empty hcell h A).eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
  by_cases hl : ρ.IsBounded N (P.loopPoint l)
  swap
  · exact hzero (by rw [semiInfiniteCell_eq_empty F hG hγ hl, Set.inter_empty])
  obtain ⟨hcoh, S, hS⟩ := And.intro hA.1.isCoherent hA.2.1
  obtain ⟨t, htdom, hcov⟩ := ρ.exists_finset_schubertVariety_subset hG P (N := N)
  let C : Set (ρ.latticeAmbient N k).left := ⋃ i ∈ S, ρ.schubertVariety P N i
  have hC : IsClosed C :=
    (Set.toFinite (S : Set (X →+ ℤ))).isClosed_biUnion fun i _ => isClosed_closure
  have hAC : IsZeroOn A ⟨Cᶜ, hC.isOpen_compl⟩ := hS _ disjoint_compl_left
  have hCuniv : C ⊆ closure (ρ.levelPoints N Set.univ) :=
    Set.iUnion₂_subset fun i _ => closure_mono (Set.image_mono fun g hg => ⟨hg.1, trivial⟩)
  obtain ⟨dJ, J, hJ, hJl⟩ := exists_latticeColumns F N l
  have hM : 2 * (N : ℤ) ≤ 2 * N := le_rfl
  have hcellEq := semiInfiniteCell_eq_attractingLocus F hJ hJl hG hl hM hγ hχ
  let n := Fintype.card (ProductVariables J)
  let ι : ProductVariables J ≃ Fin n := Fintype.equivFin _
  let g := weightSlotFrame F N
  let U := (ρ.frameChart N k hJ g).opensRange
  have hU : IsAffineOpen U := ρ.isAffineOpen_frameChart N k hJ g
  let c := ρ.frameCoordinates N k hJ g ι
  have hpoly := ρ.bijective_aeval_frameCoordinates N k hJ g ι
  let v := variableWeight J (fun i => slotWeight γ (2 * N : ℤ) (F i).weight)
  let w : Fin n → ℤ := fun i => v (ι.symm i)
  have hw : ∀ i, w i ≠ 0 := fun i => by
    exact coordinateWeight_ne_zero hM (hχ _) ((hJl _ _).1 ⟨_, rfl⟩)
      fun h => (ι.symm i).2.2.2 ((hJl _ _).2 h)
  have hsub : (U : Set (ρ.latticeAmbient N k).left) ⊆ dimensionLocus (ρ.latticeAmbient N k) n :=
    subset_dimensionLocus hU c
  rcases eq_or_ne m n with rfl | hmn
  swap
  · refine hzero (Set.eq_empty_of_forall_notMem fun x hx => hmn ?_)
    exact dimensionLocus_unique hx.1 (hsub (hcellEq.subset hx.2).1.1)
  let eneg : Fin (Fintype.card {i // w i < 0}) ↪ Fin n :=
    (Fintype.equivFin {i // w i < 0}).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let epos : Fin (Fintype.card {i // 0 < w i}) ↪ Fin n :=
    (Fintype.equivFin {i // 0 < w i}).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heneg : ∀ i, i ∈ Set.range eneg ↔ w i < 0 := fun i =>
    ⟨fun ⟨a, ha⟩ => ha ▸ ((Fintype.equivFin {i // w i < 0}).symm a).2,
      fun h => ⟨Fintype.equivFin {i // w i < 0} ⟨i, h⟩, by simp [eneg]⟩⟩
  have hepos : ∀ i, i ∈ Set.range epos ↔ 0 < w i := fun i =>
    ⟨fun ⟨a, ha⟩ => ha ▸ ((Fintype.equivFin {i // 0 < w i}).symm a).2,
      fun h => ⟨Fintype.equivFin {i // 0 < w i} ⟨i, h⟩, by simp [epos]⟩⟩
  have hYp := ρ.frameZeroLocus_eq_diff_iUnion N hJ g ι eneg (S := {i | v i < 0}) heneg
  have hYm := ρ.frameZeroLocus_eq_diff_iUnion N hJ g ι epos (S := {i | 0 < v i}) hepos
  have hp := ρ.isLocallyClosed_frameZeroLocus N hJ g {i | v i < 0}
  have hm := ρ.isLocallyClosed_frameZeroLocus N hJ g {i | 0 < v i}
  suffices Subsingleton (Ext.{u} ((LanglandsStatement.extendByZero hp).obj A)
      (structureModule (ρ.latticeAmbient N k)) q) from
    subsingleton_ext_of_inter_eq hC hAC hp hcell (Set.ext fun x => ⟨fun hx =>
      ⟨⟨hsub hx.1.1, hcellEq.superset ⟨hx.1, hCuniv hx.2⟩⟩, hx.2⟩,
      fun hx => ⟨(hcellEq.subset hx.1.2).1, hx.2⟩⟩) q
  have hAU := isChartModule_of_isCoherentDModule U hU hcoh
  have : Algebra.Smooth k Γ((ρ.latticeAmbient N k).left, U) := smooth_sections (k := k) hU
  have : IsNoetherianRing Γ((ρ.latticeAmbient N k).left, U) :=
    Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_differentialOperatorsOn U hU c
  rcases lt_or_ge q (Fintype.card {i // w i < 0}) with hqt | hqt
  · exact subsingleton_ext_of_lt_coordinates hU c eneg hp hYp hcoh hqt
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hqt
  rcases lt_or_ge n p with hpn | hpn
  · obtain ⟨E⟩ := nonempty_addEquiv_ext_standard hU c hpoly eneg hp hYp hAU p
    obtain ⟨-, -, R, -, -, -, hR, -, -⟩ := exists_dual_chartModule hU c hpoly hA.1
    have := R.subsingleton_ext_of_isZero hR
      (Monodromic.Weyl.standardModule (k := k) (freeCoordinates eneg)) (p := p) (by omega)
    exact E.toEquiv.subsingleton
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : IsEmpty (ProductVariables J) := Fintype.card_eq_zero_iff.1 hn
    have := twoRho_nonpos_of_isEmpty F hJl hG hl
    have hle : Fintype.card {i // w i < 0} ≤ n :=
      (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
    omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard : Fintype.card {i // 0 < w i} + Fintype.card {i // w i < 0} = n := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun i => show w i < 0 ↔ ¬0 < w i by
      have := hw i
      omega), Fintype.card_subtype_compl, Fintype.card_fin]
    exact Nat.add_sub_cancel' ((Fintype.card_subtype_le _).trans (Fintype.card_fin n).le)
  obtain ⟨q', hq'⟩ : ∃ q', p + q' = n := ⟨n - p, Nat.add_sub_cancel' hpn⟩
  let Ym := ρ.frameZeroLocus N hJ g {i | 0 < v i}
  let T := {ν : X →+ ℤ // ν ∈ t ∧ (Ym ∩ ρ.schubertCell P N ν).Nonempty}
  have he : ∀ i : T, ∃ e : ℕ, (i.1 - l) P.twoRho = 2 * e := fun i =>
    exists_nat_of_repelling_inter_nonempty F hJ hJl hG hl hM hγ hχ (htdom _ i.2.1) i.2.2
  choose e he using he
  refine subsingleton_ext_attractingSubspace_of_strata hU c hpoly hw eneg epos heneg hepos hp hm
    hYp hYm hA.1 (isMonodromic_euler_slotWeight N F hJ γ (2 * N : ℤ)
      hcoh.isQuasicoherent hA.2.2 hrot ι)
    (ι := T) (Z := fun i => ρ.schubertCell P N i.1)
    (fun i => ρ.isLocallyClosed_schubertCell P i.1) (d := fun i => (i.1 P.twoRho).toNat) (e := e)
    (fun x hx => ?_) (fun i x hx => ?_) (fun i => ?_) hq' (fun i => ?_)
  · by_cases hxC : x ∈ C
    · obtain ⟨ν, hν, hxν⟩ := Set.mem_iUnion₂.1 (Set.iUnion₂_subset (fun i _ => hcov i) hxC)
      exact .inr ⟨⟨ν, hν, x, hx, hxν⟩, hxν⟩
    · exact .inl ⟨_, hxC, hAC⟩
  · obtain ⟨d', V, hd, hV, hxV, h⟩ := hfields i.1 (htdom _ i.2.1) x hx.1
    exact ⟨V, hV, hxV, by rwa [show (i.1 P.twoRho).toNat = d' by omega]⟩
  · rw [Set.inter_comm]
    exact topologicalKrullDim_repellingLocus_inter_schubertCell_le F hJ hJl hG hl hM hγ hχ
      (htdom _ i.2.1) (he i).le
  · obtain ⟨x, hx⟩ := i.2.2
    obtain ⟨d', -, hd, -⟩ := hfields i.1 (htdom _ i.2.1) x hx.2
    have := he i
    rw [AddMonoidHom.sub_apply] at this
    omega

end MatrixRealisation

end SatakePackage.LanglandsStatement
