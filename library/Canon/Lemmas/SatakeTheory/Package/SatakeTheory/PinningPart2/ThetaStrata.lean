import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CentralCocharacter
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.UnitExtensions
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CofinalBorel
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Fibre.TargetParity
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaCells
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaLowest
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.WeightSplitting
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriDimensions

/-!
# The Iwahori strata of a Schubert variety and a class of lowest degree

The Schubert variety of a dominant `μ` at a level is a closed union of Iwahori strata. On those of
the open orbit a non-zero class of `IC_μ` of degree the codimension of the orbit reaches every
class, and there the extensions of `IC_μ` are lines in one degree. All extensions of `IC_μ` by
`O_n` have the parity of that codimension.

## Main results

* `SatakeTheory.subsingleton_ext_of_lowest_parity`: the parity.
* `SatakeTheory.exists_orbitStrata`: the strata.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry SatakePackage.AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake HopfAlgebra

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra operatorsRing SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {μ : X →+ ℤ}
  (hμ : P.IsDominant μ)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsIntersectionCohomology P N μ A) {n s : ℕ} (hsn : (s : ℤ) + μ P.twoRho = n)

include hG hμ hA hsn

/-- **The extensions of `IC_μ` by `O_n` have the parity of the codimension of the orbit.** -/
theorem subsingleton_ext_of_lowest_parity {q : ℕ} (hq : Odd (q + s)) :
    Subsingleton (Ext.{u} A (structureModuleOfDim (ρ.latticeAmbient N k) n) q) := by
  have := hG.1
  have hS : ρ.IsSatakeModule P N A := IsIntersectionCohomology.isSatakeModule hG P ρ hμ hA
  refine subsingleton_ext_structureModuleOfDim_of_pointPushforward hS.1 n q ?_
  obtain ⟨y, hy, hyμ⟩ := exists_antidominant_mem_arcOrbit hG P hμ
  obtain ⟨μ', hμ', hyμ', habove⟩ :=
    P.exists_dominant_above hG (fun m hm => P.closure_arcOrbit_eq hG hm) hy
  obtain rfl : μ' = μ := (P.existsUnique_mem_arcOrbit hG _).unique ⟨hμ', hyμ'⟩ ⟨hμ, hyμ⟩
  have hy2 := (lowest_translation hG P hμ hy hyμ).1
  obtain ⟨E⟩ := nonempty_weightSplitting hG P ρ hS ((n : ℤ) - q)
  refine subsingleton_of_splitting (F := ρ.weightFunctor P N) E fun l hl =>
    subsingleton_weightFunctor_intersectionCohomology hG P ρ N l hμ hA fun hcl => ?_
  obtain ⟨j, hj, -⟩ := P.exists_twoRho_eq_two_mul hG (habove l hcl)
  obtain ⟨i, hi⟩ := hq
  rw [AddMonoidHom.sub_apply] at hj
  omega

variable (v : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A s) (hv : v ≠ 0)
  (hn : ρ.schubertVariety P N μ ⊆ dimensionLocus (ρ.latticeAmbient N k) n)

include hv hn in
/-- **The strata of a Schubert variety**, Iwahori cells, with the facts on those of the open orbit:
a class of lowest degree reaches, the extensions of `IC_μ` are lines in one degree, and the stratum
is no point when the cocharacter pairs to at least two with some root. The stratum of zero is a
point. -/
theorem exists_orbitStrata :
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (T : LowerSet {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}),
      S.closedUnion T = ρ.schubertVariety P N μ ∧
      (∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈ closure (P.arcOrbit μ)) ∧
      (∃ (ι : Type u) (_ : Finite ι) (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
        (F : RootDecomposition P.torus D.P) (_ : D.P.IsReduced),
        (∀ x l, D.P.toLinearMap x l = l x) ∧ D.torus = P.torus ∧ D.root = F.rootCurve ∧
        ∀ a, S.stratum a ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.levelPoints N
          (loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell a.1)) ∧
      (∀ a ν, P.IsDominant ν → P.grassmannianPoint a.1 ∈ P.arcOrbit ν →
        S.stratum a ⊆ ρ.schubertCell P N ν) ∧
      (∀ a, a.1 = 0 → a ∈ T →
        IsMin a ∧ IsCellChart (ρ.latticeAmbient N k) (S.stratum a) n) ∧
      ∀ a, P.grassmannianPoint a.1 ∈ P.arcOrbit μ →
        ∃ m : ℕ, IsCellChart (ρ.latticeAmbient N k) (S.stratum a) m ∧
          ((∃ α ∈ P.positiveRoots, 2 ≤ |a.1 α|) → m < n) ∧
          Reaches (S.isLocallyClosed a) v (structureModuleOfDim (ρ.latticeAmbient N k) n) ∧
          ∀ q, (q + s ≠ 2 * m → Subsingleton (Ext.{u}
              ((extendByZero (S.isLocallyClosed a)).obj A)
              (structureModuleOfDim (ρ.latticeAmbient N k) n) q)) ∧
            Module.Finite k (Ext.{u} ((extendByZero (S.isLocallyClosed a)).obj A)
              (structureModuleOfDim (ρ.latticeAmbient N k) n) q) ∧
            Module.finrank k (Ext.{u} ((extendByZero (S.isLocallyClosed a)).obj A)
              (structureModuleOfDim (ρ.latticeAmbient N k) n) q) ≤ 1 := by
  classical
  have := hG.1
  have := LanglandsStatement.jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨ι, _, D, b, F, htor, hroot, hsurj, hred, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
  let Fw := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨hfin, o, S, m, hcell, hsub, hcount, hclosed, hunion⟩ :=
    exists_iwahoriStrata (N := N) (b := b) hG P ρ hev htor F hroot hsurj Fw
  have hne : ∀ {ν : X →+ ℤ}, ρ.IsBounded N (P.loopPoint ν) → (ρ.schubertPoints P N ν).Nonempty :=
    fun h => (ρ.schubertPoints_nonempty_iff P).2 h
  have hT : ∀ {ν : X →+ ℤ}, P.IsDominant ν → ρ.IsBounded N (P.loopPoint ν) →
      ∃ T, S.closedUnion T = ρ.schubertVariety P N ν ∧
        ∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈ closure (P.arcOrbit ν) := fun hν hb => by
    rw [schubertVariety_eq_closure_levelPoints hG P ρ (hne hb)]
    exact hunion _ isClosed_closure fun l x hx hxs =>
      mem_closure_arcOrbit_of_mem_cell (b := b) hG P hev htor hν hx hxs
  obtain ⟨T, hTeq, hmem⟩ := hT hμ hA.1
  have hSn : ∀ a ∈ T, S.stratum a ⊆ dimensionLocus (ρ.latticeAmbient N k) n := fun a ha x hx =>
    hn (hTeq.subset (S.mem_closedUnion.2 ⟨a, ha, hx⟩))
  have hSne : ∀ a, (S.stratum a).Nonempty := fun a =>
    ((hclosed a).symm ▸ (levelPoints_cell_nonempty_iff hG P ρ hev htor).2 a.2).mono
      Set.inter_subset_left
  refine ⟨hfin, o, S, T, hTeq, hmem, ⟨ι, inferInstance, D, b, F, hred, hev, htor, hroot, hclosed⟩,
    fun a ν hν ha => ?_, fun a ha haT => ⟨?_, ?_⟩, fun a ha => ?_⟩
  · -- a stratum lies in the cell of its orbit
    have hsub' := subset_biUnion_of_closedPoints (fun _ : Unit => ρ.schubertCell P N ν)
      (fun _ => ρ.isLocallyClosed_schubertCell P ν) {()} (S.isLocallyClosed a)
      (fun x hx => Set.mem_biUnion (Finset.mem_singleton_self ()) ?_)
    · exact fun x hx => (Set.mem_iUnion₂.1 (hsub' hx)).choose_spec.2
    obtain ⟨g, ⟨hg, g', hg', hgg'⟩, rfl⟩ := (hclosed a).subset hx
    obtain ⟨c, -, hc⟩ := exists_arc_of_mem_cell P hev htor hg'
    obtain ⟨c', hc'⟩ := ha
    refine ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨g, ⟨hg, c * c', ?_⟩, rfl⟩).1
    rw [← hgg', hc]
    change loopQuotientPoint k H (CommAlgCat.of k k) _ =
      loopQuotientPoint k H (CommAlgCat.of k k) _
    refine (loopQuotientPoint_eq_iff k H (CommAlgCat.of k k) _ _).2 ?_
    have h := (loopQuotientPoint_eq_iff k H (CommAlgCat.of k k) _ _).1 hc'
    convert h using 1
    rw [map_mul]
    group
  · -- the stratum of zero is least
    have hd0 : P.IsDominant 0 := fun x _ => le_rfl
    have hb0 : ρ.IsBounded N (P.loopPoint 0) := ha ▸ a.2
    obtain ⟨T₀, -, hmem₀⟩ := hT hd0 hb0
    intro c hc
    have hcT : c ∈ T₀ := T₀.lower hc ((hmem₀ a).2 (by
      rw [ha]; exact grassmannianPoint_mem_closure_arcOrbit P 0))
    have h0 : c.1 = 0 := by
      have h := (hmem₀ c).1 hcT
      rw [P.closure_arcOrbit_eq_of_minimal hG hd0 (fun l hl hle => by
        obtain ⟨j, hj, hj0⟩ := P.exists_twoRho_eq_two_mul hG hle
        have := twoRho_nonneg_of_isDominant P hl
        rw [AddMonoidHom.sub_apply, AddMonoidHom.zero_apply] at hj
        exact (sub_eq_zero.1 (hj0 (by omega))).symm)] at h
      obtain ⟨f, -, hf⟩ := HopfAlgebra.BorelTorus.exists_apply_eq_of_mem_arcOrbit hev htor hsurj
        ((HopfAlgebra.BorelTorus.isDominant_iff hev hpos).1 hd0) h
      rw [← hf, map_zero]
    exact le_of_eq (Subtype.ext (ha.trans h0.symm))
  · -- and a point
    obtain ⟨x, hx⟩ := hSne a
    have hd := dimensionLocus_unique (cellOpen_le_dimensionLocus P ρ Fw a.1 N (hsub a hx))
      (hSn a haT hx)
    have hempty : {q : ι × ℕ | (q.2 : ℤ) < a.1 (D.P.root q.1) ∧
        D.IsPosAffine b q.1 q.2} = ∅ := Set.eq_empty_of_forall_notMem fun q hq => by
      have := hq.1
      rw [ha, AddMonoidHom.zero_apply] at this
      omega
    have hma := hcount a
    rw [hempty, Set.ncard_empty, add_zero] at hma
    exact hd ▸ hma ▸ hcell a
  · obtain ⟨y, hy, hyμ⟩ := exists_antidominant_mem_arcOrbit hG P hμ
    have hby : ρ.IsBounded N (P.loopPoint y) := by
      obtain ⟨g, hg⟩ := hyμ
      exact ρ.isBounded_of_class_eq hG P hg (ρ.isBounded_toLoopGroup_mul hA.1 g)
    have hyn : cellOpen Fw y N ≤ dimensionLocus (ρ.latticeAmbient N k) n := by
      have hmemY := ((ρ.schubertCell_inter_closedPoints hG P hμ).superset
        ⟨_, ⟨hby, hyμ⟩, rfl⟩).1
      have hle := cellOpen_le_dimensionLocus P ρ Fw y N
      obtain rfl := dimensionLocus_unique (hle (loopClosedPoint_mem_cellOpen Fw y hby))
        (hn (Set.sdiff_subset hmemY))
      exact hle
    obtain ⟨m', hm', -, hlt, hreach, hdeg⟩ := exists_reaches_iwahoriCell hG P ρ Fw hev htor hsurj
      hpos F hroot hμ hA hsn v hyμ hby hyn
      (restriction_ne_zero_of_lowest hG P ρ hμ hA hy hyμ hsn hv
        (loopClosedPoint_mem_cellOpen Fw y hby) hyn)
      ha a.2 (S.isLocallyClosed a) (hclosed a)
    refine ⟨m', hm', fun ⟨α, hα, h2⟩ => hlt ?_, hreach, hdeg⟩
    rw [hpos] at hα
    obtain ⟨i, hi, rfl⟩ := hα
    let := D.P.indexNeg
    rcases le_or_gt 0 (a.1 (D.P.root i)) with h | h
    · rw [abs_of_nonneg h] at h2
      exact ⟨(i, 0), by push_cast; omega, Or.inr ⟨rfl, hi⟩⟩
    · rw [abs_of_neg h] at h2
      refine ⟨(-i, 1), ?_, Or.inl (by norm_num)⟩
      rw [show D.P.root (-i) = -D.P.root i by
        simp [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self], map_neg]
      push_cast
      omega

end SatakePackage.SatakeTheory

end
