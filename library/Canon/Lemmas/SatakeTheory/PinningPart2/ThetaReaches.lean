/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Graph.LoopRelations
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Predicate
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaApex
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaApexClasses
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaStrata
import Canon.Lemmas.SatakeTheory.SchubertCells.ClosedUnionClasses

/-!
# Minuscule and quasi-minuscule cocharacters reach

For a minimal dominant cocharacter the Schubert variety is the orbit, and a non-zero class of
lowest degree reaches on each of its cells. For a quasi-minuscule one the only other stratum is
the point of zero; a class of degree two on the ambient, injective on the cohomology below the
middle degree, gives as many classes dying at this point as there are cells, so the point has the
parity of the whole and the class reaches there as well.

## Main results

* `SatakeTheory.reachesSchubert_of_minimal`: the minuscule case.
* `SatakeTheory.exists_reaches_strata_quasiMinimal`: the strata of a quasi-minuscule variety.
* `SatakeTheory.reachesSchubert_of_quasiMinimal`: the quasi-minuscule case.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake HopfAlgebra Module

namespace SatakeTheory

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X]
  [Module.Finite ℤ X] in
/-- Columns with at most a one in a single row add up to at most their number. -/
theorem sum_finsum_mem_le_card {Λ : Type*} [Finite Λ] (t : Set Λ) (f : ℕ → Λ → ℕ) (M : ℕ)
    (hf : ∀ a ∈ t, ∃ d, ∀ q, f q a ≤ 1 ∧ (q ≠ d → f q a = 0)) :
    ∑ q ∈ Finset.range M, ∑ᶠ a ∈ t, f q a ≤ Nat.card t := by
  classical
  simp only [finsum_mem_eq_finite_toFinset_sum _ t.toFinite]
  rw [Finset.sum_comm, Nat.card_eq_card_finite_toFinset t.toFinite, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨d, hd⟩ := hf a (t.toFinite.mem_toFinset.1 ha)
  by_cases hdM : d ∈ Finset.range M
  · rw [Finset.sum_eq_single_of_mem d hdM fun q _ hq => (hd q).2 hq]
    exact (hd d).1
  · rw [Finset.sum_eq_zero fun q hq => (hd q).2 fun h => hdM (h ▸ hq)]
    exact zero_le_one

include hG

/-- The only translation of the orbit of zero is zero. -/
theorem eq_zero_of_mem_arcOrbit_zero {l : X →+ ℤ}
    (hl : P.grassmannianPoint l ∈ P.arcOrbit 0) : l = 0 := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
  obtain ⟨f, -, hf⟩ := HopfAlgebra.BorelTorus.exists_apply_eq_of_mem_arcOrbit hev htor hsurj
    ((HopfAlgebra.BorelTorus.isDominant_iff hev hpos).1 fun _ _ => le_rfl) hl
  rw [← hf, map_zero]

/-- A translation of the orbit of a quasi-minuscule cocharacter pairs to two with some root. -/
theorem exists_two_le_abs_of_mem_arcOrbit {θ : X →+ ℤ} (h0 : θ ≠ 0) (hθ : P.IsDominant θ)
    (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) {l : X →+ ℤ}
    (hl : P.grassmannianPoint l ∈ P.arcOrbit θ) : ∃ α ∈ P.positiveRoots, 2 ≤ |l α| := by
  obtain ⟨α, hα, hαθ⟩ := P.exists_isCoroot_of_quasiMinimal hG h0 hθ hcone hmin
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hG
  obtain ⟨i, hi, rfl⟩ := hpos ▸ hα
  obtain rfl : D.P.coroot i = θ :=
    (HopfAlgebra.BorelTorus.isCoroot_coroot hev hbrd i).unique P hαθ
  obtain ⟨f, hf, rfl⟩ := HopfAlgebra.BorelTorus.exists_apply_eq_of_mem_arcOrbit hev htor hsurj
    ((HopfAlgebra.BorelTorus.isDominant_iff hev hpos).1 hθ) hl
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hf
  rw [← (hσ i).1]
  let := D.P.indexNeg
  have h2 : D.P.coroot (σ i) (D.P.root (σ i)) = 2 := by
    rw [← hev]
    exact D.P.root_coroot_two (σ i)
  by_cases hp : b.IsPos (σ i)
  · exact ⟨D.P.root (σ i), hpos ▸ ⟨σ i, hp, rfl⟩, by rw [h2]; norm_num⟩
  · refine ⟨D.P.root (-σ i),
      hpos ▸ ⟨-σ i, (RootPairing.Base.IsPos.neg_iff_not b (σ i)).2 hp, rfl⟩, ?_⟩
    rw [show D.P.root (-σ i) = -D.P.root (σ i) by
      simp [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self], map_neg, h2]
    norm_num

variable (ρ : MatrixRealisation k H)

/-- **A minimal dominant cocharacter reaches.** -/
theorem reachesSchubert_of_minimal {μ : X →+ ℤ} (hμ : P.IsDominant μ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l μ → l = μ) : ReachesSchubert ρ P μ := by
  refine ⟨0, fun N _ n A hA hn s v hsn hv => ?_⟩
  obtain ⟨_, _, S, T, hT, hmem, -, -, -, horb⟩ :=
    exists_orbitStrata hG P ρ hμ hA hsn v hv hn
  have key : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsLocallyClosed Z),
      Z = ρ.schubertVariety P N μ → Reaches hZ v (structureModuleOfDim (ρ.latticeAmbient N k) n) →
      Reaches (isClosed_closure (s := ρ.schubertPoints P N μ)).isLocallyClosed v
        (structureModuleOfDim (ρ.latticeAmbient N k) n) := by
    intro Z hZ h hR
    subst h
    exact hR
  refine key _ hT (reaches_closedUnion S v s T (fun a ha q hq => ?_) fun a ha => ?_)
  all_goals
    obtain ⟨m, -, -, hreach, hdeg⟩ := horb a (by
      have h := (hmem a).1 ha
      rwa [P.closure_arcOrbit_eq_of_minimal hG hμ hmin] at h)
  · exact (hdeg q).1 fun h => by
      obtain ⟨i, hi⟩ := hq
      omega
  · exact hreach

variable {θ : X →+ ℤ} (hθ : P.IsDominant θ) (h0 : θ ≠ 0) (hcone : P.DominanceLE 0 θ)
  (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ)
include hθ h0 hcone hmin

/-- **The strata of a quasi-minuscule Schubert variety**, Iwahori cells: on each, the point of zero
included, the extensions of `IC_θ` have one parity and a class of lowest degree reaches, given a
class of degree two injective on the cohomology below the middle degree. -/
theorem exists_reaches_strata_quasiMinimal {N : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N θ A) {n s : ℕ} (hsn : (s : ℤ) + θ P.twoRho = n)
    (v : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A s) (hv : v ≠ 0)
    (hn : ρ.schubertVariety P N θ ⊆ dimensionLocus (ρ.latticeAmbient N k) n)
    (c : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n)
      (structureModuleOfDim (ρ.latticeAmbient N k) n) 2)
    (hinj : ∀ r r' (h : 2 + r = r'), r' ≤ n → Function.Injective
      fun x : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r => c.comp x h) :
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (T : LowerSet {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}),
      S.closedUnion T = ρ.schubertVariety P N θ ∧
      (∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈ closure (P.arcOrbit θ)) ∧
      (∃ (ι : Type u) (_ : Finite ι) (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
        (F : RootDecomposition P.torus D.P) (_ : D.P.IsReduced),
        (∀ x l, D.P.toLinearMap x l = l x) ∧ D.torus = P.torus ∧ D.root = F.rootCurve ∧
        ∀ a, S.stratum a ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.levelPoints N
          (loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell a.1)) ∧
      (∀ a ν, P.IsDominant ν → P.grassmannianPoint a.1 ∈ P.arcOrbit ν →
        S.stratum a ⊆ ρ.schubertCell P N ν) ∧
      ∀ a ∈ T,
        (∀ q, Odd (q + s) → Subsingleton (Ext.{u} ((extendByZero (S.isLocallyClosed a)).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q)) ∧
        Reaches (S.isLocallyClosed a) v (structureModuleOfDim (ρ.latticeAmbient N k) n) := by
  classical
  have : Algebra.Smooth k H := hG.1
  obtain ⟨hfinΛ, o, S, T, hT, hmem, hiw, hcellsub, hzero, horb⟩ :=
    exists_orbitStrata hG P ρ hθ hA hsn v hv hn
  refine ⟨hfinΛ, o, S, T, hT, hmem, hiw, hcellsub, ?_⟩
  have hd0 : P.IsDominant 0 := fun _ _ => le_rfl
  have hclosure := P.closure_arcOrbit_eq_of_quasiMinimal hG hθ hcone hmin
  have h00 : P.grassmannianPoint (0 : X →+ ℤ) ∈ P.arcOrbit 0 :=
    ⟨1, congrArg _ ((congrArg (· * _) (map_one _)).trans (one_mul _))⟩
  let a₀ : {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)} :=
    ⟨0, by rw [loopPoint_zero_eq_one]; exact isBounded_one ρ N⟩
  have ha₀ : a₀ ∈ T := (hmem a₀).2 (by
    rw [hclosure]
    exact Or.inl h00)
  obtain ⟨hmin₀, hchart₀⟩ := hzero a₀ rfl ha₀
  have hother : ∀ a ∈ T, a ∉ LowerSet.Iic a₀ → P.grassmannianPoint a.1 ∈ P.arcOrbit θ := by
    intro a ha hna
    have h := (hmem a).1 ha
    rw [hclosure] at h
    exact h.resolve_left fun h' =>
      hna (le_of_eq (Subtype.ext (eq_zero_of_mem_arcOrbit_zero hG P h')))
  have hlt : LowerSet.Iic a₀ < T := by
    refine lt_of_le_not_ge (fun b hb => T.lower hb ha₀) fun hle => ?_
    have hb : (⟨θ, hA.1⟩ : {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}) ≤ a₀ :=
      hle ((hmem _).2 (grassmannianPoint_mem_closure_arcOrbit P θ))
    exact h0 (congrArg Subtype.val (le_antisymm hb (hmin₀ hb)))
  have hcell : ∀ a ∈ T, a ∉ LowerSet.Iic a₀ → ∃ m, m < n ∧
      Reaches (S.isLocallyClosed a) v (structureModuleOfDim (ρ.latticeAmbient N k) n) ∧
      ∀ q, (q + s ≠ 2 * m → Subsingleton (Ext.{u}
          ((extendByZero (S.isLocallyClosed a)).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q)) ∧
        Module.Finite k (Ext.{u} ((extendByZero (S.isLocallyClosed a)).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q) ∧
        Module.finrank k (Ext.{u} ((extendByZero (S.isLocallyClosed a)).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q) ≤ 1 := fun a ha hna => by
    obtain ⟨m, -, hm, hreach, hdeg⟩ := horb a (hother a ha hna)
    exact ⟨m, hm (exists_two_le_abs_of_mem_arcOrbit hG P h0 hθ hcone hmin (hother a ha hna)),
      hreach, hdeg⟩
  have hρ2 : 0 ≤ θ P.twoRho := twoRho_nonneg_of_isDominant P hθ
  have hs : s + (2 * n - s) = 2 * n := by omega
  have hne : ∀ {m q : ℕ}, m < n → 2 * n - s ≤ q → q + s ≠ 2 * m := by omega
  have hZ0 : S.closedUnion (LowerSet.Iic a₀) ⊆ ρ.schubertCell P N 0 := fun x hx => by
    obtain ⟨a, ha, hxa⟩ := S.mem_closedUnion.1 hx
    obtain rfl : a = a₀ := le_antisymm ha (hmin₀ ha)
    exact hcellsub a₀ 0 hd0 h00 hxa
  obtain ⟨V, hV, hcard⟩ := exists_classes_apex hG P hθ ρ hA hn hcone h0 hZ0 hmin c hinj
    (S.isClosed_closedUnion _)
  obtain ⟨τ, hτ⟩ := exists_trace_detecting (k := k) (Z := ρ.latticeAmbient N k) n
    (IsIntersectionCohomology.isSatakeModule hG P ρ hθ hA).1
  have hiso : IsIso (restrictToClosed A (S.isClosed_closedUnion T)) :=
    isIso_restrictToClosed _ fun x hx =>
      Semipurity.isZero_stalkAb_of_isZeroOn
        (V := ⟨(ρ.schubertVariety P N θ)ᶜ, isClosed_closure.isOpen_compl⟩)
        (fun W hW => (isIntermediateExtensionOfStructure_iff.1 hA.2).2.1 W
          (hW.trans fun _ hy h => hy (ρ.closure_schubertCell hG P hθ ▸ h)))
        fun h => hx (hT ▸ h)
  have hcount : ∑ q ∈ Finset.range (2 * n + 1),
      (∑ᶠ a ∈ (T : Set {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}) \ LowerSet.Iic a₀,
        finrank k (Ext.{u} ((extendByZero (S.isLocallyClosed a)).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q)) ≤
      ∑ r ∈ Finset.range (2 * n + 1), finrank k (V r) := by
    refine le_trans (le_trans (sum_finsum_mem_le_card _ _ _ fun a ha => ?_) ?_) hcard
    · obtain ⟨m, -, -, hdeg⟩ := hcell a ha.1 ha.2
      refine ⟨2 * m - s, fun q => ⟨(hdeg q).2.2, fun hq => ?_⟩⟩
      have := (hdeg q).1 fun h => hq (Nat.eq_sub_of_add_eq h)
      exact finrank_zero_of_subsingleton
    · have : Finite {l : X →+ ℤ // P.grassmannianPoint l ∈ P.arcOrbit θ} :=
        ((P.finite_setOf_grassmannianPoint_mem_closure hG
          (fun l hl => P.closure_arcOrbit_eq hG hl) hθ).subset
            fun l hl => subset_closure hl).to_subtype
      refine Nat.card_le_card_of_injective (fun a => ⟨a.1.1, hother a.1 a.2.1 a.2.2⟩)
        fun a a' h => Subtype.ext (Subtype.ext ?_)
      exact congrArg (fun x : {l : X →+ ℤ // P.grassmannianPoint l ∈ P.arcOrbit θ} => x.1) h
  have hO := fun r => hchart₀.finrank_ext_ofDim (S.isLocallyClosed a₀)
    ((fun x hx => hn (hT.subset (S.mem_closedUnion.2 ⟨a₀, ha₀, hx⟩))) :
      S.stratum a₀ ⊆ dimensionLocus (ρ.latticeAmbient N k) n) n r
  have := (hO (2 * n)).2.1
  have hapex := S.parity_and_surjective_apex (k := k)
    (structureModuleOfDim (ρ.latticeAmbient N k) n) hiso hlt τ V hV
    (fun r q hrq x _ h => hτ r q hrq x h)
    (fun q a ha hna => ((hcell a ha hna).choose_spec.2.2 q).2.1)
    (fun q hq a ha hna => by
      obtain ⟨m, hm, -, hdeg⟩ := hcell a ha hna
      exact (hdeg q).1 (hne hm ((Nat.sub_le _ _).trans hq.le)))
    hcount s v (fun q hq => subsingleton_ext_of_lowest_parity hG P ρ hθ hA hsn hq) hmin₀
    (fun r hr => (hO r).1 fun h => hr h.2)
    (by rw [(hO (2 * n)).2.2, if_pos ⟨rfl, rfl⟩])
    (p := s) (q₀ := 2 * n - s) hs
    (by
      by_contra h
      push Not at h
      exact hv (hτ s (2 * n - s) hs v fun β => by rw [h β, map_zero]))
    (fun a ha hna => by
      obtain ⟨m, hm, -, hdeg⟩ := hcell a ha hna
      exact (hdeg _).1 (hne hm le_rfl))
  intro a ha
  by_cases hna : a ∈ LowerSet.Iic a₀
  · obtain rfl : a = a₀ := le_antisymm hna (hmin₀ hna)
    exact hapex
  · obtain ⟨m, -, hreach, hdeg⟩ := hcell a ha hna
    exact ⟨fun q hq => (hdeg q).1 fun h => Nat.not_even_iff_odd.2 hq (h ▸ even_two_mul m), hreach⟩

/-- **A quasi-minuscule cocharacter reaches**, given at the levels classes of degree two injective
on the cohomology below the middle degree. -/
theorem reachesSchubert_of_quasiMinimal (N₀ : ℕ)
    (hcup : ∀ N, N₀ ≤ N →
      ∀ (n : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
        ρ.IsIntersectionCohomology P N θ A →
        ∃ c : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) 2,
          ∀ r r' (h : 2 + r = r'), r' ≤ n → Function.Injective
            fun x : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r => c.comp x h) :
    ReachesSchubert ρ P θ := by
  refine ⟨N₀, fun N hN n A hA hn s v hsn hv => ?_⟩
  obtain ⟨c, hinj⟩ := hcup N hN n A hA
  obtain ⟨_, _, S, T, hT, -, -, -, hstr⟩ :=
    exists_reaches_strata_quasiMinimal hG P ρ hθ h0 hcone hmin hA hsn v hv hn c hinj
  have key : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsLocallyClosed Z),
      Z = ρ.schubertVariety P N θ → Reaches hZ v (structureModuleOfDim (ρ.latticeAmbient N k) n) →
      Reaches (isClosed_closure (s := ρ.schubertPoints P N θ)).isLocallyClosed v
        (structureModuleOfDim (ρ.latticeAmbient N k) n) := by
    intro Z hZ h hR
    subst h
    exact hR
  exact key _ hT (reaches_closedUnion S v s T (fun a ha => (hstr a ha).1)
    fun a ha => (hstr a ha).2)

end SatakeTheory

end
