import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.ArcOrbits.ResidueCharacters
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.Topology.TopDimensionalComponents

/-!
# Residues on pieces of full dimension

Let `μ ≠ ν` be dominant.  For an immersed family of arcs in `S_μ ∩ Gr^ν` of the dimension of this
intersection, the sum of the residues of the simple coordinates is not constant.  Otherwise it is
constant on a component, as the points with a given residue are closed, and there residue characters
are not constant.

## Main results

* `SatakeTheory.exists_isClosed_residue`: the points with a given residue are closed.
* `SatakeTheory.arcResidue_notMem_range`: residues are not constant on pieces of full dimension.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra LanglandsStatement LaurentSeries
  PositiveGradedBialgebra Topology
open SatakeTheory.OneLabel

/-- The closure of a subspace of full dimension is an irreducible component. -/
theorem Topology.IsInducing.closure_range_mem_irreducibleComponents {Y T : Type*}
    [TopologicalSpace Y] [TopologicalSpace T] [IrreducibleSpace Y] {e : Y → T} (he : IsInducing e)
    {d : ℕ} (hY : d ≤ topologicalKrullDim Y) (hT : topologicalKrullDim T ≤ d) :
    closure (Set.range e) ∈ irreducibleComponents T := by
  have hi : IsIrreducible (closure (Set.range e)) := by
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ Y).image e he.continuous.continuousOn).closure
  refine ⟨hi, fun s hs h => ?_⟩
  rw [hi.eq_of_le_topologicalKrullDim isClosed_closure hs.closure isClosed_closure
    (h.trans subset_closure) (hY.trans (he.codRestrict fun y =>
      subset_closure (Set.mem_range_self y)).topologicalKrullDim_le)
    (IsInducing.subtypeVal.topologicalKrullDim_le.trans hT)]
  exact subset_closure

attribute [local instance] zariskiTopologyPoints

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (hH : IsReductive k H) {ρ : MatrixRealisation k H} {N : ℕ}

variable (P ρ) in
include P hH in
/-- Closed points of the ambient have the topology of the classes of their loops. -/
theorem LanglandsStatement.MatrixRealisation.isInducing_loopQuotientPoint {Y : Type*}
    [TopologicalSpace Y] {x : Y → (ρ.latticeAmbient N k).left} (hx : IsInducing x)
    {g : Y → LoopGroup k H k} (hg : ∀ y, ρ.IsBounded N (g y))
    (h : ∀ y, ρ.loopClosedPoint N (g y) = x y) :
    IsInducing fun y => loopQuotientPoint k H (CommAlgCat.of k k) (g y) := by
  refine (isInducing_iff _).2 (hx.eq_induced.trans
    (TopologicalSpace.ext_iff_isClosed.2 fun C => ?_))
  rw [isClosed_induced_iff, isClosed_induced_iff]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨_, ρ.isClosed_image_loopClosedPoint_mem hH P hZ, Set.ext fun y =>
      ⟨fun ⟨g', ⟨hg', hmem⟩, he⟩ => ?_, fun hy => ⟨g y, ⟨hg y, by rwa [h]⟩, rfl⟩⟩⟩
    rwa [Set.mem_preimage, ← h y, ← (ρ.loopClosedPoint_eq_iff_class hH P hg' (hg y)).2 he]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨closure (ρ.levelPoints N s), isClosed_closure, Set.ext fun y =>
      ⟨fun hy => ?_, fun hy => subset_closure ⟨g y, ⟨hg y, hy⟩, h y⟩⟩⟩
    exact (ρ.loopClosedPoint_mem_levelPoints hH P (hg y)).1
      ((ρ.closure_levelPoints_inter_closedPoints_eq hH P hs).subset
        ⟨(h y).symm ▸ hy, ρ.isClosed_loopClosedPoint _⟩)

namespace SatakeTheory

variable {l μ ν : X →+ ℤ} {R S : CommAlgCat.{u} k}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The points over the ground field of a family of lattices. -/
theorem loopPointOver_closedPoint {g : LoopGroup k H R} (hg : HasLevel ρ N g) (ψ : R →ₐ[k] k) :
    (loopPointOver hg).left (PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k)) =
      ρ.loopClosedPoint N (pointsMap k H (mapCoeffAlgHom ψ) g) := by
  rw [MatrixRealisation.loopClosedPoint, ← windowPoint_eq_loopPoint (hg.map ψ),
    ← map_windowPoint hg ψ]
  rfl

include hH in
/-- The dimension of the intersection of two orbits. -/
theorem topologicalKrullDim_semiInfiniteOrbit_inter_arcOrbit_le (hν : P.IsDominant ν)
    {d : ℕ} (hd : (μ + ν) P.twoRho = 2 * d) :
    topologicalKrullDim ↥(P.semiInfiniteOrbit μ ∩ P.arcOrbit ν) ≤ d := by
  have hsub : P.semiInfiniteOrbit μ ∩ P.arcOrbit ν ⊆
      P.semiInfiniteOrbit μ ∩ closure (P.arcOrbit ν) :=
    Set.inter_subset_inter_right _ subset_closure
  rcases (P.semiInfiniteOrbit μ ∩ P.arcOrbit ν).eq_empty_or_nonempty with h | h
  · rw [h]
    exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
      C.isIrreducible'.nonempty.elim fun x _ => x.2.elim⟩).trans_le bot_le
  obtain ⟨h₁, h₂⟩ := P.semiInfiniteOrbit_inter_closure_arcOrbit hH μ hν
  obtain ⟨d', hd', hcomp⟩ := h₂ (h₁.1 (h.mono hsub))
  obtain rfl : d' = d := by omega
  refine (topologicalKrullDim_mono hsub).trans
    (topologicalKrullDim_le_of_forall_irreducibleComponents fun C hC => ?_)
  rw [← hcomp C hC, pointsDimension]
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph).le

variable [P.radical.IsHopfIdeal k]

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Moved arcs over the ground field translate a power of the coordinate. -/
theorem movedArc_eq (n : Points k (H ⧸ P.radical) (PowerSeries k)) :
    P.movedArc (R := .of k k) (l + μ) (-μ) n =
      subgroupPoints P.radical ((CharacterAction.conjugation P.isNormalised_radical).act
        (loopCharacter k (-l)) (pointsMap k _ (ofPowerSeriesAlgHom k k) n)) * P.loopPoint μ := by
  have ht (m : X →+ ℤ) : pointsMap k H (mapCoeffAlgHom (Algebra.ofId k k)) (P.loopPoint m) =
      P.loopPoint m := rfl
  have h := P.map_loopPoint (R := .of k k) (-l)
  rw [ht] at h
  rw [BorelTorus.movedArc, BorelTorus.arcLoop, CharacterAction.subgroupPoints_act, ← h, ht, ht,
    add_neg_cancel_right, P.loopPoint_add, P.loopPoint_neg, inv_inv, ← pointsMap_subgroupPoints]
  simp only [mul_assoc]
  rfl

include hH

/-- The residues at a loop in the unipotent radical are those of each arc with the same translate
of `t^μ`. -/
theorem finsum_coeff_eq_arcResidue (hμ : P.IsDominant μ) {f : P.simpleRoots → H ⧸ P.radical}
    (hf : ∀ α, f α ∈ P.radicalGrading α.1) {u : Points k (H ⧸ P.radical) (LaurentSeries k)}
    {n : Points k (H ⧸ P.radical) (PowerSeries k)}
    (h : loopQuotientPoint k H (.of k k) (subgroupPoints P.radical u * P.loopPoint μ) =
      loopQuotientPoint k H (.of k k) (P.movedArc (R := .of k k) (l + μ) (-μ) n)) :
    ∑ᶠ α, (pointHom u (f α)).coeff (-1) = BorelTorus.arcResidue f l n := by
  have := hH.1
  set m := (CharacterAction.conjugation P.isNormalised_radical).act
    (loopCharacter k (-l)) (pointsMap k _ (ofPowerSeriesAlgHom k k) n) with hm
  have ht : P.loopPoint (-μ) = _ := P.map_loopPoint (R := .of k k) (-μ)
  obtain ⟨a, ha⟩ := loopQuotientPoint_ground_eq_iff.1 h
  have h₁ : subgroupPoints P.radical ((CharacterAction.conjugation P.isNormalised_radical).act
      (loopCharacter k (-μ)) (u⁻¹ * m)) = ArcGroup.toLoopGroup k H k a := by
    rw [CharacterAction.subgroupPoints_act, ha, ← ht, movedArc_eq, ← hm, P.loopPoint_neg, map_mul,
      map_inv]
    group
  refine finsum_congr fun α => ?_
  have h₂ := BorelTorus.pointHom_mul_of_mem_simpleRoots hH α.2 (hf α) u (u⁻¹ * m)
  rw [mul_inv_cancel_left] at h₂
  rw [← hm, h₂, HahnSeries.coeff_add, left_eq_add]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f α)
  have h₃ : pointHom ((CharacterAction.conjugation P.isNormalised_radical).act
      (loopCharacter k (-μ)) (u⁻¹ * m)) (f α) ∈ degreeGE 0 := by
    rw [← hb]
    exact mem_degreeGE_zero_iff.2 ⟨_, (congrArg (fun g => g.val.ofConv b) h₁).symm⟩
  rw [CharacterAction.pointHom_act_of_mem _ _ _ (hf α)] at h₃
  have h₄ := HahnSeries.coeff_mul_single_add (r := (1 : k)) (x := pointHom (u⁻¹ * m) (f α))
    (a := -1) (b := -μ α)
  rw [mul_one] at h₄
  rw [← h₄]
  exact h₃ _ (by have := hμ α α.2.1; omega)

/-- **The points of `S_μ` with a given residue** are closed in the closure of an orbit. -/
theorem exists_isClosed_residue (ρ : MatrixRealisation k H) (hμ : P.IsDominant μ)
    {f : P.simpleRoots → H ⧸ P.radical} (hf : ∀ α, f α ∈ P.radicalGrading α.1) (c : k) :
    ∃ C : Set ((loopQuotient k H).obj (.of k k)), IsClosed C ∧
      ∀ v : Points k (H ⧸ P.radical) (LaurentSeries k),
        loopQuotientPoint k H (.of k k) (subgroupPoints P.radical v * P.loopPoint μ) ∈
          closure (P.arcOrbit ν) →
        (loopQuotientPoint k H (.of k k) (subgroupPoints P.radical v * P.loopPoint μ) ∈ C ↔
          ∑ᶠ α, (pointHom v (f α)).coeff (-1) = c) := by
  classical
  have := hH.1
  obtain ⟨d, hd⟩ := exists_isFar (P := P) hH ρ (-μ) ν
  obtain ⟨deg, -, hdeg, -⟩ := P.exists_isPositiveGrading_height hH
  have hl (α) (hα : α ∈ P.positiveRoots) : max d 0 ≤ (d.toNat • deg) α := by
    rw [AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    exact max_le ((Int.self_le_toNat d).trans (le_mul_of_one_le_right (by positivity)
      (hdeg α hα).1)) (mul_nonneg (by positivity) (hdeg α hα).1.le)
  obtain ⟨m, u, hu⟩ := BorelTorus.exists_isUniversalArc (P := P) hH (d.toNat • deg)
  generalize d.toNat • deg = l at hl hu
  have hl' : P.IsDominant l := fun α hα => (le_max_right _ _).trans (hl α hα)
  obtain ⟨N, hN⟩ := exists_hasLevel_movedArc P ρ l (-μ)
  have := isImmersion_loopPointOver_movedArc hH hl' hu (hN _ u)
  obtain ⟨W, hW, hWF⟩ := (loopPointOver (hN _ u)).left.isEmbedding.isInducing.isClosed_iff.1
    (PrimeSpectrum.isClosed_zeroLocus {BorelTorus.arcResidue f (l - μ) u - algebraMap k _ c})
  refine ⟨_, ρ.isClosed_image_loopClosedPoint_mem hH P hW, fun v hv => ?_⟩
  obtain ⟨n, hn⟩ := hd l (fun α hα => (le_max_left _ _).trans (hl α hα)) _
    ⟨⟨_, fun _ => subgroupPoints_vanish P.radical v, by rw [neg_neg]⟩, hv⟩
  obtain ⟨x, hx, -⟩ := hu k n
  obtain ⟨x, rfl⟩ : ∃ φ : affineAlgebra k m ⟶ .of k k, φ.hom = x := ⟨CommAlgCat.ofHom x, rfl⟩
  have hx' := hN (.of k k) (pointsMap k _ (PowerSeries.mapAlgHom x.hom) u)
  obtain ⟨a, ha⟩ := (windowPoint_eq_iff hx' (hN (.of k k) n)).1 (congrArg Over.Hom.left
    (loopPointOver_movedArc_eq (R := .of k k) hH hl' hx hx' (hN (.of k k) n)))
  have h₁ := hn.symm.trans (loopQuotientPoint_ground_eq_iff.2
    ⟨a, eq_inv_mul_iff_mul_eq.2 ha⟩).symm
  rw [finsum_coeff_eq_arcResidue hH hμ hf (l := l - μ) (by rw [sub_add_cancel]; exact h₁),
    ← BorelTorus.map_arcResidue, h₁, ← BorelTorus.pointsMap_movedArc]
  have hb := hasLevel_iff_isBounded.1 ((hN _ u).map x.hom)
  have h₂ : ρ.loopClosedPoint N (pointsMap k H (mapCoeffAlgHom x.hom) (P.movedArc l (-μ) u)) ∈ W ↔
      x.hom (BorelTorus.arcResidue f (l - μ) u) = c := by
    rw [← loopPointOver_closedPoint (hN _ u) x.hom]
    refine (Set.ext_iff.1 hWF _).trans (Set.singleton_subset_iff.trans ?_)
    change x.hom _ ∈ IsLocalRing.maximalIdeal k ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, map_sub, AlgHom.commutes, sub_eq_zero]
    rfl
  rw [← h₂]
  exact ⟨fun ⟨g, ⟨hg, hgW⟩, he⟩ => (ρ.loopClosedPoint_eq_iff_class hH P hg hb).2 he ▸ hgW,
    fun h => ⟨_, ⟨hb, h⟩, rfl⟩⟩

/-- **Residues are not constant on pieces of full dimension** of `S_μ ∩ Gr^ν`, for dominant
`μ ≠ ν`. -/
theorem arcResidue_notMem_range {f : P.simpleRoots → H ⧸ P.radical}
    (hf : ∀ α, f α ∈ P.radicalGrading α.1) (hf₀ : ∀ α, f α ≠ 0) (hμ : P.IsDominant μ)
    (hν : P.IsDominant ν) (hne : μ ≠ ν) [IsDomain R] [Algebra.FiniteType k R]
    {n : Points k (H ⧸ P.radical) (PowerSeries R)} (h : HasLevel ρ N (P.movedArc (l + μ) (-μ) n))
    [IsImmersion (loopPointOver h).left]
    (hx : Set.range (loopPointOver h).left ⊆ ρ.semiInfiniteCell P N μ ∩ ρ.schubertCell P N ν)
    {d : ℕ} (hd : topologicalKrullDim (PrimeSpectrum R) = d) (h2 : (μ + ν) P.twoRho = 2 * d) :
    BorelTorus.arcResidue f l n ∉ Set.range (algebraMap k R) := by
  rintro ⟨c, hc⟩
  have := hH.1
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  -- the closed points of the family, as translates of `t^μ`
  have hψ (y : closedPoints (PrimeSpectrum R)) : ∃ ψ : R →ₐ[k] k,
      PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k) = y := by
    have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y.1).1 y.2
    obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_ker_eq (k := k) y.1.asIdeal
    refine ⟨ψ, PrimeSpectrum.ext (Eq.trans ?_ hψ)⟩
    exact congrArg (Ideal.comap ψ.toRingHom) IsLocalRing.maximalIdeal_eq_bot
  choose ψ hψ using hψ
  let v (y) := (CharacterAction.conjugation P.isNormalised_radical).act (loopCharacter k (-l))
    (pointsMap k _ (ofPowerSeriesAlgHom k k) (pointsMap k _ (PowerSeries.mapAlgHom (ψ y)) n))
  have hv (y) : ∑ᶠ α, (pointHom (v y) (f α)).coeff (-1) = c := by
    change BorelTorus.arcResidue f l _ = _
    rw [← BorelTorus.map_arcResidue, ← hc, AlgHom.commutes]
    rfl
  have hg (y) : pointsMap k H (mapCoeffAlgHom (ψ y)) (P.movedArc (l + μ) (-μ) n) =
      subgroupPoints P.radical (v y) * P.loopPoint μ :=
    (BorelTorus.pointsMap_movedArc (CommAlgCat.ofHom (ψ y)) _ _ n).trans (movedArc_eq _)
  have hb (y) : ρ.IsBounded N (subgroupPoints P.radical (v y) * P.loopPoint μ) :=
    hg y ▸ hasLevel_iff_isBounded.1 (h.map (ψ y))
  have hp (y) : ρ.loopClosedPoint N (subgroupPoints P.radical (v y) * P.loopPoint μ) =
      (loopPointOver h).left y.1 := by
    rw [← hg, ← loopPointOver_closedPoint h]
    exact congrArg (loopPointOver h).left (hψ y)
  have hw (y) : loopQuotientPoint k H (.of k k)
      (subgroupPoints P.radical (v y) * P.loopPoint μ) ∈ P.arcOrbit ν :=
    (ρ.loopClosedPoint_mem_levelPoints hH P (hb y)).1 ((ρ.schubertCell_inter_closedPoints hH P
      hν).subset ⟨(hx ⟨y.1, (hp y).symm⟩).2, ρ.isClosed_loopClosedPoint _⟩)
  -- the closure of these points is a component
  let e (y : closedPoints (PrimeSpectrum R)) : ↥(P.semiInfiniteOrbit μ ∩ P.arcOrbit ν) :=
    ⟨_, ⟨_, fun _ => subgroupPoints_vanish P.radical (v y), rfl⟩, hw y⟩
  have he : IsInducing e := IsInducing.subtypeVal.of_comp_iff.1 (ρ.isInducing_loopQuotientPoint P hH
    ((loopPointOver h).left.isEmbedding.isInducing.comp IsInducing.subtypeVal) hb hp)
  have : IrreducibleSpace (closedPoints (PrimeSpectrum R)) :=
    Subtype.irreducibleSpace (isIrreducible_iff_closure.1 (by
      rw [closure_closedPoints]
      exact IrreducibleSpace.isIrreducible_univ _))
  have hZ := he.closure_range_mem_irreducibleComponents
    (hd.symm.trans_le JacobsonSpace.topologicalKrullDim_closedPoints.ge)
    (topologicalKrullDim_semiInfiniteOrbit_inter_arcOrbit_le hH hν h2)
  -- the residues are constant on this component
  obtain ⟨C, hC, hCc⟩ := exists_isClosed_residue hH ρ (ν := ν) hμ hf c
  have hZC : closure (Set.range e) ⊆ Subtype.val ⁻¹' C := closure_minimal
    (Set.range_subset_iff.2 fun y => (hCc _ (subset_closure (hw y))).2 (hv y))
    (hC.preimage continuous_subtype_val)
  obtain ⟨ι, _, D, b, F, htor, -, -, _, hev, hlpos, -, hrad, hbrd, hpos⟩ := P.exists_cellDatum hH
  choose a ha using fun α => Ideal.Quotient.mk_surjective (f α)
  refine hne (BorelTorus.eq_of_residueCharacter_eq hH hev htor hlpos hrad hpos
    (BorelTorus.isResidueCharacter_finsum hH htor hlpos hrad hbrd.image_support (a := a)
      (fun α => (ha α).symm ▸ hf α) fun α => ?_) hμ hν hZ (c := c) fun u hu hu' => ?_)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ha]
    exact hf₀ α
  · obtain ⟨z, hz, hzu⟩ := hu'
    rw [← SetLike.mem_coe, ← D.setOf_radicalIdeal_eq_loopUnipotent F htor b hlpos, ← hrad] at hu
    obtain ⟨u, rfl⟩ := exists_subgroupPoints_eq P.radical hu
    rw [← (hCc u (subset_closure (hzu ▸ z.2.2))).1 (hzu ▸ hZC hz)]
    exact finsum_congr fun α => by rw [← ha]; rfl

end SatakeTheory

end
