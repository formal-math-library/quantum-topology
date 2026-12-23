/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.FibreDimensionBound
import Canon.Lemmas.LanglandsSatake.CriticalDegree
import Canon.Lemmas.LanglandsStatement.Satake.CellDimension
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.SatakeTheory.PinningPart2.SupportedInjective
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.ChartNonvanishingPoints

/-!
# The lowest class on twisted pairs is seen over every open meeting the orbit of the first factor

Over a lattice of the Schubert variety of `θ` the closed twisted pairs are a copy of that of `μ`.
So off the pairs over an open `U` meeting the orbit of `θ` they have dimension less than
`⟨2ρ, θ + μ⟩`, and a class of degree `q ≤ n - ⟨2ρ, θ + μ⟩` of a holonomic module living on them
that vanishes over `U` is zero.

## Main results

* `SatakeTheory.exists_topologicalKrullDim_closure_pairPoints_sdiff_le`
* `SatakeTheory.ext_pairPoints_eq_zero_of_restrictDModules_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology HopfAlgebra
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  ClassicalLanglands.ProperComparison

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  SheafOfModules.hasExt smooth_ambientPair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ} {θ μ : X →+ ℤ} (hθ : P.IsDominant θ)
  (hμ : P.IsDominant μ) (hbθ : ρ.IsBounded N (P.loopPoint θ))
  (hbμ : ρ.IsBounded M (P.loopPoint μ))

include hG hμ hbθ hbμ in
/-- **Over a lattice of level `N` the closed twisted pairs are no larger than the Schubert variety
of `μ`.** -/
theorem topologicalKrullDim_closure_pairPoints_inter_fibre_le {y : LoopGroup k H k}
    (hy : ρ.IsBounded N y) :
    topologicalKrullDim ↥(closure (pairPoints ρ P (M + N) (M + N) θ μ) ∩
        (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
          {ρ.loopClosedPoint (M + N) y}) ≤
      topologicalKrullDim ↥(ρ.schubertVariety P M μ) := by
  obtain ⟨R, _, _, D, u₀, _, hyu, huhom, ⟨hpq, -⟩, hlocus⟩ :=
    exists_torsorChart_image ρ hG P (M := M) hy
  let u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k := Over.homMk u₀ huhom
  have : IsOpenImmersion u.left := ‹IsOpenImmersion u₀›
  have := isOpenImmersion_chartEmbedding D u
  have := isProper_ambientPair ρ (M + N) (M + N)
  have : IsClosedImmersion (constantGraft D).left := isClosedImmersion_constantGraft D
  have : IsProper (ρ.latticeAmbient M k).hom := ρ.isProper_latticeAmbient M k
  have : IsProper (ρ.latticeAmbient (M + N) k).hom := ρ.isProper_latticeAmbient (M + N) k
  -- the rational point of the chart over `y`
  obtain ⟨z, hz⟩ := hyu
  have : LocallyOfFiniteType (parameterSpace (k := k) R).hom := by
    rw [← Over.w u]
    infer_instance
  have hzc : z ∈ closedPoints (parameterSpace (k := k) R).left := by
    have hs := (ρ.isClosed_loopClosedPoint (N := M + N) y).preimage u.left.continuous
    rwa [← hz, show u₀ z = u.left z from rfl, ← Set.image_singleton,
      u.left.isEmbedding.injective.preimage_image] at hs
  obtain ⟨p, hp⟩ : ∃ p : baseOver k k ⟶ parameterSpace (k := k) R,
      p.left (IsLocalRing.closedPoint k) = z :=
    ⟨Over.homMk (pointOfClosedPoint (parameterSpace (k := k) R).hom z hzc) (by
      refine (pointOfClosedPoint_comp _ z hzc).trans ?_
      simp), pointOfClosedPoint_apply _ z hzc _⟩
  have hpu : p ≫ u = ρ.loopPoint (M + N) y := by
    refine LanglandsSatake.eq_of_closedPoint_eq ?_
    change u.left (p.left (IsLocalRing.closedPoint k)) = _
    rw [hp]
    exact hz
  obtain ⟨y₀, hy₀, hyp, hval⟩ := exists_loop_chartEmbedding ρ hG P D u hpq hlocus p (by
    rw [hpu]
    exact subset_closure ⟨y, hy, rfl⟩)
  -- the copy of the second ambient over it
  let t : ρ.latticeAmbient M k ⟶ parameterSpace (k := k) R :=
    toRationalPoint (ρ.latticeAmbient M k) ≫ p
  let J : ρ.latticeAmbient M k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k :=
    prod.lift t (constantGraft D) ≫ chartEmbedding D u
  have hJ : IsEmbedding J.left := by
    refine (chartEmbedding D u).left.isEmbedding.comp (IsEmbedding.of_comp
      (Scheme.Hom.continuous _) (g := (prod.snd : parameterSpace (k := k) R ⨯
        ρ.latticeAmbient (M + N) k ⟶ _).left) (Scheme.Hom.continuous _) ?_)
    have h : (prod.lift t (constantGraft D)).left ≫
        (prod.snd : parameterSpace (k := k) R ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left =
          (constantGraft D).left := by
      rw [← Over.comp_left, prod.lift_snd]
    have hcomp : ⇑(prod.snd : parameterSpace (k := k) R ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ∘
        ⇑(prod.lift t (constantGraft D)).left = ⇑(constantGraft D).left := funext fun w => by
      rw [← h]
      rfl
    exact hcomp.symm ▸ (constantGraft D).left.isEmbedding
  have : IsProper (J.left ≫ (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).hom) := by
    rw [Over.w J]
    infer_instance
  have : IsProper J.left :=
    IsProper.of_comp J.left (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).hom
  have hW : IsClosed (J.left '' ρ.schubertVariety P M μ) := J.left.isClosedMap _ isClosed_closure
  have hF : IsClosed (closure (pairPoints ρ P (M + N) (M + N) θ μ) ∩
      (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
        {ρ.loopClosedPoint (M + N) y}) :=
    isClosed_closure.inter ((ρ.isClosed_loopClosedPoint y).preimage (Scheme.Hom.continuous _))
  have : JacobsonSpace (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).left :=
    LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).hom
  refine (topologicalKrullDim_mono (hF.isLocallyClosed.subset_of_closedPoints hW.isLocallyClosed
    fun w hw => ?_)).trans
      ((hJ.homeomorphImage (ρ.schubertVariety P M μ)).isHomeomorph.topologicalKrullDim_eq _).ge
  obtain ⟨x, rfl⟩ : ∃ x : baseOver k k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k,
      x.left (IsLocalRing.closedPoint k) = w :=
    ⟨Over.homMk (pointOfClosedPoint _ w hw.2) (by
      refine (pointOfClosedPoint_comp _ w hw.2).trans ?_
      simp), pointOfClosedPoint_apply _ w hw.2 _⟩
  have hfst : x ≫ prod.fst = ρ.loopPoint (M + N) y₀ := by
    rw [← hyp, hpu]
    exact LanglandsSatake.eq_of_closedPoint_eq hw.1.2
  obtain ⟨h, hh, hhμ, hx⟩ :=
    exists_loop_of_mem_closure_pairPoints hG P ρ hμ hbθ hbμ hy₀ hfst hw.1.1
  refine ⟨_, hhμ, ?_⟩
  have e : ρ.loopPoint M h ≫ J = x := by
    have ht : ρ.loopPoint M h ≫ t = p := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ p) (Over.OverMorphism.ext ?_)).trans (Category.id_comp p)
      exact (Over.w (ρ.loopPoint M h)).trans rationalPointObj_hom
    rw [hx, ← hval h hh, ← Category.assoc, prod.comp_lift, ht]
  exact congrArg (fun q : baseOver k k ⟶ _ => q.left (IsLocalRing.closedPoint k)) e

include hG hθ hμ hbθ hbμ in
/-- **Off the pairs over an open meeting the orbit of `θ` the closed twisted pairs are smaller.** -/
theorem exists_topologicalKrullDim_closure_pairPoints_sdiff_le
    {U : Set (ρ.latticeAmbient (M + N) k).left} (hU : IsOpen U)
    (hUθ : (U ∩ ρ.schubertPoints P (M + N) θ).Nonempty) :
    closure (pairPoints ρ P (M + N) (M + N) θ μ) ⊆
        (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' U ∨
      ∃ e : ℕ, (e : ℤ) < (θ + μ) P.twoRho ∧
        topologicalKrullDim ↥(closure (pairPoints ρ P (M + N) (M + N) θ μ) \
          (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' U) ≤
            (e : ℕ) := by
  let f : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ ρ.latticeAmbient (M + N) k :=
    prod.fst
  let K := closure (pairPoints ρ P (M + N) (M + N) θ μ)
  have hb : ρ.IsBounded (M + N) (P.loopPoint θ) := isBounded_mono ρ (Nat.le_add_left N M) hbθ
  have hne : (ρ.schubertPoints P (M + N) θ).Nonempty := ⟨_, P.loopPoint θ, ⟨hb, 1, by simp⟩, rfl⟩
  have hneμ : (ρ.schubertPoints P M μ).Nonempty := ⟨_, P.loopPoint μ, ⟨hbμ, 1, by simp⟩, rfl⟩
  have hsub : K ⊆ f.left ⁻¹' ρ.schubertVariety P (M + N) θ := by
    refine closure_minimal ?_ (isClosed_closure.preimage (Scheme.Hom.continuous _))
    rintro _ ⟨⟨g, h⟩, ⟨hg, -, hgθ, -⟩, rfl⟩
    exact subset_closure ⟨g, ⟨hg, hgθ⟩, (congrArg (fun q : baseOver k k ⟶ _ =>
      q.left (IsLocalRing.closedPoint k))
      (prod.lift_fst (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h)))).symm⟩
  by_cases hS : (ρ.schubertVariety P (M + N) θ \ U).Nonempty
  swap
  · refine Or.inl fun x hx => ?_
    by_contra hxU
    exact hS ⟨_, hsub hx, hxU⟩
  obtain ⟨d₁, hd₁⟩ := exists_nat_twoRho P hG hθ
  obtain ⟨d₂, hd₂⟩ := exists_nat_twoRho P hG hμ
  have hirr : IsIrreducible (ρ.schubertVariety P (M + N) θ) := by
    rw [← ρ.closure_schubertCell hG P hθ]
    exact (ρ.isIrreducible_schubertCell hG P hθ hb).closure
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr isClosed_closure
  have hηU : η ∈ U := by
    obtain ⟨x, hxU, hx⟩ := hUθ
    obtain ⟨z, hzU, hz⟩ :=
      mem_closure_iff.1 (hη.symm ▸ subset_closure hx : x ∈ closure {η}) U hU hxU
    exact (Set.mem_singleton_iff.1 hz) ▸ hzU
  obtain ⟨e₁, he₁, hdim⟩ := LanglandsSatake.exists_topologicalKrullDim_lt (d := d₁) (η := η)
    hη.mem hη.symm.subset (ρ.topologicalKrullDim_schubertVariety_le hG P hθ hne hd₁) hU hηU
    (R := ρ.schubertVariety P (M + N) θ \ U) Set.sdiff_subset Set.disjoint_sdiff_left hS
  refine Or.inr ⟨e₁ + d₂, by rw [AddMonoidHom.add_apply]; omega, ?_⟩
  have := isProper_ambientPair ρ (M + N) (M + N)
  have : IsProper (ρ.latticeAmbient (M + N) k).hom := ρ.isProper_latticeAmbient (M + N) k
  refine topologicalKrullDim_le_add_of_fibres f
    (isClosed_closure.sdiff (hU.preimage (Scheme.Hom.continuous _)))
    (S := ρ.schubertVariety P (M + N) θ \ U) (isClosed_closure.sdiff hU)
    (fun x hx _ => ⟨hsub hx.1, hx.2⟩) hdim fun y hyS hyc => ?_
  obtain ⟨g, ⟨hg, hgθ⟩, rfl⟩ := (ρ.schubertVariety_inter_closedPoints hG P hne).subset ⟨hyS.1, hyc⟩
  refine (topologicalKrullDim_mono (Set.inter_subset_inter_left _ Set.sdiff_subset)).trans
    ((topologicalKrullDim_closure_pairPoints_inter_fibre_le hG P ρ hμ hbθ hbμ
      (isBounded_of_mem_closure_arcOrbit hG P ρ hbθ hgθ)).trans ?_)
  exact ρ.topologicalKrullDim_schubertVariety_le hG P hμ hneμ hd₂

include hG hθ hμ hbθ hbμ in
/-- **A class of the lowest degree on twisted pairs that vanishes over an open meeting the orbit of
`θ` is zero.** -/
theorem ext_pairPoints_eq_zero_of_restrictDModules_eq_zero
    {A : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k))}
    (hA : IsHolonomicDModule A)
    (hA₀ : ∀ x, x ∉ closure (pairPoints ρ P (M + N) (M + N) θ μ) →
      IsZero ((SheafOfModules.stalkAb _ x).obj A))
    {n : ℕ} (hn : closure (pairPoints ρ P (M + N) (M + N) θ μ) ⊆
      dimensionLocus (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) n)
    {U : Set (ρ.latticeAmbient (M + N) k).left} (hU : IsOpen U)
    (hUθ : (U ∩ ρ.schubertPoints P (M + N) θ).Nonempty)
    {V : Over (Spec (CommRingCat.of k))}
    (j : V ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) [IsOpenImmersion j.left]
    (hj : closure (pairPoints ρ P (M + N) (M + N) θ μ) ∩
      (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' U ⊆
        Set.range j.left)
    {q : ℕ} (hq : (q : ℤ) + (θ + μ) P.twoRho ≤ n)
    (v : Ext.{u} (structureModuleOfDim
      (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) n) A q)
    (hv : v.mapExactFunctor (restrictDModules j) = 0) : v = 0 := by
  have := isProper_ambientPair ρ (M + N) (M + N)
  rcases exists_topologicalKrullDim_closure_pairPoints_sdiff_le hG P ρ hθ hμ hbθ hbμ hU hUθ with
    hin | ⟨e, he, hdim⟩
  · have h0 : closure (pairPoints ρ P (M + N) (M + N) θ μ) \ Set.range j.left = ∅ :=
      Set.sdiff_eq_empty.2 fun x hx => hj ⟨hx, hin hx⟩
    have : IsEmpty ↥(closure (pairPoints ρ P (M + N) (M + N) θ μ) \ Set.range j.left) :=
      Set.isEmpty_coe_sort.2 h0
    have : IsEmpty (IrreducibleCloseds
        ↥(closure (pairPoints ρ P (M + N) (M + N) θ μ) \ Set.range j.left)) :=
      ⟨fun c => isEmptyElim c.isIrreducible.nonempty.some⟩
    refine ext_eq_zero_of_restrictDModules_eq_zero j hA isClosed_closure hA₀
      (Set.sdiff_subset.trans hn) (e := 0) ?_ (fun h => by simp [h0] at h) v hv
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le
  · have hsub : closure (pairPoints ρ P (M + N) (M + N) θ μ) \ Set.range j.left ⊆
        closure (pairPoints ρ P (M + N) (M + N) θ μ) \
          (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' U :=
      fun x hx => ⟨hx.1, fun hxU => hx.2 (hj ⟨hx.1, hxU⟩)⟩
    exact ext_eq_zero_of_restrictDModules_eq_zero j hA isClosed_closure hA₀
      (Set.sdiff_subset.trans hn) ((topologicalKrullDim_mono hsub).trans hdim)
      (fun _ => by omega) v hv

end SatakeTheory

end
