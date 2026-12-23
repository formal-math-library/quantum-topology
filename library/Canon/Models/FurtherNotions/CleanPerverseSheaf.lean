/-
The perverse sheaf of a pair of Lagrangians near a point where they meet cleanly.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CleanStalk
import Canon.Lemmas.FurtherTheory.LagrangianFloer.QuadricSheaf
import Canon.Lemmas.FurtherNotions.PerverseFamilies.Uniqueness
import Canon.Lemmas.FurtherNotions.SimplyConnectedCycles
import Canon.Models.FurtherNotions.SimplyConnectedVanishing

/-!
# The perverse sheaf near clean points

Near a point where two Lagrangians meet cleanly in dimension `l` the function of a chart is a sum of
squares in suitable coordinates.  On a ball its vanishing cycles are those of a quadric, so that the
perverse sheaf is the constant sheaf in degree `-l`.

## Main results

* `FurtherNotions.CleanPerverseSheaf.exists_iso_of_isCleanAt`
-/

open CategoryTheory TopologicalSpace Topology Set TopCat.Sheaf.Microlocal
open FurtherTheory.LagrangianFloer FurtherTheory.LagrangianFloer.Cotangent
open FarTopology.SkeinFloer (PairData IsCleanAt rankOneSheaf singlePlus)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CleanPerverseSheaf

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard graphChartedSpace graph_isManifold

/-- The restriction of an open embedding to the inverse image of a part is an open embedding. -/
theorem isOpenEmbedding_restrictMap {W B : Type} [TopologicalSpace W] [TopologicalSpace B]
    {G : C(W, B)} (hG : IsOpenEmbedding G) {S : Set W} {T : Set B} (h : S = G ⁻¹' T) :
    IsOpenEmbedding (restrictMap G h.subset) := by
  subst h
  exact hG.restrictPreimage T

section Family

variable {k : Type} [CommRing k] {n d : ℕ} {L : LagrangianPair n} (F : LZeroChartFamily L d)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Type} [TopologicalSpace W]
  [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ω W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
  {f' : C^ω⟮𝓘(ℂ, E), W; 𝓘(ℂ), ℂ⟯} {X' : Set W} (hX' : ∀ x ∈ X', f' x = 0) {X : TopCat.{0}}
  {j : X → L.ambient} {hj : IsIntersection L j} {K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}

/-- The complex with the vanishing cycles of a family, on a simply connected open subset of the
base. -/
theorem nonempty_iso (θ : InverseImageIso k (F.toIntersection hj) K (F.vanishingCycles k))
    (G : C(W, F.base)) (hG : IsOpenEmbedding G)
    (hf : ∀ w, f' w = F.potentialMap (G w)) (h : MapsTo G X' F.critical) :
    Nonempty (InverseImageIso k (restrictMap G h ≫ F.toIntersection hj) K
      ((vanishingCycles k f' (isDoubleCovering_fst W) hX')⟦(n : ℤ) - 1⟧)) := by
  obtain ⟨q, hq⟩ := SimplyConnectedVanishing.exists_quasiIso (k := k) F.isDoubleCovering
    F.potentialMap_eq_zero hX' G hG hf h
  let r : inverseImage k (restrictMap G h) (F.vanishingCycles k) ⟶
      (vanishingCycles k f' (isDoubleCovering_fst W) hX')⟦(n : ℤ) - 1⟧ := inverseImageShift q _
  have : IsIso (DerivedCategory.Q.map r) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_inverseImageShift q _)
  exact (θ.exists_isCompatible _ rfl r).nonempty

end Family

section Quadric

variable (k : Type) [Field k] (l m : ℕ) (U : Opens (Coord (l + m)))

/-- The quadric on an open set. -/
def quadricMap : C^ω⟮𝓘(ℂ, Coord (l + m)), U; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun q => quadric l m q, fun q => ((quadricOn l m U).2 q.1 q.2).contDiffAt.contMDiffAt.comp q
    contMDiff_subtype_val.contMDiffAt⟩

/-- Its critical points. -/
def quadricCritical : Set U :=
  {q | ∀ i, q.1 (Fin.natAdd l i) = 0}

theorem quadricMap_eq_zero : ∀ q ∈ quadricCritical l m U, quadricMap l m U q = 0 := fun q hq => by
  show ∑ i, q.1 (Fin.natAdd l i) ^ 2 = 0
  simp [hq _]

variable [Nonempty U]

/-- The zero section and the graph of the differential of the quadric, over the open set. -/
abbrev quadricPair : LagrangianPair (l + m) :=
  pair (quadricOn l m U)
    (rootOn (zeroOn U) (w := fun _ => 1) continuousOn_const fun _ _ => one_ne_zero)
    (rootOn (quadricOn l m U) (w := fun _ => 1) continuousOn_const fun _ _ => one_ne_zero)

/-- The chart of the cotangent bundle of the open set. -/
abbrev quadricChart : LZeroChart (quadricPair l m U) :=
  chart (quadricOn l m U) _ _

theorem isPerverseSheafOfPair_quadricPair
    (hj : IsIntersection (X := (quadricPair l m U).intersection) (quadricPair l m U) Subtype.val) :
    IsPerverseSheafOfPair k (X := (quadricPair l m U).intersection) hj
      (singlePlus (-(l : ℤ)) (rankOneSheaf k _)) := by
  have h0 : ∀ q ∈ U, (1 : ℂ) ≠ 0 := fun _ _ => one_ne_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (((-2 : ℂ) ^ m)⁻¹) two_pos
  exact (isPerverseSheafOfPair_iff_of_root k (fun q _ => differential_quadric q)
    continuousOn_const h0 continuousOn_const (fun _ _ => (congrArg (· * _) hr).trans
      (inv_mul_cancel₀ (pow_ne_zero m (by simp)))) (isEmbeddedPair_rootOn _ continuousOn_const h0)
        hj (quadricChart l m U) (fun x => (LZeroChart.mem_source_iff _).2 ⟨x.2.1.1, .of_forall
          fun q => quadric_eq_zero q⟩) _).2 ⟨Iso.refl _⟩

/-- Its vanishing cycles on a ball are the constant sheaf. -/
theorem nonempty_quadric_iso (hU : Convex ℝ (U : Set (Coord (l + m)))) {n d : ℕ} (hn : l + m = n)
    (hd : l = d) : Nonempty (DerivedCategory.Q.obj ((vanishingCycles k (quadricMap l m U)
      (isDoubleCovering_fst U) (quadricMap_eq_zero l m U))⟦(n : ℤ) - 1⟧) ≅
        (DerivedCategory.singleFunctor _ (-(d : ℤ))).obj
          (rankOneSheaf k (TopCat.of (quadricCritical l m U)))) := by
  subst hn hd
  have : ContractibleSpace U := hU.contractibleSpace (Set.nonempty_coe_sort.1 ‹_›)
  have : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  let F := (quadricChart l m U).toFamily
  let g := (Homeomorph.uniqueProd (Coord 0) (Coord (l + m))).symm
  let G : C(U, F.base) := ⟨fun q => ⟨g q, q.2, .of_forall fun q => quadric_eq_zero q⟩, by fun_prop⟩
  have hG : IsOpenEmbedding G :=
    .of_comp G F.base.isOpenEmbedding' (g.isOpenEmbedding.comp U.isOpenEmbedding')
  have h : MapsTo G (quadricCritical l m U) F.critical := fun q hq =>
    (differential_quadric q.1).trans (quadricDeriv_eq_zero_iff.2 hq)
  have hj : IsIntersection (X := (quadricPair l m U).intersection) (quadricPair l m U)
    Subtype.val := ⟨.subtypeVal, Subtype.range_coe⟩
  exact (isPerverseSheafOfPair_quadricPair k l m U hj).2.elim fun θ _ =>
    (nonempty_iso F (quadricMap_eq_zero l m U) (θ F) G hG (fun _ => rfl) h).map2
      (fun e e' => e.symm ≪≫ DerivedCategory.Q.mapIso e')
      (SimplyConnectedCycles.nonempty_inverseImage_single_iso k
        (restrictMap G h ≫ F.toIntersection hj) (-(l : ℤ)))

end Quadric

section Clean

variable {k : Type} [Field k] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {L : PairData V} {A : LagrangianPair L.halfDim} {ι : A.ambient → V}
  {s₀ : ∀ x, A.fst.spin.fibre x} {s₁ : ∀ x, A.snd.spin.fibre x}
  (H : IsEmbeddedPair (L := L) ι s₀ s₁) {X : TopCat.{0}} {j : X → A.ambient}
  {hj : IsIntersection A j} {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}
  (hK : IsPerverseSheafOfPair k hj K) {x : X} {l : ℕ} (hx : IsCleanAt L l (ι (j x)))
include H hK hx

/-- **The perverse sheaf near a point where the Lagrangians meet cleanly in dimension `l`** is the
constant sheaf in degree `-l`. -/
theorem exists_iso_of_isCleanAt :
    ∃ (W : TopCat.{0}) (i : W ⟶ X), IsOpenEmbedding i ∧ x ∈ range i ∧
      Nonempty (DerivedCategory.Q.obj (inverseImage k i K.obj) ≅
        (DerivedCategory.singleFunctor _ (-(l : ℤ))).obj (rankOneSheaf k W)) := by
  obtain ⟨c, hc⟩ := hK.1 x
  obtain ⟨z, rfl⟩ := c.exists_toIntersection_eq hj hc
  let F := c.toFamily
  have hz : ι (j (F.toIntersection hj z)) = (F.toChartFamily H).map (z.1.1.1, z.1.1.2, 0) :=
    congrArg ι (F.apply_toIntersection hj z)
  obtain ⟨m, e, hm, h0, h0z, ht, -, -, he, -⟩ := (F.toChartFamily H).exists_morseSubmersion hx
    (z := z.1.1) z.1.2 ((F.coordGradient_eq z.1.2).trans z.2) hz.symm
  let g := (Fin.appendHomeomorph (X := ℂ) (0 + l) m).symm
  obtain ⟨r, hr, hre⟩ := Metric.isOpen_iff.1 (e.open_source.preimage g.continuous) 0 h0
  let U : Opens (Coord (0 + l + m)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hU : Convex ℝ (U : Set (Coord (0 + l + m))) := convex_ball 0 r
  have hU0 : Nonempty U := ⟨0, Metric.mem_ball_self hr⟩
  have : ContractibleSpace U := hU.contractibleSpace ⟨0, Metric.mem_ball_self hr⟩
  have : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  let b := (U.openPartialHomeomorphSubtypeCoe hU0).trans (g.toOpenPartialHomeomorph.trans e)
  have hb : b.source = univ := eq_univ_of_forall fun q => ⟨trivial, trivial, hre q.2⟩
  have hG : IsOpenEmbedding b := b.isOpenEmbedding hb
  let G : C(U, F.base) :=
    ⟨fun q => ⟨b q, ht (e.map_source (hre q.2))⟩, hG.continuous.subtype_mk _⟩
  have hG' : IsOpenEmbedding G := .of_comp G F.base.isOpenEmbedding' hG
  have hq (q : U) := he (g q) (hre q.2)
  have h : quadricCritical (0 + l) m U = G ⁻¹' F.critical := Set.ext fun q =>
    funext_iff.symm.trans ((hq q).2.symm.trans (F.coordGradient_eq (G q).2 ▸ .rfl))
  exact ⟨_, restrictMap G h.subset ≫ F.toIntersection hj,
    (PerverseFamilies.isOpenEmbedding_toIntersection hj c).comp (isOpenEmbedding_restrictMap hG' h),
    ⟨⟨⟨0, Metric.mem_ball_self hr⟩, fun _ => rfl⟩, congrArg (F.toIntersection hj)
      (Subtype.ext (Subtype.ext h0z))⟩,
    hK.2.elim fun θ _ => (nonempty_iso F (quadricMap_eq_zero (0 + l) m U) (θ F) G hG'
      (fun q => (hq q).1.symm) h.subset).map2 (fun e' e => e' ≪≫ e)
        (nonempty_quadric_iso k (0 + l) m U hU (by rw [zero_add, hm]) (zero_add l))⟩

end Clean

end FurtherNotions.CleanPerverseSheaf

end
