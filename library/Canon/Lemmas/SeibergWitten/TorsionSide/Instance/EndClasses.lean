/-
Every end torus of a connected manifold with torus ends carries a class of infinite order.
-/
import Canon.Surface.Torus
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.EndHalfDimension
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Capping
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndPush
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.TubeCoreLoops

/-!
# The classes of the ends

By half lives the rational classes of a manifold with one torus end do not all vanish on it.
Capping the other ends shows that in a connected manifold with torus ends every end torus has a
class of infinite order.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_classMap_torus_ne_zero`: the classes.
-/

open scoped Manifold ContDiff Topology
open Set Topology Module AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

/-- With one end, half lives gives a class of infinite order on its torus. -/
theorem exists_classMap_torus_ne_zero_of_subsingleton (E : TorusManifold)
    [ConnectedSpace E.carrier] [Subsingleton (Fin E.numEnds)] (i : Fin E.numEnds) :
    ∃ c : integralH1 Torus, E.classMap (integralH1.map (E.torus i) c) ≠ 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) E.carrier
  have : PathConnectedSpace E.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let β : C(ℝ × Torus, E.carrier) :=
    ⟨fun p => E.torusEnd i (p.2, -p.1), (E.torusEnd i).continuous.comp (by fun_prop)⟩
  have hflip : IsOpenEmbedding fun p : ℝ × Torus => (p.2, -p.1) :=
    ((Homeomorph.prodComm ℝ Torus).trans
      ((Homeomorph.refl Torus).prodCongr (Homeomorph.neg ℝ))).isOpenEmbedding
  have hβ : IsOpenEmbedding β := (E.isOpenEmbedding_torusEnd i).comp hflip
  have himage : ∀ S : Set ℝ, β '' (S ×ˢ univ) = E.torusEnd i '' {p | -p.2 ∈ S} := fun S => by
    ext x
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩
      exact ⟨(v, -t), by simpa using ht, rfl⟩
    · rintro ⟨⟨v, t⟩, ht, rfl⟩
      exact ⟨(-t, v), ⟨ht, trivial⟩, by simp [β]⟩
  have hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)) := fun a => by
    rw [himage]
    exact E.isClosed_image_torusEnd_of_le i (isClosed_Iic.preimage continuous_snd.neg) (c := -a)
      fun p (hp : -p.2 ≤ a) => by linarith
  have hcpt : IsCompact (End.band β)ᶜ := by
    have : Nonempty (Fin E.numEnds) := ⟨i⟩
    have h : End.band β = ⋃ j, E.torusEnd j '' {p | 0 < p.2} := by
      rw [End.band, himage]
      refine Set.ext fun x => ⟨fun h => mem_iUnion.2 ⟨i, ?_⟩, fun h => ?_⟩
      · simpa using h
      · obtain ⟨j, h⟩ := mem_iUnion.1 h
        obtain rfl := Subsingleton.elim j i
        simpa using h
    rw [h]
    exact E.isCompact_compl
  have hV := Manifold.isOrientation_isLocalCycleAt Surface.torusOrientation (n := 2) (by simp)
    two_ne_zero fun _ => BoundarylessManifold.isInteriorPoint
  have : IsManifold (𝓡 3) 1 E.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hO' := Manifold.isOrientation_isLocalCycleAt E.orientation (n := 2 + 1)
    finrank_euclideanSpace_fin (Nat.succ_ne_zero 2) fun _ => BoundarylessManifold.isInteriorPoint
  have hhalf := End.finrank_le_two_mul_finrank_restrictionClasses (k := 1) hβ hV hO' two_ne_zero
    rfl hclosed hcpt
  rw [(singularCohomologyOneTorusEquiv ℚ ℚ).finrank_eq, finrank_prod, finrank_self] at hhalf
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ : ∃ z ∈ End.restrictionClasses β 1, z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => by
      rw [hbot, finrank_bot] at hhalf
      omega
  -- the class is a homomorphism of the fundamental group, not zero on a loop of the torus
  let T : C(Torus, E.carrier) := End.slice β (-1)
  obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup Torus (1, 1),
      singularCohomologyOneEquivHom ℚ E.carrier ℚ (T (1, 1)) a
        (Additive.ofMul (FundamentalGroup.map T (1, 1) g)) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine ha ((singularCohomologyOneEquivHom ℚ Torus ℚ (1, 1)).map_eq_zero_iff.1
      (AddMonoidHom.ext fun z => ?_))
    rw [singularCohomologyOneEquivHom_map]
    exact hall z.toMul
  refine ⟨Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv (1, 1)
    (Additive.ofMul g), fun h0 => ?_⟩
  have hT : T.Homotopic (E.torus i) := by
    have : T = (E.torusEnd i).comp ⟨fun q => (q, 1), by fun_prop⟩ :=
      ContinuousMap.ext fun q => by simp [T, End.slice, β]
    rw [this]
    exact (ContinuousMap.Homotopic.refl _).comp (homotopic_zeroSection _)
  rw [← integralH1.map_eq_of_homotopic hT, TubeCores.map_loopClass] at h0
  obtain ⟨N, hN, hN0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).1 h0)
  rw [← map_nsmul, ← ofMul_pow, Hurewicz.loopClass_eq_zero_iff] at hN0
  set f := singularCohomologyOneEquivHom ℚ E.carrier ℚ (T (1, 1)) a
  have hcomm : commutator (FundamentalGroup E.carrier (T (1, 1))) ≤
      f.toMultiplicativeRight.ker := Abelianization.commutator_subset_ker _
  have h1 : f (Additive.ofMul (FundamentalGroup.map T (1, 1) g ^ N)) = 0 :=
    congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 (hcomm hN0))
  rw [ofMul_pow, map_nsmul] at h1
  exact hg ((smul_eq_zero.1 h1).resolve_left hN.ne')

/-- **Every end torus carries a class of infinite order.** -/
theorem exists_classMap_torus_ne_zero (E : TorusManifold) [ConnectedSpace E.carrier]
    (i : Fin E.numEnds) : ∃ c : integralH1 Torus, E.classMap (integralH1.map (E.torus i) c) ≠ 0 := by
  suffices h : ∀ (m : ℕ) (E : TorusManifold), ConnectedSpace E.carrier → E.numEnds = m →
      ∀ i : Fin E.numEnds, ∃ c : integralH1 Torus, E.classMap (integralH1.map (E.torus i) c) ≠ 0
    from h _ E inferInstance rfl i
  intro m
  induction m with
  | zero => exact fun E _ hE i => absurd i.isLt (by omega)
  | succ m ih =>
    intro E _ hE i
    by_cases hsub : Subsingleton (Fin E.numEnds)
    · exact E.exists_classMap_torus_ne_zero_of_subsingleton i
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      by_contra h
      push Not at h
      exact hsub ⟨fun a b => (h a).trans (h b).symm⟩
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) E.carrier
    have : PathConnectedSpace E.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨M, T, d, hd⟩ := E.exists_drilling_end j
    have hM : M.numEnds = m := by
      have h := Fintype.card_congr d.endEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at h
      omega
    have : PathConnectedSpace M.carrier := (d.filling (Drilling.refl _)).pathConnectedSpace
    obtain ⟨x, rfl⟩ := d.endEquiv.surjective i
    rcases x with l | k
    · exact absurd (by rw [Subsingleton.elim l 0, hd]) hj
    obtain ⟨c, hc⟩ := ih M inferInstance hM k
    refine ⟨c, fun h0 => hc ?_⟩
    have hmap : d.incl.comp (E.torus (d.endEquiv (Sum.inr k))) = M.torus k :=
      ContinuousMap.ext fun q => d.incl_torusEnd (Sum.inr k) _
    rw [← hmap, integralH1.map_comp_apply, ← mapH_classMap, h0, map_zero]

end SeibergWitten.TorsionSide.TorusManifold

end
