/-
Complements of the cores of tubes in a space without first and second homology.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CentralLiftingGenerators
import Canon.Lemmas.FundamentalGroup.StallingsTheorem
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.GroupTheory.MilnorCongruence.Quotient
import Canon.Lemmas.SingularHomology.ComplementPeripheralSpan
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.TubeCoreLoops
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Complements of cores of tubes

Let `e i : Circle × ℝ × ℂ → X` be finitely many disjoint open embeddings with closed cores
`e i '' {w = 0}`, in a connected space without first and second homology. Around each core there
is a torus `(z, w) ↦ e i (z, 0, w)` in the complement of all cores.

## Main results

* `TubeCores.isPathConnected_compl`: the complement is path connected.
* `TubeCores.bijective_abelianization`: if the longitudes of the tori lie in the span of the
  meridians, then the meridians freely generate the abelianised fundamental group.
* `TubeCores.hasTorusLifting`: the tori control the lifting to central extensions.

For the cylinders of a concordance this is the homological input of the concordance invariance
of Milnor's invariants.
-/

open CategoryTheory AlgebraicTopology Set Topology
open scoped unitInterval

namespace TubeCores

/-- Two loops with the same homology class differ by a product of commutators. -/
theorem abelianization_of_eq_of_loopClass_eq {Y : Type} [TopologicalSpace Y]
    [PathConnectedSpace Y] (y : Y) (γ γ' : FundamentalGroup Y y)
    (h : Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y
        (Additive.ofMul γ) =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y
        (Additive.ofMul γ')) :
    Abelianization.of γ = Abelianization.of γ' :=
  (Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y γ γ').1 h

/-- The homology class of a loop is unchanged by transport along a path. -/
theorem loopClass_transport {Y : Type} [TopologicalSpace Y] {y y' : Y} (p : Path y y')
    (γ : FundamentalGroup Y y) :
    Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y'
        (Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ)) =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y
        (Additive.ofMul γ) :=
  Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv p (Additive.ofMul γ)

variable {X : Type} [TopologicalSpace X] {m : ℕ} {e : Fin m → Circle × ℝ × ℂ → X}

/-- The complement of the cores of the tubes. -/
def compl (e : Fin m → Circle × ℝ × ℂ → X) : Set X :=
  (⋃ i, e i '' {p | p.2.2 = 0})ᶜ

/-- A point of a tube is off the cores exactly when its disc coordinate is not zero. -/
theorem apply_mem_compl_iff (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise (Function.onFun Disjoint fun i => range (e i))) {i : Fin m}
    {p : Circle × ℝ × ℂ} : e i p ∈ compl e ↔ p.2.2 ≠ 0 := by
  refine ⟨fun h hp => h (mem_iUnion.2 ⟨i, p, hp, rfl⟩), fun hp h => ?_⟩
  obtain ⟨k, q, hq, hqp⟩ := mem_iUnion.1 h
  by_cases hki : k = i
  · subst hki
    exact hp ((he k).injective hqp ▸ hq)
  · exact Set.disjoint_left.1 (hd hki) ⟨q, rfl⟩ ⟨p, hqp.symm⟩

/-- The torus around a core. -/
noncomputable def torus (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise (Function.onFun Disjoint fun i => range (e i))) (i : Fin m) :
    C(Circle × Circle, ↥(compl e)) :=
  ⟨fun p => ⟨e i (p.1, 0, p.2), (apply_mem_compl_iff he hd).2 (Circle.coe_ne_zero p.2)⟩,
    ((he i).continuous.comp (by fun_prop)).subtype_mk _⟩

variable (he : ∀ i, IsOpenEmbedding (e i))
  (hd : Pairwise (Function.onFun Disjoint fun i => range (e i)))
  (hK : ∀ i, IsClosed (e i '' {p | p.2.2 = 0}))

include hK in
/-- The complement is open. -/
theorem isOpen_compl : IsOpen (compl e) :=
  (isClosed_iUnion_of_finite hK).isOpen_compl

include he hd hK in
/-- The complement of the cores is path connected. -/
theorem isPathConnected_compl [PathConnectedSpace X] [LocallyPathConnectedSpace X] :
    IsPathConnected (compl e) := by
  classical
  have hne : (compl e).Nonempty := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      exact ⟨Classical.arbitrary X, by simp [compl]⟩
    · exact ⟨e ⟨0, hm⟩ (1, 0, 1), (apply_mem_compl_iff he hd).2 one_ne_zero⟩
  obtain ⟨x, hx⟩ := hne
  let A := pathComponentIn (compl e) x
  have hAo : IsOpen A := (isOpen_compl hK).pathComponentIn x
  have hBo : IsOpen (compl e \ A) := by
    refine isOpen_iff_mem_nhds.2 fun y hy => Filter.mem_of_superset
      (((isOpen_compl hK).pathComponentIn y).mem_nhds (mem_pathComponentIn_self hy.1))
      fun z hz => ⟨pathComponentIn_subset hz, fun hzA => hy.2 ?_⟩
    exact JoinedIn.trans (show JoinedIn (compl e) x z from hzA)
      (show JoinedIn (compl e) y z from hz).symm
  -- the punctured tubes are path connected
  have hpun : ∀ i, IsPathConnected (e i '' {p | p.2.2 ≠ 0}) := by
    intro i
    have hc : IsPathConnected ({(0 : ℂ)}ᶜ : Set ℂ) :=
      isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0
    have := isPathConnected_iff_pathConnectedSpace.1 hc
    have h : e i '' {p | p.2.2 ≠ 0} =
        range fun p : Circle × ℝ × ↥({(0 : ℂ)}ᶜ : Set ℂ) => e i (p.1, p.2.1, p.2.2) := by
      ext y
      constructor
      · rintro ⟨⟨z, u, w⟩, hw, rfl⟩
        exact ⟨(z, u, ⟨w, hw⟩), rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨_, p.2.2.2, rfl⟩
    rw [h]
    exact isPathConnected_range ((he i).continuous.comp (by fun_prop))
  have hside : ∀ i p, e i p ∈ A → e i '' {p | p.2.2 ≠ 0} ⊆ A := by
    intro i p hp
    have hp0 : p.2.2 ≠ 0 := (apply_mem_compl_iff he hd).1 (pathComponentIn_subset hp)
    rintro _ hq
    exact JoinedIn.trans (show JoinedIn (compl e) x (e i p) from hp)
      (((hpun i).joinedIn _ ⟨p, hp0, rfl⟩ _ hq).mono (by
        rintro _ ⟨q, hq, rfl⟩
        exact (apply_mem_compl_iff he hd).2 hq))
  let P := A ∪ ⋃ i ∈ {i | e i '' {p | p.2.2 ≠ 0} ⊆ A}, range (e i)
  let Q := (compl e \ A) ∪ ⋃ i ∈ {i | ¬ e i '' {p | p.2.2 ≠ 0} ⊆ A}, range (e i)
  have hQ : Q = ∅ := by
    by_contra hQ
    obtain ⟨y, hy, hy'⟩ : (P ∩ Q).Nonempty := by
      have := isPreconnected_univ (α := X) P Q
        (hAo.union (isOpen_biUnion fun i _ => (he i).isOpen_range))
        (hBo.union (isOpen_biUnion fun i _ => (he i).isOpen_range)) ?_
        ⟨x, trivial, Or.inl (mem_pathComponentIn_self hx)⟩
        (by simpa [univ_inter] using nonempty_iff_ne_empty.2 hQ)
      · simpa [univ_inter] using this
      · intro y _
        by_cases hyK : y ∈ compl e
        · by_cases hyA : y ∈ A
          · exact Or.inl (Or.inl hyA)
          · exact Or.inr (Or.inl ⟨hyK, hyA⟩)
        · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 (notMem_compl_iff.1 hyK)
          by_cases hi : e i '' {p | p.2.2 ≠ 0} ⊆ A
          · exact Or.inl (Or.inr (mem_biUnion (show i ∈ {i | _} from hi) ⟨q, rfl⟩))
          · exact Or.inr (Or.inr (mem_biUnion (show i ∈ {i | _} from hi) ⟨q, rfl⟩))
    rcases hy' with ⟨hyK, hyA⟩ | hy'
    · rcases hy with hy | hy
      · exact hyA hy
      · obtain ⟨i, hi, q, rfl⟩ := mem_iUnion₂.1 hy
        exact hyA (hi ⟨q, (apply_mem_compl_iff he hd).1 hyK, rfl⟩)
    · obtain ⟨i, hi, q, rfl⟩ := mem_iUnion₂.1 hy'
      rcases hy with hy | hy
      · exact hi (hside i q hy)
      · obtain ⟨k, hk, q', hq'⟩ := mem_iUnion₂.1 hy
        have hki : k = i := by
          by_contra hki
          exact Set.disjoint_left.1 (hd hki) ⟨q', rfl⟩ ⟨q, hq'.symm⟩
        exact hi (hki ▸ hk)
  have hA : A = compl e := pathComponentIn_subset.antisymm fun y hy => by
    by_contra hyA
    exact (Set.eq_empty_iff_forall_notMem.1 hQ) y (Or.inl ⟨hy, hyA⟩)
  exact hA ▸ isPathConnected_pathComponentIn hx

include he hd hK in
/-- In a degree in which the space has no homology, the tori generate the homology of the
complement. -/
theorem iSup_range_torus_eq_top (k : ℕ)
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))] :
    ⨆ i, LinearMap.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (torus he hd i))).hom = ⊤ := by
  have hsub : ∀ i, range (e i) \ e i '' {p | p.2.2 = 0} ⊆ compl e := by
    rintro i _ ⟨⟨p, rfl⟩, hp⟩
    exact (apply_mem_compl_iff he hd).2 fun h => hp ⟨p, h, rfl⟩
  have key := SingularHomology.iSup_range_subspaceHomologyIncl_sdiff_eq_top
    (fun i => e i '' {p | p.2.2 = 0}) (fun i => range (e i)) hK (fun i => (he i).isOpen_range)
    (fun i => image_subset_range _ _) hd hsub k
  refine eq_top_iff.2 (key.ge.trans (iSup_mono fun i => ?_))
  let c : C(↥(range (e i) \ e i '' {p | p.2.2 = 0}), Circle × ℝ × ℂ) :=
    ⟨fun y => (he i).isEmbedding.toHomeomorph.symm ⟨y.1, y.2.1⟩,
      (he i).isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩
  have hc : ∀ y, e i (c y) = y.1 := fun y =>
    congrArg Subtype.val ((he i).isEmbedding.toHomeomorph.apply_symm_apply _)
  have hc0 : ∀ y, (c y).2.2 ≠ 0 := fun y h => y.2.2 ⟨c y, h, hc y⟩
  let r : C(↥(range (e i) \ e i '' {p | p.2.2 = 0}), Circle × Circle) :=
    ⟨fun y => ((c y).1, ⟨(c y).2.2 / (‖(c y).2.2‖ : ℂ),
        mem_sphere_zero_iff_norm.2 (by simp [norm_ne_zero_iff.2 (hc0 y)])⟩),
      Continuous.prodMk (by fun_prop) ((Continuous.div (by fun_prop) (by fun_prop) fun y => by
        simpa using hc0 y).subtype_mk _)⟩
  let rad : I × ↥(range (e i) \ e i '' {p | p.2.2 = 0}) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) + q.1 * ‖(c q.2).2.2‖⁻¹
  have hrad : ∀ q, 0 < rad q := fun q => by
    have := inv_pos.2 (norm_pos_iff.2 (hc0 q.2))
    rcases q.1.2.2.lt_or_eq with ht | ht
    · simp only [rad]
      nlinarith [q.1.2.1]
    · simp only [rad]
      rw [ht]
      linarith
  let P : C(I × ↥(range (e i) \ e i '' {p | p.2.2 = 0}), Circle × ℝ × ℂ) :=
    ⟨fun q => ((c q.2).1, (1 - (q.1 : ℝ)) * (c q.2).2.1, rad q • (c q.2).2.2),
      Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) (Continuous.smul
        ((show Continuous fun q : I × ↥(range (e i) \ e i '' {p | p.2.2 = 0}) =>
            1 - (q.1 : ℝ) by fun_prop).add
          ((show Continuous fun q : I × ↥(range (e i) \ e i '' {p | p.2.2 = 0}) =>
            (q.1 : ℝ) by fun_prop).mul ((show Continuous fun q : I ×
              ↥(range (e i) \ e i '' {p | p.2.2 = 0}) => ‖(c q.2).2.2‖ by fun_prop).inv₀
                fun q => norm_ne_zero_iff.2 (hc0 q.2)))) (by fun_prop)))⟩
  have hP : ∀ q, e i (P q) ∈ compl e := fun q =>
    (apply_mem_compl_iff he hd).2 (smul_ne_zero (hrad q).ne' (hc0 q.2))
  have hhom : (restrictPair (ContinuousMap.id X) (hsub i)).Homotopic
      ((torus he hd i).comp r) := by
    refine ⟨⟨⟨fun q => ⟨e i (P q), hP q⟩,
      ((he i).continuous.comp P.continuous).subtype_mk _⟩, fun y => Subtype.ext ?_,
      fun y => Subtype.ext ?_⟩⟩
    · change e i (P (0, y)) = y.1
      rw [show P (0, y) = c y by simp [P, rad]]
      exact hc y
    · change e i (P (1, y)) = e i ((r y).1, 0, (r y).2)
      congr 1
      simp [P, rad, r, div_eq_inv_mul]
  have hmap : SingularHomology.subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) (hsub i) k =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((torus he hd i).comp r))).hom :=
    congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_eq_of_homotopic
      (ModuleCat.of ℤ (ULift.{0} ℤ)) k
      (f := TopCat.ofHom (restrictPair (ContinuousMap.id X) (hsub i)))
      (g := TopCat.ofHom ((torus he hd i).comp r)) hhom)
  refine le_of_eq_of_le (congrArg LinearMap.range hmap) ?_
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

/-- A loop around the core of a tube is null-homotopic in every target of the whole tube. -/
theorem map_torus_meridian_eq_one {Y : Type} [TopologicalSpace Y] (E : C(Circle × ℝ × ℂ, Y))
    (a : Multiplicative ℤ) :
    FundamentalGroup.map
      (E.comp (FundamentalGroup.torusToCircleProd ⟨fun w => ((0 : ℝ), (w : ℂ)), by fun_prop⟩))
      (1, 1) ((FundamentalGroup.torusEquiv 1 1).symm (1, a)) = 1 := by
  set w₀ : C(Circle, ℝ × ℂ) := ⟨fun w => ((0 : ℝ), (w : ℂ)), by fun_prop⟩
  rw [FundamentalGroup.map_comp_apply]
  refine (congrArg (FundamentalGroup.map E _) ?_).trans (map_one _)
  apply (FundamentalGroup.circleProdEquiv (1 : Circle) (w₀ 1)).injective
  rw [FundamentalGroup.circleProdEquiv_map_torusToCircleProd, MulEquiv.apply_symm_apply]
  exact (map_one _).symm

include hK in
/-- A meridian has infinite order in the homology of the complement of its core. -/
theorem eq_zero_of_loopClass_meridian
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))] (i : Fin m) (n : ℤ)
    (j : C(↥(compl e), ↥(e i '' {p | p.2.2 = 0})ᶜ)) (hj : ∀ y, (j y).1 = y.1)
    (hn : Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (j (torus he hd i (1, 1)))
      (Additive.ofMul (FundamentalGroup.map (j.comp (torus he hd i)) (1, 1)
        ((FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd n)))) = 0) : n = 0 := by
  revert hn hj j
  set K := e i '' {p | p.2.2 = 0} with hKi
  intro j hj hn
  let M := ModuleCat.of ℤ (ULift.{0} ℤ)
  let ψ := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)
  set V := range (e i) with hV
  have hKV : K ⊆ V := image_subset_range _ _
  have hsq : SingularHomology.IsCoverSquare (V \ K) Kᶜ V univ :=
    ⟨isOpen_compl_iff.2 (hK i), (he i).isOpen_range, by rw [inter_comm]; rfl,
      eq_univ_of_forall fun y => (em (y ∈ K)).elim (fun h => Or.inr (hKV h)) Or.inl⟩
  let t : C(Circle × Circle, ↥(V \ K)) :=
    ⟨fun p => ⟨e i (p.1, 0, p.2), ⟨_, rfl⟩, fun h => by
        obtain ⟨q, hq, hqp⟩ := h
        rw [(he i).injective hqp] at hq
        exact Circle.coe_ne_zero p.2 hq⟩,
      ((he i).continuous.comp (by fun_prop)).subtype_mk _⟩
  let g := (FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd n)
  let c : SingularHomology.integralH1 (Circle × Circle) :=
    Hurewicz.loopClass (A₀ := M) ψ ((1, 1) : Circle × Circle) (Additive.ofMul g)
  let z : SingularHomology.subspaceHomology M (V \ K) 1 := SingularHomology.integralH1.map t c
  -- an image of the class is the class of the image of the loop
  have hnat : ∀ {S : Set X} (h : V \ K ⊆ S),
      SingularHomology.subspaceHomologyIncl M h 1 z =
        Hurewicz.loopClass (A₀ := M) ψ (((restrictPair (ContinuousMap.id X) h).comp t) (1, 1))
          (Additive.ofMul (FundamentalGroup.map ((restrictPair (ContinuousMap.id X) h).comp t)
            (1, 1) g)) := fun h =>
    (SingularHomology.integralH1.map_comp_apply (restrictPair (ContinuousMap.id X) h) t c).symm.trans
      (map_loopClass _ _ g)
  have hA : SingularHomology.subspaceHomologyIncl M hsq.subset_left 1 z = 0 := by
    have h3 : (restrictPair (ContinuousMap.id X) hsq.subset_left).comp t =
        j.comp (torus he hd i) := ContinuousMap.ext fun p =>
        Subtype.ext (hj (torus he hd i p)).symm
    rw [hnat, h3]
    exact hn
  have hB : SingularHomology.subspaceHomologyIncl M hsq.subset_right 1 z = 0 := by
    let E : C(Circle × ℝ × ℂ, ↥V) :=
      ⟨fun p => ⟨e i p, ⟨p, rfl⟩⟩, (he i).continuous.subtype_mk _⟩
    have h3 : (restrictPair (ContinuousMap.id X) hsq.subset_right).comp t =
        E.comp (FundamentalGroup.torusToCircleProd ⟨fun w => ((0 : ℝ), (w : ℂ)), by fun_prop⟩) :=
      rfl
    rw [hnat, h3, map_torus_meridian_eq_one, ofMul_one, map_zero]
  obtain ⟨y, hy⟩ := (hsq.exists_bd_eq_iff M 1 z).2 ⟨hA, hB⟩
  have : Subsingleton (SingularHomology.subspaceHomology M (univ : Set X) 2) :=
    (SingularHomology.univHomologyEquiv M 2).toEquiv.subsingleton
  rw [Subsingleton.elim y 0, map_zero] at hy
  -- the punctured tube retracts onto the torus
  let d : C(↥(V \ K), Circle × ℝ × ℂ) :=
    ⟨fun y => (he i).isEmbedding.toHomeomorph.symm ⟨y.1, y.2.1⟩,
      (he i).isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩
  have hd0 : ∀ y, (d y).2.2 ≠ 0 := fun y h => y.2.2 ⟨d y, h,
    congrArg Subtype.val ((he i).isEmbedding.toHomeomorph.apply_symm_apply _)⟩
  let r : C(↥(V \ K), Circle × Circle) :=
    ⟨fun y => ((d y).1, ⟨(d y).2.2 / (‖(d y).2.2‖ : ℂ),
        mem_sphere_zero_iff_norm.2 (by simp [norm_ne_zero_iff.2 (hd0 y)])⟩),
      Continuous.prodMk (by fun_prop) ((Continuous.div (by fun_prop) (by fun_prop) fun y => by
        simpa using hd0 y).subtype_mk _)⟩
  have hrt : r.comp t = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun p => ?_
    have hdt : d (t p) = (p.1, 0, (p.2 : ℂ)) :=
      (he i).injective (congrArg Subtype.val
        ((he i).isEmbedding.toHomeomorph.apply_symm_apply _))
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [r, hdt]
    · simp [r, hdt, Circle.norm_coe]
  have hc : c = 0 := by
    have h1 : SingularHomology.integralH1.map r (SingularHomology.integralH1.map t c) = c := by
      rw [← SingularHomology.integralH1.map_comp_apply, hrt, SingularHomology.integralH1.map_id,
        LinearMap.id_apply]
    rw [← h1]
    exact (congrArg (SingularHomology.integralH1.map r) hy.symm).trans (map_zero _)
  have hg : Abelianization.of g = Abelianization.of 1 :=
    abelianization_of_eq_of_loopClass_eq _ g 1 (hc.trans (by rw [ofMul_one, map_zero]))
  have h := congrArg (Abelianization.lift (FundamentalGroup.torusEquiv 1 1).toMonoidHom) hg
  simp only [Abelianization.lift_apply_of, map_one] at h
  simpa [g] using congrArg (fun p => p.2.toAdd) h

section Group

variable {x : ↥(compl e)} (δ : ∀ i, Path (torus he hd i (1, 1)) x)
  {mer lon : Fin m → FundamentalGroup ↥(compl e) x}
  (hmer : ∀ i, FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i)
    (FundamentalGroup.map (torus he hd i) (1, 1)
      ((FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1))) = mer i)
  (hlon : ∀ i, FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i)
    (FundamentalGroup.map (torus he hd i) (1, 1)
      ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))) = lon i)

include he hd hK δ hmer hlon in
/-- The abelianised group is spanned by the meridians and longitudes of the tori. -/
theorem surjective_abelianization [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))]
    (hspan : ∀ i, lon i ∈ (FreeGroup.lift fun i => (mer i)⁻¹).range ⊔
      commutator (FundamentalGroup ↥(compl e) x)) :
    Function.Surjective (Abelianization.map (FreeGroup.lift fun i => (mer i)⁻¹)) := by
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl he hd hK)
  set f := FreeGroup.lift fun i => (mer i)⁻¹ with hf
  set S := f.range ⊔ commutator (FundamentalGroup ↥(compl e) x) with hS
  let ψ := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)
  let N := S.toAddSubgroup.map (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ψ x)
  have htor : ∀ i (γ : FundamentalGroup (Circle × Circle) (1, 1)),
      FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i)
        (FundamentalGroup.map (torus he hd i) (1, 1) γ) ∈ S := by
    intro i γ
    let Φ := ((FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i)).toMonoidHom.comp
      (FundamentalGroup.map (torus he hd i) (1, 1))).comp
        (FundamentalGroup.torusEquiv 1 1).symm.toMonoidHom
    have h1 : Φ (Multiplicative.ofAdd 1, 1) ∈ S := (hlon i).symm ▸ hspan i
    have h2 : Φ (1, Multiplicative.ofAdd 1) ∈ S := by
      refine Subgroup.mem_sup_left ?_
      refine ⟨(FreeGroup.of i)⁻¹, ?_⟩
      rw [map_inv, hf, FreeGroup.lift_apply_of, inv_inv]
      exact (hmer i).symm
    have h : ∀ ab, Φ ab ∈ S := by
      intro ab
      rw [show ab = (Multiplicative.ofAdd 1, 1) ^ ab.1.toAdd *
        (1, Multiplicative.ofAdd 1) ^ ab.2.toAdd by
          ext <;> simp [← ofAdd_zsmul], map_mul, map_zpow, map_zpow]
      exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)
    simpa [Φ] using h (FundamentalGroup.torusEquiv 1 1 γ)
  have hN : ∀ c, c ∈ N := by
    intro c
    have hc : c ∈ ⨆ i, LinearMap.range (SingularHomology.integralH1.map (torus he hd i)) :=
      (iSup_range_torus_eq_top he hd hK 1).ge trivial
    refine Submodule.iSup_induction _ (motive := fun c => c ∈ N) hc ?_ (zero_mem N)
      fun _ _ => add_mem
    rintro i _ ⟨c, rfl⟩
    obtain ⟨γ, rfl⟩ := exists_loopClass_eq ((1, 1) : Circle × Circle) c
    refine ⟨Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i)
      (FundamentalGroup.map (torus he hd i) (1, 1) γ)), htor i γ, ?_⟩
    rw [map_loopClass]
    exact loopClass_transport (δ i) _
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨s, hs, hsg⟩ := hN (Hurewicz.loopClass ψ x (Additive.ofMul g))
  have heq := abelianization_of_eq_of_loopClass_eq x s.toMul g hsg
  obtain ⟨a, ⟨u, rfl⟩, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_right.1
    (show s.toMul ∈ f.range ⊔ commutator _ from hs)
  refine ⟨Abelianization.of u, ?_⟩
  change Abelianization.of (f u) = Abelianization.of g
  rw [← heq, ← hab, map_mul,
    show Abelianization.of b = 1 from (QuotientGroup.eq_one_iff b).2 hb, mul_one]

include he hd hK δ hmer hlon in
/-- **The meridians freely generate the abelianised group of the complement**, provided that the
longitudes lie in their span. -/
theorem bijective_abelianization [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))]
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))]
    (hspan : ∀ i, lon i ∈ (FreeGroup.lift fun i => (mer i)⁻¹).range ⊔
      commutator (FundamentalGroup ↥(compl e) x)) :
    Function.Bijective (Abelianization.map (FreeGroup.lift fun i => (mer i)⁻¹)) := by
  refine ⟨?_, surjective_abelianization he hd hK δ hmer hlon hspan⟩
  set f := FreeGroup.lift fun i => (mer i)⁻¹ with hf
  let expo : FreeGroup (Fin m) →* Multiplicative (Fin m → ℤ) :=
    FreeGroup.lift fun k => Multiplicative.ofAdd (Pi.single k 1)
  let back : Multiplicative (Fin m → ℤ) →* Abelianization (FreeGroup (Fin m)) :=
    ∏ k, (zpowersHom _ (Abelianization.of (FreeGroup.of k))).comp
      (Pi.evalAddMonoidHom (fun _ => ℤ) k).toMultiplicative
  have hback : back.comp expo = Abelianization.of := FreeGroup.ext_hom _ _ fun k => by
    simp [back, expo, Pi.single_apply, zpowersHom_apply, MonoidHom.finsetProd_apply]
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  have ha' : Abelianization.of (f a) = 1 := ha
  suffices h : expo a = 1 by
    change Abelianization.of a = 1
    rw [← hback, MonoidHom.comp_apply, h, map_one]
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  let j : C(↥(compl e), ↥(e i '' {p | p.2.2 = 0})ᶜ) :=
    ⟨fun y => ⟨y.1, fun hy => y.2 (mem_iUnion.2 ⟨i, hy⟩)⟩, continuous_subtype_val.subtype_mk _⟩
  let φ : FundamentalGroup ↥(compl e) x →* Multiplicative _ :=
    (AddMonoidHom.toMultiplicativeRight (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (j x))).comp (FundamentalGroup.map j x)
  have hmap : ∀ k, FundamentalGroup.map j x (mer k) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((δ k).map j.continuous)
        (FundamentalGroup.map (j.comp (torus he hd k)) (1, 1)
          ((FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1))) := fun k => by
    rw [← hmer k, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      FundamentalGroup.map_comp_apply]
  have hother : ∀ k, k ≠ i → φ (mer k) = 1 := by
    intro k hk
    let E : C(Circle × ℝ × ℂ, ↥(e i '' {p | p.2.2 = 0})ᶜ) :=
      ⟨fun p => ⟨e k p, fun hp => Set.disjoint_left.1 (hd hk) ⟨p, rfl⟩
        (image_subset_range _ _ hp)⟩, (he k).continuous.subtype_mk _⟩
    have h1 : FundamentalGroup.map j x (mer k) = 1 := by
      rw [hmap]
      refine (congrArg _ ?_).trans (map_one _)
      exact map_torus_meridian_eq_one E _
    simp only [φ, MonoidHom.comp_apply, h1, map_one]
  have hφ : φ.comp f = (zpowersHom _ (φ (mer i))⁻¹).comp
      ((Pi.evalAddMonoidHom (fun _ => ℤ) i).toMultiplicative.comp expo) :=
    FreeGroup.ext_hom _ _ fun k => by
      by_cases hk : k = i
      · subst hk
        simp [hf, expo, zpowersHom_apply]
      · simp [hf, expo, zpowersHom_apply, hother k hk, hk]
  have h1 : φ (f a) = 1 := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker φ
    ((QuotientGroup.eq_one_iff _).1 ha'))
  have h2 := (DFunLike.congr_fun hφ a).symm.trans h1
  simp only [MonoidHom.comp_apply, zpowersHom_apply, inv_zpow', ← map_zpow] at h2
  refine neg_eq_zero.1 (eq_zero_of_loopClass_meridian he hd hK i _ j (fun _ => rfl) ?_)
  have hpow : ∀ n : ℤ, (FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd n) =
      (FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1) ^ n := fun n => by
    rw [← map_zpow]
    exact congrArg _ (Prod.ext (by simp) (by simp [← ofAdd_zsmul]))
  rw [hpow, map_zpow, ← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath
    (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) _ ((δ i).map j.continuous) (Additive.ofMul _),
    toMul_ofMul, map_zpow]
  exact (congrArg (fun q => Hurewicz.loopClass _ (j x) (Additive.ofMul q))
    (congrArg (· ^ _) (hmap i).symm |>.trans (map_zpow _ _ _).symm)).trans
      (congrArg Multiplicative.toAdd h2)

include he hd hK δ hmer hlon in
/-- **Tori control central extensions**: a homomorphism from the group of the complement lifts to
a central extension as soon as the images of each meridian and longitude have commuting
preimages. -/
theorem hasTorusLifting [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))]
    (hab : Function.Bijective (Abelianization.map (FreeGroup.lift fun i => (mer i)⁻¹))) :
    FreeGroup.HasTorusLifting (FreeGroup.lift fun i => (mer i)⁻¹) fun i => (lon i)⁻¹ := by
  intro E Q _ _ p hp hc ψ hcomm
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl he hd hK)
  have := FundamentalGroup.projective_homology_one_of_abelianization x _ hab
  refine FundamentalGroup.exists_lift_of_central_of_tori x p hp hc (torus he hd) (fun _ => 1)
    (fun _ => 1) δ (iSup_range_torus_eq_top he hd hK 2) ψ fun i => ?_
  obtain ⟨u, v, huv, hu, hv⟩ := hcomm i
  refine ⟨v⁻¹, u⁻¹, huv.symm.inv_inv, ?_, ?_⟩
  · rw [hlon, map_inv, hv, map_inv, inv_inv]
  · rw [hmer, map_inv, hu, FreeGroup.lift_apply_of, map_inv, inv_inv]

end Group

end TubeCores
