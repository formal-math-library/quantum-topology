/-
The Euler characteristic of the regions left by arcs between points of the sphere.
-/
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Lemmas.SingularHomology.PuncturedBallEuler
import Canon.Lemmas.SphereArcs.Count
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Euler characteristics of regions of the sphere

Arcs between points are added one at a time to the complement of the points.  By Mayer–Vietoris
and the acyclicity of the complement of an arc, each adds one to the Euler characteristic and the
homology above degree one stays zero.  So a region is a connected open set with Euler
characteristic `1 - b₁`, and when this is one its complement and its frontier are connected.

## Main results

* `SphereArcs.ArcSystem.eulerCharacteristic_compl_carrier`: the complement of the arcs.
* `SphereArcs.exists_eulerCharacteristic_regions`: the sum over the regions.
* `SphereArcs.isPreconnected_compl_of_eulerCharacteristic_eq_one`: connected complements.
* `SphereArcs.isPreconnected_frontier`: connected frontiers.
-/

noncomputable section

open Set Metric Function CategoryTheory Limits AlgebraicTopology SingularHomology
open scoped Topology

namespace SphereArcs

attribute [local instance] locallyConnectedSpace_S2 preconnectedSpace_S2

/-- The sphere is locally path connected. -/
theorem locallyPathConnectedSpace_S2 : LocallyPathConnectedSpace S2 :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2

/-- The coefficients of integral homology. -/
abbrev intCoeff : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- The homology of an intersection of two open sets is of finite type with that of the sets and
of their union, and the Euler characteristics add up. -/
theorem isHomologyFinite_inter {A B : Set S2} (hA : IsOpen A) (hB : IsOpen B) {N : ℕ}
    (fA : IsHomologyFinite A N) (fB : IsHomologyFinite B N)
    (fU : IsHomologyFinite ↥(A ∪ B) (N + 1)) :
    IsHomologyFinite ↥(A ∩ B) N ∧ eulerCharacteristic ↥(A ∩ B) =
      eulerCharacteristic A + eulerCharacteristic B - eulerCharacteristic ↥(A ∪ B) := by
  have hI : IsHomologyFinite ↥(A ∩ B) N := by
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · have := fA.1 n
      have := fB.1 n
      have := fU.1 (n + 1)
      have h := unionMayerVietoris_exact₁ intCoeff A B hA hB n
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at h
      have h1 := (finite_biprod_and_finrank_biprod_of_finite
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).obj (TopCat.of ↥A))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).obj (TopCat.of ↥B))).1
      refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (biprod.lift
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).map
          (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).map
          (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B)))).hom ?_ ?_⟩
      · exact IsNoetherian.noetherian _
      · rw [top_inf_eq, ← h, LinearMap.range_eq_map]
        exact Submodule.FG.map _ Module.Finite.fg_top
    · have h : Mono _ := mono_lift_map_subspaceInclusion intCoeff A B hA hB n
        (ModuleCat.isZero_iff_subsingleton.2 (fU.2 (n + 1) (by omega)))
      have hz := (biprod_isZero_iff _ _).2
        ⟨ModuleCat.isZero_iff_subsingleton.2 (fA.2 n hn),
          ModuleCat.isZero_iff_subsingleton.2 (fB.2 n hn)⟩
      exact ModuleCat.isZero_iff_subsingleton.1 (hz.of_mono (biprod.lift
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).map
          (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).map
          (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B)))))
  refine ⟨hI, ?_⟩
  rw [(fA.union_of_isOpen hA hB fB hI).2]
  ring

/-- An open connected set of the sphere with the homology of a point in positive degrees. -/
theorem isHomologyFinite_of_isAcyclic {A : Set S2} (h : IsAcyclic intCoeff A) :
    IsHomologyFinite A 2 ∧ eulerCharacteristic A = 1 := by
  have := h.pathConnectedSpace
  have hsub : ∀ n, n ≠ 0 → Subsingleton
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).obj (TopCat.of ↥A)) :=
    fun n hn => ModuleCat.isZero_iff_subsingleton.1 (h.2 n hn)
  refine ⟨⟨fun n => ?_, fun n hn => hsub n (by omega)⟩, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · have := (pathConnectedSpace_iff_zerothHomotopy.1 ‹PathConnectedSpace ↥A›).2
      have := Finite.of_subsingleton (α := ZerothHomotopy ↥A)
      exact Module.Finite.equiv (singularHomologyZeroLinearEquiv intCoeff ↥A).symm
    · have := hsub n hn
      infer_instance
  · rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
      have := hsub n (by omega)
      bettiNumber_eq_zero_of_subsingleton n _, Finset.sum_range_one,
      bettiNumber_zero_of_pathConnectedSpace]
    simp

/-- The homology of the sphere. -/
theorem isHomologyFinite_univ :
    IsHomologyFinite ↥(univ : Set S2) 3 ∧ eulerCharacteristic ↥(univ : Set S2) = 2 := by
  obtain ⟨N, -, h⟩ := hasFiniteEuler_sphere 2
  have h3 : IsHomologyFinite S2 3 := by
    refine ⟨(isHomologyFinite_sphere 2).1, fun n hn => ?_⟩
    exact subsingleton_singularHomology_sphere (by omega) (by omega)
  exact ⟨h3.of_homeomorph (Homeomorph.Set.univ S2).symm,
    (eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ S2)).trans (h.trans (by norm_num))⟩

/-- The complement of a point of the sphere. -/
theorem isHomologyFinite_compl_singleton (x : S2) :
    IsHomologyFinite ↥({x}ᶜ : Set S2) 2 ∧ eulerCharacteristic ↥({x}ᶜ : Set S2) = 1 :=
  isHomologyFinite_of_isAcyclic
    (isAcyclic_compl_singleton_of_homeomorph_sphere intCoeff (Homeomorph.refl S2) x)

/-- The complement of finitely many points of the sphere, at least one. -/
theorem isHomologyFinite_compl_finset {s : Finset S2} (hs : s.Nonempty) :
    IsHomologyFinite ↥((s : Set S2)ᶜ) 2 ∧ eulerCharacteristic ↥((s : Set S2)ᶜ) = 2 - s.card := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.coe_singleton, Finset.card_singleton]
    exact isHomologyFinite_compl_singleton a
  | cons a s ha hs ih =>
    have hU : ((s : Set S2)ᶜ ∪ {a}ᶜ : Set S2) = univ := by
      rw [← compl_inter, inter_singleton_eq_empty.2 (by simpa using ha), compl_empty]
    obtain ⟨hu, hχu⟩ := isHomologyFinite_univ
    obtain ⟨ha', hχa⟩ := isHomologyFinite_compl_singleton a
    obtain ⟨h1, h2⟩ := isHomologyFinite_inter (A := (s : Set S2)ᶜ) (B := {a}ᶜ)
      s.finite_toSet.isClosed.isOpen_compl isClosed_singleton.isOpen_compl ih.1 ha'
      (by rw [hU]; exact hu)
    have he : ((Finset.cons a s ha : Finset S2) : Set S2)ᶜ = (s : Set S2)ᶜ ∩ {a}ᶜ := by
      rw [Finset.coe_cons, ← union_singleton, compl_union]
    rw [he, Finset.card_cons]
    refine ⟨h1, ?_⟩
    rw [h2, hU, ih.2, hχa, hχu]
    push_cast
    ring

/-- The complement of an arc of the sphere. -/
theorem isHomologyFinite_compl_arc {c : ℝ → S2} (hc : ContinuousOn c (Icc 0 1))
    (hi : InjOn c (Icc 0 1)) :
    IsHomologyFinite ↥((c '' Icc 0 1)ᶜ) 2 ∧ eulerCharacteristic ↥((c '' Icc 0 1)ᶜ) = 1 := by
  let γ : C(unitInterval, S2) := ⟨(Icc (0 : ℝ) 1).domRestrict c, hc.domRestrict⟩
  have h := isAcyclic_compl_range_arc_of_homeomorph_sphere intCoeff (Homeomorph.refl S2) γ
    hi.injective
  have hr : range γ = c '' Icc 0 1 := Set.range_domRestrict c (Icc 0 1)
  rw [hr] at h
  exact isHomologyFinite_of_isAcyclic h

/-- The complement of arcs between points: its homology is that of an open set of the plane and
every arc adds one to the Euler characteristic of the complement of the points. -/
theorem ArcSystem.eulerCharacteristic_compl_carrier {V E : Type*} (G : ArcSystem V E) [Fintype V]
    [Nonempty V] [DecidableEq E] {x : V → S2} (hx : ∀ v, G.piece v = {x v}) (A : Finset E) :
    IsHomologyFinite ↥((G.carrier A)ᶜ) 2 ∧
      eulerCharacteristic ↥((G.carrier A)ᶜ) = 2 - (Fintype.card V : ℤ) + A.card := by
  classical
  induction A using Finset.induction with
  | empty =>
    have hinj : Injective x := fun v w h => by
      by_contra hne
      exact (G.piece_disjoint hne).ne_of_mem (hx v ▸ mem_singleton _) (hx w ▸ mem_singleton _) h
    have hcar : G.carrier ∅ = ((Finset.univ.image x : Finset S2) : Set S2) := by
      ext z
      simp [carrier, hx, eq_comm]
    obtain ⟨h1, h2⟩ := isHomologyFinite_compl_finset
      (Finset.univ_nonempty.image x : (Finset.univ.image x).Nonempty)
    rw [hcar]
    refine ⟨h1, ?_⟩
    rw [h2, Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_empty]
    simp
  | insert e A he ih =>
    have h := G.isChord he
    have hne : G.arc e 0 ≠ G.arc e 1 := fun hh =>
      zero_ne_one (h.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hh)
    have hU : ((G.carrier A)ᶜ ∪ (G.arc e '' Icc 0 1)ᶜ : Set S2) =
        (({G.arc e 0, G.arc e 1} : Finset S2) : Set S2)ᶜ := by
      rw [← compl_inter, Finset.coe_pair]
      congr 1
      refine Subset.antisymm ?_ (insert_subset ⟨h.left_mem, 0, left_mem_Icc.2 zero_le_one, rfl⟩
        (singleton_subset_iff.2 ⟨h.right_mem, 1, right_mem_Icc.2 zero_le_one, rfl⟩))
      rintro _ ⟨hzX, t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact Or.inl rfl
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact Or.inr rfl
      exact absurd hzX (h.notMem t ⟨h0, h1⟩)
    obtain ⟨hp, hχp⟩ := isHomologyFinite_compl_finset
      (⟨_, Finset.mem_insert_self _ _⟩ : ({G.arc e 0, G.arc e 1} : Finset S2).Nonempty)
    obtain ⟨ha, hχa⟩ := isHomologyFinite_compl_arc h.continuousOn h.injOn
    obtain ⟨h1, h2⟩ := isHomologyFinite_inter h.isClosed.isOpen_compl
      h.isClosed_image.isOpen_compl ih.1 ha (by rw [hU]; exact hp.mono (Nat.le_succ 2))
    rw [G.carrier_insert, compl_union]
    refine ⟨h1, ?_⟩
    rw [h2, hU, ih.2, hχa, hχp, Finset.card_pair hne, Finset.card_insert_of_notMem he]
    push_cast
    ring

open scoped Classical in
/-- A part of an open set that is open with open rest is a retract of it, so its homology is of
finite type with that of the set. -/
theorem isHomologyFinite_of_isOpen_diff {U T : Set S2} (hTU : T ⊆ U) (hT : IsOpen T)
    (hrest : IsOpen (U \ T)) (hne : T.Nonempty) {N : ℕ} (h : IsHomologyFinite U N) :
    IsHomologyFinite T N := by
  obtain ⟨t, ht⟩ := hne
  let r : ↥U → ↥T := fun z => if hz : (z : S2) ∈ T then ⟨z, hz⟩ else ⟨t, ht⟩
  have hr : Continuous r := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : (z : S2) ∈ T
    · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2
        (continuous_subtype_val.continuousAt.congr ?_)
      filter_upwards [(hT.preimage continuous_subtype_val).mem_nhds hz] with w hw
      show (w : S2) = r w
      simp only [r, dif_pos (show (w : S2) ∈ T from hw)]
    · refine (continuousAt_const (y := (⟨t, ht⟩ : ↥T))).congr ?_
      filter_upwards [(hrest.preimage continuous_subtype_val).mem_nhds
        (show (z : S2) ∈ U \ T from ⟨z.2, hz⟩)] with w hw
      simp only [r, dif_neg hw.2]
  have hsec : subspaceInclusion hTU ≫ TopCat.ofHom ⟨r, hr⟩ = 𝟙 (TopCat.of ↥T) := by
    refine TopCat.hom_ext (ContinuousMap.ext fun z => Subtype.ext ?_)
    show ((r ⟨z, hTU z.2⟩ : ↥T) : S2) = z
    simp only [r, dif_pos z.2]
  have hsur : ∀ n, Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).map
      (TopCat.ofHom ⟨r, hr⟩)).hom := by
    intro n z
    refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff).map
      (subspaceInclusion hTU)).hom z, ?_⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, hsec,
      CategoryTheory.Functor.map_id]
    rfl
  exact ⟨fun n => have := h.1 n; Module.Finite.of_surjective _ (hsur n),
    fun n hn => have := h.2 n hn; (hsur n).subsingleton⟩

/-- The regions of a closed set with finitely many of them carry the homology of the complement. -/
theorem exists_eulerCharacteristic_regions {X : Set S2} (hX : IsClosed X)
    {S : Finset (Set S2)} (hS : (S : Set (Set S2)) = connectedComponentIn Xᶜ '' Xᶜ) {N : ℕ}
    (h : IsHomologyFinite ↥Xᶜ N) :
    (∀ T ∈ S, IsHomologyFinite ↥T N) ∧
      eulerCharacteristic ↥Xᶜ = ∑ T ∈ S, eulerCharacteristic ↥T := by
  classical
  have ho : ∀ x, IsOpen (connectedComponentIn Xᶜ x) := fun x =>
    hX.isOpen_compl.connectedComponentIn
  have hfin : ∀ T ∈ S, IsHomologyFinite ↥T N := fun T hT => by
    rw [← Finset.mem_coe, hS] at hT
    obtain ⟨x, hx, rfl⟩ := hT
    refine isHomologyFinite_of_isOpen_diff (connectedComponentIn_subset _ _) (ho x) ?_
      ⟨x, mem_connectedComponentIn hx⟩ h
    refine isOpen_iff_mem_nhds.2 fun y hy => Filter.mem_of_superset
      ((ho y).mem_nhds (mem_connectedComponentIn hy.1)) fun z hz => ⟨connectedComponentIn_subset _ _ hz,
        fun hzT => hy.2 ?_⟩
    rw [connectedComponentIn_eq hzT, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy.1
  refine ⟨hfin, ?_⟩
  let W : {T // T ∈ S} → Set S2 := Subtype.val
  have hcomp : ∀ T : {T // T ∈ S}, ∃ x ∈ Xᶜ, connectedComponentIn Xᶜ x = W T := fun T => by
    have := T.2
    rwa [← Finset.mem_coe, hS] at this
  have hW : ∀ T, IsOpen (W T) := fun T => by
    obtain ⟨x, -, hT⟩ := hcomp T
    exact hT ▸ ho x
  have hd : Pairwise (Function.onFun Disjoint W) := fun T T' hne => Set.disjoint_left.2 fun z hz hz' => by
    obtain ⟨x, -, hT⟩ := hcomp T
    obtain ⟨x', -, hT'⟩ := hcomp T'
    refine hne (Subtype.ext (hT.symm.trans ?_ |>.trans hT'))
    rw [connectedComponentIn_eq (show z ∈ connectedComponentIn Xᶜ x by rw [hT]; exact hz),
      connectedComponentIn_eq (show z ∈ connectedComponentIn Xᶜ x' by rw [hT']; exact hz')]
  have hcov : (⋃ T ∈ (Finset.univ : Finset {T // T ∈ S}), W T) = Xᶜ := by
    refine Subset.antisymm (iUnion₂_subset fun T _ => ?_) fun z hz => ?_
    · obtain ⟨x, -, hT⟩ := hcomp T
      exact hT ▸ connectedComponentIn_subset _ _
    · have hm : connectedComponentIn Xᶜ z ∈ S := by
        rw [← Finset.mem_coe, hS]
        exact ⟨z, hz, rfl⟩
      exact mem_biUnion (x := (⟨_, hm⟩ : {T // T ∈ S})) (Finset.mem_univ _)
        (mem_connectedComponentIn hz)
  obtain ⟨-, -, -, hχ⟩ :=
    exists_isHomologyFinite_of_parts W hW hd Finset.univ fun T _ => hfin T T.2
  rw [hcov] at hχ
  exact hχ.trans (Finset.sum_coe_sort S fun T => eulerCharacteristic ↥T)

/-- A connected open set whose homology stops in degree one has Euler characteristic `1 - b₁`. -/
theorem eulerCharacteristic_eq_one_sub {R : Set S2} (hR : IsOpen R) (hc : IsConnected R)
    (h : IsHomologyFinite ↥R 2) :
    eulerCharacteristic ↥R = 1 - ((bettiNumber 1 ↥R).toNat : ℤ) := by
  have := locallyPathConnectedSpace_S2
  have : PathConnectedSpace ↥R :=
    isPathConnected_iff_pathConnectedSpace.1 (hR.isConnected_iff_isPathConnected.1 hc)
  rw [eulerCharacteristic_eq_sum_range 2 fun n hn =>
    have := h.2 n hn
    bettiNumber_eq_zero_of_subsingleton n _, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_zero_of_pathConnectedSpace]
  simp
  ring

/-- Such a set has Euler characteristic at most one. -/
theorem eulerCharacteristic_le_one {R : Set S2} (hR : IsOpen R) (hc : IsConnected R)
    (h : IsHomologyFinite ↥R 2) : eulerCharacteristic ↥R ≤ 1 := by
  rw [eulerCharacteristic_eq_one_sub hR hc h]
  omega

/-- A second class of an open set other than the sphere dies in the sphere. -/
theorem map_subspaceInclusion_two_eq_zero {U : Set S2} {p : S2} (hp : p ∉ U) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj intCoeff).map
      (subspaceInclusion (subset_univ U)) = 0 := by
  have hz := (isAcyclic_compl_singleton_of_homeomorph_sphere intCoeff (Homeomorph.refl S2) p).2 2
    (by norm_num)
  rw [← subspaceInclusion_comp (subset_compl_singleton_iff.2 hp) (subset_univ _),
    Functor.map_comp, hz.eq_of_tgt (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      intCoeff).map (subspaceInclusion (subset_compl_singleton_iff.2 hp))) 0, zero_comp]

/-- A connected open set of Euler characteristic one has connected complement: otherwise the
class of the sphere would give a first class of infinite order. -/
theorem isPreconnected_compl_of_eulerCharacteristic_eq_one {R : Set S2} (hR : IsOpen R)
    (hc : IsConnected R) (h : IsHomologyFinite ↥R 2) (he : eulerCharacteristic ↥R = 1) :
    IsPreconnected Rᶜ := by
  rw [isPreconnected_closed_iff]
  intro a b ha hb hab hane hbne
  by_contra hno
  obtain ⟨p, hp⟩ := hane
  obtain ⟨q, hq⟩ := hbne
  set K := Rᶜ ∩ a with hK
  set L := Rᶜ ∩ b with hL
  have hKo : IsOpen Kᶜ := (hR.isClosed_compl.inter ha).isOpen_compl
  have hLo : IsOpen Lᶜ := (hR.isClosed_compl.inter hb).isOpen_compl
  have hI : Kᶜ ∩ Lᶜ = R := by
    rw [← compl_union, ← inter_union_distrib_left, inter_eq_left.2 hab, compl_compl]
  have hU : Kᶜ ∪ Lᶜ = univ := eq_univ_of_forall fun z => by
    by_contra hz
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hz
    exact hno ⟨z, hz.1.1, hz.1.2, hz.2.2⟩
  have hzero : ∀ {U : Set S2} {z : S2}, z ∉ U → ∀ (hUu : U ⊆ Kᶜ ∪ Lᶜ),
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj intCoeff).map
        (subspaceInclusion hUu) = 0 := by
    intro U z hz hUu
    have h0 := map_subspaceInclusion_two_eq_zero hz
    rw [← subspaceInclusion_comp hUu (subset_univ (Kᶜ ∪ Lᶜ)), Functor.map_comp] at h0
    have : IsIso (subspaceInclusion (subset_univ (Kᶜ ∪ Lᶜ))) :=
      ⟨subspaceInclusion hU.symm.subset, rfl, rfl⟩
    exact (cancel_mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj intCoeff).map
      (subspaceInclusion (subset_univ (Kᶜ ∪ Lᶜ))))).1 (h0.trans zero_comp.symm)
  have hmono : Mono (unionMayerVietorisδ intCoeff Kᶜ Lᶜ hKo hLo 1) := by
    refine (unionMayerVietoris_exact₃ intCoeff Kᶜ Lᶜ hKo hLo 1).mono_g ?_
    apply biprod.hom_ext'
    · rw [biprod.inl_desc, comp_zero]
      exact hzero (U := Kᶜ) (z := p) (fun hh => hh hp) _
    · rw [biprod.inr_desc, comp_zero]
      exact neg_eq_zero.2 (hzero (U := Lᶜ) (z := q) (fun hh => hh hq) _)
  have hle := LinearMap.rank_le_of_injective _
    ((ModuleCat.mono_iff_injective _).1 hmono)
  rw [← bettiNumber_eq_rank, ← bettiNumber_eq_rank] at hle
  have h2 : bettiNumber 2 ↥(Kᶜ ∪ Lᶜ) = 1 := by
    rw [bettiNumber_eq_of_homotopyEquiv 2
      ((Homeomorph.setCongr hU).trans (Homeomorph.Set.univ S2)).toHomotopyEquiv]
    obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv intCoeff (d := 2) (by norm_num)
    rw [bettiNumber_eq_finrank_of_linearEquiv (e.trans ULift.moduleEquiv)]
    simp
  have h1 : bettiNumber 1 ↥(Kᶜ ∩ Lᶜ) = 0 := by
    rw [hI, bettiNumber_eq_rank]
    have := h.1 1
    rw [← Module.finrank_eq_rank]
    rw [eulerCharacteristic_eq_one_sub hR hc h, toNat_bettiNumber] at he
    exact_mod_cast (by linarith : ((Module.finrank ℤ _ : ℕ) : ℤ) = 0)
  rw [h1, h2] at hle
  exact absurd hle (not_le.2 zero_lt_one)

/-- A connected open set with connected complement has connected frontier. -/
theorem isPreconnected_frontier {R : Set S2} (hR : IsOpen R) (hc : IsConnected R)
    (hcc : IsPreconnected Rᶜ) : IsPreconnected (frontier R) := by
  rw [isPreconnected_closed_iff]
  intro a b ha hb hab hane hbne
  by_contra hno
  obtain ⟨⟨x, hx⟩, hRp⟩ := hc
  set A := frontier R ∩ a with hA
  set B := frontier R ∩ b with hB
  have hAc : IsClosed A := isClosed_frontier.inter ha
  have hBc : IsClosed B := isClosed_frontier.inter hb
  have hAB : A ∩ B = ∅ := eq_empty_of_forall_notMem fun z hz => hno ⟨z, hz.1.1, hz.1.2, hz.2.2⟩
  have hfR : ∀ z ∈ frontier R, z ∉ R := fun z hz hzR =>
    (disjoint_frontier_iff_isOpen.2 hR).ne_of_mem hz hzR rfl
  -- the points cut off from `R` by one of the two parts
  set C := connectedComponentIn Aᶜ x
  set D := connectedComponentIn Bᶜ x
  have hxA : x ∈ Aᶜ := fun h => hfR x h.1 hx
  have hxB : x ∈ Bᶜ := fun h => hfR x h.1 hx
  have hRC : R ⊆ C := hRp.subset_connectedComponentIn hx fun z hz h => hfR z h.1 hz
  have hRD : R ⊆ D := hRp.subset_connectedComponentIn hx fun z hz h => hfR z h.1 hz
  have hBC : B ⊆ C := fun z hz => closure_connectedComponentIn_inter_subset hAc.isOpen_compl x
    ⟨closure_mono hRC (frontier_subset_closure hz.1), fun hzA => hAB.le ⟨hzA, hz⟩⟩
  have hAD : A ⊆ D := fun z hz => closure_connectedComponentIn_inter_subset hBc.isOpen_compl x
    ⟨closure_mono hRD (frontier_subset_closure hz.1), fun hzB => hAB.le ⟨hz, hzB⟩⟩
  have hcov : Rᶜ ⊆ Cᶜ ∪ Dᶜ := by
    intro z hz
    by_contra hzCD
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hzCD
    obtain ⟨hzC, hzD⟩ := hzCD
    have hzx := mem_connectedComponentIn_compl_union hAc hBc (hAB ▸ isPreconnected_empty) hzC hzD
    rw [hA, hB, ← inter_union_distrib_left, inter_eq_left.2 hab] at hzx
    have hsub : connectedComponentIn (frontier R)ᶜ x ⊆ R := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hR
        ⟨x, mem_connectedComponentIn fun h => hfR x h hx, hx⟩ ?_
      rintro w ⟨hw, hwC⟩
      by_contra hwR
      exact connectedComponentIn_subset _ _ hwC
        (by rw [hR.frontier_eq]; exact ⟨hw, hwR⟩)
    exact hz (hsub hzx)
  obtain ⟨p, hp⟩ := hane
  obtain ⟨q, hq⟩ := hbne
  obtain ⟨z, hz, hzC, hzD⟩ := isPreconnected_closed_iff.1 hcc Cᶜ Dᶜ
    hAc.isOpen_compl.connectedComponentIn.isClosed_compl
    hBc.isOpen_compl.connectedComponentIn.isClosed_compl hcov
    ⟨p, hfR p hp.1, fun h => connectedComponentIn_subset _ _ h hp⟩
    ⟨q, hfR q hq.1, fun h => connectedComponentIn_subset _ _ h hq⟩
  -- a point cut off by both parts
  set W := connectedComponentIn Aᶜ z
  have hzA : z ∈ Aᶜ := fun h => hzD (hAD h)
  have hWR : Disjoint W C := by
    refine Set.disjoint_left.2 fun w hw hwC => hzC ?_
    show z ∈ connectedComponentIn Aᶜ x
    rw [connectedComponentIn_eq hwC, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzA
  have hWB : W ⊆ Bᶜ := fun w hw hwB => Set.disjoint_left.1 hWR hw (hBC hwB)
  obtain ⟨w, hw, hwA⟩ : ∃ w, w ∈ closure W ∧ w ∈ A := by
    by_contra! hnone
    have : IsClosed W := closure_subset_iff_isClosed.1 fun w hw =>
      closure_connectedComponentIn_inter_subset hAc.isOpen_compl z ⟨hw, hnone w hw⟩
    have huniv : W = univ := IsClopen.eq_univ
      ⟨this, hAc.isOpen_compl.connectedComponentIn⟩ ⟨z, mem_connectedComponentIn hzA⟩
    exact connectedComponentIn_subset Aᶜ z (huniv ▸ mem_univ p : p ∈ W) hp
  have hWD : W ⊆ connectedComponentIn Bᶜ z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hzA) hWB
  have hwD := closure_connectedComponentIn_inter_subset hBc.isOpen_compl z
    ⟨closure_mono hWD hw, fun hwB => hAB.le ⟨hwA, hwB⟩⟩
  refine hzD ?_
  show z ∈ connectedComponentIn Bᶜ x
  rw [connectedComponentIn_eq (hAD hwA), ← connectedComponentIn_eq hwD]
  exact mem_connectedComponentIn fun h => hzC (hBC h)

end SphereArcs

end
