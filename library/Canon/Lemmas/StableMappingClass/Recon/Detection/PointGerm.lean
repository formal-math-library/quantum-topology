/-
The maps of germs of a stratum at a point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Cup
import Canon.Lemmas.StableMappingClass.Recon.Detection.GermInduction

/-!
# Germs at a point

At a point without local cohomology the pull-back followed by the product with a cocycle `τ` of
degree `s` is bijective as soon as the germs of the target are the multiples of `τ` in degree `s`
and null in the other degrees.  For a space over `X` with a group transitive on the fibres, itself
without local cohomology, this holds for the unit.

## Main definitions

* `StableMappingClass.Recon.IsAcyclicAt x`: no cohomology near the point but the constants.
* `StableMappingClass.Recon.GermTarget.IsPureAt`: the germs are the multiples of one class.

## Main results

* `StableMappingClass.Recon.GermMap.cupPull_isBijectiveAt_singleton`: the bijectivity.
* `StableMappingClass.Recon.GermTarget.isPureAt_ofGroup`: the target of a group.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X]

/-- Near `x` the cocycles of positive degree are null and those of degree zero constant. -/
structure IsAcyclicAt (x : X) : Prop where
  /-- A cocycle of degree zero is constant near the point. -/
  exists_const : ∀ N : Set X, IsOpen N → x ∈ N → ∀ u : singularCochain X ℂ 0,
    IsRelCocycleOn univ N u → ∃ (N' : Set X) (r : ℂ), IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧
      IsVanishingOn (u - fun _ => r) N'
  /-- A cocycle of positive degree is null near the point. -/
  exists_null : ∀ N : Set X, IsOpen N → x ∈ N → ∀ (k : ℕ) (u : singularCochain X ℂ (k + 1)),
    IsRelCocycleOn univ N u → ∃ N', IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u

/-- The product with a cochain of degree zero which is a constant on a set is there a multiple. -/
theorem isVanishingOn_cup_sub_smul {s : ℕ} (τ : singularCochain X ℂ s)
    {b : singularCochain X ℂ 0} {r : ℂ} {W : Set X} (hb : IsVanishingOn (b - fun _ => r) W) :
    IsVanishingOn (X := X) (k := s)
      (cochainCupAux (LinearMap.mul ℂ ℂ) s 0 (s + 0) τ b - r • τ) W := by
  intro σ hσ
  have h := hb ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 0 s).op σ) fun t => by
    rw [SingularSimplex.toMap_map_op_apply]
    exact hσ _
  rw [Pi.sub_apply, sub_eq_zero] at h
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
  change LinearMap.mul ℂ ℂ (τ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace s s).op σ))
    (b ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 0 s).op σ)) = r * τ σ
  rw [h, map_frontFace_self, LinearMap.mul_apply']
  exact mul_comm _ _

/-- The simplex at a point has that point as its image. -/
theorem toMap_vertexAt_apply {P : Type v} [TopologicalSpace P] (y : P)
    (t : stdSimplex ℝ (Fin 1)) : SingularSimplex.toMap (SingularSimplex.vertexAt y) t = y := by
  rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
  rfl

namespace GermTarget

variable (D : GermTarget.{u, v} X) {s : ℕ}

/-- Near `x` the cocycles of the target are null off degree `s` and in degree `s` the multiples
of `τ`, which is not null. -/
structure IsPureAt (τ : singularCochain D.carrier ℂ s) (x : X) : Prop where
  /-- Off degree `s` a cocycle is null near the point. -/
  exists_null : ∀ N : Set X, IsOpen N → x ∈ N → ∀ (k : ℕ), k ≠ s →
    ∀ w : singularCochain D.carrier ℂ k, D.IsCocycle N w →
      ∃ N', IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧ D.IsNull N' w
  /-- In degree `s` it is a multiple of `τ`. -/
  exists_smul : ∀ N : Set X, IsOpen N → x ∈ N → ∀ w : singularCochain D.carrier ℂ s,
    D.IsCocycle N w → ∃ (N' : Set X) (r : ℂ), IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧
      D.IsNull N' (w - r • τ)
  /-- No neighbourhood annihilates `τ`. -/
  not_null : ∀ N : Set X, IsOpen N → x ∈ N → ¬ D.IsNull N τ

variable {D}

/-- Below the degree of a pure class the germs at the point are null. -/
theorem IsPureAt.isNullAt {τ : singularCochain D.carrier ℂ s} {x : X} (h : D.IsPureAt τ x)
    {V : Set X} {k : ℕ} (hk : k < s) : D.IsNullAt V {x} k := fun N hN hxN _ w hw => by
  obtain ⟨N', hN', hx, hN'N, hnull⟩ := h.exists_null N hN (hxN rfl) k hk.ne w hw
  exact ⟨N', hN', singleton_subset_iff.2 hx, hN'N, hnull⟩

/-- A non-zero multiple of a cochain which is not null is not null. -/
theorem IsNull.of_smul {N : Set X} {k : ℕ} {w : singularCochain D.carrier ℂ k} {r : ℂ}
    (hr : r ≠ 0) (h : D.IsNull N (r • w)) : D.IsNull N w := fun z hz hdz => by
  have := h z hz hdz
  rw [linearCombination_smul_cochain, smul_eq_zero] at this
  exact this.resolve_left hr

end GermTarget

/-- **Bijective at a point.** -/
theorem GermMap.cupPull_isBijectiveAt_singleton {D : GermTarget.{u, v} X} {V : Set X} {s : ℕ}
    (hs : Even s) {τ : singularCochain D.carrier ℂ s}
    (hτ : IsRelCocycleOn D.supp (D.proj ⁻¹' V) τ)
    (havg : ∀ j w, D.avg (s + j) (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ
        (singularCochainTransport ℂ D.proj j w)) =
      cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ (singularCochainTransport ℂ D.proj j w))
    {x : X} (hX : IsAcyclicAt x) (hD : D.IsPureAt τ x) (j : ℕ) :
    (GermMap.cupPull D hs τ hτ havg).IsInjectiveAt {x} j ∧
      (GermMap.cupPull D hs τ hτ havg).IsSurjectiveAt {x} j := by
  set Φ := GermMap.cupPull D hs τ hτ havg
  have hconst : ∀ {u : singularCochain X ℂ 0} {r : ℂ} {N : Set X},
      IsVanishingOn (u - fun _ => r) N → D.IsNull N (Φ.toFun 0 u - r • τ) := fun {u r N} h =>
    killsRelCycles_of_isVanishingOn (isVanishingOn_cup_sub_smul τ
      (b := singularCochainTransport ℂ D.proj 0 u) (r := r) (isVanishingOn_transport D.proj h))
  refine ⟨fun N hN hxN hNV u hu hnull => ?_, fun N hN hxN hNV w hw => ?_⟩
  · rcases j with _ | i
    · obtain ⟨N', r, hN', hx, hN'N, h⟩ := hX.exists_const N hN (hxN rfl) u hu
      rcases eq_or_ne r 0 with rfl | hr
      · refine ⟨N', hN', singleton_subset_iff.2 hx, hN'N, killsRelCycles_of_isVanishingOn ?_⟩
        intro σ hσ
        simpa using h σ hσ
      · have h' : D.IsNull N' (r • τ) := by
          have := killsRelCycles_sub (hnull.mono hN'N) (hconst h)
          rwa [sub_sub_cancel] at this
        exact absurd (GermTarget.IsNull.of_smul hr h') (hD.not_null N' hN' hx)
    · obtain ⟨N', hN', hx, hN'N, h⟩ := hX.exists_null N hN (hxN rfl) i u hu
      exact ⟨N', hN', singleton_subset_iff.2 hx, hN'N, h⟩
  · rcases j with _ | i
    · obtain ⟨N', r, hN', hx, hN'N, h⟩ := hD.exists_smul N hN (hxN rfl) w hw
      refine ⟨N', fun _ => r, hN', singleton_subset_iff.2 hx, hN'N,
        isRelCocycleOn_univ_iff.2 fun σ _ => ?_, ?_⟩
      · rw [singularCoboundary_apply, Fin.sum_univ_two]
        simp
      · have := killsRelCycles_sub h
          (hconst (u := fun _ => r) (r := r) (N := N')
            (by rw [sub_self]; exact isVanishingOn_zero _ _))
        rwa [sub_sub_sub_cancel_right] at this
    · obtain ⟨N', hN', hx, hN'N, h⟩ := hD.exists_null N hN (hxN rfl) _ (by omega) w hw
      refine ⟨N', 0, hN', singleton_subset_iff.2 hx, hN'N,
        isRelCocycleOn_univ_iff.2 (by rw [map_zero]; exact isVanishingOn_zero _ _), ?_⟩
      rwa [map_zero, sub_zero]

/-- A cocycle null on the members of a finite disjoint family of open sets is null on the
union. -/
theorem killsRelCycles_biUnion_of_pairwiseDisjoint {P : Type v} [TopologicalSpace P] {ι : Type*}
    {k : ℕ} {w : singularCochain P ℂ k} {O : ι → Set P} (hO : ∀ i, IsOpen (O i))
    (t : Finset ι) (hd : (t : Set ι).PairwiseDisjoint O)
    (hw : IsRelCocycleOn univ (⋃ i ∈ t, O i) w) (h : ∀ i ∈ t, KillsRelCycles univ (O i) w) :
    KillsRelCycles univ (⋃ i ∈ t, O i) w := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using killsRelCycles_empty w
  | @insert i t hi ih =>
    simp only [Finset.set_biUnion_insert] at hw ⊢
    refine KillsRelCycles.union isClosed_univ (hO i) (isOpen_biUnion fun j _ => hO j) hw
      (h i (Finset.mem_insert_self i t))
      (ih (hd.subset (by simp)) (hw.mono subset_union_right) fun j hj =>
        h j (Finset.mem_insert_of_mem hj)) fun j _ T _ => ?_
    have he : O i ∩ ⋃ j ∈ t, O j = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨hy, hy'⟩ => ?_
      obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy'
      exact disjoint_left.1 (hd (Finset.mem_insert_self i t) (Finset.mem_insert_of_mem hl)
        fun h => hi (h ▸ hl)) hy hyl
    simp only [Finset.mem_coe] at *
    rw [he]
    exact killsRelCycles_empty T

namespace GermTarget

variable {P : Type v} [TopologicalSpace P] [T2Space P] (A : Type*) [Group A] [Fintype A]
  [MulAction A P] [ContinuousConstSMul A P]

/-- **The target of a group is pure for the unit** over a point whose fibre is an orbit. -/
theorem isPureAt_ofGroup_of_fibre (π : C(P, X)) (hπ : ∀ (a : A) y, π (a • y) = π y) {x : X}
    (hfib : ∀ y y', π y = x → π y' = x → ∃ a : A, a • y = y') (hP : ∀ y : P, IsAcyclicAt y)
    (hx : x ∈ range π)
    (hnhd : ∀ U : Set P, IsOpen U → π ⁻¹' {x} ⊆ U → ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U) :
    (ofGroup A π hπ univ isClosed_univ fun _ _ _ => mem_univ _).IsPureAt
      (fun _ => (1 : ℂ) : singularCochain P ℂ 0) x := by
  obtain ⟨y₀, rfl⟩ := hx
  set D := ofGroup A π hπ univ isClosed_univ fun _ _ _ => mem_univ _
  have hfin : (π ⁻¹' {π y₀}).Finite := by
    refine (finite_range fun a : A => a • y₀).subset fun y hy => ?_
    exact hfib y₀ y rfl hy
  refine ⟨fun N hN hxN k hk w hw => ?_, fun N hN hxN w hw => ?_, fun N hN hxN h => ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
    have hex : ∀ y : P, ∃ W, IsOpen W ∧ W ⊆ π ⁻¹' N ∧ (π y = π y₀ → y ∈ W) ∧
        KillsRelCycles univ W w := fun y => by
      by_cases hy : π y = π y₀
      · obtain ⟨W, hW, hyW, hWN, h⟩ := (hP y).exists_null (π ⁻¹' N)
          (hN.preimage π.continuous) (show π y ∈ N by rw [hy]; exact hxN) i w hw.2
        exact ⟨W, hW, hWN, fun _ => hyW, h⟩
      · exact ⟨∅, isOpen_empty, empty_subset _, fun h => absurd h hy, killsRelCycles_empty _⟩
    choose W hW hWN hyW hkill using hex
    obtain ⟨N', hN', hxN', hsub⟩ := hnhd (⋃ y ∈ hfin.toFinset, W y ∩ U y)
      (isOpen_biUnion fun y _ => (hW y).inter (hU y).2) fun y hy =>
        mem_iUnion₂.2 ⟨y, hfin.mem_toFinset.2 hy, hyW y hy, (hU y).1⟩
    refine ⟨N' ∩ N, hN'.inter hN, ⟨hxN', hxN⟩, inter_subset_right, ?_⟩
    refine KillsRelCycles.mono (killsRelCycles_biUnion_of_pairwiseDisjoint
      (fun y => (hW y).inter (hU y).2) hfin.toFinset ?_ (hw.2.mono ?_)
      fun y _ => (hkill y).mono inter_subset_left) fun y hy => hsub hy.1
    · rw [Set.Finite.coe_toFinset]
      exact hdisj.mono fun y => inter_subset_right
    · exact iUnion₂_subset fun y _ => inter_subset_left.trans (hWN y)
  · have hinv : ∀ (a : A) (y : P),
        w (SingularSimplex.vertexAt (a • y)) = w (SingularSimplex.vertexAt y) := fun a y => by
      have h := congrFun (transport_groupAverage A a 0 w) (SingularSimplex.vertexAt y)
      rw [show groupAverage A 0 w = w from hw.1] at h
      refine Eq.trans ?_ h
      refine congrArg w (SingularSimplex.ext_toMap fun t => ?_)
      change _ = SingularSimplex.toMap (SingularSimplex.ofMap ((translateMap A a).comp _)) t
      rw [SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply, toMap_vertexAt_apply,
        toMap_vertexAt_apply]
      rfl
    have hval : ∀ y, π y = π y₀ →
        w (SingularSimplex.vertexAt y) = w (SingularSimplex.vertexAt y₀) := fun y hy => by
      obtain ⟨a, rfl⟩ := hfib y₀ y rfl hy
      exact hinv a y₀
    set r := w (SingularSimplex.vertexAt y₀)
    have hex : ∀ y : P, π y = π y₀ → ∃ W, IsOpen W ∧ y ∈ W ∧
        IsVanishingOn (w - fun _ => r) W := fun y hy => by
      obtain ⟨W, r', hW, hyW, -, h⟩ := (hP y).exists_const (π ⁻¹' N) (hN.preimage π.continuous)
        (show π y ∈ N by rw [hy]; exact hxN) w hw.2
      refine ⟨W, hW, hyW, ?_⟩
      have hr : r' = r := by
        rw [← hval y hy]
        exact (sub_eq_zero.1 (h (SingularSimplex.vertexAt y) fun t => by
          rw [toMap_vertexAt_apply]; exact hyW)).symm
      rwa [← hr]
    obtain ⟨N', hN', hxN', hsub⟩ := hnhd (⋃₀ {W | IsOpen W ∧ IsVanishingOn (w - fun _ => r) W})
      (isOpen_sUnion fun W hW => hW.1) fun y hy => by
        obtain ⟨W, hW, hyW, h⟩ := hex y hy
        exact ⟨W, ⟨hW, h⟩, hyW⟩
    refine ⟨N' ∩ N, r, hN'.inter hN, ⟨hxN', hxN⟩, inter_subset_right,
      killsRelCycles_of_isVanishingOn fun σ hσ => ?_⟩
    obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have hy := hσ default
    rw [toMap_vertexAt_apply] at hy
    obtain ⟨W, ⟨-, hW⟩, hyW⟩ := hsub hy.1
    simpa using hW (SingularSimplex.vertexAt y) fun t => by rw [toMap_vertexAt_apply]; exact hyW
  · have := h.isVanishingOn_zero (SingularSimplex.vertexAt y₀) fun t => by
      rw [toMap_vertexAt_apply]; exact hxN
    exact one_ne_zero this

/-- **The target of a group is pure for the unit**, the group transitive on every fibre. -/
theorem isPureAt_ofGroup (π : C(P, X)) (hπ : ∀ (a : A) y, π (a • y) = π y)
    (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y') (hP : ∀ y : P, IsAcyclicAt y) {x : X}
    (hx : x ∈ range π)
    (hnhd : ∀ U : Set P, IsOpen U → π ⁻¹' {x} ⊆ U → ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U) :
    (ofGroup A π hπ univ isClosed_univ fun _ _ _ => mem_univ _).IsPureAt
      (fun _ => (1 : ℂ) : singularCochain P ℂ 0) x :=
  isPureAt_ofGroup_of_fibre A π hπ (fun y y' h h' => hfib y y' (h.trans h'.symm)) hP hx hnhd

end GermTarget

end StableMappingClass.Recon
