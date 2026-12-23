/-
Cycles modulo a prime of an infinite cyclic covering, up to a polynomial in the shift.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.ModFiniteness
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.ShiftModule

/-!
# Infinite cyclic coverings of spaces with infinite cyclic first homology

Let `E` be the connected infinite cyclic covering of a space `Y` with `H₁(Y) = ℤ` and `n`
generators of `H₂(Y)`, the homology of `E` being shift finitely generated.  Then a polynomial in
the shift that is not zero modulo `p` makes every cycle modulo `p` of degree one a boundary and
every one of degree two a combination of translates of `n` cycles, up to boundaries and multiples
of `p`.  This bounds the rank of the twisted homology without any compact model of `Y`.

## Main definitions

* `FarTopology.CG.classHom`: the class of a cycle.
* `FarTopology.CG.shiftHom`, `FarTopology.CG.chainShift`: the maps of a self map.

## Main results

* `FarTopology.CG.exists_bound_of_cyclic_covering`: the bound.
-/

open CategoryTheory AlgebraicTopology Polynomial CassonGordon CyclicCovering
open scoped Polynomial

noncomputable section

namespace FarTopology.CG

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- The class of a cycle, as a homomorphism. -/
def classHom (X : Type) [TopologicalSpace X] (k : ℕ) :
    (chainD X k).ker →+ ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  AddMonoidHom.mk' (fun c => (singularHomologyEquivB X (k + 1) ℤ).symm
    (cycleClass ℤ (singularChainComplexB ℤ X) (k + 1) c.1)) fun c c' => by
      rw [← map_add, AddSubgroup.coe_add, cycleClass_add ℤ _ _ _
        ((isCycle_succ_iff ℤ k _).2 c.2) ((isCycle_succ_iff ℤ k _).2 c'.2)]

/-- The map on homology of a self map, as an endomorphism. -/
def shiftHom (f : C(X, X)) (k : ℕ) : AddMonoid.End (((singularHomologyFunctor (ModuleCat.{0} ℤ)
    k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom f)).hom.toAddMonoidHom

/-- The map on chains of a self map, as an endomorphism. -/
def chainShift (f : C(X, X)) (k : ℕ) : AddMonoid.End ((singularChainComplexB ℤ X).X k) :=
  chainPush f k

/-- Every class is the class of a cycle. -/
theorem classHom_surjective (k : ℕ) : Function.Surjective (classHom X k) := fun x => by
  obtain ⟨c, hc, hcx⟩ := exists_cycleClass ℤ (k + 1) (singularHomologyEquivB X (k + 1) ℤ x)
  exact ⟨⟨c, (isCycle_succ_iff ℤ k _).1 hc⟩,
    (congrArg _ hcx).trans ((singularHomologyEquivB X (k + 1) ℤ).symm_apply_apply x)⟩

/-- A cycle whose class is zero is a boundary. -/
theorem exists_chainD_eq_of_classHom_eq_zero {k : ℕ} {c : (chainD X k).ker}
    (h : classHom X k c = 0) : ∃ w, chainD X (k + 1) w = c :=
  exists_d_eq_of_cycleClass_eq_zero ℤ (k + 1) c.1 ((isCycle_succ_iff ℤ k _).2 c.2)
    ((singularHomologyEquivB X (k + 1) ℤ).symm.map_eq_zero_iff.1 h)

/-- A boundary has class zero. -/
theorem classHom_eq_zero_of_chainD_eq {k : ℕ} {c : (chainD X k).ker}
    {w : (singularChainComplexB ℤ X).X (k + 1 + 1)} (h : chainD X (k + 1) w = c) :
    classHom X k c = 0 := by
  show (singularHomologyEquivB X (k + 1) ℤ).symm (cycleClass ℤ _ (k + 1) c.1) = 0
  rw [← h]
  exact (congrArg _ (cycleClass_d ℤ (k + 1) w)).trans (map_zero _)

/-- The class of a cycle is natural. -/
theorem classHom_chainPush (f : C(X, X')) (k : ℕ) (c : (chainD X k).ker)
    (h : chainPush f (k + 1) c ∈ (chainD X' k).ker) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (classHom X k c) = classHom X' k ⟨_, h⟩ := by
  apply (singularHomologyEquivB X' (k + 1) ℤ).injective
  show _ = singularHomologyEquivB X' (k + 1) ℤ ((singularHomologyEquivB X' (k + 1) ℤ).symm _)
  rw [LinearEquiv.apply_symm_apply, singularHomologyEquivB_map]
  show (HomologicalComplex.homologyMap (singularChainMap ℤ f) (k + 1)).hom
    (singularHomologyEquivB X (k + 1) ℤ ((singularHomologyEquivB X (k + 1) ℤ).symm _)) = _
  rw [LinearEquiv.apply_symm_apply,
    homologyMap_cycleClass ℤ _ (k + 1) c.1 ((isCycle_succ_iff ℤ k _).2 c.2)]
  rfl

/-- Polynomials in a self map commute with the boundary. -/
theorem chainD_aeval (f : C(X, X)) (P : ℤ[X]) (k : ℕ)
    (x : (singularChainComplexB ℤ X).X (k + 1)) :
    chainD X k (aeval (chainShift f (k + 1)) P x) =
      aeval (chainShift f k) P (chainD X k x) :=
  map_aeval_apply (chainD X k) (fun x => (chainPush_chainD f k x).symm) P x

/-- The class of the value of a polynomial in a self map on a cycle. -/
theorem classHom_aeval (f : C(X, X)) (P : ℤ[X]) (k : ℕ) (c : (chainD X k).ker)
    (h : aeval (chainShift f (k + 1)) P c.1 ∈ (chainD X k).ker) :
    classHom X k ⟨_, h⟩ = aeval (shiftHom f (k + 1)) P (classHom X k c) := by
  let s : AddMonoid.End (chainD X k).ker := AddMonoidHom.mk'
    (fun x => ⟨chainPush f (k + 1) x.1, by
      rw [AddMonoidHom.mem_ker, ← chainPush_chainD, AddMonoidHom.mem_ker.1 x.2, map_zero]⟩)
    fun x y => Subtype.ext (map_add _ _ _)
  rw [show (⟨_, h⟩ : (chainD X k).ker) = aeval s P c from Subtype.ext
    (map_aeval_apply (chainD X k).ker.subtype (s := s)
      (t := (chainShift f (k + 1))) (fun _ => rfl) P c).symm]
  exact map_aeval_apply (classHom X k) (s := s) (t := shiftHom f (k + 1)) (fun x =>
      (classHom_chainPush f k x _).symm) P c

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {q : E → Y}
  (hq : IsAddQuotientCoveringMap q ℤ)

/-- Deck transformations compose on chains. -/
theorem chainPush_deck_deck (i j : ℤ) (k : ℕ) (x : (singularChainComplexB ℤ E).X k) :
    chainPush (deck hq i) k (chainPush (deck hq j) k x) = chainPush (deck hq (i + j)) k x := by
  rw [← chainPush_comp]
  congr 2
  exact ContinuousMap.ext fun y => (add_vadd i j y).symm

/-- The projection sees only the value at `1` of a polynomial in the shift. -/
theorem chainPush_proj_aeval (P : ℤ[X]) (k : ℕ) (x : (singularChainComplexB ℤ E).X k) :
    chainPush (proj hq) k (aeval (chainShift (deck hq 1) k) P x) =
      P.eval 1 • chainPush (proj hq) k x := by
  refine (map_aeval_apply (s := chainShift (deck hq 1) k)
    (t := (1 : AddMonoid.End _)) (chainPush (proj hq) k)
    (fun x => singularChainMap_proj_deck hq k x) P x).trans ?_
  rw [← map_one (algebraMap ℤ (AddMonoid.End _)), aeval_algebraMap_apply_eq_algebraMap_eval,
    eq_intCast]
  rfl

/-- The shift is bijective on homology. -/
theorem bijective_shiftHom_deck (k : ℕ) : Function.Bijective (shiftHom (deck hq 1) k) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).mapIso
    (Alexander.deckIso hq 1)).toLinearEquiv.bijective

/-- In a connected space a point chain with a multiple that bounds is a boundary. -/
theorem exists_chainD_eq_of_nsmul_eq {p : ℕ} (hp : p ≠ 0) {X : Type} [TopologicalSpace X]
    {b : (singularChainComplexB ℤ X).X 0} {c : (singularChainComplexB ℤ X).X 1}
    (hc : chainD X 0 c = p • b) : ∃ w, chainD X 0 w = b := by
  let z := singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ) X
  let e := singularHomologyEquivB X 0 ℤ
  refine exists_d_eq_of_cycleClass_eq_zero ℤ 0 b (isCycle_zero ℤ b) (e.symm.injective ?_)
  have h : p • e.symm (cycleClass ℤ (singularChainComplexB ℤ X) 0 b) = 0 := by
    rw [← map_nsmul, ← natCast_zsmul, ← (cycleClass_zsmul _ 0 p b (isCycle_zero ℤ b)).2,
      natCast_zsmul, ← hc]
    exact (congrArg _ (cycleClass_d ℤ 0 c)).trans (map_zero _)
  have h' := congrArg z h
  rw [map_nsmul, map_zero] at h'
  rw [map_zero]
  exact z.map_eq_zero_iff.1 ((smul_eq_zero.1 h').resolve_left hp)

/-- A cycle translated is a cycle. -/
theorem chainPush_mem_ker (f : C(X, X')) {k : ℕ} {c : (singularChainComplexB ℤ X).X (k + 1)}
    (hc : chainD X k c = 0) : chainPush f (k + 1) c ∈ (chainD X' k).ker := by
  rw [AddMonoidHom.mem_ker, ← chainPush_chainD, hc, map_zero]

variable {ι : Type*} {c : ι → (singularChainComplexB ℤ E).X 2} (hc : ∀ l, chainD E 1 (c l) = 0)

/-- The classes of the integral combinations of the translates of some cycles. -/
def translatesClasses : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) :=
  (AddSubgroup.closure (Set.range fun v : ι × ℤ =>
    (⟨_, chainPush_mem_ker (deck hq v.2) (hc v.1)⟩ : (chainD E 1).ker))).map (classHom E 1)

/-- They form a stable subgroup. -/
theorem isShiftStable_translatesClasses :
    (translatesClasses hq hc).IsShiftStable (shiftHom (deck hq 1) 2) := by
  let sh : _ →+ _ := shiftHom (deck hq 1) 2
  have himg : (translatesClasses hq hc).map sh = translatesClasses hq hc := by
    simp only [translatesClasses, AddMonoidHom.map_closure]
    rw [← Set.image_comp, ← Set.range_comp, ← Set.range_comp]
    refine congrArg AddSubgroup.closure (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨⟨l, j⟩, rfl⟩
      refine ⟨(l, 1 + j), ?_⟩
      exact ((classHom_chainPush (deck hq 1) 1 _ (by
        rw [chainPush_deck_deck]; exact chainPush_mem_ker _ (hc l))).trans (congrArg _ (Subtype.ext
          (chainPush_deck_deck hq 1 j 2 _)))).symm
    · rintro ⟨⟨l, j⟩, rfl⟩
      refine ⟨(l, j - 1), ?_⟩
      exact (classHom_chainPush (deck hq 1) 1 _ (by
        rw [chainPush_deck_deck]; exact chainPush_mem_ker _ (hc l))).trans (congrArg _ (Subtype.ext
          ((chainPush_deck_deck hq 1 _ 2 _).trans (by rw [add_sub_cancel]))))
  intro x
  conv_lhs => rw [← himg]
  exact AddSubgroup.mem_map_iff_mem (f := sh) (bijective_shiftHom_deck hq 2).1

/-- A polynomial killing degree one lifts multiples of cycles of degree two. -/
theorem exists_cycle_lift {P : ℤ[X]}
    (hkill : ∀ x, chainD E 0 x = 0 →
      ∃ w, chainD E 1 w = aeval (chainShift (deck hq 1) 1) P x)
    (z : (singularChainComplexB ℤ Y).X 2) (hz : chainD Y 1 z = 0) :
    ∃ u, chainD E 1 u = 0 ∧ chainPush (proj hq) 2 u = P.eval 1 • z := by
  let s : ∀ k, AddMonoid.End ((singularChainComplexB ℤ E).X k) := fun k =>
    chainShift (deck hq 1) k
  obtain ⟨u, hu⟩ := surjective_singularChainMap_proj hq 2 z
  obtain ⟨x, hx⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hq 1 (chainD E 1 u) (by
    show chainPush (proj hq) 1 (chainD E 1 u) = 0
    rw [chainPush_chainD, show chainPush (proj hq) 2 u = _ from hu]
    exact hz)
  have hx0 : chainD E 0 x = 0 := eq_zero_of_singularChainMap_deck_eq hq _ _ (by
    have h := congrArg (chainD E 0) hx
    rw [chainD_chainD, map_sub] at h
    exact (chainPush_chainD (deck hq 1) 0 x).trans (sub_eq_zero.1 h.symm))
  obtain ⟨w, hw⟩ := hkill x hx0
  refine ⟨aeval (s 2) P u - (s 2 w - w), ?_, ?_⟩
  · rw [map_sub, map_sub, chainD_aeval, show chainD E 1 (s 2 w) = s 1 (chainD E 1 w) from
      (chainPush_chainD (deck hq 1) 1 w).symm, hw,
      show chainD E 1 u = s 1 x - x from hx, map_sub,
      show s 1 (aeval (s 1) P x) = aeval (s 1) P (s 1 x) from
        map_aeval_apply (s 1) (s := s 1) (t := s 1) (fun _ => rfl) P x]
    exact sub_self _
  · rw [map_sub, map_sub, chainPush_proj_aeval, show chainPush (proj hq) 2 u = _ from hu,
      show chainPush (proj hq) 2 (s 2 w) = chainPush (proj hq) 2 w from
        singularChainMap_proj_deck hq 2 w, sub_self, sub_zero]

/-- If the lifts project to multiples of generators of `H₂(Y)`, then up to that multiple every
class is a combination of their translates plus the image of `t - 1`. -/
theorem exists_zsmul_eq_add_sub {n : ℕ} {c : Fin n → (singularChainComplexB ℤ E).X 2}
    (hc : ∀ l, chainD E 1 (c l) = 0) {ζ : Fin n → (chainD Y 1).ker} {m : ℤ}
    (hcπ : ∀ i, chainPush (proj hq) 2 (c i) = m • (ζ i).1)
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)}
    (hgen : ∃ a : Fin n → ℤ, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hq))).hom x = ∑ i, a i • classHom Y 1 (ζ i)) :
    ∃ z ∈ translatesClasses hq hc, ∃ v, m • x = z + (shiftHom (deck hq 1) 2 v - v) := by
  let s : ∀ k, AddMonoid.End ((singularChainComplexB ℤ E).X k) := fun k =>
    chainShift (deck hq 1) k
  have hcj : ∀ v : Fin n × ℤ, chainPush (deck hq v.2) 2 (c v.1) ∈ (chainD E 1).ker := fun v =>
    chainPush_mem_ker (deck hq v.2) (hc v.1)
  obtain ⟨z, rfl⟩ := classHom_surjective 1 x
  have hπz : chainPush (proj hq) 2 z.1 ∈ (chainD Y 1).ker := by
    rw [AddMonoidHom.mem_ker, ← chainPush_chainD, AddMonoidHom.mem_ker.1 z.2, map_zero]
  obtain ⟨a, ha⟩ := hgen
  rw [classHom_chainPush (proj hq) 1 z hπz] at ha
  let σ : (chainD E 1).ker := ∑ i, a i • (⟨_, hcj (i, 0)⟩ : (chainD E 1).ker)
  have hσ : classHom E 1 σ ∈ translatesClasses hq hc := ⟨σ, sum_mem fun i _ =>
    zsmul_mem (AddSubgroup.subset_closure (show (⟨_, hcj (i, 0)⟩ : (chainD E 1).ker) ∈
      Set.range fun v : Fin n × ℤ => (⟨_, hcj v⟩ : (chainD E 1).ker) from ⟨(i, 0), rfl⟩)) _, rfl⟩
  -- the difference projects to a boundary
  obtain ⟨w, hw⟩ := exists_chainD_eq_of_classHom_eq_zero (c := (⟨_, hπz⟩ : (chainD Y 1).ker) -
      ∑ i, a i • ζ i) (by
    rw [map_sub, map_sum, ha, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).symm)
  obtain ⟨W, hW⟩ := surjective_singularChainMap_proj hq 3 (m • w)
  obtain ⟨v, hv⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hq 2
    (m • z.1 - σ.1 - chainD E 2 W) (by
      show chainPush (proj hq) 2 _ = 0
      rw [map_sub, map_sub, chainPush_chainD, show chainPush (proj hq) 3 W = _ from hW,
        map_zsmul, map_zsmul, hw, AddSubgroup.coe_sub, zsmul_sub]
      simp only [σ, AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul, map_sum, map_zsmul]
      rw [← zsmulAddGroupHom_apply m (∑ i, _), map_sum, sub_eq_zero, sub_right_inj]
      simp only [zsmulAddGroupHom_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show chainPush (deck hq 0) 2 (c i) = c i from ?_, hcπ, smul_comm]
        rw [show deck hq 0 = ContinuousMap.id E from
          ContinuousMap.ext fun y => zero_vadd ℤ y]
        exact chainPush_id 2 (c i))
  have hv0 : v ∈ (chainD E 1).ker := eq_zero_of_singularChainMap_deck_eq hq _ _ (by
    have h := congrArg (chainD E 1) hv
    rw [map_sub, map_sub, map_sub, map_zsmul, chainD_chainD, AddMonoidHom.mem_ker.1 z.2,
      AddMonoidHom.mem_ker.1 σ.2, zsmul_zero, sub_zero, sub_zero] at h
    exact (chainPush_chainD (deck hq 1) 1 v).trans (sub_eq_zero.1 h.symm))
  have hsv : s 2 v ∈ (chainD E 1).ker := by
    show chainPush (deck hq 1) 2 v ∈ _
    rw [AddMonoidHom.mem_ker, ← chainPush_chainD, AddMonoidHom.mem_ker.1 hv0, map_zero]
  refine ⟨classHom E 1 σ, hσ, classHom E 1 ⟨v, hv0⟩, ?_⟩
  rw [show shiftHom (deck hq 1) 2 (classHom E 1 ⟨v, hv0⟩) = classHom E 1 ⟨_, hsv⟩ from
    classHom_chainPush _ 1 ⟨v, hv0⟩ hsv, ← map_zsmul, ← map_sub, ← map_add, ← sub_eq_zero,
    ← map_sub]
  refine classHom_eq_zero_of_chainD_eq (w := W) ?_
  simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, AddSubgroup.coe_zsmul]
  rw [← show m • z.1 - σ.1 - chainD E 2 W = s 2 v - v from hv]
  abel

/-- **The bound.**  If `H₁(Y) = ℤ` and `H₂(Y)` has `n` generators, a polynomial in the shift of the
connected infinite cyclic covering that is not zero modulo `p` makes every cycle modulo `p` of
degree one a boundary and every one of degree two a combination of translates of `n` cycles, up
to boundaries and multiples of `p`. -/
theorem exists_bound_of_cyclic_covering (p : ℕ) [Fact p.Prime] [PathConnectedSpace E]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) ≃+ ℤ))
    {n : ℕ} (g : Fin n → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y))
    (hg : ∀ x, ∃ a : Fin n → ℤ, x = ∑ i, a i • g i)
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hq 1) k)) :
    ∃ (P : ℤ[X]) (c : Fin n → (singularChainComplexB ℤ E).X 2),
      P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (∀ l, chainD E 1 (c l) = 0) ∧
      (∀ x b, chainD E 0 x = p • b → ∃ e f,
        aeval (chainShift (deck hq 1) 1) P x = chainD E 1 e + p • f) ∧
      ∀ x b, chainD E 1 x = p • b → ∃ z ∈ AddSubgroup.closure
          (Set.range fun v : Fin n × ℤ => chainPush (deck hq v.2) 2 (c v.1)), ∃ e f,
        aeval (chainShift (deck hq 1) 2) P x = z + chainD E 2 e + p • f := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let s : ∀ k, AddMonoid.End ((singularChainComplexB ℤ E).X k) := fun k =>
    chainShift (deck hq 1) k
  -- degree one is killed by a polynomial with value at one prime to `p`
  obtain ⟨P₁, hP₁, hP₁'⟩ := exists_aeval_mem_of_sub_one p (bijective_shiftHom_deck hq 1) (hfg 1)
    (N := ⊥) (m := 1) (fun x => by
      rw [AddSubgroup.mem_bot, AddSubgroup.mem_bot]
      exact map_eq_zero_iff _ (bijective_shiftHom_deck hq 1).1)
    (fun h => (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast h))
    fun x => by
      obtain ⟨y, hy⟩ := exists_vadd_sub_eq_of_addEquiv_int hq h₁ x
      exact ⟨0, zero_mem _, y, by rw [one_smul, zero_add]; exact hy.symm⟩
  have hkill : ∀ x, chainD E 0 x = 0 → ∃ w, chainD E 1 w = aeval (s 1) P₁ x := fun x hx =>
    exists_chainD_eq_of_classHom_eq_zero (c := ⟨_, by
      rw [AddMonoidHom.mem_ker, chainD_aeval, hx, map_zero]⟩)
      ((classHom_aeval (deck hq 1) P₁ 0 ⟨x, hx⟩ _).trans (AddSubgroup.mem_bot.1 (hP₁' _)))
  -- lifts of multiples of the generators
  choose ζ hζ using fun i => classHom_surjective 1 (g i)
  choose c hc hcπ using fun i => exists_cycle_lift hq hkill (ζ i).1 (ζ i).2
  obtain ⟨P₂, hP₂, hP₂'⟩ := exists_aeval_mem_of_sub_one p (bijective_shiftHom_deck hq 2) (hfg 2)
    (isShiftStable_translatesClasses hq hc) hP₁
    (fun x => exists_zsmul_eq_add_sub hq hc hcπ (by
      obtain ⟨a, ha⟩ := hg _
      exact ⟨a, ha.trans (Finset.sum_congr rfl fun i _ => by rw [hζ])⟩))
  refine ⟨P₂ * P₁, c, fun h => ?_, hc, fun x b hx => ?_, fun x b hx => ?_⟩
  · have h1 := congrArg (Polynomial.eval 1) h
    rw [Polynomial.eval_zero, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_one_map,
      Polynomial.eval_one_map, eq_intCast, eq_intCast, mul_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact h1.elim hP₂ hP₁
  · obtain ⟨w, hw⟩ := exists_chainD_eq_of_nsmul_eq hp hx
    obtain ⟨e, he⟩ := hkill (x - p • w) (by rw [map_sub, map_nsmul, hx, hw, sub_self])
    refine ⟨aeval (s 2) P₂ e, aeval (s 1) (P₂ * P₁) w, ?_⟩
    rw [chainD_aeval, he, map_sub, map_nsmul, map_sub, map_nsmul, map_mul]
    exact (sub_add_cancel _ _).symm
  · have hb : chainD E 0 b = 0 := eq_zero_of_nsmul_chain_eq_zero hp _ (by
      rw [← map_nsmul, ← hx, chainD_chainD])
    obtain ⟨w, hw⟩ := hkill b hb
    have hy : aeval (s 2) P₁ x - p • w ∈ (chainD E 1).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, chainD_aeval, hw, hx, map_nsmul, sub_self]
    have hy' : aeval (s 2) P₂ (aeval (s 2) P₁ x - p • w) ∈ (chainD E 1).ker := by
      rw [AddMonoidHom.mem_ker, chainD_aeval, AddMonoidHom.mem_ker.1 hy, map_zero]
    obtain ⟨σ, hσ, hσ'⟩ := hP₂' (classHom E 1 ⟨_, hy⟩)
    obtain ⟨e, he⟩ := exists_chainD_eq_of_classHom_eq_zero (c := ⟨_, hy'⟩ - σ) (by
      rw [map_sub, hσ', classHom_aeval _ _ _ ⟨_, hy⟩, sub_self])
    refine ⟨σ.1, ?_, e, aeval (s 2) P₂ w, ?_⟩
    · refine AddSubgroup.closure_induction
        (p := fun x _ => x.1 ∈ AddSubgroup.closure _) ?_ ?_ ?_ ?_ hσ
      · rintro _ ⟨v, rfl⟩
        exact AddSubgroup.subset_closure ⟨v, rfl⟩
      · exact zero_mem _
      · exact fun _ _ _ _ ha hb => add_mem ha hb
      · exact fun _ _ ha => neg_mem ha
    · rw [show chainD E 2 e = aeval (s 2) P₂ (aeval (s 2) P₁ x - p • w) - σ.1 from he, map_sub,
        map_nsmul, map_mul,
        show (aeval (chainShift (deck hq 1) 2) P₂ * aeval (chainShift (deck hq 1) 2) P₁) x =
          aeval (s 2) P₂ (aeval (s 2) P₁ x) from rfl]
      abel

end FarTopology.CG

end
