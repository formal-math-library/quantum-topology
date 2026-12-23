/-
The complement of the new core of a zero surgery, and the phase on the surgery.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.TubeTopology

/-!
# The complement of the new core and the phase

The surgery along a tube of a knot without the core of the new solid torus is the complement of
the knot: the point `(r e^{it}, v)` of the solid torus is the point `T (t, r v)` of the tube.  A
function on the sphere that is the disc coordinate on the tube gives a map of the surgery to the
circle which is the core coordinate on the new solid torus.

## Main results

* `FarTopology.CG.exists_complementHomeomorph`: the homeomorphism.
* `FarTopology.CG.exists_surgeryPhase`: the map to the circle.
-/

open Set Metric Topology Function

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)
open scoped Manifold

variable {L : Link (𝓡 3) Sphere₃ 1} (T : Tube L)

/-- The core of the new solid torus. -/
def newCore : C(Circle, T.ZeroSurgerySpace) :=
  T.newTorus.comp ⟨fun v => (⟨0, mem_closedBall_self zero_le_one⟩, v), by fun_prop⟩

/-- The new solid torus meets the new core in its axis. -/
theorem newTorus_mem_range_newCore_iff (q : closedBall (0 : ℂ) 1 × Circle) :
    T.newTorus q ∈ range (newCore T) ↔ (q.1 : ℂ) = 0 := by
  refine ⟨fun ⟨v, hv⟩ => ?_, fun h => ⟨q.2, congrArg T.newTorus (Prod.ext
      (Subtype.ext h.symm) rfl)⟩⟩
  rw [← T.isClosedEmbedding_newTorus.injective hv]
  rfl

/-- The exterior misses the new core. -/
theorem toSurgery_notMem_range_newCore (x : T.exterior) :
    T.toSurgery x ∉ range (newCore T) := by
  rintro ⟨v, hv⟩
  obtain ⟨t, -, ht⟩ := T.toSurgery_eq_newTorus_iff.1 hv.symm
  exact Complex.exp_ne_zero _ ht.symm

/-- A point of the exterior is off the knot. -/
theorem notMem_carrier_of_mem_exterior {x : Sphere₃} (hx : x ∈ T.exterior) : x ∉ L.carrier := by
  intro h
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
  rw [← T.core, T.apply_mem_exterior_iff, norm_zero] at hx
  exact zero_lt_one.not_ge hx

/-- The seam in the coordinates of the tube. -/
theorem toSurgery_eq_newTorus_of_norm_eq_one {x : T.exterior} {q : closedBall (0 : ℂ) 1 × Circle}
    (hq : ‖(q.1 : ℂ)‖ = 1)
    (hx : (x : Sphere₃) = T.circleTubeMap (Complex.circleArg q.1, (q.2 : ℂ))) :
    T.toSurgery x = T.newTorus q := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (Complex.circleArg q.1)
  rw [← ht, T.circleTubeMap_exp] at hx
  refine T.toSurgery_eq_newTorus_iff.2 ⟨t, hx, ?_⟩
  rw [← Circle.coe_exp, ht]
  simpa [hq] using (Complex.norm_mul_circleArg (q.1 : ℂ)).symm

/-- The point of the tube over a point of the new solid torus. -/
def tubePoint (q : closedBall (0 : ℂ) 1 × Circle) : Sphere₃ :=
  T.circleTubeMap (Complex.circleArg q.1, ‖(q.1 : ℂ)‖ • (q.2 : ℂ))

/-- On the torus of modulus one the point of the tube is the seam. -/
theorem tubePoint_of_norm_eq_one {q : closedBall (0 : ℂ) 1 × Circle} (hq : ‖(q.1 : ℂ)‖ = 1) :
    tubePoint T q = T.circleTubeMap (Complex.circleArg q.1, (q.2 : ℂ)) := by
  rw [tubePoint, hq, one_smul]

/-- Off the axis the point of the tube is off the knot. -/
theorem tubePoint_notMem_carrier {q : closedBall (0 : ℂ) 1 × Circle} (hq : (q.1 : ℂ) ≠ 0) :
    tubePoint T q ∉ L.carrier :=
  (T.circleTubeMap_notMem_carrier_iff _).2
    (smul_ne_zero (norm_ne_zero_iff.2 hq) (Circle.coe_ne_zero _))

/-- A point of the closed tube off the knot is the point over one of the new solid torus. -/
theorem exists_tubePoint_eq {y : Sphere₃} (hy : y ∉ T.exterior) (hyL : y ∉ L.carrier) :
    ∃ q : closedBall (0 : ℂ) 1 × Circle, (q.1 : ℂ) ≠ 0 ∧ tubePoint T q = y := by
  have hmem : y ∈ T.closedTube :=
    ((T.exterior_union_closedTube.symm ▸ mem_univ y) : y ∈ T.exterior ∪ T.closedTube).resolve_left
        hy
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hmem
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hyL (mem_iUnion.2 ⟨0, t, (T.core 0 t).symm⟩)
  have hm : ‖(‖w‖ : ℂ) * (Circle.exp t : ℂ)‖ = ‖w‖ := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  refine ⟨(⟨(‖w‖ : ℂ) * (Circle.exp t : ℂ), mem_closedBall_zero_iff.2
    (hm.trans_le (mem_closedBall_zero_iff.1 hw))⟩, Complex.circleArg w),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)) (Circle.coe_ne_zero _), ?_⟩
  show T.circleTubeMap (Complex.circleArg ((‖w‖ : ℂ) * (Circle.exp t : ℂ)),
    ‖(‖w‖ : ℂ) * (Circle.exp t : ℂ)‖ • (Complex.circleArg w : ℂ)) = _
  rw [hm, Complex.circleArg_ofReal_mul_coe (norm_pos_iff.2 hw0), Complex.real_smul,
    Complex.norm_mul_circleArg, T.circleTubeMap_exp]

/-- A point of the exterior over a point of the new solid torus is on the seam. -/
theorem norm_eq_one_of_tubePoint_mem {q : closedBall (0 : ℂ) 1 × Circle}
    (h : tubePoint T q ∈ T.exterior) : ‖(q.1 : ℂ)‖ = 1 := by
  rw [tubePoint, ← Circle.exp_arg (Complex.circleArg _), T.circleTubeMap_exp,
    T.apply_mem_exterior_iff, norm_smul, Circle.norm_coe, mul_one, norm_norm] at h
  exact le_antisymm (mem_closedBall_zero_iff.1 q.1.2) h

/-- The point of the tube determines the point of the new solid torus, off the axis. -/
theorem tubePoint_injOn : InjOn (tubePoint T) {q | (q.1 : ℂ) ≠ 0} := by
  intro q hq q' hq' h
  have hq : (q.1 : ℂ) ≠ 0 := hq
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (T.isOpenEmbedding_circleTubeMap.injective h)
  have hn : ‖(q.1 : ℂ)‖ = ‖(q'.1 : ℂ)‖ := by
    simpa [norm_smul, Circle.norm_coe] using congrArg norm h₂
  refine Prod.ext (Subtype.ext ?_) (Circle.coe_injective ?_)
  · rw [← Complex.norm_mul_circleArg (q.1 : ℂ), hn, show Complex.circleArg (q.1 : ℂ) = _ from h₁,
      Complex.norm_mul_circleArg]
  · dsimp only at h₂
    rw [← hn] at h₂
    exact smul_right_injective ℂ (norm_ne_zero_iff.2 hq) h₂

/-- **The complement of the new core is the complement of the knot.** -/
theorem exists_complementHomeomorph :
    ∃ Θ : ↥(L.carrier)ᶜ ≃ₜ ↥(range (newCore T))ᶜ,
      (∀ (x : T.exterior) (h : (x : Sphere₃) ∈ L.carrierᶜ),
        (Θ ⟨x, h⟩ : T.ZeroSurgerySpace) = T.toSurgery x) ∧
      ∀ (q : closedBall (0 : ℂ) 1 × Circle) (h : tubePoint T q ∈ L.carrierᶜ),
        (Θ ⟨tubePoint T q, h⟩ : T.ZeroSurgerySpace) = T.newTorus q := by
  classical
  -- the inverse, on the surgery off the core
  let S : Set ↥(range (newCore T))ᶜ := Subtype.val ⁻¹' range T.toSurgery
  let N : Set ↥(range (newCore T))ᶜ := Subtype.val ⁻¹' range T.newTorus
  let eS := T.isClosedEmbedding_toSurgery.isEmbedding.toHomeomorph
  let eN := T.isClosedEmbedding_newTorus.isEmbedding.toHomeomorph
  have hcov : ∀ m, m ∈ S ∨ m ∈ N := fun m =>
    (T.surgery_cases m.1).imp (fun ⟨x, h⟩ => ⟨x, h⟩) fun ⟨x, h⟩ => ⟨x, h⟩
  let Λ : ↥(range (newCore T))ᶜ → Sphere₃ := fun m =>
    if h : m ∈ S then (eS.symm ⟨m.1, h⟩ : Sphere₃)
    else tubePoint T (eN.symm ⟨m.1, (hcov m).resolve_left h⟩)
  have hΛS : ∀ (x : T.exterior) m, T.toSurgery x = m.1 → Λ m = x := fun x m hx => by
    refine (dif_pos (⟨x, hx⟩ : m ∈ S)).trans (congrArg Subtype.val ?_)
    exact (Homeomorph.symm_apply_eq eS).2 (Subtype.ext hx.symm)
  have hΛN : ∀ q m, T.newTorus q = m.1 → Λ m = tubePoint T q := fun q m hq => by
    by_cases h : m ∈ S
    · obtain ⟨x, hx⟩ := h
      obtain ⟨t, hxt, hqt⟩ := T.toSurgery_eq_newTorus_iff.1 (hx.trans hq.symm)
      have hn : ‖(q.1 : ℂ)‖ = 1 := by rw [hqt, Complex.norm_exp_ofReal_mul_I]
      rw [hΛS x m hx, tubePoint_of_norm_eq_one T hn, hxt, hqt, ← Circle.coe_exp,
        Complex.circleArg_coe, T.circleTubeMap_exp]
    · refine (dif_neg h).trans (congrArg (tubePoint T) ?_)
      exact (Homeomorph.symm_apply_eq eN).2 (Subtype.ext hq.symm)
  have hΛc : Continuous Λ := by
    rw [← continuousOn_univ, show (univ : Set _) = S ∪ N from
      (eq_univ_of_forall fun m => hcov m).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (T.isClosedEmbedding_toSurgery.isClosed_range.preimage continuous_subtype_val)
      (T.isClosedEmbedding_newTorus.isClosed_range.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (eS.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun m : S => m.2))).congr
        fun m => ?_
      exact (show Λ m.1 = _ from dif_pos m.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      let co : N → closedBall (0 : ℂ) 1 × Circle := fun m => eN.symm ⟨m.1.1, m.2⟩
      have hco : Continuous co := eN.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun m : N => m.2)
      have hval : ∀ m, T.newTorus (co m) = m.1.1 := fun m =>
        congrArg Subtype.val (eN.apply_symm_apply ⟨m.1.1, m.2⟩)
      have hne : ∀ m, ((co m).1 : ℂ) ≠ 0 := fun m h0 => m.1.2
        (hval m ▸ (newTorus_mem_range_newCore_iff T _).2 h0)
      refine (T.circleTubeMap.continuous.comp (Continuous.prodMk
        (continuous_iff_continuousAt.2 fun m => ContinuousAt.comp (g := Complex.circleArg)
          (f := fun m => ((co m).1 : ℂ)) (Complex.continuousAt_circleArg (hne m))
          (continuous_subtype_val.comp hco.fst).continuousAt)
        ((continuous_subtype_val.comp hco.fst).norm.smul
          (continuous_subtype_val.comp hco.snd)))).congr fun m => ?_
      exact (hΛN (co m) m.1 (hval m)).symm
  have hΛmem : ∀ m, Λ m ∈ L.carrierᶜ := fun m => by
    rcases hcov m with ⟨x, hx⟩ | ⟨q, hq⟩
    · rw [hΛS x m hx]
      exact notMem_carrier_of_mem_exterior T x.2
    · rw [hΛN q m hq]
      exact tubePoint_notMem_carrier T fun h0 =>
        m.2 (hq ▸ (newTorus_mem_range_newCore_iff T q).2 h0)
  -- the map on the complement of the knot
  let Z : Set ↥L.carrierᶜ := Subtype.val ⁻¹' T.exterior
  let C : Set ↥L.carrierᶜ := Subtype.val ⁻¹' (T.circleTubeMap '' (univ ×ˢ closedBall (0 : ℂ) 1))
  let eT := T.isOpenEmbedding_circleTubeMap.isEmbedding.toHomeomorph
  have hch : ∀ y, y ∈ Z ∨ y ∈ C := fun y => (em (y ∈ Z)).imp id fun h => by
    obtain ⟨q, -, hq⟩ := exists_tubePoint_eq T h y.2
    exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
      exact mem_closedBall_zero_iff.1 q.1.2)⟩, hq⟩
  let co : C → Circle × ℂ := fun y => eT.symm ⟨y.1.1, image_subset_range _ _ y.2⟩
  have hco : Continuous co := eT.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y : C =>
      image_subset_range _ _ y.2)
  have hcoval : ∀ y, T.circleTubeMap (co y) = y.1.1 := fun y =>
    congrArg Subtype.val (eT.apply_symm_apply ⟨y.1.1, _⟩)
  have hco0 : ∀ y, (co y).2 ≠ 0 := fun y =>
    (T.circleTubeMap_notMem_carrier_iff _).1 ((hcoval y).symm ▸ y.1.2)
  have hco1 : ∀ y, ‖(co y).2‖ ≤ 1 := fun y => by
    obtain ⟨p, hp, hpy⟩ := y.2
    rw [← T.isOpenEmbedding_circleTubeMap.injective (hpy.trans (hcoval y).symm)]
    exact mem_closedBall_zero_iff.1 hp.2
  let qOf : C → closedBall (0 : ℂ) 1 × Circle := fun y =>
    (⟨‖(co y).2‖ • ((co y).1 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]; exact hco1 y)⟩,
      Complex.circleArg (co y).2)
  have hq0 : ∀ y, ((qOf y).1 : ℂ) ≠ 0 := fun y =>
    smul_ne_zero (norm_ne_zero_iff.2 (hco0 y)) (Circle.coe_ne_zero _)
  have hqval : ∀ y, tubePoint T (qOf y) = y.1.1 := fun y => by
    have hn : ‖((qOf y).1 : ℂ)‖ = ‖(co y).2‖ := by
      simp [qOf, Circle.norm_coe]
    rw [tubePoint, hn, show ((qOf y).1 : ℂ) = (‖(co y).2‖ : ℂ) * ((co y).1 : ℂ) from
      Complex.real_smul, Complex.circleArg_ofReal_mul_coe (norm_pos_iff.2 (hco0 y)),
      show ((qOf y).2 : ℂ) = Complex.circleArg (co y).2 from rfl, Complex.real_smul,
      Complex.norm_mul_circleArg]
    exact hcoval y
  let Θ : ↥L.carrierᶜ → T.ZeroSurgerySpace := fun y =>
    if h : y ∈ Z then T.toSurgery ⟨y.1, h⟩ else T.newTorus (qOf ⟨y, (hch y).resolve_left h⟩)
  have hΘC : ∀ y : C, Θ y.1 = T.newTorus (qOf y) := fun y => by
    by_cases h : y.1 ∈ Z
    · rw [show Θ y.1 = _ from dif_pos h]
      have hn : ‖((qOf y).1 : ℂ)‖ = 1 :=
        norm_eq_one_of_tubePoint_mem T ((hqval y).symm ▸ h)
      exact toSurgery_eq_newTorus_of_norm_eq_one T hn
        ((hqval y).symm.trans (tubePoint_of_norm_eq_one T hn))
    · exact dif_neg h
  have hΘc : Continuous Θ := by
    rw [← continuousOn_univ, show (univ : Set _) = Z ∪ C from
      (eq_univ_of_forall fun y => hch y).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (T.isClosed_exterior.preimage continuous_subtype_val) ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (T.toSurgery.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y : Z => y.2)).congr
        fun y => ?_
      exact (show Θ y.1 = _ from dif_pos y.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (T.newTorus.continuous.comp (Continuous.prodMk
        ((hco.snd.norm.smul (continuous_subtype_val.comp hco.fst)).subtype_mk
          fun y => (qOf y).1.2)
        (continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := Complex.circleArg)
          (f := fun y => (co y).2) (Complex.continuousAt_circleArg (hco0 y))
          hco.snd.continuousAt))).congr fun y => ?_
      exact (hΘC y).symm
    · exact (((isCompact_univ.prod (isCompact_closedBall _ _)).image
        T.circleTubeMap.continuous).isClosed).preimage continuous_subtype_val
  have hΘS : ∀ y h, Θ y = T.toSurgery ⟨y.1, h⟩ := fun y h => dif_pos h
  have hΘN : ∀ q (h : tubePoint T q ∈ L.carrierᶜ),
      Θ ⟨tubePoint T q, h⟩ = T.newTorus q := fun q h => by
    have hq : (q.1 : ℂ) ≠ 0 := fun h0 => h (by
      rw [tubePoint, h0, norm_zero, zero_smul]
      by_contra hc
      exact (T.circleTubeMap_notMem_carrier_iff _).1 hc rfl)
    have hC : (⟨tubePoint T q, h⟩ : ↥L.carrierᶜ) ∈ C := ⟨_, ⟨mem_univ _,
      mem_closedBall_zero_iff.2 (by
        rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
        exact mem_closedBall_zero_iff.1 q.1.2)⟩, rfl⟩
    rw [hΘC ⟨_, hC⟩, tubePoint_injOn T (hq0 _) hq (hqval ⟨_, hC⟩)]
  have hΘmem : ∀ y, Θ y ∈ (range (newCore T))ᶜ := fun y => by
    rcases hch y with h | h
    · rw [hΘS y h]
      exact toSurgery_notMem_range_newCore T _
    · rw [hΘC ⟨y, h⟩]
      exact fun hc => hq0 _ ((newTorus_mem_range_newCore_iff T _).1 hc)
  refine ⟨
    { toFun := fun y => ⟨Θ y, hΘmem y⟩
      invFun := fun m => ⟨Λ m, hΛmem m⟩
      left_inv := fun y => Subtype.ext ?_
      right_inv := fun m => Subtype.ext ?_
      continuous_toFun := hΘc.subtype_mk _
      continuous_invFun := hΛc.subtype_mk _ }, fun x h => hΘS ⟨x, h⟩ x.2, hΘN⟩
  · rcases hch y with h | h
    · exact hΛS ⟨y.1, h⟩ ⟨Θ y, hΘmem y⟩ (hΘS y h).symm
    · exact (hΛN _ ⟨Θ y, hΘmem y⟩ (hΘC ⟨y, h⟩).symm).trans (hqval _)
  · rcases hcov m with ⟨x, hx⟩ | ⟨q, hq⟩
    · refine Eq.trans ?_ hx
      show Θ ⟨Λ m, hΛmem m⟩ = _
      rw [hΘS _ (show Λ m ∈ T.exterior by rw [hΛS x m hx]; exact x.2)]
      exact congrArg T.toSurgery (Subtype.ext (hΛS x m hx))
    · refine Eq.trans ?_ hq
      show Θ ⟨Λ m, hΛmem m⟩ = _
      have h1 : tubePoint T q ∈ L.carrierᶜ := by rw [← hΛN q m hq]; exact hΛmem m
      rw [show (⟨Λ m, hΛmem m⟩ : ↥L.carrierᶜ) = ⟨tubePoint T q, h1⟩ from
        Subtype.ext (hΛN q m hq), hΘN q h1]

/-- **The phase on the surgery.**  A function cutting out the knot that is the disc coordinate on
the tube has a direction that extends to the surgery, as the core coordinate of the new solid
torus. -/
theorem exists_surgeryPhase {g : Sphere₃ → ℂ} (hg : Continuous g)
    (hg0 : ∀ y, g y = 0 ↔ y ∈ L.carrier) (hgT : ∀ t w, ‖w‖ ≤ 1 → g (T 0 (t, w)) = w) :
    ∃ U : C(T.ZeroSurgerySpace, Circle),
      (∀ x : T.exterior, U (T.toSurgery x) = Complex.circleArg (g x)) ∧
      ∀ q, U (T.newTorus q) = q.2 := by
  have hne : ∀ x : T.exterior, g x ≠ 0 := fun x h =>
    notMem_carrier_of_mem_exterior T x.2 ((hg0 _).1 h)
  let U : T.ZeroSurgerySpace → Circle :=
    GluedSpace.desc (fun x : T.exterior => Complex.circleArg (g x)) Prod.snd fun y => by
      obtain ⟨a, b⟩ := y
      obtain ⟨t, rfl⟩ := Circle.exp_surjective a
      show Complex.circleArg (g (T.framingTorus (Circle.exp t, b))) = b
      rw [T.framingTorus_exp, hgT _ _ (Circle.norm_coe b).le, Complex.circleArg_coe]
  refine ⟨⟨U, GluedSpace.continuous_desc _ (continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := Complex.circleArg) (f := fun x : T.exterior => g x)
      (Complex.continuousAt_circleArg (hne x)) (hg.comp continuous_subtype_val).continuousAt)
    continuous_snd⟩, fun x => rfl, fun q => rfl⟩

end FarTopology.CG
