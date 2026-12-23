import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.SatakeTheory.Parabolic.Filtration
import Canon.Lemmas.SatakeTheory.Parabolic.Part

/-!
# The layers of the filtration of the attractor

Let `U n` be the filtration of the attractor `P` of a one-parameter group of automorphisms by the
order of contact with the unit.  For positive `n` the coefficient of order `n` of the orbit of a
point of `U n` is a tangent vector at the unit.  This is a homomorphism with kernel `U (n + 1)`,
natural in the algebra, and `P` acts on its values linearly, through its retraction onto the fixed
subgroup.  In characteristic zero every tangent vector of degree `n` is such a coefficient.

## Main results

* `SatakeTheory.Parabolic.layer`: the tangent vector of a point of `U n`.
* `SatakeTheory.Parabolic.layer_mul`, `layer_eq_zero_iff`, `layer_conj`: it is a homomorphism with
  kernel `U (n + 1)`, equivariant under `P`.
* `SatakeTheory.Parabolic.exists_layer_eq`: surjectivity in characteristic zero.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv
open scoped TensorProduct

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ) {R : Type u} [CommRing R] [Algebra k R]

/-- The counit on homogeneous functions of non-zero degree for `l`. -/
theorem counit_eq_zero_of_degree {x : X} {a : H} (ha : a ∈ T.grading x) (hx : l x ≠ 0) :
    Coalgebra.counit (R := k) a = 0 :=
  counit_eq_zero_of_mem T ha (by rintro rfl; simp at hx)

/-- A point of level `n` on a function of degree less than `n`. -/
theorem pointHom_of_level {n : ℕ} {g : Points k H R}
    (hg : ∀ a ∈ levelIdeal T l n, pointHom g a = 0) {x : X} (hx : l x < n) {a : H}
    (ha : a ∈ T.grading x) : pointHom g a = algebraMap k R (Coalgebra.counit (R := k) a) := by
  rw [(forall_levelIdeal_iff T l n g).1 hg x hx a ha, pointHom_one]

/-- The tangent vector of a point of level `n`: its values at the functions of degree `n`. -/
def layer {n : ℕ} (hn : 0 < n) (g : Points k H R) (hg : ∀ a ∈ levelIdeal T l n, pointHom g a = 0) :
    tangentSpace k H R :=
  ⟨(pointHom g).toLinearMap ∘ₗ part T (fun x => l x = n), fun a b => by
    classical
    induction a using induction_grading T with
    | h0 => simp
    | hadd a a' h h' => simp only [add_mul, map_add, h, h']; ring
    | h x a ha =>
    induction b using induction_grading T with
    | h0 => simp
    | hadd b b' h h' => simp only [mul_add, map_add, h, h']; ring
    | h y b hb =>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, part_of_mem T (fun x => l x = n) ha,
      part_of_mem T (fun x => l x = n) hb,
      part_of_mem T (fun x => l x = n) (SetLike.GradedMul.mul_mem ha hb), map_add]
    by_cases hx : l x = 0
    · rw [if_neg (show ¬ l x = n by omega), map_zero, zero_mul, add_zero, hx, zero_add]
      split_ifs
      · rw [map_mul, pointHom_of_level T l hg (by omega) ha]
      · simp
    by_cases hy : l y = 0
    · rw [if_neg (show ¬ l y = n by omega), map_zero, mul_zero, zero_add, hy, add_zero]
      split_ifs
      · rw [map_mul, pointHom_of_level T l hg (by omega) hb]
      · simp
    rw [counit_eq_zero_of_degree T l ha hx, counit_eq_zero_of_degree T l hb hy, map_zero, zero_mul,
      mul_zero, add_zero]
    split_ifs with h
    · rw [map_mul]
      rcases lt_or_ge (l x) n with hx' | hx'
      · rw [pointHom_of_level T l hg hx' ha, counit_eq_zero_of_degree T l ha hx, map_zero, zero_mul]
      · rw [pointHom_of_level T l hg (show l y < n by omega) hb, counit_eq_zero_of_degree T l hb hy,
          map_zero, mul_zero]
    · exact map_zero _⟩

/-- The tangent vector of a point of level `n` on a homogeneous function. -/
theorem layer_of_mem {n : ℕ} (hn : 0 < n) (g : Points k H R)
    (hg : ∀ a ∈ levelIdeal T l n, pointHom g a = 0) {x : X} {a : H} (ha : a ∈ T.grading x) :
    (layer T l hn g hg : H →ₗ[k] R) a = if l x = n then pointHom g a else 0 := by
  change pointHom g (part T (fun x => l x = n) a) = _
  rw [part_of_mem T (fun x => l x = n) ha]
  split_ifs
  · rfl
  · exact map_zero _

/-- Equal points have equal tangent vectors. -/
theorem layer_congr {n : ℕ} (hn : 0 < n) {g g' : Points k H R}
    (hg : ∀ a ∈ levelIdeal T l n, pointHom g a = 0)
    (hg' : ∀ a ∈ levelIdeal T l n, pointHom g' a = 0)
    (h : ∀ x, l x = n → ∀ a ∈ T.grading x, pointHom g a = pointHom g' a) :
    layer T l hn g hg = layer T l hn g' hg' := by
  refine Subtype.ext (linearMap_ext_grading T fun x a ha => ?_)
  rw [layer_of_mem T l hn g hg ha, layer_of_mem T l hn g' hg' ha]
  split_ifs with hx
  · exact h x hx a ha
  · rfl

/-- The tangent vector of a product is the sum. -/
theorem layer_mul {n : ℕ} (hn : 0 < n) {g g' : Points k H R}
    (hg : ∀ a ∈ levelIdeal T l n, pointHom g a = 0)
    (hg' : ∀ a ∈ levelIdeal T l n, pointHom g' a = 0)
    (hgg' : ∀ a ∈ levelIdeal T l n, pointHom (g * g') a = 0) :
    layer T l hn (g * g') hgg' = layer T l hn g hg + layer T l hn g' hg' := by
  classical
  refine Subtype.ext (linearMap_ext_grading T fun x a ha => ?_)
  rw [Submodule.coe_add, LinearMap.add_apply, layer_of_mem T l hn _ _ ha,
    layer_of_mem T l hn _ _ ha, layer_of_mem T l hn _ _ ha]
  split_ifs with hx
  swap
  · rw [add_zero]
  conv_rhs => rw [← mul_one g, ← one_mul g']
  rw [pointHom_mul, pointHom_mul, pointHom_mul]
  have hm := T.comul_mem x ha
  generalize Coalgebra.comul (R := k) a = z at hm
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, hyw, b, hb, c, hc, rfl⟩ := hz
    have hl : l y + l w = n := by rw [← map_add, hyw, hx]
    simp only [Algebra.TensorProduct.lift_tmul, pointHom_one]
    by_cases hy : l y = 0
    · rw [pointHom_of_level T l hg (by omega) hb, counit_eq_zero_of_degree T l hc (by omega)]
      simp
    by_cases hw : l w = 0
    · rw [pointHom_of_level T l hg' (by omega) hc, counit_eq_zero_of_degree T l hb (by omega)]
      simp
    rw [counit_eq_zero_of_degree T l hb hy, counit_eq_zero_of_degree T l hc hw, map_zero, mul_zero,
      zero_mul, add_zero]
    rcases lt_or_ge (l y) n with hy' | hy'
    · rw [pointHom_of_level T l hg hy' hb, counit_eq_zero_of_degree T l hb hy, map_zero, zero_mul]
    · rw [pointHom_of_level T l hg' (show l w < n by omega) hc, counit_eq_zero_of_degree T l hc hw,
        map_zero, mul_zero]
  | zero => simp
  | add z z' _ _ hz hz' => simp only [map_add, hz, hz']; ring
  | smul c z _ hz => simp only [map_smul, hz, smul_add]

/-- The points of level `n` with zero tangent vector are those of level `n + 1`. -/
theorem layer_eq_zero_iff {n : ℕ} (hn : 0 < n) {g : Points k H R}
    (hg : ∀ a ∈ levelIdeal T l n, pointHom g a = 0) :
    layer T l hn g hg = 0 ↔ ∀ a ∈ levelIdeal T l (n + 1), pointHom g a = 0 := by
  rw [forall_levelIdeal_iff]
  refine ⟨fun h x hx a ha => ?_, fun h => Subtype.ext (linearMap_ext_grading T fun x a ha => ?_)⟩
  · rcases (Int.lt_add_one_iff.1 (show l x < n + 1 by exact_mod_cast hx)).lt_or_eq with hx | hx
    · rw [pointHom_of_level T l hg hx ha, pointHom_one]
    · have h' := layer_of_mem T l hn g hg ha
      rw [h, if_pos hx] at h'
      rw [pointHom_one, counit_eq_zero_of_degree T l ha (by omega), map_zero]
      exact h'.symm
  · rw [layer_of_mem T l hn g hg ha]
    split_ifs with hx
    · rw [h x (by push_cast; omega) a ha, pointHom_one,
        counit_eq_zero_of_degree T l ha (by omega), map_zero]
      rfl
    · rfl

/-- The adjoint action on tangent vectors, through the conjugation coaction. -/
theorem tangentAdjoint_apply (g : Points k H R) (D : tangentSpace k H R) (a : H) :
    (tangentAdjoint g D : H →ₗ[k] R) a = (Algebra.TensorProduct.lift (tangentAlgHom D)
      ((inlAlgHom k R).comp (pointHom g)) (fun _ _ => Commute.all _ _)
      (conjugationCoaction k H a)).snd := by
  have h := congrArg (fun p => (pointHom p a).snd) (tangentPoint_tangentAdjoint g D)
  rw [pointHom_conj] at h
  exact (snd_tangentAlgHom _ a).symm.trans h

/-- The attractor acts on the tangent vectors of level `n` linearly, through its retraction onto
the fixed subgroup. -/
theorem layer_conj {n : ℕ} (hn : 0 < n) (p : Points k (H ⧸ attractorIdeal T l) R) {u : Points k H R}
    (hu : ∀ a ∈ levelIdeal T l n, pointHom u a = 0) :
    layer T l hn (subgroupPoints _ p * u * (subgroupPoints _ p)⁻¹)
        (conj_levelIdeal T l n (fun _ ha => subgroupPoints_vanish _ p ha) hu) =
      tangentAdjoint (subgroupPoints _ (contract T l 0 p)) (layer T l hn u hu) := by
  classical
  have hp : ∀ a ∈ attractorIdeal T l, pointHom (subgroupPoints _ p) a = 0 := fun _ ha =>
    subgroupPoints_vanish _ p ha
  have hp0 : ∀ w, ∀ c ∈ T.grading w, pointHom (subgroupPoints _ (contract T l 0 p)) c =
      if l w = 0 then pointHom (subgroupPoints _ p) c else 0 := fun w c hc => by
    rcases lt_trichotomy (l w) 0 with hw | hw | hw
    · rw [if_neg hw.ne]
      exact pointHom_eq_zero_of_neg T l (fun _ ha => subgroupPoints_vanish _ _ ha) hw hc
    · rw [if_pos hw]
      refine (pointHom_contract_of_mem T l 0 p hc hw.ge).trans ?_
      rw [hw, Int.toNat_zero, pow_zero, one_mul]
      rfl
    · rw [if_neg hw.ne']
      refine (pointHom_contract_of_mem T l 0 p hc hw.le).trans ?_
      rw [zero_pow (by omega), zero_mul]
  refine Subtype.ext (linearMap_ext_grading T fun x a ha => ?_)
  rw [layer_of_mem T l hn _ _ ha, tangentAdjoint_apply]
  have hm := conjugationCoaction_mem T ha
  have h1 : l x = n → Algebra.TensorProduct.lift (pointHom (1 : Points k H R))
      (pointHom (subgroupPoints _ p)) (fun _ _ => Commute.all _ _)
      (conjugationCoaction k H a) = 0 := fun hx => by
    rw [← pointHom_conj, mul_one, mul_inv_cancel, pointHom_one,
      counit_eq_zero_of_degree T l ha (by omega), map_zero]
  rw [pointHom_conj]
  suffices h : (if l x = n then Algebra.TensorProduct.lift (pointHom u)
      (pointHom (subgroupPoints _ p)) (fun _ _ => Commute.all _ _) (conjugationCoaction k H a) -
        Algebra.TensorProduct.lift (pointHom (1 : Points k H R))
          (pointHom (subgroupPoints _ p)) (fun _ _ => Commute.all _ _)
          (conjugationCoaction k H a) else 0) = (Algebra.TensorProduct.lift
        (tangentAlgHom (layer T l hn u hu))
        ((inlAlgHom k R).comp (pointHom (subgroupPoints _ (contract T l 0 p))))
        (fun _ _ => Commute.all _ _) (conjugationCoaction k H a)).snd by
    rw [← h]
    split_ifs with hx
    · rw [h1 hx, sub_zero]
    · rfl
  generalize conjugationCoaction k H a = z at hm
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, hyw, b, hb, c, hc, rfl⟩ := hz
    have hl : l y + l w = l x := by rw [← map_add, hyw]
    have hs : (Algebra.TensorProduct.lift (tangentAlgHom (layer T l hn u hu))
        ((inlAlgHom k R).comp (pointHom (subgroupPoints _ (contract T l 0 p))))
        (fun _ _ => Commute.all _ _) (b ⊗ₜ[k] c)).snd = (if l y = n then pointHom u b else 0) *
          if l w = 0 then pointHom (subgroupPoints _ p) c else 0 := by
      rw [Algebra.TensorProduct.lift_tmul, ← hp0 w c hc, ← layer_of_mem T l hn u hu hb]
      simp [snd_tangentAlgHom, mul_comm]
    rw [hs, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, pointHom_one]
    rcases lt_trichotomy (l w) 0 with hw | hw | hw
    · rw [pointHom_eq_zero_of_neg T l hp hw hc, if_neg hw.ne]
      simp
    · rw [if_pos hw, show l x = l y by omega]
      split_ifs with hy
      · rw [counit_eq_zero_of_degree T l hb (by omega), map_zero, zero_mul, sub_zero]
      · rw [zero_mul]
    · rw [if_neg hw.ne', mul_zero]
      split_ifs with hx
      · rw [pointHom_of_level T l hu (by omega) hb, sub_self]
      · rfl
  | zero => simp
  | add z z' _ _ hz hz' =>
    simp only [map_add, TrivSqZeroExt.snd_add, ← hz, ← hz']
    split_ifs
    · ring
    · simp
  | smul c z _ hz =>
    simp only [map_smul, TrivSqZeroExt.snd_smul, ← hz]
    split_ifs
    · rw [smul_sub]
    · simp

/-- The tangent vector is natural in the algebra. -/
theorem layer_pointsMap {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) {n : ℕ}
    (hn : 0 < n) {g : Points k H R} (hg : ∀ a ∈ levelIdeal T l n, pointHom g a = 0)
    (hg' : ∀ a ∈ levelIdeal T l n, pointHom (pointsMap k H φ g) a = 0) :
    layer T l hn (pointsMap k H φ g) hg' = tangentBaseChange φ (layer T l hn g hg) :=
  rfl

/-- In characteristic zero every tangent vector of degree `n` comes from a point of level `n`. -/
theorem exists_layer_eq [CharZero k] {n : ℕ} (hn : 0 < n) (D : tangentSpace k H R)
    (hD : ∀ x, l x ≠ n → ∀ a ∈ T.grading x, (D : H →ₗ[k] R) a = 0) :
    ∃ (g : Points k H R) (hg : ∀ a ∈ levelIdeal T l n, pointHom g a = 0),
      layer T l hn g hg = D := by
  classical
  have hA := isPositiveGrading_unipotent T l
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k)
    (restrictAction (isStable_unipotentIdeal T l)).grading
  choose e he he' using fun i => exists_mem_grading (isStable_unipotentIdeal T l) (G.elem_mem i)
  have hU : ∀ D : tangentSpace k H R, (∀ x, l x ≠ n → ∀ a ∈ T.grading x, (D : H →ₗ[k] R) a = 0) →
      ∃ u, subgroupPoints (unipotentIdeal T l) u = tangentPoint D := fun D hD => by
    refine exists_subgroupPoints_eq _ ?_
    rw [← levelIdeal_one]
    refine (forall_levelIdeal_iff T l 1 _).2 fun x hx a ha => ?_
    refine TrivSqZeroExt.ext (fst_tangentAlgHom D a) ((snd_tangentAlgHom D a).trans ?_)
    rw [hD x (by push_cast at hx; omega) a ha, pointHom_one]
    rfl
  let c : I → R := fun i => if l (G.degree i) = n then (D : H →ₗ[k] R) (e i) else 0
  let g : Points k (H ⧸ unipotentIdeal T l) R := (G.pointsEquiv hA).symm c
  have hc : ∀ i, pointHom (subgroupPoints _ g) (e i) = c i := fun i => by
    have h := congrFun (G.coord_pointsEquiv_symm hA c) i
    rwa [Generators.coord, ← he' i] at h
  have hg : ∀ a ∈ levelIdeal T l n, pointHom (subgroupPoints _ g) a = 0 := by
    refine (forall_levelIdeal_iff T l n _).2 fun x hx a ha => ?_
    have h : g ∈ G.level hA n := (G.mem_level_iff hA).2 fun i hi =>
      (congrFun (G.coord_pointsEquiv_symm hA c) i).trans (if_neg hi.ne)
    exact (Generators.Agree.eq_of_mem G hA h hx (mk_mem_grading _ ha)).trans (by
      rw [pointHom_one, pointHom_one]; rfl)
  refine ⟨subgroupPoints _ g, hg, tangentPoint_injective ?_⟩
  obtain ⟨u, hu⟩ := hU (layer T l hn _ hg) fun x hx a ha => by
    rw [layer_of_mem T l hn _ hg ha, if_neg hx]
  obtain ⟨v, hv⟩ := hU D hD
  rw [← hu, ← hv]
  congr 1
  refine G.ext_coord hA fun i => ?_
  have hu' := congrArg (pointHom · (e i)) hu
  have hv' := congrArg (pointHom · (e i)) hv
  rw [Generators.coord, Generators.coord, ← he' i]
  refine hu'.trans (Eq.trans ?_ hv'.symm)
  refine TrivSqZeroExt.ext ((fst_tangentAlgHom _ _).trans (fst_tangentAlgHom _ _).symm)
    ((snd_tangentAlgHom _ _).trans (Eq.trans ?_ (snd_tangentAlgHom _ _).symm))
  rw [layer_of_mem T l hn _ hg (he i), hc]
  by_cases h : l (G.degree i) = n
  · rw [if_pos h]
    exact if_pos h
  · rw [if_neg h, hD _ h _ (he i)]

end SatakeTheory.Parabolic
