/-
Two-cycles on tori are boundaries up to an error of any small norm, by averaged cones.
-/
import Canon.Lemmas.SingularHomology.Bounded.ConvexCone
import Canon.Lemmas.SingularHomology.SweptAngle
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Chains

/-!
# Cycles on tori are boundaries up to small error

Let a subset `B` be homeomorphic to finitely many tori.  The average of the cones in the plane
over a lift of a simplex, from the lattice points of a large square, changes little when the lift
is moved by a lattice vector.  So the averaged cone of a cycle `b` of positive dimension in `B`
has norm at most `‖b‖` and its boundary differs from `b` by an error of small norm.

Route: Følner averages stand for the uniform boundary condition of amenable groups; for infinite
chains the error may be carried further and further, so no exact filling is needed.

## Main results

* `Manifold3.OpenVolume.exists_almost_filling`: the statement.
-/

noncomputable section

open AlgebraicTopology Set SingularSubdivision TopManifold Finset
open Manifold3.GromovThurston

universe u

namespace Manifold3.OpenVolume

/-- The cone commutes with translations. -/
theorem convexCone_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (x g : F) (σ : C(Splx n, F)) (t : Splx (n + 1)) :
    convexCone x (translate g σ) t = convexCone (x - g) σ t + g := by
  show t 0 • x + (1 - t 0) • (σ (tailPoint t) + g) =
    t 0 • (x - g) + (1 - t 0) • σ (tailPoint t) + g
  module

/-- The two names of the inclusion of a face agree. -/
theorem stdFace_eq_face {n : ℕ} (i : Fin (n + 2)) : stdFace i = face n i := rfl

/-- Two continuous lifts to the line of one map of a simplex to the circle differ by one multiple
of `2π`. -/
theorem exists_int_of_circleExp_eq {n : ℕ} {F G : C(Splx n, ℝ)}
    (h : ∀ t, Circle.exp (F t) = Circle.exp (G t)) :
    ∃ m : ℤ, ∀ t, F t = G t + m * (2 * Real.pi) := by
  have : PreconnectedSpace (Splx n) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h (stdSimplex.vertex 0))
  refine ⟨m, fun t => ?_⟩
  have h' := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => F s)
    (g₂ := fun s => G s + m * (2 * Real.pi)) F.continuous (G.continuous.add continuous_const)
    (funext fun s => by simp [Circle.exp_add, h s])
    (stdSimplex.vertex 0) hm
  exact congrFun h' t

section Average

variable {V : Type*} [AddCommGroup V] (p : V → ℝ) (hadd : ∀ x y, p (x + y) ≤ p x + p y)
  (hneg : ∀ x, p (-x) = p x) (h0 : p 0 = 0)

include hadd hneg h0 in
/-- Moving a sum over `0, …, N - 1` by `m` changes it by at most `2 |m|` terms. -/
theorem apply_sum_range_sub_le {K : ℝ} (f : ℤ → V) (hf : ∀ j, p (f j) ≤ K) (N : ℕ) (m : ℤ) :
    p (∑ j ∈ range N, f (j + m) - ∑ j ∈ range N, f j) ≤ 2 * |(m : ℝ)| * K := by
  have hK : 0 ≤ K := by
    have h := hadd (f 0) (-f 0)
    rw [add_neg_cancel, h0, hneg] at h
    linarith [hf 0]
  have one : ∀ k : ℤ, p (∑ j ∈ range N, f (j + (k + 1)) - ∑ j ∈ range N, f (j + k)) ≤ 2 * K := by
    intro k
    rw [← Finset.sum_sub_distrib]
    have e : ∑ j ∈ range N, (f (j + (k + 1)) - f (j + k)) =
        f ((N : ℕ) + k) - f ((0 : ℕ) + k) := by
      rw [← Finset.sum_range_sub (fun j : ℕ => f (j + k)) N]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring_nf
    rw [e, sub_eq_add_neg]
    refine (hadd _ _).trans ?_
    rw [hneg, two_mul]
    exact add_le_add (hf _) (hf _)
  induction m using Int.induction_on with
  | zero => simp [h0]
  | succ i ih =>
    have h := hadd (∑ j ∈ range N, f (j + ((i : ℤ) + 1)) - ∑ j ∈ range N, f (j + i))
      (∑ j ∈ range N, f (j + i) - ∑ j ∈ range N, f j)
    rw [sub_add_sub_cancel] at h
    have hb := one i
    have e : |(((i : ℤ) + 1 : ℤ) : ℝ)| = |((i : ℤ) : ℝ)| + 1 := by
      push_cast
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rw [e]
    nlinarith
  | pred i ih =>
    have h := hadd (-(∑ j ∈ range N, f (j + ((-(i : ℤ) - 1) + 1)) -
        ∑ j ∈ range N, f (j + (-(i : ℤ) - 1))))
      (∑ j ∈ range N, f (j + -(i : ℤ)) - ∑ j ∈ range N, f j)
    rw [hneg, sub_add_cancel (-(i : ℤ)) 1, neg_sub, sub_add_sub_cancel] at h
    have hb := one (-(i : ℤ) - 1)
    rw [sub_add_cancel (-(i : ℤ)) 1] at hb
    have e : |((-(i : ℤ) - 1 : ℤ) : ℝ)| = |((-(i : ℤ) : ℤ) : ℝ)| + 1 := by
      push_cast
      rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ i by positivity),
        abs_of_nonpos (show -(i : ℝ) - 1 ≤ 0 by linarith [i.cast_nonneg (α := ℝ)])]
      ring
    rw [e]
    nlinarith

end Average

variable {M : Type u} [TopologicalSpace M] {B : Set M} {k n : ℕ}

/-- The plane over the `i`-th torus. -/
def planeMap (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (i : Fin k) : C(ℝ × ℝ, M) :=
  ⟨fun p => (e.symm (i, (Circle.exp p.1, Circle.exp p.2)) : M), continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_const.prodMk ((Circle.exp.continuous.comp continuous_fst)
      |>.prodMk (Circle.exp.continuous.comp continuous_snd))))⟩

/-- A lattice vector. -/
def latticePoint (a b : ℤ) : ℝ × ℝ := (a * (2 * Real.pi), b * (2 * Real.pi))

/-- The map of the plane is periodic. -/
theorem planeMap_add (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (i : Fin k) (p : ℝ × ℝ) (a b : ℤ) :
    planeMap e i (p + latticePoint a b) = planeMap e i p := by
  simp [planeMap, latticePoint, Circle.exp_add]

/-- A simplex in `B` lifts to one of the planes. -/
theorem exists_planeLift (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (σ : C(Splx n, M))
    (hσ : Set.range σ ⊆ B) :
    ∃ (i : Fin k) (F : C(Splx n, ℝ × ℝ)), (planeMap e i).comp F = σ := by
  have : PreconnectedSpace (Splx n) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  let s : C(Splx n, Fin k × (Circle × Circle)) :=
    ⟨fun t => e ⟨σ t, hσ ⟨t, rfl⟩⟩, e.continuous.comp (σ.continuous.subtype_mk _)⟩
  have hconst : ∀ t, (s t).1 = (s (stdSimplex.vertex 0)).1 := fun t =>
    PreconnectedSpace.constant (f := fun x => (s x).1) this (continuous_fst.comp s.continuous)
  obtain ⟨F₁, h₁⟩ := TopCat.exists_circleSimplexLift
    (n := n) ((ContinuousMap.fst.comp ContinuousMap.snd).comp s)
  obtain ⟨F₂, h₂⟩ := TopCat.exists_circleSimplexLift
    (n := n) ((ContinuousMap.snd.comp ContinuousMap.snd).comp s)
  refine ⟨(s (stdSimplex.vertex 0)).1, F₁.prodMk F₂, ContinuousMap.ext fun t => ?_⟩
  show (e.symm ((s (stdSimplex.vertex 0)).1, (Circle.exp (F₁ t), Circle.exp (F₂ t))) : M) = σ t
  rw [h₁ t, h₂ t, ← hconst t]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨σ t, hσ ⟨t, rfl⟩⟩)

/-- Two lifts of one simplex lie over one torus and differ by a lattice vector. -/
theorem exists_lattice_of_planeMap_eq (e : ↥B ≃ₜ Fin k × (Circle × Circle)) {i j : Fin k}
    {F G : C(Splx n, ℝ × ℝ)} (h : (planeMap e i).comp F = (planeMap e j).comp G) :
    i = j ∧ ∃ a b : ℤ, F = translate (latticePoint a b) G := by
  have h' : ∀ t, (i, (Circle.exp (F t).1, Circle.exp (F t).2)) =
      (j, (Circle.exp (G t).1, Circle.exp (G t).2)) := fun t =>
    e.symm.injective (Subtype.ext (ContinuousMap.congr_fun h t))
  obtain ⟨a, ha⟩ := exists_int_of_circleExp_eq (F := ContinuousMap.fst.comp F)
    (G := ContinuousMap.fst.comp G) fun t => congrArg (fun q => q.2.1) (h' t)
  obtain ⟨b, hb⟩ := exists_int_of_circleExp_eq (F := ContinuousMap.snd.comp F)
    (G := ContinuousMap.snd.comp G) fun t => congrArg (fun q => q.2.2) (h' t)
  exact ⟨congrArg Prod.fst (h' (stdSimplex.vertex 0)), a, b,
    ContinuousMap.ext fun t => Prod.ext (ha t) (hb t)⟩

/-- The sum of the cones over a lift from the lattice points of a square. -/
def coneSum (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (N : ℕ) (i : Fin k) (F : C(Splx n, ℝ × ℝ)) :
    (singularChainComplexB ℝ (univ : Set M)).X (n + 1) :=
  ∑ a ∈ range N, ∑ b ∈ range N, simplexTerm ((planeMap e i).comp (convexCone (latticePoint a b) F))

/-- Moving the lift by a lattice vector moves the sum of cones by few terms. -/
theorem chainNorm_coneSum_translate_sub_le (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (N : ℕ)
    (i : Fin k) (F : C(Splx n, ℝ × ℝ)) (c d : ℤ) :
    relativeChainNorm univ ∅ (n + 1)
        (coneSum e N i (translate (latticePoint c d) F) - coneSum e N i F) ≤
      2 * (|(c : ℝ)| + |(d : ℝ)|) * N := by
  set f : ℤ → ℤ → (singularChainComplexB ℝ (univ : Set M)).X (n + 1) := fun a b =>
    simplexTerm ((planeMap e i).comp (convexCone (latticePoint a b) F))
  have h1 : coneSum e N i (translate (latticePoint c d) F) =
      ∑ a ∈ range N, ∑ b ∈ range N, f (a + -c) (b + -d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    refine congrArg simplexTerm (ContinuousMap.ext fun t => ?_)
    simp only [ContinuousMap.comp_apply]
    rw [convexCone_translate, planeMap_add]
    congr 2
    simp only [latticePoint, Prod.mk_sub_mk]
    push_cast
    ring_nf
  set p : (singularChainComplexB ℝ (univ : Set M)).X (n + 1) → ℝ :=
    fun x => relativeChainNorm univ ∅ (n + 1) x
  have hadd : ∀ x y, p (x + y) ≤ p x + p y := relativeChainNorm_add_le
  have hneg : ∀ x, p (-x) = p x := relativeChainNorm_neg
  have h0 : p 0 = 0 := relativeChainNorm_zero
  have hf : ∀ a b, p (f a b) ≤ 1 := fun a b => chainNorm_simplexTerm_le _
  have row : ∀ g : ℤ → (singularChainComplexB ℝ (univ : Set M)).X (n + 1), (∀ j, p (g j) ≤ 1) →
      p (∑ j ∈ range N, g j) ≤ N := fun g hg => by
    refine (relativeChainNorm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun (j : ℕ) _ => hg j).trans ?_)
    simp
  have hA : p (∑ a ∈ range N, ∑ b ∈ range N, f (a + -c) (b + -d) -
      ∑ a ∈ range N, ∑ b ∈ range N, f a (b + -d)) ≤ 2 * |(c : ℝ)| * N := by
    have h := apply_sum_range_sub_le p hadd hneg h0 (fun a => ∑ b ∈ range N, f a (b + -d))
      (fun a => row (fun b => f a (b + -d)) fun b => hf _ _) N (-c)
    simpa using h
  have hB : p (∑ a ∈ range N, ∑ b ∈ range N, f a (b + -d) -
      ∑ a ∈ range N, ∑ b ∈ range N, f a b) ≤ 2 * |(d : ℝ)| * N := by
    rw [← Finset.sum_sub_distrib]
    refine (relativeChainNorm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => 2 * |((-d : ℤ) : ℝ)| * 1) fun (a : ℕ) _ =>
      apply_sum_range_sub_le p hadd hneg h0 (fun b => f a b) (fun b => hf _ _) N (-d)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [abs_neg]
    exact le_of_eq (by ring)
  have h2 : coneSum e N i F = ∑ a ∈ range N, ∑ b ∈ range N, f a b := rfl
  rw [h1, h2]
  calc p _ = p ((_ - ∑ a ∈ range N, ∑ b ∈ range N, f a (b + -d)) +
        (∑ a ∈ range N, ∑ b ∈ range N, f a (b + -d) - _)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := hadd _ _
    _ ≤ 2 * |(c : ℝ)| * N + 2 * |(d : ℝ)| * N := add_le_add hA hB
    _ = _ := by ring

/-- A chosen lift of a simplex of `B`: the torus and the map to its plane. -/
def planeLift (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (σ : C(Splx n, M))
    (h : Set.range σ ⊆ B) : Fin k × C(Splx n, ℝ × ℝ) :=
  ((exists_planeLift e σ h).choose, (exists_planeLift e σ h).choose_spec.choose)

/-- The chosen lift lifts. -/
theorem planeMap_comp_planeLift (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (σ : C(Splx n, M))
    (h : Set.range σ ⊆ B) : (planeMap e (planeLift e σ h).1).comp (planeLift e σ h).2 = σ :=
  (exists_planeLift e σ h).choose_spec.choose_spec

open Classical in
/-- The averaged cone over a simplex of `B`; zero on the others. -/
def averageCone (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (N : ℕ) (σ : C(Splx n, M)) :
    (singularChainComplexB ℝ (univ : Set M)).X (n + 1) :=
  if h : Set.range σ ⊆ B then
    ((N : ℝ) ^ 2)⁻¹ • coneSum e N (planeLift e σ h).1 (planeLift e σ h).2
  else 0

/-- The averaged cone lies in `B` and has norm at most one. -/
theorem averageCone_spec (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (N : ℕ) (σ : C(Splx n, M)) :
    averageCone e N σ ∈ chainsOn B (n + 1) ∧
      relativeChainNorm univ ∅ (n + 1) (averageCone e N σ) ≤ 1 := by
  classical
  rw [averageCone]
  split_ifs with h
  · refine ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      simplexTerm_mem (Set.range_subset_iff.2 fun t => (e.symm _).2)), ?_⟩
    rw [relativeChainNorm_smul, abs_of_nonneg (by positivity)]
    have hN : relativeChainNorm univ ∅ (n + 1)
        (coneSum e N (planeLift e σ h).1 (planeLift e σ h).2) ≤ (N : ℝ) ^ 2 := by
      refine (relativeChainNorm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ =>
        (relativeChainNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ => chainNorm_simplexTerm_le _)).trans ?_)
      simp [pow_two]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    · rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact hN
  · exact ⟨zero_mem _, by rw [relativeChainNorm_zero]; exact zero_le_one⟩

/-- **The boundary of an averaged cone**: the simplex, less the averaged cones over its faces, up
to an error of norm at most `L / N`. -/
theorem exists_averageCone_error (e : ↥B ≃ₜ Fin k × (Circle × Circle)) (σ : C(Splx (n + 1), M))
    (hσ : Set.range σ ⊆ B) :
    ∃ L : ℝ, ∀ N : ℕ, 0 < N → relativeChainNorm univ ∅ (n + 1)
      (simplexTerm σ -
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • averageCone e N (σ.comp (stdFace i)) -
        ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom (averageCone e N σ)) ≤
      L / N := by
  classical
  obtain ⟨⟨i₀, F⟩, hlift⟩ : ∃ p, planeLift e σ hσ = p := ⟨_, rfl⟩
  have hF : (planeMap e i₀).comp F = σ := by
    have h := planeMap_comp_planeLift e σ hσ
    rwa [hlift] at h
  have hface : ∀ i, Set.range (σ.comp (stdFace i)) ⊆ B := fun i =>
    Set.range_subset_iff.2 fun t => hσ ⟨stdFace i t, rfl⟩
  have hdiff : ∀ i, ∃ a b : ℤ, planeLift e _ (hface i) =
      (i₀, translate (latticePoint a b) (F.comp (face n i))) := fun i => by
    obtain ⟨hi, a, b, hab⟩ := exists_lattice_of_planeMap_eq e
      ((planeMap_comp_planeLift e _ (hface i)).trans
        (show σ.comp (stdFace i) = (planeMap e i₀).comp (F.comp (face n i)) by
          rw [← ContinuousMap.comp_assoc, hF, stdFace_eq_face]))
    exact ⟨a, b, Prod.ext hi hab⟩
  choose a b hab using hdiff
  refine ⟨∑ i : Fin (n + 2), 2 * (|(a i : ℝ)| + |(b i : ℝ)|), fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- the boundary of one cone
  have hone : ∀ x : ℝ × ℝ, ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom
      (simplexTerm ((planeMap e i₀).comp (convexCone x F))) = simplexTerm σ -
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          simplexTerm ((planeMap e i₀).comp (convexCone x (F.comp (face n i)))) := fun x => by
    rw [d_simplexTerm, Fin.sum_univ_succ]
    simp only [stdFace_eq_face, ContinuousMap.comp_assoc, convexCone_comp_face_zero,
      convexCone_comp_face_succ, hF, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ',
      neg_one_mul, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hd : ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom (averageCone e N σ) =
      simplexTerm σ - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((N : ℝ) ^ 2)⁻¹ • coneSum e N i₀ (F.comp (face n i))) := by
    rw [averageCone, dif_pos hσ, hlift, map_smul, coneSum]
    simp only [map_sum, hone, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      smul_sub, smul_smul]
    congr 1
    · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, ← pow_two,
        inv_mul_cancel₀ (by positivity), one_smul]
    · simp only [coneSum, Finset.smul_sum, smul_comm (((N : ℝ) ^ 2)⁻¹) ((-1 : ℤ) ^ _)]
      rw [Finset.sum_comm (s := Finset.univ)]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hd, show ∀ s T U : (singularChainComplexB ℝ (univ : Set M)).X (n + 1),
    s - T - (s - U) = U - T from fun s T U => by abel, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (relativeChainNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [averageCone, dif_pos (hface i), hab, ← smul_sub, ← smul_sub,
    relativeChainNorm_neg_one_pow_zsmul, relativeChainNorm_smul, abs_of_nonneg (by positivity),
    ← relativeChainNorm_neg, neg_sub]
  refine (mul_le_mul_of_nonneg_left
    (chainNorm_coneSum_translate_sub_le e N i₀ _ (a i) (b i)) (by positivity)).trans
    (le_of_eq ?_)
  field_simp

/-- **Cycles on tori are almost boundaries.**  For a cycle `b` of positive dimension in a subset
homeomorphic to finitely many tori and `δ > 0`, a chain `u` of the subset of norm at most `‖b‖`
has `‖b - ∂u‖ ≤ δ`. -/
theorem exists_almost_filling (e : ↥B ≃ₜ Fin k × (Circle × Circle))
    (b : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)) (hbB : b ∈ chainsOn B (n + 1))
    (hb : ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom b = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ∈ chainsOn B (n + 2),
      relativeChainNorm univ ∅ (n + 2) u ≤ relativeChainNorm univ ∅ (n + 1) b ∧
      relativeChainNorm univ ∅ (n + 1)
        (b - ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom u) ≤ δ := by
  classical
  set S := (finite_chainCoefficient_ne_zero (n + 1) b).toFinset with hSdef
  have hS : ∀ σ, chainCoefficient (n + 1) b σ ≠ 0 → σ ∈ S := fun σ hσ =>
    (finite_chainCoefficient_ne_zero (n + 1) b).mem_toFinset.2 hσ
  have hSB : ∀ σ ∈ S, Set.range σ ⊆ B := fun σ hσ =>
    range_subset_of_mem hbB ((finite_chainCoefficient_ne_zero (n + 1) b).mem_toFinset.1 hσ)
  choose! L hL using fun (σ : C(Splx (n + 1), M)) (h : Set.range σ ⊆ B) =>
    exists_averageCone_error e σ h
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ σ ∈ S, |chainCoefficient (n + 1) b σ| * |L σ|) / δ)
  have hN0 : 0 < N + 1 := N.succ_pos
  set M₀ := N + 1
  obtain ⟨Λ, hΛ⟩ := exists_linearMap (V := (singularChainComplexB ℝ (univ : Set M)).X (n + 1))
    (averageCone (n := n) e M₀)
  obtain ⟨U, hU⟩ := exists_linearMap (V := (singularChainComplexB ℝ (univ : Set M)).X (n + 2))
    (averageCone (n := n + 1) e M₀)
  refine ⟨U b, ?_, ?_, ?_⟩
  · rw [eq_sum_simplexTerm b hS, map_sum]
    exact Submodule.sum_mem _ fun σ _ => by
      rw [map_smul, hU]
      exact Submodule.smul_mem _ _ (averageCone_spec e M₀ σ).1
  · refine (chainNorm_map_le U b (K := 1) fun σ _ => ?_).trans_eq (one_mul _)
    rw [hU]
    exact (averageCone_spec e M₀ σ).2
  · set d₁ := ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom
    set d₂ := ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom
    set W : _ →ₗ[ℝ] (singularChainComplexB ℝ (univ : Set M)).X (n + 1) :=
      LinearMap.id - Λ.comp d₁ - d₂.comp U with hWdef
    have hW : b - d₂ (U b) = W b := by
      simp [W, d₁, hb]
    rw [hW, eq_sum_simplexTerm b hS, map_sum]
    refine (relativeChainNorm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun σ => |chainCoefficient (n + 1) b σ| *
      (|L σ| / M₀)) fun σ hσ => ?_) ?_
    · rw [map_smul, relativeChainNorm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans ?_ ((hL σ (hSB σ hσ) M₀ hN0).trans
        (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)))
      refine le_of_eq (congrArg _ ?_)
      simp only [W, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hU, d₁, d₂,
        d_simplexTerm, map_sum, map_zsmul, hΛ]
    · simp only [← mul_div_assoc, ← Finset.sum_div]
      rw [div_le_iff₀ (Nat.cast_pos.2 hN0)]
      rw [div_lt_iff₀ hδ] at hN
      push_cast [M₀]
      nlinarith

end Manifold3.OpenVolume
