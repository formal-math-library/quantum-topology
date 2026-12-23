/-
The positive tetrahedra of a D-triangulation from signs that cancel across every face.
-/
import Canon.QuantumHyperbolic.StateSum
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SpineCalculus.DoubledSphereOrientation
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Signs of tetrahedra that cancel across the faces

Let `T` be a D-triangulation of a connected space with charts in `ℝ³` and give each tetrahedron a
sign such that, with the branching, the two signed copies of every face cancel.  The signed sum
of the tetrahedra is then a cycle, and its local classes are a locally consistent family which is
at every barycentre the signed class of one tetrahedron.  That class is a generator, as an open
tetrahedron is an open subset.  So the family is one of the two orientations, and the signs are
those of the branching for an orientation or its opposite.

## Main definitions

* `QuantumHyperbolic.SignPattern.openChart`: an open tetrahedron as the image of `ℝ³`.
* `QuantumHyperbolic.SignPattern.family`: the local classes of the signed sum.

## Main results

* `QuantumHyperbolic.SignPattern.ofSimplex_eq_or_neg`: the class of a tetrahedron at its
  barycentre is an orientation or its negative.
* `QuantumHyperbolic.forall_isPositive_iff_or`: the signs are those of the branching, up to one
  common change.
-/

noncomputable section

open AlgebraicTopology Set TuraevViro Module

namespace QuantumHyperbolic

variable {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)

namespace SignPattern

open SpineCalculus.DoubledSphere (frame affine_frame affine_frame_eq_zero_iff
  linearIndependent_frame
  sign_of_generators)

/-- The coordinates of a point after a permutation of the vertices. -/
theorem map_equiv_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (x : stdSimplex ℝ α)
    (b : β) : (stdSimplex.map e x).1 b = x.1 (e.symm b) := by
  classical
  change FunOnFinite.linearMap ℝ ℝ e x.1 b = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single (e.symm b)]
  · intro c hc hne
    simp at hc
    exact absurd (by rw [← hc, e.symm_apply_apply]) hne
  · intro h; simp at h

/-- A gluing joins only points with a coordinate zero, so a point of an open tetrahedron is glued
to itself only. -/
theorem eq_of_eqvGen {p q : Σ t : T.tri.Tet, truncatedTetrahedron (T.tri.ideal t)}
    (h : Relation.EqvGen (GlueStep T.tri.side T.tri.perm T.tri.ideal) p q) :
    ((∀ a, 0 < (p.2 : Fin 4 → ℝ) a) ∨ ∀ a, 0 < (q.2 : Fin 4 → ℝ) a) → p = q := by
  induction h with
  | rel p q h =>
    obtain ⟨f, -, h0, -, hq⟩ := h
    rintro (hp | hp)
    · exact absurd h0 (hp _).ne'
    · have := hp (T.tri.perm f (T.tri.side (f, false)).2)
      rw [hq] at this
      simp [h0] at this
  | refl => exact fun _ => rfl
  | symm _ _ _ ih => exact fun h => (ih h.symm).symm
  | trans p q r _ _ ih ih' =>
    rintro (hp | hr)
    · obtain rfl := ih (.inl hp)
      exact ih' (.inl hp)
    · obtain rfl := ih' (.inr hr)
      exact ih (.inr hr)

/-- The point of a simplex in the space, as a class of the gluing. -/
def preimage (t : T.tri.Tet) (x : stdSimplex ℝ (Fin 4)) :
    Σ t : T.tri.Tet, truncatedTetrahedron (T.tri.ideal t) :=
  ⟨t, ⟨(stdSimplex.map (T.vertex t) x).1, (stdSimplex.map (T.vertex t) x).2,
    fun a ha => absurd ha (T.not_ideal t a)⟩⟩

/-- A point inside a tetrahedron is met by that tetrahedron only, and there once. -/
theorem eq_of_simplex_eq {t t' : T.tri.Tet} {x y : stdSimplex ℝ (Fin 4)} (hx : ∀ a, 0 < x.1 a)
    (h : T.simplex t x = T.simplex t' y) : t = t' ∧ x = y := by
  have key := eq_of_eqvGen T
    (Quot.eqvGen_exact (T.tri.homeo.injective (a₁ := Quot.mk _ (preimage T t x))
      (a₂ := Quot.mk _ (preimage T t' y)) h))
    (.inl fun a => by
      change 0 < (stdSimplex.map ((T.rank t).symm) x).1 a
      rw [map_equiv_apply]
      exact hx _)
  obtain rfl : t = t' := congrArg Sigma.fst key
  refine ⟨rfl, Subtype.ext (funext fun a => ?_)⟩
  have e := congrArg (fun z : truncatedTetrahedron (T.tri.ideal t) => (z : Fin 4 → ℝ)
    ((T.rank t).symm a)) (eq_of_heq (Sigma.mk.inj_iff.1 key).2)
  change (stdSimplex.map ((T.rank t).symm) x).1 _ = (stdSimplex.map ((T.rank t).symm) y).1 _ at e
  simpa [map_equiv_apply] using e

/-- The barycentre is inside. -/
theorem barycenter_pos (a : Fin 4) :
    0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 a := by
  simp [stdSimplex.barycenter]

/-- The barycentre of a tetrahedron. -/
def centre (t : T.tri.Tet) : W := T.simplex t stdSimplex.barycenter

/-- The exponents of the point of the open tetrahedron over a point of `ℝ³`. -/
def logCoord (v : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![0, v 0, v 1, v 2]

/-- The open tetrahedron parametrised by `ℝ³`: the normalised exponentials. -/
def soft (v : EuclideanSpace ℝ (Fin 3)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun a => Real.exp (logCoord v a) / ∑ b, Real.exp (logCoord v b),
    fun _ => by positivity,
    by rw [← Finset.sum_div, div_self (by positivity)]⟩

/-- The parametrisation is continuous. -/
theorem continuous_soft : Continuous soft := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  have h : ∀ a, Continuous fun v => Real.exp (logCoord v a) := fun a =>
    Real.continuous_exp.comp (by fin_cases a <;> simp [logCoord] <;> fun_prop)
  exact (h a).div (continuous_finsetSum _ fun b _ => h b) fun v =>
    (Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty).ne'

/-- The parametrisation has values inside. -/
theorem soft_pos (v : EuclideanSpace ℝ (Fin 3)) (a : Fin 4) : 0 < (soft v).1 a :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

/-- The parametrisation is an open embedding. -/
theorem isOpenEmbedding_soft : Topology.IsOpenEmbedding soft := by
  let g : {x : stdSimplex ℝ (Fin 4) // ∀ a, 0 < x.1 a} → EuclideanSpace ℝ (Fin 3) := fun x =>
    !₂[Real.log (x.1.1 1) - Real.log (x.1.1 0), Real.log (x.1.1 2) - Real.log (x.1.1 0),
      Real.log (x.1.1 3) - Real.log (x.1.1 0)]
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ {x : stdSimplex ℝ (Fin 4) // ∀ a, 0 < x.1 a} :=
    { toFun := fun v => ⟨soft v, soft_pos v⟩
      invFun := g
      left_inv := fun v => by
        have hs : (∑ b, Real.exp (logCoord v b)) ≠ 0 :=
          (Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty).ne'
        have hl : ∀ a, Real.log ((soft v).1 a) =
            logCoord v a - Real.log (∑ b, Real.exp (logCoord v b)) := fun a =>
          (Real.log_div (Real.exp_ne_zero _) hs).trans (by rw [Real.log_exp])
        ext i
        fin_cases i <;> simp [g, hl] <;> simp [logCoord]
      right_inv := fun x => by
        have hx := x.2
        have hl : ∀ a, Real.exp (logCoord (g x) a) = x.1.1 a / x.1.1 0 := fun a => by
          have e : logCoord (g x) a = Real.log (x.1.1 a) - Real.log (x.1.1 0) := by
            fin_cases a <;> simp [g, logCoord]
          rw [e, Real.exp_sub, Real.exp_log (hx a), Real.exp_log (hx 0)]
        refine Subtype.ext (Subtype.ext (funext fun a => ?_))
        change Real.exp (logCoord (g x) a) / ∑ b, Real.exp (logCoord (g x) b) = _
        simp only [hl]
        rw [← Finset.sum_div, x.1.2.2]
        field_simp [(hx 0).ne']
      continuous_toFun := continuous_soft.subtype_mk _
      continuous_invFun := by
        have h : ∀ a, Continuous fun x : {x : stdSimplex ℝ (Fin 4) // ∀ a, 0 < x.1 a} =>
            Real.log (x.1.1 a) := fun a =>
          ((continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val)).log
            fun x => (x.2 a).ne'
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        exacts [(h 1).sub (h 0), (h 2).sub (h 0), (h 3).sub (h 0)] }
  have ho : IsOpen {x : stdSimplex ℝ (Fin 4) | ∀ a, 0 < x.1 a} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun a =>
      isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)
  exact ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The tetrahedron `t` inside, parametrised by `ℝ³`. -/
def openChart (t : T.tri.Tet) : C(EuclideanSpace ℝ (Fin 3), W) :=
  (T.simplex t).comp ⟨soft, continuous_soft⟩

/-- The parametrisation sends `0` to the barycentre. -/
theorem soft_zero : soft 0 = stdSimplex.barycenter := by
  refine Subtype.ext (funext fun a => ?_)
  have h : logCoord (0 : EuclideanSpace ℝ (Fin 3)) = fun _ => 0 := by
    funext b; fin_cases b <;> simp [logCoord]
  change Real.exp (logCoord 0 a) / ∑ b, Real.exp (logCoord 0 b) = _
  simp [h, stdSimplex.barycenter]

/-- An open tetrahedron is an open subset. -/
theorem isOpenEmbedding_openChart (t : T.tri.Tet) : Topology.IsOpenEmbedding (openChart T t) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (openChart T t).continuous
    (fun u v h => isOpenEmbedding_soft.injective (eq_of_simplex_eq T (soft_pos u) h).2)
    fun U hU => ?_
  have hpre : ∀ q : Σ t : T.tri.Tet, truncatedTetrahedron (T.tri.ideal t),
      T.tri.homeo (Quot.mk _ q) ∈ openChart T t '' U ↔ ∃ u ∈ U, preimage T t (soft u) = q := by
    refine fun q => ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, ?_⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h ▸ rfl⟩⟩
    refine eq_of_eqvGen T (Quot.eqvGen_exact (T.tri.homeo.injective h)) (.inl fun a => ?_)
    change 0 < (stdSimplex.map ((T.rank t).symm) (soft u)).1 a
    rw [map_equiv_apply]
    exact soft_pos u _
  rw [← T.tri.homeo.isOpen_preimage]
  refine (isQuotientMap_quot_mk (r := GlueStep T.tri.side T.tri.perm T.tri.ideal)).isOpen_preimage.1
    (isOpen_sigma_iff.2 fun s => ?_)
  by_cases hs : s = t
  · subst hs
    let r : truncatedTetrahedron (T.tri.ideal s) → stdSimplex ℝ (Fin 4) := fun z =>
      stdSimplex.map (T.rank s) ⟨z.1, z.2.1⟩
    have hr : Continuous r := (stdSimplex.continuous_map _).comp
      (continuous_subtype_val.subtype_mk _)
    have hrU : IsOpen (r ⁻¹' (soft '' U)) :=
      (isOpenEmbedding_soft.isOpenMap U hU).preimage hr
    refine (congrArg IsOpen (Set.ext fun z => ?_)).mpr hrU
    refine (hpre ⟨s, z⟩).trans ⟨?_, ?_⟩
    · rintro ⟨u, hu, h⟩
      refine ⟨u, hu, Subtype.ext (funext fun a => ?_)⟩
      have e := congrArg (fun z : truncatedTetrahedron (T.tri.ideal s) => (z : Fin 4 → ℝ)
        ((T.rank s).symm a)) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      change (stdSimplex.map ((T.rank s).symm) (soft u)).1 _ = _ at e
      rw [map_equiv_apply] at e
      simp only [r, map_equiv_apply]
      simpa using e
    · rintro ⟨u, hu, h⟩
      refine ⟨u, hu, Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun a => ?_)))⟩
      change (stdSimplex.map ((T.rank s).symm) (soft u)).1 a = _
      simp [r, h, map_equiv_apply]
  · refine (congrArg IsOpen (Set.ext fun z => ?_)).mpr isOpen_empty
    simp only [mem_empty_iff_false, iff_false]
    intro hz
    obtain ⟨u, -, h⟩ := (hpre ⟨s, z⟩).1 hz
    exact hs (congrArg Sigma.fst h).symm

/-- The class at its barycentre of a tetrahedron, with its vertices in the order of the
branching. -/
def centreClass (t : T.tri.Tet) : homologyAlong ℤ ({centre T t} : Set W) 3 :=
  relativeHomology.ofSimplex ℤ univ ({centre T t}ᶜ : Set W) (subset_univ _) 3 (T.simplex t)

/-- The normalised exponentials of the coordinates of a point. -/
def soften : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) :=
  (⟨soft, continuous_soft⟩ : C(EuclideanSpace ℝ (Fin 3), stdSimplex ℝ (Fin 4))).comp
    (SingularSimplex.affine frame)

/-- The coordinates of the softened point are ordered as those of the point. -/
theorem soften_lt_iff (x : stdSimplex ℝ (Fin 4)) (a b : Fin 4) :
    (soften x).1 a < (soften x).1 b ↔ x.1 a < x.1 b := by
  have e : ∀ c, logCoord (SingularSimplex.affine frame x) c = x.1 c - x.1 0 := fun c => by
    rw [affine_frame]; fin_cases c <;> simp [logCoord]
  change Real.exp _ / _ < Real.exp _ / _ ↔ _
  rw [div_lt_div_iff_of_pos_right
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty), Real.exp_lt_exp, e, e,
    sub_lt_sub_iff_right]

/-- The straight homotopy from the identity to `soften` is at the barycentre only there. -/
theorem eq_barycenter_of_combination {x : stdSimplex ℝ (Fin 4)} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (h : ∀ a, (1 - s) * x.1 a + s * (soften x).1 a =
      (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 a) : x = stdSimplex.barycenter := by
  have hall : ∀ a b, ¬ x.1 a < x.1 b := fun a b hab => by
    have hs := (soften_lt_iff x a b).2 hab
    have ha := h a
    have hb := h b
    simp [stdSimplex.barycenter] at ha hb
    rcases h0.eq_or_lt with rfl | hp
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hab.le), mul_pos hp (sub_pos.2 hs)]
  have hsum := x.2.2
  rw [Fin.sum_univ_four] at hsum
  refine Subtype.ext (funext fun a => ?_)
  have := hall 0 1; have := hall 1 0; have := hall 0 2; have := hall 2 0
  have := hall 0 3; have := hall 3 0
  simp [stdSimplex.barycenter]
  fin_cases a <;> simp <;> linarith

/-- All module structures over the integers multiply alike. -/
theorem bijective_zsmul_iff {M : Type*} [AddCommGroup M] (h : Module ℤ M) (x : M) :
    (Function.Bijective fun r : ℤ => h.smul r x) ↔ Function.Bijective fun r : ℤ => r • x := by
  simp only [int_smul_eq_zsmul]

/-- The class of a tetrahedron at its barycentre is a free generator. -/
theorem bijective_smul_centreClass [T1Space W] (t : T.tri.Tet) :
    Function.Bijective fun r : ℤ => r • centreClass T t := by
  let w := basisOfLinearIndependentOfCardEqFinrank linearIndependent_frame (by simp)
  have hw : ∀ i, w i = frame i.succ - frame 0 :=
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  have hz : (0 : EuclideanSpace ℝ (Fin 3)) ∈ openSimplex frame :=
    ⟨stdSimplex.barycenter, barycenter_pos, (affine_frame_eq_zero_iff _).2 rfl⟩
  have hne : ∀ (i : Fin 4) (x : stdSimplex ℝ (Fin 3)),
      stdFace i x ≠ (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) := fun i x e =>
    (barycenter_pos i).ne' ((congrArg (fun z : stdSimplex ℝ (Fin 4) => z.1 i) e).symm.trans
      (stdFace_apply_self i x))
  have h0 : openChart T t 0 = centre T t := congrArg (T.simplex t) soft_zero
  -- the class of the affine tetrahedron carried into the space
  have hst : MapsTo (openChart T t) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
      ({openChart T t 0}ᶜ : Set W) := fun v hv h =>
    hv ((isOpenEmbedding_openChart T t).injective h)
  have hgen := relativeHomology.bijective_smul_ofSimplex_affine ℤ frame w hw hz
  have hb := homologyAlong.bijective_map ℤ (openChart T t) (isOpenEmbedding_openChart T t) 0 3
  have hm := relativeHomology.map_ofSimplex ℤ (subset_univ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
    3 (openChart T t) (subset_univ ({openChart T t 0}ᶜ : Set W)) (mapsTo_univ _ _) hst
    (SingularSimplex.affine frame) (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) _ 2 _
      (fun _ => mem_univ _) fun i x h => hne i x ((affine_frame_eq_zero_iff _).1 h))
  -- it is homotopic to the tetrahedron away from the barycentre
  let mix : C(stdSimplex ℝ (Fin 4) × unitInterval, stdSimplex ℝ (Fin 4)) :=
    ⟨fun p => ⟨fun a => (1 - (p.2 : ℝ)) * p.1.1 a + (p.2 : ℝ) * (soften p.1).1 a,
        fun a => add_nonneg (mul_nonneg (sub_nonneg.2 p.2.2.2) (p.1.2.1 a))
          (mul_nonneg p.2.2.1 ((soften p.1).2.1 a)),
        by simp [Finset.sum_add_distrib, ← Finset.mul_sum, p.1.2.2, (soften p.1).2.2]⟩,
      Continuous.subtype_mk (continuous_pi fun a => by
        have hs : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => (soften p.1).1 a :=
          (continuous_apply a).comp
            (continuous_subtype_val.comp (soften.continuous.comp continuous_fst))
        have hx : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => p.1.1 a :=
          (continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)
        fun_prop) _⟩
  let H : C(stdSimplex ℝ (Fin 4) × unitInterval, W) := (T.simplex t).comp mix
  have hH : ∀ x ∈ ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4))), ∀ s,
      H (x, s) ∈ ({centre T t}ᶜ : Set W) := fun x hx s h => hx (by
    have e := (eq_of_simplex_eq T barycenter_pos (h : T.simplex t (mix (x, s)) = _).symm).2
    exact eq_barycenter_of_combination s.2.1 s.2.2 fun a =>
      (congrArg (fun z : stdSimplex ℝ (Fin 4) => z.1 a) e).symm)
  have h00 : ∀ x, H (x, 0) = T.simplex t x := fun x =>
    congrArg (T.simplex t) (Subtype.ext (funext fun a => by simp [mix]))
  have h01 : ∀ x, H (x, 1) = (openChart T t).comp (SingularSimplex.affine frame) x := fun x =>
    congrArg (T.simplex t) (Subtype.ext (funext fun a => by simp [mix, soften]))
  have hf : MapsTo (T.simplex t) ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
      ({centre T t}ᶜ : Set W) := fun x hx => h00 x ▸ hH x hx 0
  have hg : MapsTo ((openChart T t).comp (SingularSimplex.affine frame))
      ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
      ({centre T t}ᶜ : Set W) := fun x hx => h01 x ▸ hH x hx 1
  have htaut : ∀ (f : C(stdSimplex ℝ (Fin 4), W))
      (hf : MapsTo f ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
        ({centre T t}ᶜ : Set W)),
      (relativeHomology.map ℤ f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf 3).hom
        (relativeHomology.ofSimplex ℤ univ ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
          (subset_univ _) 3 (ContinuousMap.id _)) =
        relativeHomology.ofSimplex ℤ univ ({centre T t}ᶜ : Set W) (subset_univ _) 3 f :=
    fun f hf => relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 f (subset_univ _)
      (mapsTo_univ _ _) hf (ContinuousMap.id _) (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _) hne)
  have heq : centreClass T t = relativeHomology.ofSimplex ℤ univ ({centre T t}ᶜ : Set W)
      (subset_univ _) 3 ((openChart T t).comp (SingularSimplex.affine frame)) := by
    rw [centreClass, ← htaut _ hf, ← htaut _ hg,
      relativeHomology.map_eq_of_homotopy ℤ hf hg H h00 h01 hH 3]
  rw [heq, ← h0, ← hm]
  exact (bijective_zsmul_iff _ _).1 ((bijective_smul_apply_iff _ hb _).2 hgen)

/-- The class of a tetrahedron at its barycentre is an orientation or its negative. -/
theorem ofSimplex_eq_or_neg [T1Space W] (μ : TopManifold.ROrientation ℤ 3 W) (t : T.tri.Tet) :
    centreClass T t = (μ.toFun (centre T t)).val ∨
      centreClass T t = -(μ.toFun (centre T t)).val :=
  (sign_of_generators (R := ℤ) (fun _ _ => Int.eq_one_or_neg_one_of_mul_eq_one) (by decide)
    ((bijective_zsmul_iff _ _).2 (bijective_smul_centreClass T t))).1 _
    (μ.toFun (centre T t)).span_eq_top

variable (ε : T.tri.Tet → Bool)

/-- The sign of a tetrahedron as an integer. -/
def sgnInt (t : T.tri.Tet) : ℤ := bif ε t then 1 else -1

/-- The signed sum of the tetrahedra, as a chain. -/
def chain : (singularChainComplexB ℤ (univ : Set W)).X 3 :=
  ∑ t, sgnInt T ε t •
    singularChainComplexB.ofSimplex ℤ 3 (corestrict (T.simplex t) univ fun _ => mem_univ _)

/-- Two signed copies of every face cancel. -/
def Cancels : Prop :=
  ∀ f, ((-1 : ℤ) ^ (T.rank (T.tri.side (f, false)).1 (T.tri.side (f, false)).2).val) *
      sgnInt T ε (T.tri.side (f, false)).1 +
    ((-1 : ℤ) ^ (T.rank (T.tri.side (f, true)).1 (T.tri.side (f, true)).2).val) *
      sgnInt T ε (T.tri.side (f, true)).1 = 0

/-- The two sides of a face are one triangle of the space, with the vertices in one order. -/
theorem simplex_stdFace_side (f : T.tri.Face) (x : stdSimplex ℝ (Fin 3)) :
    T.simplex (T.tri.side (f, false)).1
        (stdFace (T.rank (T.tri.side (f, false)).1 (T.tri.side (f, false)).2) x) =
      T.simplex (T.tri.side (f, true)).1
        (stdFace (T.rank (T.tri.side (f, true)).1 (T.tri.side (f, true)).2) x) := by
  set t := (T.tri.side (f, false)).1 with ht
  set a := (T.tri.side (f, false)).2 with ha
  set t' := (T.tri.side (f, true)).1 with ht'
  set a' := (T.tri.side (f, true)).2 with ha'
  set k := T.rank t a
  set k' := T.rank t' a'
  have hne : ∀ j, (T.rank t).symm (k.succAbove j) ≠ a := fun j h =>
    Fin.succAbove_ne k j ((T.rank t).symm_apply_eq.1 h)
  have hord : (fun j => T.rank t' (T.tri.perm f ((T.rank t).symm (k.succAbove j)))) =
      k'.succAbove := by
    have hmono : StrictMono fun j => T.rank t' (T.tri.perm f ((T.rank t).symm (k.succAbove j))) :=
      fun i j hij => (T.isBranching f _ _ (hne i) (hne j)).2 (by
        simpa [← ht] using Fin.strictMono_succAbove k hij)
    refine (hmono.range_inj (Fin.strictMono_succAbove k')).1 (Set.ext fun m => ?_)
    rw [Fin.range_succAbove, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩ h
      refine hne j ((T.tri.perm f).injective ?_)
      rw [T.tri.perm_apex f]
      exact (T.rank t').injective h
    · intro hm
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq
        (x := T.rank t ((T.tri.perm f).symm ((T.rank t').symm m))) (y := k) fun h => hm (by
          have h' := (T.rank t).injective h
          rw [(T.tri.perm f).symm_apply_eq, T.tri.perm_apex f] at h'
          exact ((T.rank t').symm_apply_eq.1 h'))
      exact ⟨j, by simp [hj]⟩
  refine congrArg T.tri.homeo (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩)
  · change (stdSimplex.map ((T.rank t).symm) (stdFace k x)).1 a = 0
    rw [map_equiv_apply]
    exact stdFace_apply_self k x
  · change (stdSimplex.map ((T.rank t').symm) (stdFace k' x)).1 =
      (stdSimplex.map ((T.rank t).symm) (stdFace k x)).1 ∘ (T.tri.perm f).symm
    funext m
    simp only [Function.comp_apply, map_equiv_apply, Equiv.symm_symm]
    by_cases hm : T.rank t' m = k'
    · rw [(T.rank t').injective hm, show (T.tri.perm f).symm a' = a from
        (T.tri.perm f).symm_apply_eq.2 (T.tri.perm_apex f).symm]
      exact (stdFace_apply_self k' x).trans (stdFace_apply_self k x).symm
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hm
      have e : T.rank t ((T.tri.perm f).symm m) = k.succAbove j := by
        have hj' := congrFun hord j
        rw [hj] at hj'
        rw [← (T.rank t').injective hj', Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rw [← hj, e]
      exact (stdFace_apply_succAbove k' x j).trans (stdFace_apply_succAbove k x j).symm

variable {ε}

/-- The signed sum is a cycle. -/
theorem d_chain (hε : Cancels T ε) :
    ((singularChainComplexB ℤ (univ : Set W)).d 3 2).hom (chain T ε) = 0 := by
  let F : T.tri.Tet × Fin 4 → (singularChainComplexB ℤ (univ : Set W)).X 2 := fun p =>
    singularChainComplexB.ofSimplex ℤ 2
      ((corestrict (T.simplex p.1) univ fun _ => mem_univ _).comp (stdFace (T.rank p.1 p.2)))
  let G : T.tri.Tet × Fin 4 → ℤ := fun p => (-1) ^ (T.rank p.1 p.2).val * sgnInt T ε p.1
  have key : ((singularChainComplexB ℤ (univ : Set W)).d 3 2).hom (chain T ε) = ∑ p, G p • F p := by
    rw [chain, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_zsmul, singularChainComplexB.d_ofSimplex, ← Finset.sum_zsmul,
      ← Equiv.sum_comp (T.rank t)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_zsmul, mul_comm]
  rw [key, ← Equiv.sum_comp T.tri.side, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun f _ => ?_
  have e : F (T.tri.side (f, true)) = F (T.tri.side (f, false)) :=
    congrArg (singularChainComplexB.ofSimplex ℤ 2)
      (ContinuousMap.ext fun x => Subtype.ext (simplex_stdFace_side T f x).symm)
  rw [Fintype.sum_bool, e, ← add_zsmul, add_comm (G _), hε f, zero_zsmul]

variable (ε) in
/-- The signed sum modulo a subset. -/
def relChain (B : Set W) : (relativeChainComplex ℤ (univ : Set W) B (subset_univ _)).X 3 :=
  ((toRelativeChainComplex ℤ (univ : Set W) B (subset_univ _)).f 3).hom (chain T ε)

/-- The signed sum is a cycle modulo any subset. -/
theorem isCycle_relChain (hε : Cancels T ε) (B : Set W) :
    IsCycle ℤ (relativeChainComplex ℤ (univ : Set W) B (subset_univ _)) 3 (relChain T ε B) :=
  isCycle_map_of_map_eq_d ℤ (S := pairShortComplex ℤ univ B (subset_univ _)) 2 _ 0
    ((map_zero _).trans (d_chain T hε).symm)

variable (ε) in
/-- The local classes of the signed sum. -/
def family (y : W) : homologyAlong ℤ ({y} : Set W) 3 :=
  (homologyAlong.restrict ℤ (subset_univ {y}) 3).hom
    (cycleClass ℤ (relativeChainComplex ℤ univ (univ : Set W)ᶜ (subset_univ _)) 3
      (relChain T ε (univ : Set W)ᶜ))

variable (ε) in
/-- The local classes of the signed sum are locally consistent. -/
theorem isLocallyConsistent_family : IsLocallyConsistent ℤ 3 (family T ε) :=
  fun _ => ⟨univ, isOpen_univ, mem_univ _, _, fun _ _ => rfl⟩

/-- Inside a tetrahedron the family is the signed class of that tetrahedron. -/
theorem family_simplex (hε : Cancels T ε) (t : T.tri.Tet) {x : stdSimplex ℝ (Fin 4)}
    (hx : ∀ a, 0 < x.1 a) :
    family T ε (T.simplex t x) = sgnInt T ε t •
      relativeHomology.ofSimplex ℤ univ ({T.simplex t x}ᶜ : Set W) (subset_univ _) 3
        (T.simplex t) := by
  set p := T.simplex t x with hp
  have hne : ∀ t' y, t ≠ t' ∨ (∃ a, y.1 a = 0) → T.simplex t' y ≠ p := fun t' y h e => by
    obtain ⟨h1, h2⟩ := eq_of_simplex_eq T hx e.symm
    rcases h with h | ⟨a, ha⟩
    · exact h h1
    · exact (hx a).ne' (h2 ▸ ha)
  have h1 : family T ε p =
      cycleClass ℤ (relativeChainComplex ℤ univ ({p} : Set W)ᶜ (subset_univ _)) 3
        (relChain T ε ({p} : Set W)ᶜ) := by
    refine (relativeHomology.map_cycleClass ℤ (subset_univ _) 3 (ContinuousMap.id W)
      (subset_univ _) (mapsTo_univ _ _) _ _ (isCycle_relChain T hε _)).trans ?_
    simp only [relChain, chain, map_sum, map_zsmul, singularChainComplexB.map_ofSimplex]
    rfl
  rw [h1, relChain, chain, map_sum, Finset.sum_eq_single t]
  · have hcyc := isCycle_toRelativeChainComplex_ofSimplex ℤ (univ : Set W) ({p}ᶜ : Set W)
      (subset_univ _) 2 (T.simplex t) (fun _ => mem_univ _) fun i x =>
        hne t _ (.inr ⟨i, stdFace_apply_self i x⟩)
    rw [relativeHomology.ofSimplex_of_mem ℤ univ _ (subset_univ _) 3 (T.simplex t)
      fun _ => mem_univ _, map_zsmul]
    cases he : ε t
    · simp [sgnInt, he]
      exact (cycleClass_neg ℤ 3 _ hcyc).trans (neg_one_zsmul _).symm
    · simp [sgnInt, he]
      exact (one_zsmul _).symm
  · intro s _ hs
    rw [map_zsmul, ← inclusionChainMap_ofSimplex ℤ univ ({p}ᶜ : Set W) (subset_univ _) 3
        (T.simplex s)
      fun x => hne s x (.inl (Ne.symm hs)),
      toRelativeChainComplex_inclusionChainMap_apply, zsmul_zero]
  · simp

/-- At a barycentre the family is the signed class of the tetrahedron. -/
theorem family_centre (hε : Cancels T ε) (t : T.tri.Tet) :
    family T ε (centre T t) = sgnInt T ε t • centreClass T t :=
  family_simplex T hε t barycenter_pos

end SignPattern

open SignPattern

/-- Signs with which the two copies of every face cancel are those of the branching, for the
orientation or for its opposite. -/
theorem forall_isPositive_iff_or [T2Space W] [PreconnectedSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (μ : TopManifold.ROrientation ℤ 3 W)
    (ε : T.tri.Tet → Bool) (hε : Cancels T ε) :
    (∀ t, IsPositive T μ t ↔ ε t = true) ∨ ∀ t, IsPositive T μ t ↔ ε t = false := by
  rcases isEmpty_or_nonempty T.tri.Tet with h | ⟨⟨t₁⟩⟩
  · exact .inl fun t => isEmptyElim t
  have hchart : ∀ x : W, ∃ e : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3)),
      x ∈ e.source := fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩
  have hμ : IsLocallyConsistent ℤ 3 fun x => (μ.toFun x).val := fun x => by
    obtain ⟨U, hU, hx, z, -, hz⟩ := μ.locally_consistent x
    exact ⟨U, hU, hx, z, hz⟩
  have hne : ∀ x, -(μ.toFun x).val ≠ (μ.toFun x).val := fun x => by
    obtain ⟨e, he⟩ := hchart x
    exact TopManifold.LocalOrientation.neg_val_ne e he (μ.toFun x)
  have hpos : ∀ t, IsPositive T μ t ↔ centreClass T t = (μ.toFun (centre T t)).val :=
    fun t => Iff.rfl
  -- the family is the orientation or its negative at every barycentre
  have hfam : (∀ t, family T ε (centre T t) = (μ.toFun (centre T t)).val) ∨
      ∀ t, family T ε (centre T t) = -(μ.toFun (centre T t)).val := by
    have h1 : family T ε (centre T t₁) = (μ.toFun (centre T t₁)).val ∨
        family T ε (centre T t₁) = -(μ.toFun (centre T t₁)).val := by
      rw [family_centre T hε]
      rcases ofSimplex_eq_or_neg T μ t₁ with h | h <;> cases he : ε t₁ <;>
        simp [sgnInt, he, h]
    rcases h1 with h | h
    · exact .inl fun t => IsLocallyConsistent.eq_of_eq hchart
        (isLocallyConsistent_family T ε) hμ h _
    · exact .inr fun t => IsLocallyConsistent.eq_of_eq hchart
        (isLocallyConsistent_family T ε) hμ.neg h _
  rcases hfam with hfam | hfam
  · refine .inl fun t => ?_
    have e := hfam t
    rw [family_centre T hε] at e
    rw [hpos]
    cases he : ε t <;> simp [sgnInt, he] at e ⊢
    · exact fun h => hne _ (by rw [h] at e; exact e)
    · exact e
  · refine .inr fun t => ?_
    have e := hfam t
    rw [family_centre T hε] at e
    rw [hpos]
    cases he : ε t <;> simp [sgnInt, he] at e ⊢
    · exact e
    · exact fun h => hne _ (by rw [h] at e; exact e.symm)

end QuantumHyperbolic

end
