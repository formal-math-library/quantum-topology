/-
Representations in the hyperbolic isometries move along the rational relations of their entries.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Representation
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Translations
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Specialisations

A point `w` specialises a point `z` when it satisfies every rational polynomial relation of `z`.
Whatever is computed from coordinates by sums and products is then carried from `z` to `w`, so
identities between Lorentz products and between images under words are kept.  A representation
whose matrices are read off `z` moves to each nearby specialisation and does so continuously.

## Main definitions

* `LowDimensionalTopology.Specialises`, `LowDimensionalTopology.PairScalar`, `LowDimensionalTopology.PairVec`,
  `LowDimensionalTopology.PairMap`.

## Main results

* `LowDimensionalTopology.exists_specialised_rep`: representations move to nearby specialisations.
-/

open Filter Topology MvPolynomial Hyperbolic Hyperbolic.HalfSpaceModel
open Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy

noncomputable section

namespace LowDimensionalTopology

variable {ι : Type*}

/-- The point `w` satisfies the rational relations of `z`. -/
def Specialises (z w : ι → ℝ) : Prop :=
  ∀ f : MvPolynomial ι ℚ, aeval z f = 0 → aeval w f = 0

/-- One rational polynomial takes the values `a` at `z` and `b` at `w`. -/
def PairScalar (z w : ι → ℝ) (a b : ℝ) : Prop :=
  ∃ f : MvPolynomial ι ℚ, aeval z f = a ∧ aeval w f = b

/-- Two vectors with corresponding coordinates. -/
def PairVec (z w : ι → ℝ) (u v : ℝ × EuclideanSpace ℝ (Fin 3)) : Prop :=
  PairScalar z w u.1 v.1 ∧ ∀ i, PairScalar z w (u.2 i) (v.2 i)

/-- Two linear maps that carry corresponding vectors to corresponding vectors. -/
def PairMap (z w : ι → ℝ)
    (S T : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ u v, PairVec z w u v → PairVec z w (S u) (T v)

variable {z w : ι → ℝ}

theorem PairScalar.add {a b a' b' : ℝ} (h : PairScalar z w a b) (h' : PairScalar z w a' b') :
    PairScalar z w (a + a') (b + b') := by
  obtain ⟨f, rfl, rfl⟩ := h
  obtain ⟨g, rfl, rfl⟩ := h'
  exact ⟨f + g, by simp, by simp⟩

theorem PairScalar.mul {a b a' b' : ℝ} (h : PairScalar z w a b) (h' : PairScalar z w a' b') :
    PairScalar z w (a * a') (b * b') := by
  obtain ⟨f, rfl, rfl⟩ := h
  obtain ⟨g, rfl, rfl⟩ := h'
  exact ⟨f * g, by simp, by simp⟩

theorem PairScalar.neg {a b : ℝ} (h : PairScalar z w a b) : PairScalar z w (-a) (-b) := by
  obtain ⟨f, rfl, rfl⟩ := h
  exact ⟨-f, by simp, by simp⟩

theorem PairScalar.sub {a b a' b' : ℝ} (h : PairScalar z w a b) (h' : PairScalar z w a' b') :
    PairScalar z w (a - a') (b - b') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem pairScalar_ratCast (q : ℚ) : PairScalar z w q q :=
  ⟨C q, by simp, by simp⟩

theorem pairScalar_apply (i : ι) : PairScalar z w (z i) (w i) :=
  ⟨X i, by simp, by simp⟩

/-- Equal scalars specialise to equal scalars. -/
theorem PairScalar.eq_of_eq (hzw : Specialises z w) {a b a' b' : ℝ} (h : PairScalar z w a b)
    (h' : PairScalar z w a' b') (he : a = a') : b = b' := by
  obtain ⟨f, rfl, rfl⟩ := h
  obtain ⟨g, rfl, rfl⟩ := h'
  exact sub_eq_zero.1 (by simpa using hzw (f - g) (by simp [he]))

/-- A vector whose coordinates are among the variables. -/
def vectorAt (e : Fin 4 → ι) (w : ι → ℝ) : (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  Exact.point (w (e 0)) (w (e 1)) (w (e 2)) (w (e 3))

theorem pairVec_vectorAt (e : Fin 4 → ι) : PairVec z w (vectorAt e z) (vectorAt e w) := by
  refine ⟨pairScalar_apply _, fun i => ?_⟩
  fin_cases i <;> exact pairScalar_apply _

theorem pairVec_point (a b c d : ℚ) :
    PairVec z w (Exact.point a b c d) (Exact.point a b c d) := by
  refine ⟨pairScalar_ratCast _, fun i => ?_⟩
  fin_cases i <;> exact pairScalar_ratCast _

/-- The unit vectors. -/
def unitVector (a : Fin 4) : (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  Exact.point (if a = 0 then 1 else 0) (if a = 1 then 1 else 0) (if a = 2 then 1 else 0)
    (if a = 3 then 1 else 0)

theorem pairVec_unitVector (a : Fin 4) : PairVec z w (unitVector a) (unitVector a) := by
  simpa [unitVector, apply_ite (fun q : ℚ => (q : ℝ))] using pairVec_point (z := z) (w := w)
    (if a = 0 then 1 else 0) (if a = 1 then 1 else 0) (if a = 2 then 1 else 0)
    (if a = 3 then 1 else 0)

theorem eq_sum_unitVector (u : (ℝ × EuclideanSpace ℝ (Fin 3))) : u = u.1 • unitVector 0 + u.2 0 •
    unitVector 1 +
    u.2 1 • unitVector 2 + u.2 2 • unitVector 3 := by
  conv_lhs => rw [Exact.eq_point u]
  simp [unitVector, Exact.point, ← WithLp.toLp_smul, ← WithLp.toLp_add]

theorem PairVec.add {u v u' v' : (ℝ × EuclideanSpace ℝ (Fin 3))} (h : PairVec z w u v)
    (h' : PairVec z w u' v') :
    PairVec z w (u + u') (v + v') :=
  ⟨h.1.add h'.1, fun i => (h.2 i).add (h'.2 i)⟩

theorem PairVec.smul {a b : ℝ} {u v : (ℝ × EuclideanSpace ℝ (Fin 3))} (ha : PairScalar z w a b)
    (h : PairVec z w u v) :
    PairVec z w (a • u) (b • v) :=
  ⟨ha.mul h.1, fun i => ha.mul (h.2 i)⟩

theorem PairVec.sub {u v u' v' : (ℝ × EuclideanSpace ℝ (Fin 3))} (h : PairVec z w u v)
    (h' : PairVec z w u' v') :
    PairVec z w (u - u') (v - v') :=
  ⟨h.1.sub h'.1, fun i => (h.2 i).sub (h'.2 i)⟩

/-- Equal vectors specialise to equal vectors. -/
theorem PairVec.eq_of_eq (hzw : Specialises z w) {u v u' v' : (ℝ × EuclideanSpace ℝ (Fin 3))}
    (h : PairVec z w u v)
    (h' : PairVec z w u' v') (he : u = u') : v = v' := by
  subst he
  refine Prod.ext (h.1.eq_of_eq hzw h'.1 rfl) ?_
  ext i
  exact (h.2 i).eq_of_eq hzw (h'.2 i) rfl

theorem PairVec.lorentz {u v u' v' : (ℝ × EuclideanSpace ℝ (Fin 3))} (h : PairVec z w u v)
    (h' : PairVec z w u' v') :
    PairScalar z w (lorentzProd u u') (lorentzProd v v') := by
  simp only [lorentzProd_apply, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  exact (h.1.mul h'.1).sub ((((h'.2 0).mul (h.2 0)).add ((h'.2 1).mul (h.2 1))).add
    ((h'.2 2).mul (h.2 2)))

theorem PairVec.translate {n n' b b' u v : (ℝ × EuclideanSpace ℝ (Fin 3))} (hn : PairVec z w n n')
    (hb : PairVec z w b b')
    (hu : PairVec z w u v) :
    PairVec z w (LowDimensionalTopology.translate n b u) (LowDimensionalTopology.translate n' b' v) := by
  simp only [LowDimensionalTopology.translate, div_eq_mul_inv]
  refine (hu.add (.smul (hu.lorentz hn) hb)).sub (.smul ((hu.lorentz hb).add
    (((hu.lorentz hn).mul (hb.lorentz hb)).mul ?_)) hn)
  simpa using pairScalar_ratCast (z := z) (w := w) 2⁻¹

/-- Linear maps correspond when their values at the unit vectors do. -/
theorem pairMap_of_unitVector {S T : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin
    3))}
    (h : ∀ a, PairVec z w (S (unitVector a)) (T (unitVector a))) : PairMap z w S T := by
  intro u v huv
  rw [eq_sum_unitVector u, eq_sum_unitVector v]
  simp only [map_add, map_smul]
  exact ((((h 0).smul huv.1).add ((h 1).smul (huv.2 0))).add ((h 2).smul (huv.2 1))).add
    ((h 3).smul (huv.2 2))

/-- The coordinates of a vector are Lorentz products with the unit vectors. -/
theorem eq_point_lorentz (u : (ℝ × EuclideanSpace ℝ (Fin 3))) : u = Exact.point
    (lorentzProd u (unitVector 0))
    (-lorentzProd u (unitVector 1)) (-lorentzProd u (unitVector 2))
    (-lorentzProd u (unitVector 3)) := by
  conv_lhs => rw [Exact.eq_point u]
  conv_rhs => rw [Exact.eq_point u]
  simp [unitVector, Exact.lorentz_point]

/-- The inverses of corresponding isometries correspond. -/
theorem PairMap.inv {g g' : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    (h : PairMap z w (linearRep g) (linearRep g')) :
    PairMap z w (linearRep g⁻¹) (linearRep g'⁻¹) := by
  intro u v huv
  have key : ∀ (g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) (u e : (ℝ × EuclideanSpace ℝ (Fin 3))),
      lorentzProd (linearRep g⁻¹ u) e = lorentzProd u (linearRep g e) := fun g u e => by
    rw [← lorentzProd_linearRep g⁻¹ u (linearRep g e), linearRep_inv_apply]
  rw [eq_point_lorentz (linearRep g⁻¹ u), eq_point_lorentz (linearRep g'⁻¹ v)]
  simp only [key]
  have hp := fun a => huv.lorentz (h _ _ (pairVec_unitVector a))
  refine ⟨hp 0, fun i => ?_⟩
  fin_cases i
  exacts [(hp 1).neg, (hp 2).neg, (hp 3).neg]

/-- Products of corresponding isometries correspond. -/
theorem PairMap.comp {g g' k k' : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    (h : PairMap z w (linearRep g) (linearRep g'))
    (h' : PairMap z w (linearRep k) (linearRep k')) :
    PairMap z w (linearRep (g * k)) (linearRep (g' * k')) := fun u v huv => by
  simpa only [map_mul, mul_apply_eq_comp] using h _ _ (h' u v huv)

theorem pairMap_one : PairMap z w (linearRep (1 : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
    (linearRep 1) := fun u v h => by
  simpa only [map_one, one_apply_eq_self] using h

/-- Corresponding images of the generators give corresponding images of all elements. -/
theorem pairMap_lift {f f' : ℕ → HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    (hf : ∀ k, PairMap z w (linearRep (f k)) (linearRep (f' k))) (x : FreeGroup ℕ) :
    PairMap z w (linearRep (FreeGroup.lift f x)) (linearRep (FreeGroup.lift f' x)) := by
  induction x using FreeGroup.induction_on with
  | C1 => simpa using pairMap_one
  | of k => simpa using hf k
  | inv_of k _ => simpa using (hf k).inv
  | mul a b ha hb => simpa using ha.comp hb

/-- The linear map with the given images of the unit vectors. -/
def columnMap (c : Fin 4 → (ℝ × EuclideanSpace ℝ (Fin 3))) : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => u.1 • c 0 + u.2 0 • c 1 + u.2 1 • c 2 + u.2 2 • c 3
      map_add' := fun u v => by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul]
        abel
      map_smul' := fun r u => by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul] }

theorem columnMap_apply (c : Fin 4 → (ℝ × EuclideanSpace ℝ (Fin 3)))
    (u : (ℝ × EuclideanSpace ℝ (Fin 3))) :
    columnMap c u = u.1 • c 0 + u.2 0 • c 1 + u.2 1 • c 2 + u.2 2 • c 3 :=
  rfl

theorem columnMap_unitVector (c : Fin 4 → (ℝ × EuclideanSpace ℝ (Fin 3))) (a : Fin 4) : columnMap c
    (unitVector a) = c a := by
  fin_cases a <;> simp [columnMap_apply, unitVector, Exact.point]

/-- **A representation moves to the nearby specialisations of its matrices**: the matrices of
the generators are those of the point, all images of elements correspond and depend continuously
on the point. -/
theorem exists_specialised_rep {P : Presentation}
    (ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (z : ι → ℝ)
    (e : Fin P.1 → Fin 4 → Fin 4 → ι)
    (he : ∀ k a, linearRep (ρ (listedVal P [(k.1, true)])) (unitVector a) = vectorAt (e k a) z) :
    ∃ ρ' : {w : ι → ℝ // Specialises z w} → listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2),
      (∀ᶠ w : {w : ι → ℝ // Specialises z w} in comap Subtype.val (𝓝 z),
        (∀ k a, linearRep (ρ' w (listedVal P [(k.1, true)])) (unitVector a) =
          vectorAt (e k a) w.1) ∧
        ∀ g, PairMap z w.1 (linearRep (ρ g)) (linearRep (ρ' w g))) ∧
      ∀ g u, Tendsto (fun w => linearRep (ρ' w g) u) (comap Subtype.val (𝓝 z))
        (𝓝 (linearRep (ρ g) u)) := by
  classical
  set W := {w : ι → ℝ // Specialises z w}
  set F : Filter W := comap Subtype.val (𝓝 z)
  let f₀ : ℕ → HalfSpaceModel 2 ≃ᵢ (HalfSpaceModel 2) := fun k => ρ (listedVal P [(k, true)])
  let col : W → Fin P.1 → Fin 4 → (ℝ × EuclideanSpace ℝ (Fin 3)) := fun w k a => vectorAt (e k a)
      w.1
  let gen : W → ℕ → HalfSpaceModel 2 ≃ᵢ (HalfSpaceModel 2) := fun w k =>
    if h : k < P.1 then
      if hg : ∃ g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2, linearRep g = columnMap (col w ⟨k, h⟩)
          then hg.choose else 1
    else 1
  have hunit : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) = unitVector 0 := by
    refine Prod.ext (by simp [unitVector, Exact.point]) ?_
    ext i
    fin_cases i <;> simp [unitVector, Exact.point]
  have hgen : ∀ w : W, (∀ k, 0 < (col w k 0).1) → ∀ k : Fin P.1,
      linearRep (gen w k) = columnMap (col w k) := by
    intro w hw k
    have hg : ∃ g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2, linearRep g = columnMap (col w k) := by
      refine exists_isometry_of_lorentz _ (fun x y => ?_)
        (by rw [hunit, columnMap_unitVector]; exact hw k)
      have hab : ∀ a b, lorentzProd (col w k a) (col w k b) =
          lorentzProd (unitVector a) (unitVector b) := fun a b =>
        ((pairVec_vectorAt (z := z) (e k a)).lorentz (pairVec_vectorAt (e k b))).eq_of_eq w.2
          ((pairVec_unitVector a).lorentz (pairVec_unitVector b))
          (by rw [← he, ← he, lorentzProd_linearRep])
      conv_rhs => rw [eq_sum_unitVector x, eq_sum_unitVector y]
      rw [columnMap_apply, columnMap_apply]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hab]
    show linearRep (gen w k) = _
    simp only [gen, dif_pos k.2, Fin.eta, dif_pos hg]
    exact hg.choose_spec
  have hpair : ∀ w : W, (∀ k, 0 < (col w k 0).1) → ∀ k,
      PairMap z w.1 (linearRep (f₀ k)) (linearRep (gen w k)) := by
    intro w hw k
    by_cases hk : k < P.1
    · refine pairMap_of_unitVector fun a => ?_
      rw [he ⟨k, hk⟩, hgen w hw ⟨k, hk⟩, columnMap_unitVector]
      exact pairVec_vectorAt _
    · simpa [f₀, gen, hk, listedVal_of_le (Nat.not_lt.1 hk)] using pairMap_one
  have hlift : ∀ x, FreeGroup.lift f₀ x = ρ (PresentedGroup.mk (relations P) x) := fun x =>
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift f₀)
      (ρ.comp (PresentedGroup.mk (relations P))) fun k => by simp [f₀, listedVal, FreeGroup.of]) x
  have hrel : ∀ w : W, (∀ k, 0 < (col w k 0).1) → ∀ r ∈ relations P,
      FreeGroup.lift (gen w) r = 1 := by
    intro w hw r hr
    refine linearRep_injective (ContinuousLinearMap.ext fun u => ?_)
    have h1 : ∀ a, linearRep (FreeGroup.lift (gen w) r) (unitVector a) = unitVector a := fun a =>
      (pairMap_lift (hpair w hw) r _ _ (pairVec_unitVector a)).eq_of_eq w.2 (pairVec_unitVector a)
        (by rw [hlift, PresentedGroup.one_of_mem hr, map_one, map_one, one_apply_eq_self])
    rw [eq_sum_unitVector u, map_one, one_apply_eq_self]
    simp only [map_add, map_smul, h1]
  let ρ' : W → listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) := fun w =>
    if h : ∀ r ∈ relations P, FreeGroup.lift (gen w) r = 1 then PresentedGroup.toGroup h else ρ
  have hρ' : ∀ w : W, (∀ k, 0 < (col w k 0).1) → ∀ x,
      ρ' w (PresentedGroup.mk (relations P) x) = FreeGroup.lift (gen w) x := fun w hw x => by
    simp only [ρ', dif_pos (hrel w hw)]
    rfl
  have hev : ∀ᶠ w : W in F, ∀ k, 0 < (col w k 0).1 := by
    refine eventually_all.2 fun k => ?_
    have h0 : 0 < z (e k 0 0) := by
      have := congrArg Prod.fst (he k 0)
      rw [← hunit, ← hyperboloid_base (n := 2), linearRep_hyperboloid] at this
      exact (time_pos _).trans_eq this
    exact (tendsto_comap.eventually (((continuous_apply (e k 0 0)).tendsto z).eventually_const_lt
      h0) : _)
  refine ⟨ρ', hev.mono fun w hw => ⟨fun k a => ?_, fun g => ?_⟩, fun g u => ?_⟩
  · rw [show listedVal P [(k.1, true)] = PresentedGroup.mk (relations P) (FreeGroup.of k.1) from
      rfl, hρ' w hw, FreeGroup.lift_apply_of, hgen w hw, columnMap_unitVector]
  · obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ g
    rw [hρ' w hw, ← hlift]
    exact pairMap_lift (hpair w hw) x
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ g
  rw [← hlift]
  refine Tendsto.congr' (f₁ := fun w => linearRep (FreeGroup.lift (gen w) x) u)
    (hev.mono fun w hw => by simp only [hρ' w hw]) ?_
  have hsum : ∀ {T : W → (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3))}
      {T₀ : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3))}
      {v : W → (ℝ × EuclideanSpace ℝ (Fin 3))} {v₀ : (ℝ × EuclideanSpace ℝ (Fin 3))},
      (∀ u, Tendsto (fun w => T w u) F (𝓝 (T₀ u))) → Tendsto v F (𝓝 v₀) →
      Tendsto (fun w => T w (v w)) F (𝓝 (T₀ v₀)) := by
    intro T T₀ v v₀ hT hv
    have hcoord : ∀ i, Tendsto (fun w => (v w).2 i) F (𝓝 (v₀.2 i)) := fun i =>
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).tendsto _).comp hv.snd_nhds
    have e1 : ∀ (T : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)))
        (u : (ℝ × EuclideanSpace ℝ (Fin 3))), T u = u.1 • T (unitVector 0) + u.2 0 • T
        (unitVector 1) +
        u.2 1 • T (unitVector 2) + u.2 2 • T (unitVector 3) := fun T u => by
      conv_lhs => rw [eq_sum_unitVector u]
      simp only [map_add, map_smul]
    rw [e1 T₀ v₀]
    exact (((hv.fst_nhds.smul (hT _)).add ((hcoord 0).smul (hT _))).add
      ((hcoord 1).smul (hT _))).add ((hcoord 2).smul (hT _)) |>.congr fun w => (e1 _ _).symm
  induction x using FreeGroup.induction_on generalizing u with
  | C1 => simpa using tendsto_const_nhds
  | of k =>
    by_cases hk : k < P.1
    · simp only [FreeGroup.lift_apply_of]
      have e2 : linearRep (f₀ k) u = columnMap (fun a => vectorAt (e ⟨k, hk⟩ a) z) u := by
        rw [columnMap_apply]
        conv_lhs => rw [eq_sum_unitVector u]
        simp only [map_add, map_smul, f₀]
        rw [he ⟨k, hk⟩, he ⟨k, hk⟩, he ⟨k, hk⟩, he ⟨k, hk⟩]
      rw [e2]
      refine Tendsto.congr' (f₁ := fun w => columnMap (col w ⟨k, hk⟩) u)
        (hev.mono fun w hw => by simp only [← hgen w hw ⟨k, hk⟩]) ?_
      have hvec : ∀ a, Tendsto (fun w : W => col w ⟨k, hk⟩ a) F
          (𝓝 (vectorAt (e ⟨k, hk⟩ a) z)) := fun a => by
        refine Tendsto.comp (g := vectorAt (e ⟨k, hk⟩ a)) (Continuous.tendsto ?_ z) tendsto_comap
        unfold vectorAt Exact.point
        fun_prop
      simp only [columnMap_apply]
      exact (((tendsto_const_nhds.smul (hvec 0)).add (tendsto_const_nhds.smul (hvec 1))).add
        (tendsto_const_nhds.smul (hvec 2))).add (tendsto_const_nhds.smul (hvec 3))
    · simpa [f₀, gen, hk, listedVal_of_le (Nat.not_lt.1 hk)] using tendsto_const_nhds
  | inv_of k ih =>
    have key : ∀ (g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) (u : (ℝ × EuclideanSpace ℝ (Fin 3))),
        linearRep g⁻¹ u =
        Exact.point (lorentzProd u (linearRep g (unitVector 0)))
          (-lorentzProd u (linearRep g (unitVector 1)))
              (-lorentzProd u (linearRep g (unitVector 2)))
          (-lorentzProd u (linearRep g (unitVector 3))) := fun g u => by
      conv_lhs => rw [eq_point_lorentz (linearRep g⁻¹ u)]
      simp only [← lorentzProd_linearRep g (linearRep g⁻¹ u),
        show ∀ v, linearRep g (linearRep g⁻¹ v) = v from fun v => by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]]
    simp only [map_inv, key]
    have hc : Continuous fun c : ℝ × ℝ × ℝ × ℝ =>
        Exact.point c.1 (-c.2.1) (-c.2.2.1) (-c.2.2.2) := by
      unfold Exact.point
      fun_prop
    have hP : ∀ a, Tendsto (fun w : W => lorentzProd u
        (linearRep (FreeGroup.lift (gen w) (FreeGroup.of k)) (unitVector a))) F (𝓝 (lorentzProd u
          (linearRep (FreeGroup.lift f₀ (FreeGroup.of k)) (unitVector a)))) := fun a =>
      (((lorentzProd u).continuous_of_finiteDimensional).tendsto _).comp (ih (unitVector a))
    exact (hc.tendsto _).comp ((hP 0).prodMk_nhds
      ((hP 1).prodMk_nhds ((hP 2).prodMk_nhds (hP 3))))
  | mul a b ha hb =>
    simp only [map_mul, mul_apply_eq_comp]
    exact hsum ha (hb u)

end LowDimensionalTopology
