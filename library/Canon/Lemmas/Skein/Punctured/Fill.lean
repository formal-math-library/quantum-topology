/-
Filling the puncture: from the skein algebra of the once-punctured torus to that of the torus.
-/
import Canon.Lemmas.Skein.Punctured.Line
import Canon.Lemmas.Skein.Punctured.Product
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.TorusParallelPairs
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Filling the puncture: from the skein algebra of the once-punctured torus to that of the torus

The inclusion of the once-punctured torus `Surface.puncturedTorus` into the torus
`Circle × Circle` preserves orientation for the standard orientation of the torus or for its
opposite, and so induces a homomorphism of skein algebras.  This file computes it on the classes
of the curves of the various slopes and on the class of the loop round the puncture, and shows
that it is surjective.

* The straight line of slope `u` of the plane covers a translate of the curve of slope `u` of
  the torus, and the translations of the torus do not change the classes of curves: the class of
  the curve of slope `u` goes to the class of the curve of slope `u` of the torus.
* The circle round the origin of the plane covers the circle of a coordinate square of the
  torus: the class of the loop round the puncture goes to the scalar `-(A² + A⁻²)`.
* The unit and the powers of the classes of the curves of the various slopes form a basis of the
  skein algebra of the torus with its standard orientation.  The exchange of the two factors of
  the torus carries the skein algebra of the torus with the opposite orientation onto it, and
  the slope `(p, q)` to the slope `(q, p)`.

## Main results

* `Skein.Punctured.mapAlgHom_val_slopeClass`, `Skein.Punctured.mapAlgHom_val_punctureClass`: the
  images of the classes of the curves of the various slopes and of the loop round the puncture.
* `Skein.Punctured.exists_algHom_torus`: the homomorphism induced by the inclusion is
  surjective, the unit and the powers of the classes of the curves of the various slopes stay
  linearly independent, and the class of the loop round the puncture becomes a scalar.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-! ### The covering of the torus and of the punctured torus -/

/-- The image in the torus of the curve of the punctured torus covered by a curve of the plane
off the lattice. -/
theorem image_val_pSet_single {c : ℝ → ℝ × ℝ} (hc : ∀ s, c s ∉ lattice) :
    (Subtype.val : Surface.puncturedTorus → Circle × Circle) '' pSet ![c] =
      range fun s => pexp (c s) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [pSet, mem_iUnion] at hy
    obtain ⟨i, s, rfl⟩ := hy
    refine ⟨s, ?_⟩
    show pexp (c s) = ((proj (![c] i s) : Surface.puncturedTorus) : Circle × Circle)
    rw [Matrix.cons_val_fin_one]
    exact (coe_proj_of_notMem (hc s)).symm
  · rintro ⟨s, rfl⟩
    exact ⟨proj (c s), mem_iUnion.2 ⟨0, s, rfl⟩, coe_proj_of_notMem (hc s)⟩

/-! ### The straight lines and the circle round the origin, in the torus -/

/-- The image in the torus of the straight line of slope `u` is a translate of the curve of
slope `u` of the torus. -/
theorem exists_range_pexp_slopeLoop (u : ℤ × ℤ) :
    ∃ α β : ℝ, (range fun s => pexp (slopeLoop u s)) =
      (fun p : Circle × Circle => (Circle.exp α * p.1, Circle.exp β * p.2)) ''
        torusCurve u.1 u.2 := by
  refine ⟨2 * Real.pi * (slopeLoop u 0).1, 2 * Real.pi * (slopeLoop u 0).2, ?_⟩
  have h : (fun s => pexp (slopeLoop u s)) =
      (fun p : Circle × Circle => (Circle.exp (2 * Real.pi * (slopeLoop u 0).1) * p.1,
        Circle.exp (2 * Real.pi * (slopeLoop u 0).2) * p.2)) ∘ Torus.slopeParam u.1 u.2 := by
    funext s
    simp only [Function.comp_apply, Cover.pexp_apply, Torus.slopeParam, ← Circle.exp_add]
    refine Prod.ext ?_ ?_
    · refine congrArg Circle.exp ?_
      simp only [slopeLoop, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · refine congrArg Circle.exp ?_
      simp only [slopeLoop, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  rw [h, range_comp, range_slopeParam_eq_torusCurve]

/-- The coordinate square of the torus about its unit:
`x ↦ (exp (2 i x₀ / 3), exp (2 i x₁ / 3))`. -/
def torusUnitSquare (x : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  SmoothCover.torus (2 / 3 * x 0, 2 / 3 * x 1)

/-- The coordinate square of the torus about its unit is smooth. -/
theorem contMDiff_torusUnitSquare : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ torusUnitSquare := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => 2 / 3 * x 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => 2 / 3 * x 1 := by fun_prop
  exact SmoothCover.contMDiff_torus.comp (h0.contMDiff.prodMk h1.contMDiff)

/-- The differential of the coordinate square of the torus about its unit is invertible. -/
theorem bijective_mfderiv_torusUnitSquare (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Bijective (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) torusUnitSquare x) := by
  let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x => (2 / 3 * x 0, 2 / 3 * x 1)
  let m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => !₂[3 / 2 * p.1, 3 / 2 * p.2]
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => 2 / 3 * x 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => 2 / 3 * x 1 := by fun_prop
  have hℓ : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ ℓ := h0.contMDiff.prodMk h1.contMDiff
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ m := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiff.contMDiff ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.mul contDiff_fst
    · exact contDiff_const.mul contDiff_snd
  have hmℓ : ∀ y, m (ℓ y) = y := by
    intro y
    ext k
    fin_cases k
    · show 3 / 2 * (2 / 3 * y 0) = y 0
      ring
    · show 3 / 2 * (2 / 3 * y 1) = y 1
      ring
  have hℓm : ∀ p, ℓ (m p) = p := by
    intro p
    refine Prod.ext ?_ ?_
    · show 2 / 3 * (3 / 2 * p.1) = p.1
      ring
    · show 2 / 3 * (3 / 2 * p.2) = p.2
      ring
  have hℓd : ∀ y, MDifferentiableAt (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℓ y := fun y =>
    hℓ.mdifferentiableAt (by simp)
  have hmd : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) m p := fun p =>
    hm.mdifferentiableAt (by simp)
  have hb : Function.Bijective (mfderiv (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℓ x) := by
    refine ⟨injective_mfderiv_of_leftInverse (hℓd x) (hmd _) hmℓ, ?_⟩
    have h := surjective_mfderiv_of_rightInverse (y := ℓ x) (hℓd _) (hmd _) hℓm
    rw [hmℓ] at h
    exact h
  have hcomp : mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) torusUnitSquare x =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus (ℓ x)).comp
        (mfderiv (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℓ x) :=
    mfderiv_comp x (SmoothCover.mdifferentiableAt_torus (ℓ x)) (hℓd x)
  rw [hcomp]
  exact (SmoothCover.mfderiv_torus_bijective (ℓ x)).comp hb

/-- The coordinate square of the torus about its unit is injective on the square `[-3, 3]²`. -/
theorem injOn_torusUnitSquare : InjOn torusUnitSquare {x | ∀ k, |x k| ≤ 3} := by
  intro x hx y hy h
  obtain ⟨m, k, hm, hk⟩ := SmoothCover.torus_eq_iff.1 h
  have hpi := Real.pi_gt_three
  have key : ∀ (a b : ℝ) (n : ℤ), |a| ≤ 3 → |b| ≤ 3 → 2 / 3 * a = 2 / 3 * b + n * (2 * Real.pi) →
      a = b := by
    intro a b n ha hb hn
    have ha' := abs_le.1 ha
    have hb' := abs_le.1 hb
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    rw [hn0] at hn
    simp only [Int.cast_zero, zero_mul, add_zero] at hn
    linarith
  ext i
  fin_cases i
  · exact key _ _ m (hx 0) (hy 0) hm
  · exact key _ _ k (hx 1) (hy 1) hk

/-- The loop round the puncture is the circle of radius `3/2` of the coordinate square of the
torus about its unit. -/
theorem range_pexp_punctureLoop :
    (range fun s => pexp (punctureLoop s)) =
      torusUnitSquare '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
  rw [← range_planeCircle, ← range_comp]
  have h : ∀ t : ℝ, torusUnitSquare (planeCircle (Circle.exp t)) =
      pexp (punctureLoop (t / (2 * Real.pi))) := by
    intro t
    rw [planeCircle_exp, Cover.pexp_apply]
    have ht : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
    refine Prod.ext (congrArg Circle.exp ?_) (congrArg Circle.exp ?_)
    · show 2 / 3 * (3 / 2 * Real.cos t) = 2 * Real.pi * (punctureLoop (t / (2 * Real.pi))).1
      simp only [punctureLoop, Prod.smul_fst, smul_eq_mul, ht]
      field_simp
    · show 2 / 3 * (3 / 2 * Real.sin t) = 2 * Real.pi * (punctureLoop (t / (2 * Real.pi))).2
      simp only [punctureLoop, Prod.smul_snd, smul_eq_mul, ht]
      field_simp
  ext q
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨Circle.exp (2 * Real.pi * s), ?_⟩
    show torusUnitSquare (planeCircle (Circle.exp (2 * Real.pi * s))) = _
    rw [h]
    congr 2
    field_simp
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * Real.pi), (h t).symm⟩

/-! ### The skein algebra of the torus -/

/-- A translate of a system of curves of the torus has the same class in the skein algebra,
whatever the orientation of the torus. -/
theorem curveClass_torus_translate
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) {C : Set (Circle × Circle)}
    (hC : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (α β : ℝ) :
    curveClass o R A
        ((fun p : Circle × Circle => (Circle.exp α * p.1, Circle.exp β * p.2)) '' C) =
      curveClass o R A C := by
  let ψ : ℝ → (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    fun t => (Surface.LevelLink.rotation α t).prodCongr (Surface.LevelLink.rotation β t)
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : ℝ × Circle × Circle => ψ p.1 p.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (fun p : ℝ × Circle × Circle => (p.1, p.2.1)) :=
      contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (fun p : ℝ × Circle × Circle => (p.1, p.2.2)) :=
      contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    have h3 := ((Surface.LevelLink.contMDiff_rotation α).comp h1).prodMk
      ((Surface.LevelLink.contMDiff_rotation β).comp h2)
    exact h3
  have h0 : ψ 0 = Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞ := by
    ext p : 1
    simp only [ψ, Surface.LevelLink.rotation_zero, Diffeomorph.coe_prodCongr,
      Diffeomorph.coe_refl, Prod.map_id, id_eq]
  have h1 : (ψ 1 : Circle × Circle → Circle × Circle) =
      fun p : Circle × Circle => (Circle.exp α * p.1, Circle.exp β * p.2) := by
    funext ⟨z, w⟩
    simp only [ψ, Diffeomorph.coe_prodCongr, Prod.map_apply, Surface.LevelLink.rotation_apply,
      one_mul]
  have key := (curveClass_image_of_family o R A hC ψ hψ h0).2
  rw [h1] at key
  exact key

/-- A homomorphism of algebras into the skein algebra of the torus whose range contains the
classes of the curves of all slopes is surjective. -/
theorem surjective_of_curveClass_mem_range {K : Type*} [Ring K] [Algebra R K]
    (φ : K →ₐ[R] SkeinAlgebra Surface.torusOrientation R A)
    (h : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 →
      curveClass Surface.torusOrientation R A (torusCurve u.1 u.2) ∈ φ.range) :
    Function.Surjective φ := by
  obtain ⟨b, hb⟩ := exists_basis_torusPower R A
  have hmem : ∀ i, b i ∈ Subalgebra.toSubmodule φ.range := by
    intro i
    rw [hb]
    rcases i with _ | v
    · have h1 : torusPower R A none = 1 := rfl
      rw [h1]
      exact Subalgebra.one_mem φ.range
    · have h1 : torusPower R A (some v) = curveClass Surface.torusOrientation R A
          (torusCurve (v.1.1 / (Int.gcd v.1.1 v.1.2 : ℤ)) (v.1.2 / (Int.gcd v.1.1 v.1.2 : ℤ))) ^
            Int.gcd v.1.1 v.1.2 := rfl
      rw [h1]
      exact Subalgebra.pow_mem φ.range
        (h (v.1.1 / (Int.gcd v.1.1 v.1.2 : ℤ), v.1.2 / (Int.gcd v.1.1 v.1.2 : ℤ))
          (Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd v.2.gcd_pos))) _
  have hle : Submodule.span R (range b) ≤ Subalgebra.toSubmodule φ.range :=
    Submodule.span_le.2 (range_subset_iff.2 hmem)
  rw [b.span_eq] at hle
  intro y
  exact hle Submodule.mem_top

/-- An automorphism of the lattice of pairs of integers preserves the coprime pairs. -/
theorem isCoprime_addEquiv (κ : ℤ × ℤ ≃+ ℤ × ℤ) {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    IsCoprime (κ u).1 (κ u).2 := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left (κ u).1 (κ u).2
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right (κ u).1 (κ u).2
  have h1 : κ u = (Int.gcd (κ u).1 (κ u).2 : ℤ) • (a, b) := Prod.ext ha hb
  have h2 : u = (Int.gcd (κ u).1 (κ u).2 : ℤ) • κ.symm (a, b) := by
    rw [← map_zsmul, ← h1, AddEquiv.symm_apply_apply]
  have h3 : (Int.gcd (κ u).1 (κ u).2 : ℤ) ∣ u.1 := ⟨_, congrArg Prod.fst h2⟩
  have h4 : (Int.gcd (κ u).1 (κ u).2 : ℤ) ∣ u.2 := ⟨_, congrArg Prod.snd h2⟩
  have h5 := Int.dvd_coe_gcd h3 h4
  rw [Int.isCoprime_iff_gcd_eq_one.1 hu] at h5
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.1 h5)

/-- The unit and the powers of the classes of the curves of the slopes `κ u`, where `u` runs
through the slopes and `κ` is an automorphism of the lattice of pairs of integers, are linearly
independent in the skein algebra of the torus. -/
theorem linearIndependent_one_pow_curveClass_addEquiv (κ : ℤ × ℤ ≃+ ℤ × ℤ) :
    LinearIndependent R fun i : Option (ℕ × Slope) =>
      i.elim (1 : SkeinAlgebra Surface.torusOrientation R A) fun p =>
        curveClass Surface.torusOrientation R A (torusCurve (κ p.2.1).1 (κ p.2.1).2) ^
          (p.1 + 1) := by
  have hex : ∀ u : Slope, ∃ w : {w : ℤ × ℤ // IsRep w ∧ IsCoprime w.1 w.2},
      torusCurve w.1.1 w.1.2 = torusCurve (κ u.1).1 (κ u.1).2 ∧
        (w.1 = κ u.1 ∨ w.1 = -κ u.1) := by
    intro u
    have hc := isCoprime_addEquiv κ u.2.1
    rcases eq_zero_or_isRep_or_isRep_neg (κ u.1) with h0 | h | h
    · rw [h0] at hc
      exact absurd hc not_isCoprime_zero_zero
    · exact ⟨⟨κ u.1, h, hc⟩, rfl, Or.inl rfl⟩
    · exact ⟨⟨-κ u.1, h, hc.neg_neg⟩, torusCurve_neg_neg _ _, Or.inr rfl⟩
  choose ρ hρ1 hρ2 using hex
  have hρ : Function.Injective ρ := by
    intro u v h
    have h' : (ρ u).1 = (ρ v).1 := congrArg Subtype.val h
    have key : u.1 = v.1 ∨ u.1 = -v.1 := by
      rcases hρ2 u with h1 | h1 <;> rcases hρ2 v with h2 | h2
      · exact Or.inl (κ.injective (h1.symm.trans (h'.trans h2)))
      · refine Or.inr (κ.injective ?_)
        rw [map_neg]
        exact h1.symm.trans (h'.trans h2)
      · refine Or.inr (κ.injective ?_)
        rw [map_neg, ← h2, ← h', h1, neg_neg]
      · refine Or.inl (κ.injective ?_)
        rw [← neg_neg (κ u.1), ← h1, h', h2, neg_neg]
    rcases key with h | h
    · exact Subtype.ext h
    · exact absurd (h ▸ u.2.2) (not_isRep_neg v.2.2)
  have hfam : (fun i : Option (ℕ × Slope) =>
      i.elim (1 : SkeinAlgebra Surface.torusOrientation R A) fun p =>
        curveClass Surface.torusOrientation R A (torusCurve (κ p.2.1).1 (κ p.2.1).2) ^
          (p.1 + 1)) =
      (fun i : Option ({u : ℤ × ℤ // IsRep u ∧ IsCoprime u.1 u.2} × ℕ) =>
        i.elim (1 : SkeinAlgebra Surface.torusOrientation R A) fun w =>
          curveClass Surface.torusOrientation R A (torusCurve w.1.1.1 w.1.1.2) ^ (w.2 + 1)) ∘
        Option.map fun p : ℕ × Slope => (ρ p.2, p.1) := by
    funext i
    rcases i with _ | p
    · rfl
    · simp only [Function.comp_apply, Option.map_some, Option.elim_some]
      rw [hρ1]
  rw [hfam]
  refine (linearIndependent_one_pow_curveClass_torusCurve R A).comp _
    (Option.map_injective fun p q h => ?_)
  exact Prod.ext (congrArg Prod.snd h) (hρ (congrArg Prod.fst h))

/-- The exchange of the two factors of the torus induces an isomorphism from the skein algebra
of the torus with the opposite of its standard orientation onto the skein algebra of the torus
with its standard orientation, which sends the class of the curve of slope `(p, q)` to the class
of the curve of slope `(q, p)`. -/
theorem exists_algEquiv_swap :
    ∃ σ : SkeinAlgebra (-Surface.torusOrientation) R A ≃ₐ[R]
        SkeinAlgebra Surface.torusOrientation R A,
      ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 →
        σ (curveClass (-Surface.torusOrientation) R A (torusCurve u.1 u.2)) =
          curveClass Surface.torusOrientation R A (torusCurve u.2 u.1) := by
  have hrev : Surface.torusOrientation.Preserves (-Surface.torusOrientation)
      (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞) :=
    Surface.reverses_torusOrientation_swap
  refine ⟨(SkeinAlgebra.mapAlgEquiv (R := R) (A := A)
    (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞) hrev).symm, fun u hu => ?_⟩
  rw [AlgEquiv.symm_apply_eq, SkeinAlgebra.mapAlgEquiv_apply]
  have himg : (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞) '' torusCurve u.2 u.1 =
      torusCurve u.1 u.2 := by
    unfold torusCurve
    rw [← range_comp]
    rfl
  have h := SkeinAlgebra.map_mk_ofSet_prod Surface.torusOrientation (-Surface.torusOrientation)
    R A (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).contMDiff
    (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).injective hrev
    (C := torusCurve u.2 u.1) (T := Icc (-1 : ℝ) 1)
    ⟨_, coe_ofSet_torusCurve_prod_Icc hu.symm (by norm_num)⟩
  rw [himg] at h
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless]
  exact h.symm

/-! ### The homomorphism induced by the inclusion -/

/-- The inclusion of the punctured torus into the torus preserves orientation for the standard
orientation of the torus or for its opposite. -/
theorem exists_orientation_preserves_val :
    ∃ o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      (o = Surface.torusOrientation ∨ o = -Surface.torusOrientation) ∧
        o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle) := by
  have : PreconnectedSpace Surface.puncturedTorus :=
    (isConnected_iff_connectedSpace.1 Torus.isConnected_ne_one).toPreconnectedSpace
  rcases Manifold.Orientation.eq_or_eq_neg o'
    (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) with h | h
  · exact ⟨_, Or.inl rfl, h ▸ Manifold.Orientation.restrictOpens_preserves _ _⟩
  · refine ⟨_, Or.inr rfl, ?_⟩
    have h2 : o' = (-Surface.torusOrientation).restrictOpens Surface.puncturedTorus := by
      rw [h]
      exact Manifold.Orientation.ext fun x => rfl
    rw [h2]
    exact Manifold.Orientation.restrictOpens_preserves _ _

/-- The homomorphism induced by the inclusion of the punctured torus into the torus sends the
class of a system of curves to the class of its image. -/
theorem mapAlgHom_val_curveClass
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {C : Set Surface.puncturedTorus}
    (hC : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ),
      (L : Set (Surface.puncturedTorus × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) :
    SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val Subtype.val_injective ho
        (curveClass o' R A C) =
      curveClass o R A ((Subtype.val : Surface.puncturedTorus → Circle × Circle) '' C) := by
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless]
  exact SkeinAlgebra.map_mk_ofSet_prod o' o R A contMDiff_subtype_val Subtype.val_injective ho hC

/-- The homomorphism induced by the inclusion of the punctured torus into the torus sends the
class of the curve of slope `u` to the class of the curve of slope `u` of the torus. -/
theorem mapAlgHom_val_slopeClass
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val Subtype.val_injective ho
        (slopeClass o' R A u) =
      curveClass o R A (torusCurve u.1 u.2) := by
  have hl := isPLoop_slopeLoop hu
  unfold slopeClass pClass
  rw [mapAlgHom_val_curveClass o' R A ho (exists_framedLink_pSet (isPMulti_single hl)),
    image_val_pSet_single hl.2.2.2.1]
  obtain ⟨α, β, h⟩ := exists_range_pexp_slopeLoop u
  rw [h]
  exact curveClass_torus_translate R A o ⟨_, coe_ofSet_torusCurve_prod_Icc hu (by norm_num)⟩ α β

/-- The homomorphism induced by the inclusion of the punctured torus into the torus sends the
class of the loop round the puncture to the scalar `-(A² + A⁻²)`. -/
theorem mapAlgHom_val_punctureClass
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle)) :
    SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val Subtype.val_injective ho
        (punctureClass o' R A) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (1 : SkeinAlgebra o R A)) := by
  have hl := isPLoop_punctureLoop
  unfold punctureClass pClass
  rw [mapAlgHom_val_curveClass o' R A ho (exists_framedLink_pSet (isPMulti_single hl)),
    image_val_pSet_single hl.2.2.2.1, range_pexp_punctureLoop,
    ← range_chartCircle torusUnitSquare contMDiff_torusUnitSquare.continuous]
  exact curveClass_range_chartCircle o R A contMDiff_torusUnitSquare
    bijective_mfderiv_torusUnitSquare injOn_torusUnitSquare

/-! ### Filling the puncture -/

/-- A homomorphism from the skein algebra of the punctured torus to that of the torus which
sends the class of the curve of every slope `u` to the class of the curve of slope `κ u` of the
torus, for an automorphism `κ` of the lattice of pairs of integers, is surjective, and the
images of the unit and of the powers of the classes of the curves of the various slopes are
linearly independent. -/
theorem surjective_and_linearIndependent_of_map_slopeClass
    (φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A)
    (κ : ℤ × ℤ ≃+ ℤ × ℤ)
    (hφ : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 → φ (slopeClass o' R A u) =
      curveClass Surface.torusOrientation R A (torusCurve (κ u).1 (κ u).2)) :
    Function.Surjective φ ∧ LinearIndependent R fun i => φ (slopeBasis o' R A i) := by
  refine ⟨surjective_of_curveClass_mem_range R A φ fun v hv =>
    (AlgHom.mem_range φ).2 ⟨slopeClass o' R A (κ.symm v), ?_⟩, ?_⟩
  · rw [hφ _ (isCoprime_addEquiv κ.symm hv), AddEquiv.apply_symm_apply]
  · have hfam : (fun i => φ (slopeBasis o' R A i)) = fun i : Option (ℕ × Slope) =>
        i.elim (1 : SkeinAlgebra Surface.torusOrientation R A) fun p =>
          curveClass Surface.torusOrientation R A (torusCurve (κ p.2.1).1 (κ p.2.1).2) ^
            (p.1 + 1) := by
      funext i
      rcases i with _ | p
      · exact map_one φ
      · show φ (slopeClass o' R A p.2.1 ^ (p.1 + 1)) = _
        rw [map_pow, hφ _ p.2.2.1]
        rfl
    rw [hfam]
    exact linearIndependent_one_pow_curveClass_addEquiv R A κ

/-- **Filling the puncture.**  The inclusion of the punctured torus into the torus induces a
surjective homomorphism of skein algebras, for a suitable orientation of the torus, under which
the unit and the powers of the classes of the curves of the various slopes stay linearly
independent and the class of the loop round the puncture becomes a scalar. -/
theorem exists_algHom_torus :
    ∃ (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
      (π : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra o R A),
      Function.Surjective π ∧ LinearIndependent R (fun i => π (slopeBasis o' R A i)) ∧
      π (punctureClass o' R A) ∈ Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  obtain ⟨o, ho | ho, hp⟩ := exists_orientation_preserves_val o'
  · subst ho
    obtain ⟨h1, h2⟩ := surjective_and_linearIndependent_of_map_slopeClass o' R A
      (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp) (AddEquiv.refl _)
      fun u hu => mapAlgHom_val_slopeClass o' R A hp hu
    refine ⟨_, _, h1, h2, ?_⟩
    rw [mapAlgHom_val_punctureClass]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1))
  · subst ho
    obtain ⟨σ, hσ⟩ := exists_algEquiv_swap R A
    obtain ⟨h1, h2⟩ := surjective_and_linearIndependent_of_map_slopeClass o' R A
      ((σ : SkeinAlgebra (-Surface.torusOrientation) R A →ₐ[R]
        SkeinAlgebra Surface.torusOrientation R A).comp
        (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp))
      AddEquiv.prodComm fun u hu => by
        show σ (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp
          (slopeClass o' R A u)) = _
        rw [mapAlgHom_val_slopeClass o' R A hp hu, hσ u hu]
        rfl
    refine ⟨_, SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp,
      Function.Surjective.of_comp_left h1 σ.injective,
      LinearIndependent.of_comp σ.toLinearMap h2, ?_⟩
    rw [mapAlgHom_val_punctureClass]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1))

end Skein.Punctured
