/-
A product of a torus and the line with a flat frame adapted to a class.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Admissible
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.CoveredFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.Coordinates

/-!
# The flat cylinder of a class

A product of a torus and the line is covered by three-space.  In linear coordinates in which the
form of a class not zero on the torus is the differential of the first and the periods of the
second are dense, the coordinate fields are a positive frame of commuting fields, and the two
ends are the coordinates far out, the lower one with the last two reversed.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.FlatCylinder`: the data.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.nonempty_flatCylinder`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Module AlgebraicTopology CircleLattice SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

/-- A cover of a product of a torus and the line by three-space adapted to a class `x`. -/
structure FlatCylinder (W : TorusManifold) {n : ℕ} (b : Basis (Fin n) ℤ W.H) (x : Fin n → ℝ) where
  /-- The cover. -/
  cover : (Fin 3 → ℝ) → W.carrier
  contMDiff_cover : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ cover
  surjective_cover : Surjective cover
  /-- The periods. -/
  periods : Set (Fin 3 → ℝ)
  periods_two : ∀ l ∈ periods, l 2 = 0
  cover_add : ∀ l ∈ periods, ∀ y, cover (y + l) = cover y
  exists_box : ∃ R, ∀ y : Fin 3 → ℝ, ∃ l ∈ periods, |(y + l) 0| ≤ R ∧ |(y + l) 1| ≤ R
  dense_periods : Dense ((fun l : Fin 3 → ℝ => l 1) '' periods)
  /-- The coordinate frame. -/
  frame : Fin 3 → W.Field
  isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ
  orientation_eq : ∀ p, ((isFrame.toBasisAt (mem_univ p)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = W.orientation.toFun p
  mfderiv_cover : ∀ y k,
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) cover y (Pi.single k 1) = frame k (cover y)
  structureFunction_eq_zero : ∀ i j k p, structureFunction isFrame i j k p = 0
  /-- The coordinate along the line. -/
  height : W.carrier → ℝ
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ height
  height_cover : ∀ y, height (cover y) = y 2
  /-- The translations along the line. -/
  shift : ℝ → W.carrier → W.carrier
  contMDiff_shift : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × W.carrier => shift q.1 q.2
  shift_cover : ∀ t y, shift t (cover y) = cover (y + t • Pi.single 2 1)
  /-- The upper end. -/
  top : Fin W.numEnds
  /-- The lower end. -/
  bottom : Fin W.numEnds
  eq_or : ∀ i, i = top ∨ i = bottom
  top_ne_bottom : top ≠ bottom
  height_top : ∀ p : Torus × ℝ, 0 ≤ p.2 → height (W.torusEnd top p) = p.2 + 1 / 2
  height_bottom : ∀ p : Torus × ℝ, 0 ≤ p.2 → height (W.torusEnd bottom p) = -p.2 - 1 / 2
  exists_of_height : ∀ p, 1 / 2 < |height p| → ∃ i q, 0 < q.2 ∧ W.torusEnd i q = p
  /-- The coordinates of the upper end. -/
  topCoord : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)
  /-- The coordinates of the lower end. -/
  bottomCoord : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)
  topCoord_two : ∀ y, topCoord y 2 = y 2
  bottomCoord_two : ∀ y, bottomCoord y 2 = y 2
  endMap_top : ∀ y : Fin 3 → ℝ, 0 ≤ y 2 →
    W.endMap top topCoord y = cover ![y 0, y 1, y 2 + 1 / 2]
  endMap_bottom : ∀ y : Fin 3 → ℝ, 0 ≤ y 2 →
    W.endMap bottom bottomCoord y = cover ![y 0, -y 1, -y 2 - 1 / 2]
  dense_top : Dense (range fun k : ℤ × ℤ => topCoord.symm ![(k.1 : ℝ), k.2, 0] 1)
  dense_bottom : Dense (range fun k : ℤ × ℤ => bottomCoord.symm ![(k.1 : ℝ), k.2, 0] 1)
  /-- Maps to the circle, one for each coordinate. -/
  circleMap : Fin n → W.carrier → ℂ
  contMDiff_circleMap : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (circleMap j)
  isWindingHom_circleMap : ∀ j,
    IsWindingHom (circleMap j) ((b.coord j).toAddMonoidHom.comp W.classMap)
  exists_angularForm_eq : ∀ j, ∃ a : Fin 3 → ℝ, a 2 = 0 ∧ ∀ p k,
    angularForm (𝓡 3) (circleMap j) p (fun _ => frame k p) = a k
  angularForm_eq : ∀ p k,
    ∑ j, x j * angularForm (𝓡 3) (circleMap j) p (fun _ => frame k p) =
      (Pi.single 0 1 : Fin 3 → ℝ) k

/-- A class which is not zero on a torus has there two coefficients not both zero. -/
private theorem exists_monomials (W : TorusManifold) {n : ℕ} (b : Basis (Fin n) ℤ W.H)
    (x : Fin n → ℝ) (i : Fin W.numEnds)
    (hx : ∃ c : integralH1 Torus,
      b.constr ℤ x (W.classMap (integralH1.map (W.torus i) c)) ≠ 0) :
    ∃ (F : Fin n → W.carrier → ℂ) (m k : Fin n → ℤ),
      (∀ j, IsWindingHom (F j) ((b.coord j).toAddMonoidHom.comp W.classMap)) ∧
      (∀ j q, F j (W.torusEnd i (q, 1)) = (q.1 : ℂ) ^ m j * (q.2 : ℂ) ^ k j) ∧
      ((∑ j, x j * m j) ≠ 0 ∨ (∑ j, x j * k j) ≠ 0) := by
  choose F _ hw m k hFmk using fun j => W.exists_isWindingHom_monomial (b.coord j).toAddMonoidHom
  refine ⟨F, fun j => m j i, fun j => k j i, hw, fun j q => hFmk j i (q, 1) zero_le_one, ?_⟩
  obtain ⟨c, hc⟩ := hx
  let T₁ : C(Torus, W.carrier) := (W.torusEnd i).comp ⟨fun q => (q, 1), by fun_prop⟩
  have hT : T₁.Homotopic (W.torus i) :=
    (ContinuousMap.Homotopic.refl (W.torusEnd i)).comp (homotopic_zeroSection _)
  obtain ⟨γ, hγ⟩ := exists_addEquiv_isWindingHom_circle
  have hp := hγ.comp_continuousMap (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle))
  have hq := hγ.comp_continuousMap (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle))
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q : ℤ, ∀ j, b.coord j (W.classMap (integralH1.map (W.torus i) c)) =
      m j i * P + k j i * Q := ⟨_, _, fun j => by
    have h := (hw j).comp_continuousMap T₁
    rw [show (fun z : Torus => F j (T₁ z)) = fun z => (z.1 : ℂ) ^ m j i * (z.2 : ℂ) ^ k j i from
      funext fun z => hFmk j i (z, 1) zero_le_one] at h
    rw [← integralH1.map_eq_of_homotopic hT]
    exact winding_monomial_eq h hp hq c⟩
  by_contra h
  push Not at h
  refine hc ?_
  set g := W.classMap (integralH1.map (W.torus i) c)
  have hsum : b.constr ℤ x g = ∑ j, (b.coord j g : ℝ) * x j := by
    rw [Basis.constr_apply_fintype]
    simp [zsmul_eq_mul, Basis.equivFun_apply, Basis.coord_apply]
  rw [hsum]
  simp only [hPQ, Int.cast_add, Int.cast_mul]
  calc ∑ j, ((m j i : ℝ) * P + (k j i : ℝ) * Q) * x j
      = (∑ j, x j * (m j i : ℝ)) * P + (∑ j, x j * (k j i : ℝ)) * Q := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h.1, h.2]; ring

/-- The exchange of the two circles, reversing the line. -/
private def flipCoord : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => ![u 1, u 0, -u 2]
      invFun := fun u => ![u 1, u 0, -u 2]
      map_add' := fun u v => by
        funext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c u => by
        funext i
        fin_cases i <;> simp
      left_inv := fun u => by
        funext i
        fin_cases i <;> simp
      right_inv := fun u => by
        funext i
        fin_cases i <;> simp }

/-- The reversal of the last two coordinates. -/
private def turnCoord : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => ![u 0, -u 1, -u 2]
      invFun := fun u => ![u 0, -u 1, -u 2]
      map_add' := fun u v => by
        funext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c u => by
        funext i
        fin_cases i <;> simp
      left_inv := fun u => by
        funext i
        fin_cases i <;> simp
      right_inv := fun u => by
        funext i
        fin_cases i <;> simp }

/-- A class not zero on the upper torus of a product of a torus and the line with a positive
frame has a flat cylinder. -/
theorem nonempty_flatCylinder {W : TorusManifold} (C : W.CylinderCoordinates)
    {e₀ : Fin 3 → W.Field}
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ)
    (hpos : ∀ p, ((he₀.toBasisAt (mem_univ p)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = W.orientation.toFun p)
    (h₀ : ∀ q, C.torusMap 0 q = q) (h₁ : ∀ q, C.torusMap 1 q = q.swap) {n : ℕ}
    (b : Basis (Fin n) ℤ W.H) (x : Fin n → ℝ)
    (hx : ∃ c : integralH1 Torus,
      b.constr ℤ x (W.classMap (integralH1.map (W.torus (C.ends 0)) c)) ≠ 0) :
    Nonempty (W.FlatCylinder b x) := by
  obtain ⟨G, hGt, hGb⟩ := C.exists_straight h₀ h₁
  set top := C.ends 0
  set bot := C.ends 1
  have : ConnectedSpace W.carrier := G.surjective.connectedSpace G.continuous
  obtain ⟨F₀, m, k, hw, hFmk, hab⟩ := exists_monomials W b x top hx
  obtain ⟨A, hA2, hAe, hA0, hA1, hcol, hdet, hdense⟩ :=
    (W.isTorusCollar_endCollar top 1).exists_irrationalCoordinates
      (b := ![Pi.single 0 1, Pi.single 1 1]) (by simp) (fun l => mem_torusPeriods) hab one_pos he₀
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hA0 hA1
  have hs : ∀ y, A.symm y 2 = y 2 := fun y => by
    conv_rhs => rw [← A.apply_symm_apply y]
    exact (hA2 _).symm
  have hAs2 : A.symm (Pi.single 2 1) = Pi.single 2 1 := by
    conv_lhs => rw [← hAe]
    exact A.symm_apply_apply _
  have hA' : ∀ u, A u 0 = (∑ j, x j * m j) * u 0 + (∑ j, x j * k j) * u 1 := fun u => by
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp [map_smul, Fin.sum_univ_three, hA0, hA1, hAe, mul_comm]
  let Φ : (Fin 3 → ℝ) → W.carrier := fun y => G (torusCover (A.symm y))
  -- the torus cover is a local diffeomorphism
  have hΦl : IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ Φ := by
    intro y
    have hfd : ∀ z, Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover z) := fun z => by
      have hgen : ∀ T : (Fin 3 → ℝ) →L[ℝ]
          ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ),
          Injective T → Bijective T := fun T hT =>
        ⟨hT, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (T : (Fin 3 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ))
          (by simp)).1 hT⟩
      exact hgen _ (injective_mfderiv_torusCover z)
    have hT : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) endModel ∞ torusCover (A.symm y) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall contMDiff_torusCover) (hfd _)
    exact IsLocalDiffeomorphAt.comp (𝓡 3) W.carrier
      (IsLocalDiffeomorphAt.comp endModel (Torus × ℝ)
        (A.symm.toDiffeomorph.isLocalDiffeomorph y) hT)
      (G.isLocalDiffeomorph _)
  have hΦs : Surjective Φ :=
    G.surjective.comp (surjective_torusCover.comp A.symm.surjective)
  set L : Set (Fin 3 → ℝ) :=
    {l | l ∈ torusPeriods.map (A : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))}
  have hper : ∀ y z, torusCover y = torusCover z → z - y ∈ torusPeriods := fun y z h => by
    set ℓ := |y 2| + |z 2| + 1
    exact ((W.isTorusCollar_endCollar top ℓ).eq_iff y
      (mem_slab.2 (by simp only [ℓ]; linarith [abs_nonneg (z 2)])) z
      (mem_slab.2 (by simp only [ℓ]; linarith [abs_nonneg (y 2)]))).1
      (congrArg (W.torusEnd top) h)
  have hadd : ∀ l ∈ torusPeriods, ∀ y, torusCover (y + l) = torusCover y := fun l hl y =>
    (W.isOpenEmbedding_torusEnd top).injective
      ((W.isTorusCollar_endCollar top (|y 2| + 1)).apply_add hl (mem_slab.2 (by linarith)))
  have hL : ∀ l, l ∈ L → ∀ y, Φ (y + l) = Φ y := by
    rintro _ ⟨l, hl, rfl⟩ y
    show G (torusCover (A.symm (y + A l))) = G (torusCover (A.symm y))
    rw [map_add, A.symm_apply_apply, hadd l hl]
  obtain ⟨f, hf, hfd, hf0⟩ := exists_coveredFrame hΦl hΦs fun y z h w => by
    refine hL _ ⟨A.symm z - A.symm y, hper _ _ (G.injective h), ?_⟩ w
    show A (A.symm z - A.symm y) = z - y
    rw [map_sub, A.apply_symm_apply, A.apply_symm_apply]
  have hhalf : ∀ y : Fin 3 → ℝ, 0 ≤ y 2 →
      W.endMap top A.symm y = Φ ![y 0, y 1, y 2 + 1 / 2] := fun y hy => by
    have e : (![y 0, y 1, y 2 + 1 / 2] : Fin 3 → ℝ) = y + (1 / 2 : ℝ) • Pi.single 2 1 := by
      funext i
      fin_cases i <;> simp
    show W.torusEnd top ((torusCover (A.symm y)).1, (torusCover (A.symm y)).2) = _
    refine (hGt _ _ (le_of_le_of_eq hy (hs y).symm)).trans ?_
    rw [e]
    show _ = G (torusCover (A.symm (y + (1 / 2 : ℝ) • Pi.single 2 1)))
    rw [map_add, map_smul, hAs2]
    congr 1
    simp [torusCover, hs]
  set Abot : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := (turnCoord.trans A.symm).trans flipCoord
  have hflip : ∀ u, flipCoord u = ![u 1, u 0, -u 2] := fun u => rfl
  have hturn : ∀ u, turnCoord u = ![u 0, -u 1, -u 2] := fun u => rfl
  have hb2 : ∀ y, Abot y 2 = y 2 := fun y => by
    simp [Abot, hflip, hs, hturn]
  have hhalf' : ∀ y : Fin 3 → ℝ, 0 ≤ y 2 →
      W.endMap bot Abot y = Φ ![y 0, -y 1, -y 2 - 1 / 2] := fun y hy => by
    have e : (![y 0, -y 1, -y 2 - 1 / 2] : Fin 3 → ℝ) =
        turnCoord y - (1 / 2 : ℝ) • Pi.single 2 1 := by
      funext i
      fin_cases i <;> simp [hturn]
    show W.torusEnd bot ((torusCover (Abot y)).1, (torusCover (Abot y)).2) = _
    refine (hGb _ _ (le_of_le_of_eq hy (hb2 y).symm)).trans ?_
    rw [e]
    show _ = G (torusCover (A.symm (turnCoord y - (1 / 2 : ℝ) • Pi.single 2 1)))
    rw [map_sub, map_smul, hAs2]
    congr 1
    simp [torusCover, Abot, hflip, hturn, hs]
  -- the frame is positive
  have hΦmd : ∀ y, MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y := fun y =>
    hΦl.contMDiff.mdifferentiableAt (by simp)
  set y₀ : Fin 3 → ℝ := Pi.single 2 (1 / 2 : ℝ)
  have hdet₀ : 0 < (frameMatrix he₀ f (Φ (y₀ + (1 / 2 : ℝ) • Pi.single 2 1))).det := by
    have hy₀ : y₀ ∈ slab 1 := by
      simp [y₀, mem_slab]
      norm_num
    refine lt_of_lt_of_eq (hdet y₀ hy₀) (congrArg Matrix.det (Matrix.ext fun i j => ?_))
    have hev : W.endMap top A.symm =ᶠ[𝓝 y₀] Φ ∘ fun z => z + (1 / 2 : ℝ) • Pi.single 2 1 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 2)).mem_nhds
        (show (0 : ℝ) < y₀ 2 by simp [y₀])] with z hz
      rw [hhalf z (le_of_lt hz)]
      exact congrArg Φ (funext fun i => by fin_cases i <;> simp)
    have htr : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (fun z : Fin 3 → ℝ => z + (1 / 2 : ℝ) • Pi.single 2 1) y₀
        (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y₀).add_const _)
    show he₀.coeff j (W.endMap top A.symm y₀)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (W.endMap top A.symm) y₀ (Pi.single i 1)) = _
    rw [hev.mfderiv_eq, ((hΦmd _).hasMFDerivAt.comp y₀ htr).mfderiv, hev.eq_of_nhds]
    exact congrArg (he₀.coeff j (Φ (y₀ + (1 / 2 : ℝ) • Pi.single 2 1))) (hfd _ i)
  have hdetpos : ∀ p, 0 < (frameMatrix he₀ f p).det := fun p => by
    have hc := (contMDiff_det_frameMatrix he₀ hf).continuous
    have hne : ∀ q, (frameMatrix he₀ f q).det ≠ 0 := fun q =>
      (isUnit_det_frameMatrix he₀ hf q).ne_zero
    by_contra hp
    obtain ⟨q, hq⟩ := intermediate_value_univ p (Φ (y₀ + (1 / 2 : ℝ) • Pi.single 2 1)) hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_not_gt hp, hdet₀.le⟩)
    exact hne q hq
  have hor : ∀ p, ((hf.toBasisAt (mem_univ p)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = W.orientation.toFun p := fun p => by
    rw [← hpos p, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    have h1 := Basis.det_sum_smul (he₀.toBasisAt (mem_univ p)) (frameMatrix he₀ f p)
    simp only [he₀.toBasisAt_coe, sum_frameMatrix_smul] at h1
    refine lt_of_lt_of_eq (hdetpos p) (h1.symm.trans ?_)
    congr 1
    funext i
    simp [IsLocalFrameOn.toBasisAt_coe]
  -- the maps to the circle
  let F : Fin n → W.carrier → ℂ := fun j p =>
    ((G.symm p).1.1 : ℂ) ^ m j * ((G.symm p).1.2 : ℂ) ^ k j
  have hturnF : ∀ j y, F j (Φ y) = turn (m j * A.symm y 0 + k j * A.symm y 1) := fun j y => by
    have hpow : ∀ (t : ℝ) (l : ℤ), turn t ^ l = turn (l * t) := fun t l => by
      simp only [turn, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    show ((G.symm (G _)).1.1 : ℂ) ^ m j * ((G.symm (G _)).1.2 : ℂ) ^ k j = _
    rw [G.symm_apply_apply, (coe_torusCover_fst _).1, (coe_torusCover_fst _).2, hpow, hpow,
      ← turn_add]
  have hFs : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F j) := fun j => fun p => by
    obtain ⟨y, rfl⟩ := hΦs p
    obtain ⟨Ψ, hy, hΨ⟩ := hΦl y
    have hjy : Φ y ∈ Ψ.target := by rw [hΨ hy]; exact Ψ.map_source hy
    have hlin : ContDiff ℝ ∞ fun z : Fin 3 → ℝ =>
        turn (m j * A.symm z 0 + k j * A.symm z 1) :=
      contDiff_turn.comp ((contDiff_const.mul ((contDiff_apply ℝ ℝ 0).comp A.symm.contDiff)).add
        (contDiff_const.mul ((contDiff_apply ℝ ℝ 1).comp A.symm.contDiff)))
    refine ((hlin.contMDiff.contMDiffAt).comp _
      (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hjy))).congr_of_eventuallyEq ?_
    filter_upwards [Ψ.open_target.mem_nhds hjy] with z hz
    conv_lhs => rw [← (hΨ (Ψ.map_target hz)).trans (Ψ.right_inv hz)]
    exact hturnF j _
  have hang : ∀ j y (i : Fin 3),
      angularForm (𝓡 3) (F j) (Φ y) (fun _ => f i (Φ y)) =
        m j * A.symm (Pi.single i 1) 0 + k j * A.symm (Pi.single i 1) 1 := fun j y i => by
    set ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.comp
        ((m j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
          (k j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)
        (A.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    have h := angularForm_comp_mfderiv ((hFs j).mdifferentiableAt (by simp)) (hΦmd y)
      (Pi.single i 1)
    rw [hfd] at h
    rw [show (fun _ : Fin 1 => f i (Φ y)) = ![f i (Φ y)] from
      funext fun l => by fin_cases l; rfl]
    refine h.trans ?_
    rw [show F j ∘ Φ = fun z => turn (ℓ z) from funext fun z => by
      rw [comp_apply, hturnF]; simp [ℓ]]
    refine (Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ)
      (ℓ.differentiableAt.mdifferentiableAt) _).trans ?_
    show mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ℓ y (Pi.single i 1) = _
    rw [mfderiv_eq_fderiv, ℓ.fderiv]
    simp only [ℓ]
    rfl
  have hwind : ∀ j, IsWindingHom (F j) ((b.coord j).toAddMonoidHom.comp W.classMap) := fun j => by
    let P : C(W.carrier, W.carrier) := (W.torusEnd top).comp
      ⟨fun p => ((G.symm p).1, 1),
        (continuous_fst.comp G.symm.continuous).prodMk continuous_const⟩
    have hP : P.Homotopic (ContinuousMap.id W.carrier) :=
      ⟨{ toFun := fun z => G ((G.symm z.2).1,
            (1 - (z.1 : ℝ)) * (1 + 1 / 2) + (z.1 : ℝ) * (G.symm z.2).2)
         continuous_toFun := by
           have := G.continuous
           have := G.symm.continuous
           fun_prop
         map_zero_left := fun p => by
           show G _ = W.torusEnd top _
           refine Eq.trans ?_ (hGt _ 1 zero_le_one).symm
           simp
         map_one_left := fun p => by simp }⟩
    have h := (hw j).comp_continuousMap P
    rw [show (fun p => F₀ j (P p)) = F j from funext fun p => hFmk j _] at h
    convert h using 1
    refine AddMonoidHom.ext fun c => ?_
    show b.coord j (W.classMap c) = b.coord j (W.classMap (integralH1.map P c))
    rw [integralH1.map_eq_of_homotopic hP, integralH1.map_id]
    rfl
  refine ⟨{
    cover := Φ
    contMDiff_cover := hΦl.contMDiff
    surjective_cover := hΦs
    periods := L
    periods_two := fun l hl => hcol.horizontal l hl
    cover_add := hL
    exists_box := hcol.exists_box
    dense_periods := hdense.mono fun t => by
      rintro ⟨l, ⟨hl, -⟩, rfl⟩
      exact ⟨l, hl, rfl⟩
    frame := f
    isFrame := hf
    orientation_eq := hor
    mfderiv_cover := hfd
    structureFunction_eq_zero := hf0
    height := fun p => (G.symm p).2
    contMDiff_height := contMDiff_snd.comp G.symm.contMDiff
    height_cover := fun y => by
      show (G.symm (G (torusCover (A.symm y)))).2 = y 2
      rw [G.symm_apply_apply]
      exact hs y
    shift := fun t p => G ((G.symm p).1, (G.symm p).2 + t)
    contMDiff_shift := G.contMDiff.comp (((contMDiff_fst.comp G.symm.contMDiff).comp
      contMDiff_snd).prodMk (((contMDiff_snd.comp G.symm.contMDiff).comp contMDiff_snd).add
        contMDiff_fst))
    shift_cover := fun t y => by
      show G ((G.symm (G (torusCover (A.symm y)))).1, (G.symm (G (torusCover (A.symm y)))).2 + t) =
        G (torusCover (A.symm (y + t • Pi.single 2 1)))
      rw [G.symm_apply_apply, map_add, map_smul, hAs2]
      congr 1
      simp [torusCover]
    top := top
    bottom := bot
    eq_or := fun i => ?_
    top_ne_bottom := fun h => absurd (C.ends.injective h) (by decide)
    height_top := fun p hp => by
      show (G.symm (W.torusEnd top (p.1, p.2))).2 = _
      rw [hGt _ _ hp, G.symm_apply_apply]
    height_bottom := fun p hp => by
      show (G.symm (W.torusEnd bot (p.1, p.2))).2 = _
      rw [hGb _ _ hp, G.symm_apply_apply]
    exists_of_height := fun p hp => ?_
    topCoord := A.symm
    bottomCoord := Abot
    topCoord_two := hs
    bottomCoord_two := hb2
    endMap_top := hhalf
    endMap_bottom := hhalf'
    dense_top := hdense.mono ?_
    dense_bottom := ((Homeomorph.neg ℝ).surjective.denseRange.dense_image
      (Homeomorph.neg ℝ).continuous hdense).mono ?_
    circleMap := F
    contMDiff_circleMap := hFs
    isWindingHom_circleMap := hwind
    exists_angularForm_eq := fun j =>
      ⟨fun i => m j * A.symm (Pi.single i 1) 0 + k j * A.symm (Pi.single i 1) 1,
        by simp [hAs2], fun p i => by obtain ⟨y, rfl⟩ := hΦs p; exact hang j y i⟩
    angularForm_eq := fun p i => ?_ }⟩
  · obtain ⟨l, rfl⟩ := C.ends.surjective i
    fin_cases l
    exacts [Or.inl rfl, Or.inr rfl]
  · obtain ⟨⟨q, t⟩, rfl⟩ : ∃ z, G z = p := ⟨_, G.apply_symm_apply p⟩
    rw [G.symm_apply_apply] at hp
    rcases lt_abs.1 hp with h | h
    · refine ⟨top, (q, t - 1 / 2), by linarith, ?_⟩
      rw [hGt _ _ (by linarith), sub_add_cancel]
    · refine ⟨bot, (q.swap, -t - 1 / 2), by linarith, ?_⟩
      rw [hGb _ _ (by linarith), Prod.swap_swap]
      exact congrArg (fun z => G (q, z)) (by ring)
  · rintro _ ⟨l, ⟨⟨u, hu, rfl⟩, -⟩, rfl⟩
    obtain ⟨v, rfl⟩ := mem_torusPeriods.1 hu
    refine ⟨(v 0, v 1), congrArg (fun z => A z 1) ?_⟩
    funext i
    fin_cases i <;> simp
  · rintro _ ⟨_, ⟨l, ⟨⟨u, hu, rfl⟩, -⟩, rfl⟩, rfl⟩
    obtain ⟨v, rfl⟩ := mem_torusPeriods.1 hu
    refine ⟨(v 1, v 0), ?_⟩
    show turnCoord (A (flipCoord ![(v 1 : ℝ), v 0, 0])) 1 = _
    rw [hflip, hturn, show (![![(v 1 : ℝ), v 0, 0] 1, ![(v 1 : ℝ), v 0, 0] 0,
      -![(v 1 : ℝ), v 0, 0] 2] : Fin 3 → ℝ) =
        (v 0 : ℝ) • Pi.single 0 1 + (v 1 : ℝ) • Pi.single 1 1 by
      funext i; fin_cases i <;> simp]
    simp
  · obtain ⟨y, rfl⟩ := hΦs p
    simp only [hang]
    calc ∑ j, x j * ((m j : ℝ) * A.symm (Pi.single i 1) 0 + k j * A.symm (Pi.single i 1) 1)
        = A (A.symm (Pi.single i 1)) 0 := by
          rw [hA', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [A.apply_symm_apply]
          fin_cases i <;> simp

end SeibergWitten.TorsionSide.TorusManifold

end
