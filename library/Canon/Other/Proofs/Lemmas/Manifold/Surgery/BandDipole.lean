import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CyclicLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DipoleExchange
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.Shell
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Canon.Other.Proofs.Skein.Torus.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Dipoles along bands in a product with the circle

Bands in a surface give tubes in disjoint slabs of the product with the circle, one after another.
Where the bands pass through one point, the twist of these tubes by the turn of the dipole carries
the vertical circle over the point to a curve over the loop that runs round the cores one after
another.

## Main definitions

* `Canon.BandDipole.height`, `Canon.BandDipole.tubes`: the tubes;
* `Canon.BandDipole.loopClass`: the class of the core of a band through the base point.

## Main results

* `Canon.BandDipole.isTubeSystem`, `Canon.BandDipole.preservesOrientationAt_tubes`;
* `Canon.BandDipole.exists_loop`: the twisted vertical circle and its class.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- A loop cut at times where it is at the base point is the product of the classes of its
pieces, the first piece last. -/
theorem fromPath_eq_prod_of_subpath {X : Type*} [TopologicalSpace X] {x₀ : X} (p : Path x₀ x₀)
    {n : ℕ} (t : ℕ → unitInterval) (h0 : t 0 = 0) (hn : t n = 1) (ht : ∀ k, p (t k) = x₀)
    (c : Fin n → FundamentalGroup X x₀)
    (hc : ∀ i : Fin n, FundamentalGroup.fromPath
      (.mk ((p.subpath (t i) (t (i + 1))).cast (ht i).symm (ht (i + 1)).symm)) = c i) :
    FundamentalGroup.fromPath (.mk p) = ((List.ofFn c).reverse).prod := by
  suffices key : ∀ k ≤ n, FundamentalGroup.fromPath
      (.mk ((p.subpath (t 0) (t k)).cast (ht 0).symm (ht k).symm)) =
      (((List.ofFn c).take k).reverse).prod by
    have h := key n le_rfl
    rw [List.take_of_length_le (by rw [List.length_ofFn])] at h
    rw [← h]
    refine congrArg FundamentalGroup.fromPath (congrArg _ (Path.ext (funext fun s => ?_)))
    simp [Path.subpath, h0, hn]
  intro k hk
  induction k with
  | zero =>
    rw [List.take_zero, List.reverse_nil, List.prod_nil, FundamentalGroup.one_def]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
    simp [ht]
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; exact hk),
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons,
      List.getElem_ofFn, ← ih (Nat.le_of_succ_le hk), ← hc ⟨k, hk⟩, FundamentalGroup.mul_def,
      FundamentalGroup.fromPath, FundamentalGroup.fromPath]
    have aux : ∀ {a b c : X} (P : Path a b) (Q : Path b c) (R : Path a c), (P.trans Q).Homotopic R →
        ∀ (ha : x₀ = a) (hb : x₀ = b) (hc : x₀ = c),
          ((P.cast ha hb).trans (Q.cast hb hc)).Homotopic (R.cast ha hc) := by
      intro a b c P Q R h ha hb hc
      subst ha hb hc
      exact h
    exact (Quotient.sound (aux _ _ _
      ⟨Path.Homotopy.subpathTransSubpath p (t 0) (t k) (t (k + 1))⟩ _ _ _)).symm

namespace BandDipole

/-- The height of the `y`-th level of the slab of the tube `i` among `n`. -/
def height (n : ℕ) (i : Fin n) (y : ℝ) : ℝ :=
  ((i : ℝ) + 1 / 2 + Real.arctan y / π) / n

/-- Bands as tubes in disjoint slabs of the product with the circle. -/
def tubes {F N : Type*} {n : ℕ} (f : F × Circle → N) (e : Fin n → ℝ × ℝ → F) (i : Fin n)
    (q : ℝ × ℂ) : N :=
  f (e i (q.1, q.2.re), Circle.exp (2 * π * height n i q.2.im))

/-- A height lies in its slab. -/
theorem height_mem {n : ℕ} (i : Fin n) (y : ℝ) :
    height n i y ∈ Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h1 : Real.arctan y / π < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two y]
  have h2 : -(1 / 2) < Real.arctan y / π := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan y]
  constructor <;> rw [height, div_lt_div_iff_of_pos_right hn] <;> linarith

/-- Heights agree on the circle only in one slab and at one level. -/
theorem eq_of_exp_height {n : ℕ} {i j : Fin n} {y y' : ℝ}
    (h : Circle.exp (2 * π * height n i y) = Circle.exp (2 * π * height n j y')) :
    i = j ∧ y = y' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hb : ∀ (l : Fin n) (z : ℝ), height n l z ∈ Ioo (0 : ℝ) 1 := fun l z =>
    ⟨lt_of_le_of_lt (by positivity) (height_mem l z).1, (height_mem l z).2.trans_le
      ((div_le_one hn).2 (by exact_mod_cast l.isLt))⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hk' : height n i y = height n j y' + k := by
    nlinarith [Real.two_pi_pos]
  have h0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (show ((-1 : ℤ) : ℝ) < k by
      push_cast; linarith [(hb i y).1, (hb j y').2])
    have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by
      linarith [(hb i y).2, (hb j y').1])
    omega
  rw [h0, Int.cast_zero, add_zero] at hk'
  have hij : i = j := by
    have h1 := (height_mem i y).1.trans_le (hk'.trans_le (height_mem j y').2.le)
    have h2 := (height_mem j y').1.trans_le (hk'.symm.trans_le (height_mem i y).2.le)
    rw [div_lt_div_iff_of_pos_right hn] at h1 h2
    have h1' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
    have h2' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
    exact Fin.ext (by omega)
  subst hij
  refine ⟨rfl, Real.arctan_injective ?_⟩
  rw [height, height, div_left_inj' hn.ne', add_right_inj,
    div_left_inj' Real.pi_pos.ne'] at hk'
  exact hk'

/-- The height rises smoothly. -/
theorem hasDerivAt_height (n : ℕ) (i : Fin n) (y : ℝ) :
    HasDerivAt (height n i) (1 / (1 + y ^ 2) / π / n) y :=
  (((Real.hasDerivAt_arctan y).div_const π).const_add _).div_const _

theorem contDiff_height (n : ℕ) (i : Fin n) : ContDiff ℝ ∞ (height n i) :=
  ((contDiff_const.add (Real.contDiff_arctan.div_const π))).div_const _

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {f : F × Circle → N} {n : ℕ} {e : Fin n → ℝ × ℝ → F}

/-- The level map of a slab in the circle. -/
def level (n : ℕ) (i : Fin n) (y : ℝ) : Circle := Circle.exp (2 * π * height n i y)

theorem isLocalDiffeomorph_level (n : ℕ) (i : Fin n) :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (level n i) := by
  refine TQFT.isLocalDiffeomorph_circleExp.comp (isLocalDiffeomorph_of_bijective_mfderiv
    (contDiff_const.mul (contDiff_height n i)).contMDiff fun y => ?_)
  rw [mfderiv_eq_fderiv, ((hasDerivAt_height n i y).const_mul (2 * π)).hasFDerivAt.fderiv]
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hc : 2 * π * (1 / (1 + y ^ 2) / π / n) ≠ 0 := by positivity
  have key : ∀ c : ℝ, c ≠ 0 → Bijective fun z : ℝ => z * c := fun c hc =>
    ⟨fun _ _ h => mul_right_cancel₀ hc h, fun z => ⟨z / c, div_mul_cancel₀ z hc⟩⟩
  exact key _ hc

theorem preservesOrientationAt_level (n : ℕ) (i : Fin n) (y : ℝ) :
    PreservesOrientationAt ManifoldOrientation.real TQFT.circleOrientation (level n i) y := by
  have hd : HasDerivAt (fun y => 2 * π * height n i y) (2 * π * (1 / (1 + y ^ 2) / π / n)) y :=
    (hasDerivAt_height n i y).const_mul _
  refine PreservesOrientationAt.comp (TQFT.isOrientationPreserving_circleExp _) ?_
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
    hd.differentiableAt.mdifferentiableAt
  show PreservesOrientation (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) _ y).toLinearMap _ _
  rw [show differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y => 2 * π * height n i y) y = _ from
    mfderiv_eq_fderiv.trans hd.hasFDerivAt.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  rw [LinearMap.det_ring]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  positivity

/-- The coordinates of a band and a slab as those of the cover. -/
def coords : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ℝ × ℂ :=
  ({ toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
     invFun := fun q => ((q.1, q.2.re), q.2.im)
     map_add' := fun _ _ => rfl
     map_smul' := fun c p => Prod.ext rfl (Complex.ext (by simp) (by simp))
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ℝ × ℂ).toContinuousLinearEquiv

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- In the coordinates of band and slab a tube is the product of the band and the level. -/
theorem tubes_comp_coords (f : F × Circle → N) (e : Fin n → ℝ × ℝ → F) (i : Fin n) :
    tubes f e i ∘ coords = f ∘ Prod.map (e i) (level n i) := rfl

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] [IsManifold (𝓡 3) ∞ N] in
/-- The product of band and level is a local diffeomorphism. -/
theorem isLocalDiffeomorph_model (hf : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ f)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (i : Fin n) :
    IsLocalDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ (f ∘ Prod.map (e i) (level n i)) := by
  have h := hf.comp ((isLocalDiffeomorph_of_bijective_mfderiv (he i).contMDiff
    (he i).bijective_mfderiv).prodMap (isLocalDiffeomorph_level n i))
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] [IsManifold (𝓡 3) ∞ N] in
/-- **Bands give tubes.** -/
theorem isTubeSystem (hf : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ f)
    (hfi : Injective f) (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) : IsTubeSystem (tubes f e) where
  isLocalDiffeomorph i p := by
    have h := (coords.symm.toDiffeomorph.isLocalDiffeomorph p).comp _ _
      (isLocalDiffeomorph_model hf he i _)
    rwa [show (f ∘ Prod.map (e i) (level n i)) ∘ ⇑coords.symm.toDiffeomorph = tubes f e i from
      rfl] at h
  periodic i t z := congrArg f (Prod.ext ((he i).periodic t z.re) rfl)
  eq_imp i j p q h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hfi h)
    obtain ⟨rfl, him⟩ := eq_of_exp_height h2
    obtain ⟨hre, hk⟩ := (he i).injective_mod _ _ h1
    exact ⟨rfl, Complex.ext hre him, hk⟩

omit [T2Space F] in
/-- The tubes of positive bands are positive. -/
theorem preservesOrientationAt_tubes {oF : ManifoldOrientation (𝓡 2) F}
    {o : ManifoldOrientation (𝓡 3) N}
    (hf : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving (oF.prod TQFT.circleOrientation) o f)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hpos : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation oF (e i))
    (i : Fin n) (q : ℝ × ℂ) :
    PreservesOrientationAt SolidTorus.coverManifoldOrientation o (tubes f e i) q := by
  obtain ⟨p, rfl⟩ := coords.surjective q
  have hed : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) p.1 :=
    (he i).contMDiff.mdifferentiableAt (by simp)
  have hld : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (level n i) p.2 :=
    (isLocalDiffeomorph_level n i).mdifferentiable (by simp) _
  have h1 : PreservesOrientationAt
      (Skein.Torus.planeManifoldOrientation.prod ManifoldOrientation.real) o
      (tubes f e i ∘ coords) p := by
    rw [tubes_comp_coords]
    exact PreservesOrientationAt.comp (hfo _)
      (PreservesOrientationAt.prodMap (hpos i p.1) (preservesOrientationAt_level n i p.2) hed hld)
      ((hf _).mdifferentiableAt (by simp)) (hed.prodMap hld)
  have hc : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) coords p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact coords.differentiableAt.mdifferentiableAt
  refine PreservesOrientationAt.of_comp_right (f := coords) ?_ h1
    (((isTubeSystem hf hfi he).isLocalDiffeomorph i _).mdifferentiableAt (by simp)) hc
  have hd : differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) coords p =
      (coords : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℂ) := by
    rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact coords.fderiv
  show PreservesOrientation (differential _ _ _ _).toLinearMap _ _
  rw [hd]
  refine SolidTorus.preservesOrientation_cover_of_det _ ?_
  simp [coords, Matrix.det_fin_three]

variable {x₀ : F}

/-- The class of the core of a band through the base point. -/
def loopClass {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (h0 : e (0, 0) = x₀) :
    FundamentalGroup F x₀ :=
  FundamentalGroup.fromPath (.mk (he.coreLoop.cast h0.symm h0.symm))

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The vertical circle over the base point does not meet the cores of the dipoles. -/
theorem notMem_tubeCores (hfi : Injective f) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (h0 : ∀ i, e i (0, 0) = x₀) (c : Circle) :
    f (x₀, c) ∉ tubeCores (dipoleTubes (tubes f e)) := fun hm => by
  obtain ⟨i, u, h | h⟩ := mem_tubeCores_dipole.1.1 hm <;>
  · have h1 := ((he i).injective_mod _ _
      ((h0 i).trans (congrArg Prod.fst (hfi h)))).1
    simp [Dipole.poleA, Dipole.poleB] at h1

/-- The level of the vertical circle at a time of its slab, kept off the ends. -/
def slabLevel (τ : ℝ) : ℝ :=
  Real.tan (π * (max (1 / 2 - Real.arctan 5 / π) (min (1 / 2 + Real.arctan 5 / π) τ) - 1 / 2))

/-- The winding of the twisted vertical circle at a time of its slab. -/
def winding (τ : ℝ) : ℝ := Dipole.axisLift (slabLevel τ)

theorem slabLevel_spec :
    Continuous slabLevel ∧ (∀ τ : ℝ, τ ≤ 0 → slabLevel τ = -5) ∧
      (∀ τ : ℝ, 1 ≤ τ → slabLevel τ = 5) ∧
      ∀ y : ℝ, slabLevel (1 / 2 + Real.arctan y / π) = max (-5) (min 5 y) := by
  have ha : Real.arctan 5 / π < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two 5]
  have ha0 : 0 < Real.arctan 5 / π := div_pos (Real.arctan_pos.2 (by norm_num)) Real.pi_pos
  refine ⟨?_, fun τ hτ => ?_, fun τ hτ => ?_, fun y => ?_⟩
  · refine continuous_iff_continuousAt.2 fun τ => (Real.continuousAt_tan.2 ?_).comp
      (by fun_prop)
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have := le_max_left (1 / 2 - Real.arctan 5 / π) (min (1 / 2 + Real.arctan 5 / π) τ)
      nlinarith [Real.pi_pos]
    · have := max_le (show 1 / 2 - Real.arctan 5 / π ≤ 1 / 2 + Real.arctan 5 / π by linarith)
        (min_le_left (1 / 2 + Real.arctan 5 / π) τ)
      nlinarith [Real.pi_pos]
  · rw [slabLevel, max_eq_left ((min_le_right _ _).trans (by linarith)),
      show π * (1 / 2 - Real.arctan 5 / π - 1 / 2) = -Real.arctan 5 by field_simp; ring,
      Real.tan_neg, Real.tan_arctan]
  · rw [slabLevel, min_eq_left (by linarith), max_eq_right (by linarith),
      show π * (1 / 2 + Real.arctan 5 / π - 1 / 2) = Real.arctan 5 by field_simp; ring,
      Real.tan_arctan]
  · have hm : Monotone fun y => 1 / 2 + Real.arctan y / π := fun a b h =>
      add_le_add_right (div_le_div_of_nonneg_right (Real.arctan_mono h) Real.pi_pos.le) _
    have e : max (1 / 2 - Real.arctan 5 / π)
        (min (1 / 2 + Real.arctan 5 / π) (1 / 2 + Real.arctan y / π)) =
        1 / 2 + Real.arctan (max (-5) (min 5 y)) / π := by
      rw [hm.map_max, hm.map_min, Real.arctan_neg]
      ring_nf
    rw [slabLevel, e, show π * (1 / 2 + Real.arctan (max (-5) (min 5 y)) / π - 1 / 2) =
      Real.arctan (max (-5) (min 5 y)) by field_simp; ring, Real.tan_arctan]

theorem winding_zero_one : winding 0 = 0 ∧ winding 1 = 1 :=
  ⟨by rw [winding, slabLevel_spec.2.1 0 le_rfl, Dipole.axisLift_eq.1 (by norm_num)],
    by rw [winding, slabLevel_spec.2.2.1 1 le_rfl, Dipole.axisLift_eq.2 (by norm_num)]⟩

/-- The winding at the time of a level lifts the turn there. -/
theorem winding_arctan (y : ℝ) : winding (1 / 2 + Real.arctan y / π) = Dipole.axisLift y := by
  rw [winding, slabLevel_spec.2.2.2]
  rcases le_total y (-5) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h), Dipole.axisLift_eq.1 (by norm_num),
      Dipole.axisLift_eq.1 (by linarith)]
  rcases le_total 5 y with h' | h'
  · rw [min_eq_left h', max_eq_right (by norm_num), Dipole.axisLift_eq.2 (by norm_num),
      Dipole.axisLift_eq.2 (by linarith)]
  · rw [min_eq_right h', max_eq_right h]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] [IsManifold (𝓡 3) ∞ N] in
/-- **The twisted vertical circle**: it keeps its circle coordinate and follows a loop whose
class is the product of those of the cores, the first band last. -/
theorem exists_loop (hf : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ f) (hfi : Injective f)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (h0 : ∀ i, e i (0, 0) = x₀) {g : ℝ → F}
    (hg : Continuous g)
    (htwist : ∀ t, tubeTwist (tubes f e) Dipole.turn (f (x₀, Circle.exp (2 * π * t))) =
      f (g t, Circle.exp (2 * π * t))) :
    ∃ p : Path x₀ x₀, (∀ t : unitInterval, p t = g t) ∧ FundamentalGroup.fromPath (.mk p) =
      ((List.ofFn fun i => loopClass (he i) (h0 i)).reverse).prod := by
  have hJ := isTubeSystem hf hfi he
  -- on the slabs
  have hslab : ∀ (i : Fin n) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 →
      g (((i : ℝ) + τ) / n) = e i (winding τ, 0) := by
    have hn : ∀ i : Fin n, (0 : ℝ) < n := fun i => by exact_mod_cast i.pos
    have hfix : ∀ k : ℕ, g ((k : ℝ) / n) = x₀ := fun k => by
      refine congrArg Prod.fst (hfi ((htwist _).symm.trans (hJ.tubeTwist_eq_self ?_)))
      intro i q hq
      exfalso
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd (hfi hq))
      have h := height_mem i q.2.im
      have hh : height n i q.2.im = (k : ℝ) / n + l := by nlinarith [Real.two_pi_pos]
      rw [hh, show (k : ℝ) / n + l = ((k : ℤ) + l * n : ℤ) / (n : ℝ) by
        push_cast; field_simp [(hn i).ne'], mem_Ioo, div_lt_div_iff_of_pos_right (hn i),
        div_lt_div_iff_of_pos_right (hn i)] at h
      obtain ⟨h1, h2⟩ := h
      have h1' : ((i : ℕ) : ℤ) < (k : ℤ) + l * n := by exact_mod_cast h1
      have h2' : (k : ℤ) + l * n < ((i : ℕ) : ℤ) + 1 := by exact_mod_cast h2
      omega
    intro i τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · rw [add_zero, hfix, winding_zero_one.1, h0]
    rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
    · rw [show ((i : ℝ) + 1) = ((i : ℕ) + 1 : ℕ) by push_cast; rfl, hfix, winding_zero_one.2,
        ← h0 i]
      simpa using ((he i).periodic 0 0).symm
    · set y := Real.tan (π * (τ - 1 / 2)) with hy
      have hh : height n i y = ((i : ℝ) + τ) / n := by
        rw [height, hy, Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]),
          mul_div_cancel_left₀ _ Real.pi_pos.ne']
        ring
      have hw : winding τ = Dipole.axisLift y := by
        rw [← winding_arctan y, hy, Real.arctan_tan (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos]), mul_div_cancel_left₀ _ Real.pi_pos.ne', add_sub_cancel]
      have hpt : f (x₀, Circle.exp (2 * π * (((i : ℝ) + τ) / n))) =
          tubes f e i (0, y * Complex.I) :=
        congrArg f (Prod.ext (by simp [h0]) (by simp [hh]))
      have h := htwist (((i : ℝ) + τ) / n)
      rw [hpt, hJ.tubeTwist_lift i 0 _ (Dipole.exp_axisLift y), zero_add] at h
      rw [hw]
      simpa using (congrArg Prod.fst (hfi h)).symm
  -- the ends and the pieces
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hconst : ∀ t, g t = x₀ := fun t =>
      congrArg Prod.fst (hfi ((htwist t).symm.trans (hJ.tubeTwist_eq_self fun i => i.elim0)))
    refine ⟨Path.refl x₀, fun t => (hconst _).symm, ?_⟩
    simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil]
    rfl
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  let t : ℕ → unitInterval := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / n)
  have htv : ∀ k ≤ n, ((t k : unitInterval) : ℝ) = (k : ℝ) / n := fun k hk => by
    rw [show t k = ⟨(k : ℝ) / n, by positivity, (div_le_one hn).2 (by exact_mod_cast hk)⟩ from
      projIcc_of_mem _ _]
  have hends : g 0 = x₀ ∧ g 1 = x₀ := by
    constructor
    · have := hslab ⟨0, hpos⟩ 0 ⟨le_rfl, zero_le_one⟩
      rwa [winding_zero_one.1, h0, Nat.cast_zero, add_zero, zero_div] at this
    · have := hslab ⟨n - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩
      rw [winding_zero_one.2, show ((⟨n - 1, by omega⟩ : Fin n) : ℕ) = n - 1 from rfl,
        Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, div_self hn.ne'] at this
      rw [this, ← h0 ⟨n - 1, by omega⟩]
      simpa using (he _).periodic 0 0
  let p : Path x₀ x₀ := ⟨⟨fun s => g s, hg.comp continuous_subtype_val⟩, hends.1, hends.2⟩
  have ht : ∀ k, p (t k) = x₀ := fun k => by
    rcases le_total k n with hk | hk
    · show g _ = x₀
      rw [htv k hk]
      rcases eq_or_lt_of_le hk with rfl | hk'
      · rw [div_self hn.ne']; exact hends.2
      · have := hslab ⟨k, hk'⟩ 0 ⟨le_rfl, zero_le_one⟩
        rwa [winding_zero_one.1, h0, add_zero] at this
    · rw [show t k = 1 from projIcc_of_right_le _ ((one_le_div hn).2 (by exact_mod_cast hk))]
      exact p.target
  refine ⟨p, fun _ => rfl, fromPath_eq_prod_of_subpath p t (Subtype.ext (by simp [htv 0]))
    (Subtype.ext (by rw [htv n le_rfl, div_self hn.ne']; rfl)) ht _ fun i => ?_⟩
  let w : Path (0 : ℝ) 1 := ⟨⟨fun s => winding s,
    ((Dipole.continuous_axisLift.comp slabLevel_spec.1)).comp continuous_subtype_val⟩,
    winding_zero_one.1, winding_zero_one.2⟩
  let line : Path (0 : ℝ) 1 := ⟨⟨fun s => (s : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic w line
  have hw : ∀ s : unitInterval, p.subpath (t i) (t (i + 1)) s = e i (w s, 0) := fun s => by
    show g _ = _
    refine (congrArg g ?_).trans (hslab i s s.2)
    rw [Icc.coe_convexComb, htv _ i.isLt.le, htv _ i.isLt]
    push_cast
    field_simp
    ring
  refine Quotient.sound ⟨
    { toFun := fun q => e i (H q, 0)
      continuous_toFun := (he i).contMDiff.continuous.comp (by fun_prop)
      map_zero_left := fun s => (congrArg (fun x => e i (x, 0)) (H.map_zero_left s)).trans
        (hw s).symm
      map_one_left := fun s => congrArg (fun x => e i (x, 0)) (H.map_one_left s)
      prop' := fun u s hs => (congrArg (fun x => e i (x, 0)) (H.prop u s hs)).trans (hw s).symm }⟩

end BandDipole

end Canon

end
