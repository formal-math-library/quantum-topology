/-
No stretch map of the torus is homotopic to a shear.
-/
import Canon.Lemmas.Covering.FlatTorusMaximalAbelian
import Canon.Lemmas.Surface.FlatCover.LiftStretch
import Canon.Lemmas.Surface.FlatCover.Minimal
import Canon.Lemmas.Surface.FlatCover.ModelPseudoAnosov
import Canon.Lemmas.Surface.FlatCover.Quadrilateral
import Canon.Lemmas.Surface.FlatTorusExample
import Canon.Lemmas.Surface.TorusType
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# A stretch map of the torus is not homotopic to a shear

In an irreducible flat cover a horizontal segment meets a vertical one at most once.  So its
length is bounded by the number of translates of one compact set near which it passes.  On the
plane a lift of a map homotopic to an integral shear differs boundedly from a shear, so its `n`-th
iterate leaves a segment within a ball of radius quadratic in `n`, which meets polynomially many
translates; but it multiplies the length by `cⁿ`.  The identity and the Dehn twists are shears.

* `Surface.FlatCover.exists_length_bound`: the length of a horizontal segment.
* `Surface.not_isPseudoAnosovMap_torus_of_homotopy`: the conclusion, with singular points allowed.
-/

open Complex Filter Topology Set Metric
open scoped Manifold

namespace Surface

namespace FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A horizontal segment is no longer than a multiple of the number of deck transformations
which bring one of its points into a certain compact set. -/
theorem exists_length_bound (P : D.IsIrreducible) :
    ∃ (K : Set X) (M : ℝ), IsCompact K ∧ 0 < M ∧ ∀ (g : ℝ → X) (L : ℝ) (B : Finset G),
      D.IsHSeg g (Icc 0 L) → (∀ t ∈ Icc 0 L, ∀ γ : G, γ • g t ∈ K → γ ∈ B) →
        L ≤ M * (B.card + 1) := by
  classical
  set ρ := D.radius / 20 with hρdef
  have hρ : 0 < ρ := by have := D.radius_pos; positivity
  obtain ⟨T, e, r, he, hcov⟩ :=
    D.exists_finite_cover (s := 2 * ρ) (η := ρ / 2) (by positivity) (by linarith) (by positivity)
  refine ⟨⋃ p ∈ T, (e p).symm '' closedBall (e p p) (r p), 20 * ρ * (T.card + 1),
    T.isCompact_biUnion fun p hp => (isCompact_closedBall _ _).image_of_continuousOn
      ((e p).symm.continuousOn.mono ((closedBall_subset_ball
        (by linarith [(he p hp).2.2.1])).trans (he p hp).2.2.2.2)),
    by positivity, fun g L B hg hB => ?_⟩
  set n := ⌊L / (20 * ρ)⌋₊
  -- in each of `n` windows a leaf of a finite list is crossed by a translate of the segment
  have hwin : ∀ i : Fin n, ∃ p ∈ T, ∃ γ ∈ B,
      ∃ u ∈ Ioo ((i : ℕ) * (20 * ρ) + 3 * ρ) ((i : ℕ) * (20 * ρ) + 17 * ρ),
        u ∈ Icc 0 L ∧ ∃ v ∈ Icc (-(2 * r p)) (2 * r p),
          γ • g u = (e p).symm ((v : ℂ) * I + e p p) := by
    intro i
    have hi : ((i : ℕ) : ℝ) * (20 * ρ) + 20 * ρ ≤ L := by
      have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have hL : 0 ≤ L := by
        by_contra hL
        have : n = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hL)
          (by positivity))
        exact (this ▸ i).elim0
      have h2 : (n : ℝ) ≤ L / (20 * ρ) := Nat.floor_le (by positivity)
      have := (le_div_iff₀ (by positivity : 0 < 20 * ρ)).1 (h1.trans h2)
      linarith
    have hi0 : 0 ≤ ((i : ℕ) : ℝ) * (20 * ρ) := by positivity
    set c := ((i : ℕ) : ℝ) * (20 * ρ) + 10 * ρ
    obtain ⟨t, ht, hout⟩ := (hg.mono (s' := Icc (c - 5 * ρ) (c + 5 * ρ)) fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩).exists_outsideStars hρ (by linarith)
    obtain ⟨p, hp, γ, hs, hb⟩ := hcov _ hout
    obtain ⟨hep, -, hr, hrη, hball⟩ := he p hp
    have htL : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨p, hp, γ, hB t htL γ (mem_iUnion₂.2 ⟨p, hp, _, ball_subset_closedBall hb,
      (e p).left_inv hs⟩), ?_⟩
    obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine
      ((D.isNatural_symm hep).mono hball) (hg.smul γ)
      (ball_subset_ball (by linarith) hb) (mem_image_of_mem ofReal htL)
      (by simpa using (e p).left_inv hs)
    set w := e p (γ • g t)
    have hwp : |(e p p).re - w.re| ≤ r p ∧ |w.im - (e p p).im| ≤ r p := by
      rw [mem_ball, dist_eq_norm] at hb
      constructor
      · rw [abs_sub_comm]
        exact ((abs_re_le_norm (w - e p p)).trans_eq' (by simp)).trans hb.le
      · exact ((abs_im_le_norm (w - e p p)).trans_eq' (by simp)).trans hb.le
    set S := Icc (t - 2 * r p) (t + 2 * r p)
    have hS : S ⊆ Icc 0 L := fun x hx =>
      ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    have hσ1 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or σ with h | h <;> simp [h]
    have heq := hσ (ofReal '' S) (image_mono hS)
      (isPreconnected_Icc.image _ continuous_ofReal.continuousOn)
      (mem_image_of_mem _ ⟨by linarith, by linarith⟩) (forall_mem_image.2 fun x hx => by
        rw [mem_ball, dist_eq_norm, add_sub_assoc]
        refine (norm_add_le _ _).trans_lt ?_
        rw [mem_ball, dist_eq_norm] at hb
        have : ‖((σ : ℤ) : ℂ) * ((x : ℂ) - t)‖ ≤ 2 * r p := by
          rw [norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs]
          rcases Int.units_eq_one_or σ with h | h <;>
            simp [h, abs_le] <;> constructor <;> linarith [hx.1, hx.2]
        linarith)
    set u := t + ((σ : ℤ) : ℝ) * ((e p p).re - w.re)
    have hu : |u - t| ≤ r p := by
      rw [show u - t = ((σ : ℤ) : ℝ) * ((e p p).re - w.re) by simp [u], abs_mul]
      rcases Int.units_eq_one_or σ with h | h <;> simpa [h] using hwp.1
    rw [abs_le] at hu
    have huS : u ∈ S := ⟨by linarith, by linarith⟩
    refine ⟨u, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hS huS, w.im - (e p p).im, ?_, ?_⟩
    · have := abs_le.1 hwp.2
      exact ⟨by linarith, by linarith⟩
    · have := heq (mem_image_of_mem ofReal huS)
      simp only [ofReal_re] at this
      rw [this]
      refine congrArg (e p).symm (Complex.ext ?_ ?_)
      · simp [u, ← mul_assoc, hσ1]
      · simp [u]
  choose p hp γ hγ u hu huL v hv heq using hwin
  have hinj : Function.Injective fun i => (p i, γ i) := by
    intro i j hij
    simp only [Prod.mk.injEq] at hij
    obtain ⟨hpij, hγij⟩ := hij
    obtain ⟨hep, -, hr, -, hball⟩ := he (p i) (hp i)
    have hm : D.IsVSeg (fun v : ℝ => (e (p i)).symm ((v : ℂ) * I + e (p i) (p i)))
        (Icc (-(2 * r (p i))) (2 * r (p i))) := by
      have := isVSeg_comp (D.isNatural_symm hep) 1 (e (p i) (p i))
        (s := Icc (-(2 * r (p i))) (2 * r (p i))) fun v hv => hball <| by
          have := abs_le.2 hv
          simp only [Units.val_one, Int.cast_one, one_mul, mem_ball, dist_eq_norm,
            add_sub_cancel_right, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
          linarith
      simpa using this
    have huu := (meet_unique P ordConnected_Icc ordConnected_Icc (hg.smul (γ i)) hm (huL i)
      (huL j) (hv i) (hpij ▸ hv j) (heq i) (by rw [hpij, hγij]; exact heq j)).1
    refine Fin.ext ?_
    by_contra hne
    have h1 := hu i
    have h2 := hu j
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hn : n ≤ T.card * B.card := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := T ×ˢ B)
      (fun i : Fin n => (p i, γ i))
      (fun i _ => Finset.mem_product.2 ⟨hp i, hγ i⟩) (hinj.injOn)
    simpa using this
  have h1 : L / (20 * ρ) < n + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at h1
  have h2 : (n : ℝ) ≤ T.card * B.card := by exact_mod_cast hn
  nlinarith [T.card.cast_nonneg (α := ℝ), B.card.cast_nonneg (α := ℝ)]

end FlatCover

noncomputable section

/-- The covering projection of the torus as a homomorphism. -/
def torusProjHom : EuclideanSpace ℝ (Fin 2) →+ Manifold.FlatTorus 2 :=
  AddMonoidHom.mk' Manifold.FlatTorus.proj Manifold.FlatTorus.proj_add

/-- The flat torus is a closed surface of genus one. -/
theorem isPuncturedSurface_flatTorus :
    IsPuncturedSurface (id : Manifold.FlatTorus 2 → Manifold.FlatTorus 2) 1 0 :=
  ⟨isOfType_of_homeomorph_standard (FlatTorusExample.toCircles.trans torusHomeomorphStandard),
    IsOpenEmbedding.id, by simp, by simp⟩

/-- The shear `(x, y) ↦ (x + k y, y)` of the plane. -/
def planeShear (k : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[y 0 + k * y 1, y 1]

/-- A shear of the plane is continuous. -/
theorem continuous_planeShear (k : ℝ) : Continuous (planeShear k) := by
  unfold planeShear
  fun_prop

/-- A shear of the plane is additive. -/
theorem planeShear_add (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planeShear k (x + y) = planeShear k x + planeShear k y := by
  ext i
  fin_cases i <;> simp [planeShear]
  ring

/-- Two shears of the plane compose to the shear by the sum. -/
theorem planeShear_planeShear (k l : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    planeShear k (planeShear l y) = planeShear (l + k) y := by
  ext i
  fin_cases i <;> simp [planeShear]
  ring

/-- The lattice translations of length at most `N` lie among `(2 N + 1) ^ 2` ones. -/
theorem exists_finset_lattice (N : ℕ) :
    ∃ B : Finset (Multiplicative torusProjHom.ker),
      B.card ≤ (2 * N + 1) ^ 2 ∧ ∀ γ : Multiplicative torusProjHom.ker,
        ‖((Multiplicative.toAdd γ : torusProjHom.ker) : EuclideanSpace ℝ (Fin 2))‖ ≤ N → γ ∈ B := by
  let v : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun m => !₂[(m.1 : ℝ), (m.2 : ℝ)]
  have hv : ∀ m, v m ∈ torusProjHom.ker := fun m => by
    show Manifold.FlatTorus.proj (v m) = 0
    rw [← Manifold.FlatTorus.proj_zero]
    refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨-m.1, by simp [v]⟩
    · exact ⟨-m.2, by simp [v]⟩
  refine ⟨(Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).image fun m =>
    Multiplicative.ofAdd ⟨v m, hv m⟩, Finset.card_image_le.trans (le_of_eq ?_), fun γ hγ => ?_⟩
  · rw [Finset.card_product, Int.card_Icc,
      show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega, pow_two]
  obtain ⟨w, hw⟩ := γ
  change ‖w‖ ≤ N at hγ
  have hw' : Manifold.FlatTorus.proj w = Manifold.FlatTorus.proj 0 := by
    rw [Manifold.FlatTorus.proj_zero]
    exact hw
  obtain ⟨m₀, hm₀⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hw' 0
  obtain ⟨m₁, hm₁⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hw' 1
  simp only [PiLp.zero_apply, zero_sub] at hm₀ hm₁
  have hb : ∀ i, |w i| ≤ N := fun i => (PiLp.norm_apply_le w i).trans hγ
  have hmem : ∀ (x : ℝ) (m : ℤ), -x = m → |x| ≤ N → -m ∈ Finset.Icc (-(N : ℤ)) N :=
    fun x m hm hx => by
      rw [show x = ((-m : ℤ) : ℝ) by push_cast; linarith, ← Int.cast_abs] at hx
      exact Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast hx))
  refine Finset.mem_image.2 ⟨(-m₀, -m₁),
    Finset.mem_product.2 ⟨hmem _ _ hm₀ (hb 0), hmem _ _ hm₁ (hb 1)⟩, ?_⟩
  refine congrArg Multiplicative.ofAdd (Subtype.ext ?_)
  ext i
  fin_cases i <;> simp [v] <;> linarith

/-- The square of a map homotopic to the shear by `k` lifts to the plane at a bounded distance
from the shear by `2 k`. -/
theorem exists_lift_near_planeShear
    (φ : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2) (k : ℤ)
    (H : C(unitInterval × Manifold.FlatTorus 2, Manifold.FlatTorus 2))
    (h0 : ∀ y, H (0, Manifold.FlatTorus.proj y) = Manifold.FlatTorus.proj (planeShear k y))
    (h1 : ∀ x, H (1, x) = φ x) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (d : ℝ), Continuous ψ ∧ 0 ≤ d ∧
      (∀ x, Manifold.FlatTorus.proj (ψ x) = (φ.trans φ) (Manifold.FlatTorus.proj x)) ∧
      ∀ x, ‖ψ x - planeShear ((2 * k : ℤ) : ℝ) x‖ ≤ d := by
  let P : EuclideanSpace ℝ (Fin 2) → Manifold.FlatTorus 2 := Manifold.FlatTorus.proj
  have hcov : IsCoveringMap P := Manifold.FlatTorus.isCoveringMap_proj
  let H₀ : C(unitInterval × EuclideanSpace ℝ (Fin 2), Manifold.FlatTorus 2) :=
    ⟨fun q => H (q.1, H (q.1, P q.2)), H.continuous.comp (continuous_fst.prodMk
      (H.continuous.comp (continuous_fst.prodMk (hcov.continuous.comp continuous_snd))))⟩
  let T : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) :=
    ⟨planeShear ((2 * k : ℤ) : ℝ), continuous_planeShear _⟩
  have hTadd : ∀ x y, T (x + y) = T x + T y := planeShear_add _
  have hH₀ : ∀ x, H₀ (0, x) = P (T x) := fun x => by
    show H (0, H (0, Manifold.FlatTorus.proj x)) =
      Manifold.FlatTorus.proj (planeShear ((2 * k : ℤ) : ℝ) x)
    rw [h0, h0, planeShear_planeShear]
    push_cast
    ring_nf
  let L := hcov.liftHomotopy H₀ T hH₀
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => L (1, x)
  have hψc : Continuous ψ := L.continuous.comp (by fun_prop)
  have hψP : ∀ x, P (ψ x) = (φ.trans φ) (P x) := fun x => by
    show P (L (1, x)) = φ (φ (P x))
    rw [← h1 (φ (P x)), ← h1 (P x)]
    exact congrFun (hcov.liftHomotopy_lifts H₀ T hH₀) (1, x)
  have hψv : ∀ v, P v = P 0 → ∀ x, ψ (x + v) = ψ x + T v := fun v hv x => by
    have hPv : ∀ y, P (y + v) = P y := fun y => by
      show Manifold.FlatTorus.proj (y + v) = Manifold.FlatTorus.proj y
      rw [Manifold.FlatTorus.proj_add,
        show Manifold.FlatTorus.proj v = Manifold.FlatTorus.proj 0 from hv,
        Manifold.FlatTorus.proj_zero, add_zero]
    have hPT : ∀ y, P (y + T v) = P y := fun y => by
      have hTv : Manifold.FlatTorus.proj (T v) = Manifold.FlatTorus.proj 0 := by
        obtain ⟨m₀, hm₀⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hv 0
        obtain ⟨m₁, hm₁⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hv 1
        simp only [PiLp.zero_apply, zero_sub] at hm₀ hm₁
        refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
        fin_cases i
        · refine ⟨m₀ + 2 * k * m₁, ?_⟩
          simp [T, planeShear]
          linear_combination hm₀ + (2 * (k : ℝ)) * hm₁
        · exact ⟨m₁, by simpa [T, planeShear] using hm₁⟩
      show Manifold.FlatTorus.proj (y + T v) = Manifold.FlatTorus.proj y
      rw [Manifold.FlatTorus.proj_add, hTv, Manifold.FlatTorus.proj_zero, add_zero]
    have key := hcov.eq_of_comp_eq (A := unitInterval)
      (g₁ := fun s => L (s, x + v)) (g₂ := fun s => L (s, x) + T v)
      (L.continuous.comp (by fun_prop)) ((L.continuous.comp (by fun_prop)).add continuous_const)
      (funext fun s => by
        show P (L (s, x + v)) = P (L (s, x) + T v)
        have e : ∀ y, P (L (s, y)) = H₀ (s, y) := fun y =>
          congrFun (hcov.liftHomotopy_lifts H₀ T hH₀) (s, y)
        rw [hPT, e, e]
        show H (s, H (s, P (x + v))) = H (s, H (s, P x))
        rw [hPv]) 0 (by
        have hz := hcov.liftHomotopy_zero H₀ T hH₀
        show L (0, x + v) = L (0, x) + T v
        rw [hz, hz, hTadd])
    exact congrFun key 1
  have hdc : Continuous fun x => ψ x - T x := hψc.sub T.continuous
  obtain ⟨d, hd⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).exists_bound_of_continuousOn
    hdc.continuousOn
  have hdisp : ∀ x, ‖ψ x - T x‖ ≤ d := fun x => by
    let v : EuclideanSpace ℝ (Fin 2) := !₂[(⌊x 0⌋ : ℝ), (⌊x 1⌋ : ℝ)]
    have hv : P v = P 0 := Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => by
      fin_cases i
      · exact ⟨-⌊x 0⌋, by simp [v]⟩
      · exact ⟨-⌊x 1⌋, by simp [v]⟩
    have hx : ψ x - T x = ψ (x - v) - T (x - v) := by
      conv_lhs => rw [← sub_add_cancel x v, hψv v hv, hTadd]
      abel
    rw [hx]
    refine hd _ ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num)]
    have := Int.floor_le (x 0)
    have := Int.lt_floor_add_one (x 0)
    have := Int.floor_le (x 1)
    have := Int.lt_floor_add_one (x 1)
    simp [v, Real.norm_eq_abs, sq_abs]
    nlinarith [Int.fract_nonneg (x 0), Int.fract_lt_one (x 0), Int.fract_nonneg (x 1),
      Int.fract_lt_one (x 1)]
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hdisp 0)
  exact ⟨ψ, d, hψc, hd0, hψP, hdisp⟩

/-- One step of the growth of a point under a map at distance `d` from a shear. -/
theorem abs_apply_le_of_near_planeShear {x y : EuclideanSpace ℝ (Fin 2)} {s d u n : ℝ}
    (h : ‖y - planeShear s x‖ ≤ d) (h₁ : |x 1| ≤ u) (h₀ : |x 0| ≤ u * (1 + n * |s|))
    (hd : 0 ≤ d) (hn : 0 ≤ n) :
    |y 1| ≤ u + d ∧ |y 0| ≤ (u + d) * (1 + (n + 1) * |s|) := by
  have e₀ := abs_le.1 ((PiLp.norm_apply_le (y - planeShear s x) 0).trans h)
  have e₁ := abs_le.1 ((PiLp.norm_apply_le (y - planeShear s x) 1).trans h)
  simp [planeShear] at e₀ e₁
  have hm : |s * x 1| ≤ |s| * u := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
  have hns : 0 ≤ d * (n * |s|) := by positivity
  have hs : 0 ≤ d * |s| := by positivity
  rw [abs_le] at h₁ h₀ hm
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- An exponential outgrows a polynomial of degree four. -/
theorem false_of_pow_le {q ε C : ℝ} (hq : 1 < q) (hε : 0 < ε) (hC : 0 ≤ C) {A U : ℕ}
    (h : ∀ j : ℕ, 1 ≤ j →
      q ^ (5 * j) * ε ≤ C * ((2 * ((A : ℝ) + U * j ^ 2) + 1) ^ 2 + 1)) : False := by
  set a := q - 1 with hadef
  have ha : 0 < a := by linarith
  set Q : ℝ := 2 * A + 2 * U + 2
  obtain ⟨j, hj⟩ := exists_nat_gt (max 1 (C * Q ^ 2 / (ε * a ^ 5)))
  have hj1 : (1 : ℝ) < j := (le_max_left _ _).trans_lt hj
  have hb : (j * a) ^ 5 ≤ q ^ (5 * j) := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ a by linarith) j
    rw [show 1 + a = q by simp [hadef]] at h
    calc (j * a) ^ 5 ≤ (q ^ j) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ = q ^ (5 * j) := by rw [← pow_mul, mul_comm j 5]
  have hj2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ hj1.le
  have h3 : 2 * ((A : ℝ) + U * j ^ 2) + 1 + 1 ≤ Q * j ^ 2 := by
    have := le_mul_of_one_le_right (A.cast_nonneg (α := ℝ)) hj2
    simp only [Q]
    linarith
  have h4 : (0 : ℝ) ≤ 2 * ((A : ℝ) + U * j ^ 2) + 1 := by positivity
  have h5 : (2 * ((A : ℝ) + U * j ^ 2) + 1) ^ 2 + 1 ≤ (Q * j ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    linarith
  have hfin : ε * a ^ 5 * j ≤ C * Q ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < j ^ 4 by positivity)
    calc ε * a ^ 5 * j * j ^ 4 = (j * a) ^ 5 * ε := by ring
      _ ≤ q ^ (5 * j) * ε := mul_le_mul_of_nonneg_right hb hε.le
      _ ≤ C * ((2 * ((A : ℝ) + U * j ^ 2) + 1) ^ 2 + 1) := h j (by exact_mod_cast hj1.le)
      _ ≤ C * (Q * j ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h5 hC
      _ = C * Q ^ 2 * j ^ 4 := by ring
  have := (le_max_right _ _).trans_lt hj
  rw [div_lt_iff₀ (by positivity)] at this
  linarith

/-- A map of the torus homotopic to an integral shear, such as the identity or a Dehn twist,
stretches no pair of measured foliations. -/
theorem not_isPseudoAnosovMap_torus_of_homotopy
    (φ : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2) (k : ℤ)
    (H : C(unitInterval × Manifold.FlatTorus 2, Manifold.FlatTorus 2))
    (h0 : ∀ y, H (0, Manifold.FlatTorus.proj y) = Manifold.FlatTorus.proj (planeShear k y))
    (h1 : ∀ x, H (1, x) = φ x) :
    ¬ IsPseudoAnosovMap (id : Manifold.FlatTorus 2 → Manifold.FlatTorus 2) φ := by
  classical
  rintro ⟨-, c, F, hc, hφ⟩
  obtain ⟨M, hM, -, hns, hns', hnl, hnl', -, -, -⟩ :=
    exists_flatModel_stretch isPuncturedSurface_flatTorus hc hφ
  let P : EuclideanSpace ℝ (Fin 2) → Manifold.FlatTorus 2 := Manifold.FlatTorus.proj
  have hcov : IsCoveringMap P := Manifold.FlatTorus.isCoveringMap_proj
  have hker : IsDiscrete (torusProjHom.ker : Set (EuclideanSpace ℝ (Fin 2))) :=
    isDiscrete_iff_discreteTopology.2 (hcov 0).1
  have hp : IsQuotientCoveringMap P (Multiplicative torusProjHom.ker) :=
    ((Manifold.FlatTorus.isQuotientMap_proj (d := 2)).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
      (f := torusProjHom) hker).toMultiplicative
  have := hp.toContinuousConstSMul
  have : Countable (Multiplicative torusProjHom.ker) := by
    have : DiscreteTopology torusProjHom.ker := isDiscrete_iff_discreteTopology.1 hker
    have : Countable torusProjHom.ker := countable_of_Lindelof_of_discrete
    exact inferInstanceAs (Countable torusProjHom.ker)
  have hnone : ∀ q, M.point q ≠ none := fun q hq => by
    obtain ⟨s, hs, h⟩ := M.eventually_notMem_compact q hq univ isCompact_univ
    exact h (s / 2) ⟨half_pos hs, half_lt_self hs⟩ 0 (mem_univ _)
  have hδ : ∀ q, M.point q = none → ∀ m : ℤ, M.starDeck hp q ^ m = 1 → m = 0 :=
    fun q hq => absurd hq (hnone q)
  set D := M.cover hp hδ
  have hns₁ := M.cover_noSaddle hp hδ hns
  have hns₂ := M.cover_rotate_noSaddle hp hδ hns'
  have hnl₁ := M.cover_noInvariantLeaf hp hδ hnl
  have hnl₂ := M.cover_rotate_noInvariantLeaf hp hδ hnl'
  have Pi : D.IsIrreducible := ⟨hns₁, hnl₁, FlatCover.isMinimal_of_noSaddle hns₁ hnl₁, hns₂, hnl₂,
    FlatCover.isMinimal_of_noSaddle hns₂ hnl₂⟩
  obtain ⟨K, C, hK, hC, hlen⟩ := FlatCover.exists_length_bound Pi
  obtain ⟨ψ, d, hψc, hd0, hψP, hdisp⟩ := exists_lift_near_planeShear φ k H h0 h1
  -- a segment and its images
  have hne : ∃ g₀ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ ε > 0, D.IsHSeg g₀ (Icc 0 ε) := by
    obtain ⟨a, ha⟩ : ∃ a, ∀ q, D.point q ≠ some a := by
      by_contra! h
      have := D.countable_special
      refine not_countable_univ (α := ℝ) ((((countable_range D.point).preimage
        (Option.some_injective _)).preimage (f := fun t : ℝ => EuclideanSpace.single (0 : Fin 2) t)
          fun t u e => by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) e).mono
        fun t _ => ?_)
      obtain ⟨q, hq⟩ := h (EuclideanSpace.single (0 : Fin 2) t)
      exact ⟨q, hq⟩
    obtain ⟨e, he, hae⟩ := D.exists_chart a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hae)
    refine ⟨_, ε / 2, half_pos hε, FlatCover.isHSeg_comp (D.isNatural_symm he) 1 (e a)
      fun u hu => hball ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    simp [abs_of_nonneg hu.1]
    linarith [hu.2]
  obtain ⟨g₀, ε, hε, hg₀⟩ := hne
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn hg₀.continuousOn).isBounded.exists_norm_le
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.exists_norm_le
  have hc2 : 1 < c ^ 2 := one_lt_pow₀ hc two_ne_zero
  have hC0 : c ^ 2 ≠ 0 := by positivity
  set S := |((2 * k : ℤ) : ℝ)| with hS
  have hS0 : 0 ≤ S := abs_nonneg _
  have himg : ∀ n : ℕ, ∃ g : ℝ → EuclideanSpace ℝ (Fin 2),
      D.IsHSeg g (Icc 0 ((c ^ 2) ^ n * ε)) ∧ ∀ t ∈ Icc 0 ((c ^ 2) ^ n * ε),
        |g t 1| ≤ R₀ + n * d ∧ |g t 0| ≤ (R₀ + n * d) * (1 + n * S) := by
    intro n
    induction n with
    | zero =>
      exact ⟨g₀, by simpa using hg₀, fun t ht => by
        have := hR₀ _ (mem_image_of_mem g₀ (by simpa using ht))
        simpa using And.intro ((PiLp.norm_apply_le (g₀ t) 1).trans this)
          ((PiLp.norm_apply_le (g₀ t) 0).trans this)⟩
    | succ n ih =>
      obtain ⟨g, hg, hgb⟩ := ih
      have hscale : ∀ t ∈ Icc 0 ((c ^ 2) ^ (n + 1) * ε), t / c ^ 2 ∈ Icc 0 ((c ^ 2) ^ n * ε) :=
        fun t ht => ⟨div_nonneg ht.1 (by positivity), by
          rw [div_le_iff₀ (by positivity)]
          calc t ≤ (c ^ 2) ^ (n + 1) * ε := ht.2
            _ = _ := by ring⟩
      refine ⟨fun t => ψ (g (t / c ^ 2)), ?_, fun t ht => ?_⟩
      · refine IsNatural.of_comp hcov.isLocalHomeomorph ?_ ?_
        · refine (hψc.comp_continuousOn (hg.continuousOn.comp (f := fun z : ℂ => z.re / c ^ 2)
            (continuous_re.div_const _).continuousOn ?_))
          rintro _ ⟨t, ht, rfl⟩
          simpa using hscale t ht
        · have := hM _ _ hg.comp
          refine (this.mono ?_).congr fun z _ => ?_
          · rintro _ ⟨t, ht, rfl⟩
            refine ⟨_, mem_image_of_mem ofReal (hscale t ht), Complex.ext ?_ ?_⟩
            · simp only [ofReal_re, mul_div_cancel₀ _ hC0]
            · simp only [ofReal_im, zero_div]
          · exact (hψP _).symm
      · obtain ⟨h₁, h₀⟩ := hgb _ (hscale t ht)
        have := abs_apply_le_of_near_planeShear (hdisp _) h₁ h₀ hd0 (Nat.cast_nonneg n)
        rw [← hS] at this
        push_cast
        rw [show R₀ + ((n : ℝ) + 1) * d = R₀ + n * d + d by ring]
        exact this
  -- exponential against polynomial
  obtain ⟨A, hA⟩ := exists_nat_ge (max (max R₀ R₁) (max d S))
  have hA' : R₀ ≤ A ∧ R₁ ≤ A ∧ d ≤ A ∧ S ≤ A := by simpa [and_assoc] using hA
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  refine false_of_pow_le hc2 hε hC.le (A := A) (U := 6 * A * (2 + 5 * A)) fun j hj => ?_
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨g, hg, hgb⟩ := himg (5 * j)
  obtain ⟨B, hBcard, hB⟩ := exists_finset_lattice (A + 6 * A * (2 + 5 * A) * j ^ 2)
  have hu : R₀ + (5 * j : ℕ) * d ≤ 6 * A * j := by
    push_cast
    have := mul_le_mul_of_nonneg_left hA'.2.2.1 (by positivity : (0 : ℝ) ≤ 5 * j)
    linarith [hA'.1, le_mul_of_one_le_right hA0 hj1]
  have hw : 2 + (5 * j : ℕ) * S ≤ (2 + 5 * A) * j := by
    push_cast
    have := mul_le_mul_of_nonneg_left hA'.2.2.2 (by positivity : (0 : ℝ) ≤ 5 * j)
    linarith
  have hL := hlen g _ B hg fun t ht γ hγ => hB γ <| by
    have h1 : ‖Multiplicative.toAdd γ +ᵥ g t‖ ≤ R₁ := hR₁ _ hγ
    rw [AddSubgroup.vadd_def, vadd_eq_add] at h1
    obtain ⟨h₁, h₀⟩ := hgb t ht
    have hnorm : ‖g t‖ ≤ |g t 0| + |g t 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
      simp only [Real.norm_eq_abs]
      linarith [mul_nonneg (abs_nonneg (g t 0)) (abs_nonneg (g t 1)),
        show (|g t 0| + |g t 1|) ^ 2 = |g t 0| ^ 2 + |g t 1| ^ 2 + 2 * (|g t 0| * |g t 1|) by ring]
    have hu0 : 0 ≤ R₀ + (5 * j : ℕ) * d := (abs_nonneg _).trans h₁
    have h3 : ‖g t‖ ≤ 6 * A * (2 + 5 * A) * j ^ 2 :=
      calc ‖g t‖ ≤ (R₀ + (5 * j : ℕ) * d) * (2 + (5 * j : ℕ) * S) := by linarith
        _ ≤ (6 * A * j) * ((2 + 5 * A) * j) := mul_le_mul hu hw (by positivity) (by positivity)
        _ = _ := by ring
    push_cast
    have := norm_le_add_norm_add
      ((Multiplicative.toAdd γ : torusProjHom.ker) : EuclideanSpace ℝ (Fin 2)) (g t)
    linarith [hA'.2.1]
  refine hL.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have : (B.card : ℝ) ≤ (2 * (A + 6 * A * (2 + 5 * A) * j ^ 2) + 1) ^ 2 := by exact_mod_cast hBcard
  push_cast
  linarith

end

end Surface
