/-
Tubes with tunnels in oriented three-manifolds in normal form.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.TunnelFilling.CollarGerms
import Canon.Lemmas.Manifold3.TunnelFilling.Squeeze
import Canon.Lemmas.Manifold3.TunnelFilling.TubeMove

/-!
# Normal form of a tube with tunnels

In an oriented three-manifold, a closed tube of a knot with tunnels is re-parametrised so that
near the ends of the tunnels the collar coordinates of the tube are the coordinates of the
tunnels, up to a translation by one of a fixed list of points of the torus.

## Main results

* `Manifold3.TunnelFilling.exists_normal`: the normal form.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold3.TunnelFilling

/-- The standard orientation of Euclidean three-space. -/
abbrev oE : Manifold.Orientation (𝓡 3) E3 := Manifold.Orientation.euclidean 3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

/-- The charts `φ` are charts of tunnels for the set `S`: they are diffeomorphisms of space onto
disjoint open sets, and `S` is `1 ≤ |z|` in each of them. -/
def IsTunnelCharts {t : ℕ} (S : Set M) (φ : Fin t → E3 → M) : Prop :=
  (∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ i) ∧ Injective (φ i)) ∧
    Pairwise (fun i j => Disjoint (range (φ i)) (range (φ j))) ∧
    ∀ i, φ i ⁻¹' S = {q | 1 ≤ |q 2|}

/-- The coordinates at the upper end `(0, 0, 1)` of a tunnel, for `b = true`, or at its lower end
`(0, 0, -1)`; in both, the third coordinate is nonnegative on the side of the tube. -/
def endMap (b : Bool) (u : E3) : E3 :=
  if b then WithLp.toLp 2 ![u 0, u 1, u 2 + 1] else WithLp.toLp 2 ![u 0, -u 1, -u 2 - 1]

/-- The end coordinates are smooth. -/
theorem contDiff_endMap (b : Bool) : ContDiff ℝ ∞ (endMap b) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  rw [contDiff_piLp]
  intro i
  cases b <;> fin_cases i <;> simp only [endMap, Bool.false_eq_true, if_false, if_true]
  exacts [hc 0, (hc 1).neg, (hc 2).neg.sub contDiff_const, hc 0, hc 1, (hc 2).add contDiff_const]

/-- Near the ends, the tube side of a tunnel is the side of nonnegative third coordinate. -/
theorem one_le_abs_endMap_iff (b : Bool) {u : E3} (hu : |u 2| < 1) :
    1 ≤ |endMap b u 2| ↔ 0 ≤ u 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  cases b
  · have : endMap false u 2 = -(u 2 + 1) := by simp [endMap]; ring
    rw [this, abs_neg, abs_of_pos (by linarith)]
    constructor <;> intro <;> linarith
  · have : endMap true u 2 = u 2 + 1 := by simp [endMap]
    rw [this, abs_of_pos (by linarith)]
    constructor <;> intro <;> linarith

/-- The differential of the end coordinates has determinant one. -/
theorem det_fderiv_endMap (b : Bool) (u : E3) : (fderiv ℝ (endMap b) u).det = 1 := by
  set A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal (if b then ![1, 1, 1] else ![1, -1, -1])
  have h : endMap b = fun v => Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A v + endMap b 0 := by
    funext v
    cases b <;> ext i <;> fin_cases i <;>
      simp [endMap, A, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal] <;> ring
  rw [h, fderiv_add_const, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  cases b <;> simp [A, Fin.prod_univ_three]

/-- A self-map of space preserves the standard orientation at a point exactly when its Jacobian
determinant there is positive. -/
theorem preservesAt_euclidean_iff {f : E3 → E3} {x : E3} :
    oE.PreservesAt oE f x ↔ 0 < (fderiv ℝ f x).det := by
  have key : ∀ (w : _root_.Orientation ℝ E3 (Fin (Module.finrank ℝ E3))) (L : E3 →L[ℝ] E3),
      Manifold.CarriesOrientation w w L ↔ 0 < L.det := fun w L => by
    rw [Manifold.carriesOrientation_iff_sign_det w, if_pos rfl, one_mul, ContinuousLinearMap.det]
    exact ⟨fun h => sign_eq_one_iff.1 h.symm, fun h => (sign_pos h).symm⟩
  rw [Manifold.Orientation.preservesAt_iff_carriesOrientation, mfderiv_eq_fderiv]
  exact key _ _

variable {K : Knot.Link (𝓡 3) M 1}

/-- A point given by a tube lies in its closed tube exactly when its disc coordinate has length
at most one. -/
theorem apply_mem_closedTube_iff (T : Knot.Tube K) (p : ℝ × ℂ) :
    T 0 p ∈ T.closedTube ↔ ‖p.2‖ ≤ 1 := by
  simp only [Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
    mem_closedBall_zero_iff]
  constructor
  · rintro ⟨i, ⟨s, w⟩, hw, h⟩
    rw [← (T.injective (s := s) (w := w) (t := p.1) (w' := p.2) h).2.1]
    exact hw
  · exact fun h => ⟨0, p, h, rfl⟩

/-- The point with given collar coordinates lies in the closed tube exactly when the third
coordinate is nonnegative. -/
theorem collar_mem_closedTube_iff (T : Knot.Tube K) (q : E3) :
    T 0 (collarPoint q) ∈ T.closedTube ↔ 0 ≤ q 2 := by
  rw [apply_mem_closedTube_iff, norm_collarPoint_snd_le_one_iff]

/-- The collar coordinates of a tube, as a map of space, are smooth. -/
theorem contMDiff_collar (T : Knot.Tube K) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun q => T 0 (collarPoint q) :=
  ContMDiff.comp (g := T 0) (f := collarPoint) (T.contMDiff_self 0) contDiff_collarPoint.contMDiff

/-- The collar coordinates of a tube have bijective differential. -/
theorem bijective_mfderiv_collar (T : Knot.Tube K) (q : E3) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (fun q => T 0 (collarPoint q)) q) := by
  have hd := contDiff_collarPoint.differentiable (by simp)
  change Bijective (mfderiv (𝓡 3) (𝓡 3) (T 0 ∘ collarPoint) q)
  rw [mfderiv_comp q (((T.contMDiff_self 0).mdifferentiable (by simp)) _)
    (hd q).mdifferentiableAt, mfderiv_eq_fderiv]
  exact (T.mfderiv_self_bijective 0 _).comp (bijective_fderiv_collarPoint q)

variable [IsManifold (𝓡 3) ∞ M]

/-- The collar coordinates of a tube are a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar (T : Knot.Tube K) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun q => T 0 (collarPoint q) := fun q =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => (contMDiff_collar T) y) (bijective_mfderiv_collar T q)

/-- The mirror `(x, y, z) ↦ (x, -y, z)`. -/
def mirror : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => WithLp.toLp 2 ![q 0, -q 1, q 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp
      invFun := fun q => WithLp.toLp 2 ![q 0, -q 1, q 2]
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp }

/-- The value of the mirror. -/
theorem mirror_apply (q : E3) : mirror q = WithLp.toLp 2 ![q 0, -q 1, q 2] := rfl

/-- The mirror reverses orientation. -/
theorem det_mirror : (mirror : E3 →L[ℝ] E3).det = -1 := by
  have h : (mirror : E3 →L[ℝ] E3) =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal ![1, -1, 1]) := by
    ext v i
    fin_cases i <;> simp [mirror_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  rw [h]
  simp [ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Fin.prod_univ_three]

/-- The mirror preserves the tunnel model and its piece. -/
theorem mirror_mem_tunnelPiece_iff (q : E3) : mirror q ∈ tunnelPiece ↔ q ∈ tunnelPiece := by
  simp [tunnelPiece, tunnelModel, mirror_apply]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Charts of tunnels composed with mirrors are charts of tunnels with the same tunnels. -/
theorem IsTunnelCharts.mirror {t : ℕ} {S : Set M} {φ : Fin t → E3 → M}
    (h : IsTunnelCharts S φ) (A : Fin t → Prop) [DecidablePred A] :
    IsTunnelCharts S (fun i => if A i then φ i ∘ TunnelFilling.mirror else φ i) ∧
      ∀ i, (if A i then φ i ∘ TunnelFilling.mirror else φ i) '' tunnelPiece =
        φ i '' tunnelPiece := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩, fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨fun x => (TunnelFilling.mirror.toDiffeomorph.isLocalDiffeomorph x).comp (𝓡 3) M
        ((h1 i).1 _), (h1 i).2.comp TunnelFilling.mirror.injective⟩
    · exact h1 i
  · refine (h2 hij).mono ?_ ?_ <;> dsimp only <;> split_ifs <;>
      first | exact le_rfl | exact range_comp_subset_range _ _
  · dsimp only
    split_ifs
    · rw [preimage_comp, h3 i]
      ext q
      simp [mirror_apply]
    · exact h3 i
  · split_ifs
    · rw [image_comp]
      congr 1
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (mirror_mem_tunnelPiece_iff p).2 hp
      · exact fun hq => ⟨TunnelFilling.mirror q, (mirror_mem_tunnelPiece_iff q).2 hq, by
          ext i; fin_cases i <;> simp [mirror_apply]⟩
    · rfl

/-- The standard points of the torus at which tunnels end. -/
def endPoint {t : ℕ} (k : Fin t × Bool) : E3 :=
  WithLp.toLp 2 ![(2 * (k.1 : ℝ) + if k.2 then 1 else 0) / (2 * t + 1), 0, 0]

/-- The standard end points are pairwise not congruent. -/
theorem pairwise_endPoint (t : ℕ) :
    Pairwise fun j k : Fin t × Bool => wrap (endPoint j - endPoint k) ≠ 0 := by
  intro j k hjk h
  obtain ⟨m, n, hmn⟩ := wrap_eq_zero_iff.1 h
  have h0 : endPoint j 0 - endPoint k 0 = 2 * Real.pi * m := by
    simpa using congrArg (· 0) hmn
  have hbound : ∀ l : Fin t × Bool, 0 ≤ endPoint l 0 ∧ endPoint l 0 < 1 := by
    rintro ⟨i, b⟩
    have hi : (i : ℝ) + 1 ≤ t := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    simp only [endPoint, Matrix.cons_val_zero]
    rw [le_div_iff₀ (by positivity), div_lt_one (by positivity)]
    split_ifs <;> constructor <;> linarith
  obtain ⟨hj0, hj1⟩ := hbound j
  obtain ⟨hk0, hk1⟩ := hbound k
  have hπ := Real.pi_gt_three
  have hm : m = 0 := by
    by_contra hm
    have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h' : 2 * Real.pi * |(m : ℝ)| < 1 := by
      rw [← abs_of_pos (show 0 < 2 * Real.pi by positivity), ← abs_mul, ← h0, abs_lt]
      constructor <;> linarith
    nlinarith
  rw [hm, Int.cast_zero, mul_zero, sub_eq_zero] at h0
  simp only [endPoint, Matrix.cons_val_zero] at h0
  rw [div_left_inj' (by positivity)] at h0
  obtain ⟨i, b⟩ := j
  obtain ⟨i', b'⟩ := k
  cases b <;> cases b' <;> simp at h0 hjk
  · exact hjk (Fin.ext (by exact_mod_cast h0))
  · have : (2 * i.val : ℕ) = 2 * i'.val + 1 := by exact_mod_cast h0
    omega
  · have : (2 * i.val + 1 : ℕ) = 2 * i'.val := by exact_mod_cast h0
    omega
  · exact hjk (Fin.ext (by exact_mod_cast h0))

/-- The tube `T` and the charts `φ` are in normal form: near each end of a tunnel, collar
coordinates about the standard point are the end coordinates of the tunnel. -/
def IsNormal {t : ℕ} (T : Knot.Tube K) (φ : Fin t → E3 → M) : Prop :=
  ∀ k : Fin t × Bool,
    ∀ᶠ u in 𝓝 0, T 0 (collarPoint (endPoint k + u)) = φ k.1 (endMap k.2 u)

/-- The end of a tunnel in collar coordinates. -/
theorem exists_lift {t : ℕ} (T : Knot.Tube K) {φ : Fin t → E3 → M}
    (hφ : IsTunnelCharts T.closedTube φ) (k : Fin t × Bool) :
    ∃ ψ : E3 → E3, (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ ψ x) ∧ ψ 0 2 = 0 ∧
      (∀ᶠ x in 𝓝 0, x 2 = 0 → ψ x 2 = 0) ∧ (∀ᶠ x in 𝓝 0, 0 ≤ x 2 → 0 ≤ ψ x 2) ∧
      ∀ᶠ x in 𝓝 0, T 0 (collarPoint (ψ x)) = φ k.1 (endMap k.2 x) := by
  obtain ⟨i, b⟩ := k
  obtain ⟨hφ1, -, hφ3⟩ := hφ
  set f : E3 → M := fun x => φ i (endMap b x)
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    ContMDiff.comp (g := φ i) (f := endMap b) (hφ1 i).1.contMDiff (contDiff_endMap b).contMDiff
  have hside : ∀ x : E3, |x 2| < 1 → (f x ∈ T.closedTube ↔ 0 ≤ x 2) := fun x hx => by
    rw [← one_le_abs_endMap_iff b hx]
    exact Set.ext_iff.1 (hφ3 i) (endMap b x)
  have h0 : f 0 ∈ T.closedTube := (hside 0 (by simp)).2 (by simp)
  simp only [Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
    mem_closedBall_zero_iff] at h0
  obtain ⟨j, p, hp, hpf⟩ := h0
  obtain rfl : j = 0 := Subsingleton.elim _ _
  -- points of the plane with small negative height are outside the closed tube
  have hlow : Tendsto (fun s : ℝ => -s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (𝓝[>] 0) (𝓝 (0 : E3)) :=
    ((continuous_id.neg.smul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hp1 : ‖p.2‖ = 1 := by
    refine le_antisymm hp (not_lt.1 fun hlt => ?_)
    have hnhds : T 0 '' {x | ‖x.2‖ < 1} ∈ 𝓝 (f 0) :=
      hpf ▸ (T.isOpenMap 0 _ (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
        (mem_image_of_mem _ hlt)
    obtain ⟨s, hs, hs0, hs1⟩ := ((hlow.eventually (hf.continuous.continuousAt.tendsto.eventually
      hnhds)).and (eventually_mem_nhdsWithin.and
        ((eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds))).exists
    obtain ⟨x, hx, hxf⟩ := hs
    have h1 := (hside _ (by simp [abs_lt]; constructor <;> linarith [mem_Ioi.1 hs0])).1
      (hxf ▸ (apply_mem_closedTube_iff T x).2 (le_of_lt hx))
    simp at h1
    linarith [mem_Ioi.1 hs0]
  have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (by rw [hp1]; exact one_pos)
  set q₀ := collarLift p
  have hq₀ : collarPoint q₀ = p := collarPoint_collarLift hp0
  have hq₀2 : q₀ 2 = 0 := by simp [q₀, collarLift, hp1]
  have hloc := isLocalDiffeomorph_collar T q₀
  have hfx : f 0 = T 0 (collarPoint q₀) := by rw [hq₀, hpf]
  set G := hloc.localInverse
  have hG0 : f 0 ∈ G.source := hfx ▸ hloc.localInverse_mem_source
  refine ⟨fun x => G (f x), ?_, ?_, ?_⟩
  · filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hG0)]
      with x hx
    exact ((G.contMDiffOn_toFun.contMDiffAt (G.open_source.mem_nhds hx)).comp x (hf x)).contDiffAt
  · show G (f 0) 2 = 0
    rw [hfx]
    have h := hloc.localInverse_left_inv hloc.localInverse_mem_target
    rw [h]
    exact hq₀2
  have hT : ∀ᶠ x in 𝓝 0, T 0 (collarPoint (G (f x))) = f x := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hG0)]
      with x hx
    exact hloc.localInverse_right_inv hx
  have hiff : ∀ᶠ x in 𝓝 0, (0 ≤ G (f x) 2 ↔ 0 ≤ x 2) := by
    have hsmall : ∀ᶠ x : E3 in 𝓝 0, |x 2| < 1 :=
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
        continuous_const).mem_nhds (by simp)
    filter_upwards [hT, hsmall] with x hx hx'
    rw [← collar_mem_closedTube_iff T, hx, hside x hx']
  refine ⟨?_, hiff.mono fun x hx h => hx.2 h, hT⟩
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 hiff
  filter_upwards [hUo.mem_nhds hU0,
    hf.continuous.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hG0)] with x hx hxs h2
  refine le_antisymm (not_lt.1 fun hpos => ?_) ((hU x hx).2 h2.ge)
  have hc : ContinuousAt (fun y => G (f y) 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
      ((G.contMDiffOn_toFun.contMDiffAt (G.open_source.mem_nhds hxs)).continuousAt.comp
        hf.continuous.continuousAt)
  have htend : Tendsto (fun s : ℝ => x + -s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (𝓝[>] 0) (𝓝 x) := by
    simpa using hlow.const_add x
  have hxU : ∀ᶠ y in 𝓝 x, y ∈ U := hUo.mem_nhds hx
  obtain ⟨s, ⟨hsU, hs⟩, hs0⟩ := ((htend.eventually (hxU.and
    (hc.eventually (eventually_gt_nhds hpos)))).and self_mem_nhdsWithin).exists
  have := (hU _ hsU).1 hs.le
  simp [h2] at this
  exact absurd hs0 (not_lt.2 this)

/-- The lift of the end of a tunnel is positively oriented if the collar and the tunnel are. -/
theorem det_pos_of_lift (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube K)
    (hT : oE.Preserves o fun q => T 0 (collarPoint q)) {φ : E3 → M}
    (hφd : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hφ : oE.Preserves o φ) (b : Bool) {ψ : E3 → E3}
    (hψ : ContDiffAt ℝ ∞ ψ 0)
    (hψe : ∀ᶠ x in 𝓝 0, T 0 (collarPoint (ψ x)) = φ (endMap b x)) :
    0 < (fderiv ℝ ψ 0).det := by
  set C : E3 → M := fun q => T 0 (collarPoint q)
  have hCd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) C x :=
    (contMDiff_collar T).mdifferentiable (by simp)
  have hed : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) (endMap b) x :=
    (contDiff_endMap b).contMDiff.mdifferentiable (by simp)
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ 0 := hψ.contMDiffAt.mdifferentiableAt (by simp)
  have hright : oE.PreservesAt o (φ ∘ endMap b) 0 :=
    (hφ _).comp (preservesAt_euclidean_iff.2 (by rw [det_fderiv_endMap]; exact one_pos))
      ((hφd.mdifferentiable (by simp)) _) (hed 0)
  have hbij : Bijective (mfderiv (𝓡 3) (𝓡 3) ψ 0) := by
    obtain ⟨A, hA, -⟩ := hright
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) ψ 0) := by
      intro u v huv
      apply A.injective
      rw [hA, hA]
      have he : mfderiv (𝓡 3) (𝓡 3) (C ∘ ψ) 0 = mfderiv (𝓡 3) (𝓡 3) (φ ∘ endMap b) 0 :=
        Filter.EventuallyEq.mfderiv_eq hψe
      rw [mfderiv_comp 0 (hCd _) hψd] at he
      rw [← he]
      exact congrArg (mfderiv (𝓡 3) (𝓡 3) C (ψ 0)) huv
    rw [mfderiv_eq_fderiv] at hinj ⊢
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ ψ 0).toLinearMap)).1 hinj⟩
  rcases Manifold.Orientation.preservesAt_or_neg oE oE hbij with h | h
  · exact preservesAt_euclidean_iff.1 h
  · exfalso
    have h1 : oE.PreservesAt (-o) (C ∘ ψ) 0 :=
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hT (ψ 0))).comp h (hCd _) hψd
    exact hright.not_neg (h1.congr_of_eventuallyEq hψe)

/-- **Normal form.**  In an oriented manifold a closed tube with tunnels has, after a
re-parametrisation of the tube and the tunnels, the normal form. -/
theorem exists_normal {t : ℕ} (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube K)
    {φ : Fin t → E3 → M} (hφ : IsTunnelCharts T.closedTube φ) :
    ∃ (T' : Knot.Tube K) (φ' : Fin t → E3 → M), T'.closedTube = T.closedTube ∧
      IsTunnelCharts T.closedTube φ' ∧ (∀ i, φ' i '' tunnelPiece = φ i '' tunnelPiece) ∧
      IsNormal T' φ' := by
  classical
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 3) M,
      oE.Preserves o' fun q => T 0 (collarPoint q) := by
    have hpre : ∀ o' : Manifold.Orientation (𝓡 3) M,
        oE.PreservesAt o' (fun q => T 0 (collarPoint q)) 0 →
          oE.Preserves o' fun q => T 0 (collarPoint q) := fun o' h x =>
      Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
        (fun y _ => ((contMDiff_collar T).of_le (by simp)).contMDiffAt)
        (fun y _ => bijective_mfderiv_collar T y) (mem_univ _) h (mem_univ x)
    rcases Manifold.Orientation.preservesAt_or_neg oE o (bijective_mfderiv_collar T 0) with h | h
    · exact ⟨o, hpre o h⟩
    · exact ⟨-o, hpre (-o) h⟩
  set A : Fin t → Prop := fun i => ¬oE.Preserves o' (φ i)
  obtain ⟨hφ', himage⟩ := hφ.mirror A
  set φ' : Fin t → E3 → M := fun i => if A i then φ i ∘ mirror else φ i
  have hpos : ∀ i, oE.Preserves o' (φ' i) := fun i => by
    have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) (φ i) x :=
      (hφ.1 i).1.contMDiff.mdifferentiable (by simp)
    have hb : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) (φ i) x) := fun x =>
      ((hφ.1 i).1 x).mfderivToContinuousLinearEquiv (by simp) |>.bijective
    by_cases hA : A i
    · have hneg : ∀ x, oE.PreservesAt (-o') (φ i) x := fun x => by
        rcases Manifold.Orientation.preservesAt_or_neg oE o' (hb x) with h | h
        · exact absurd (fun y => Manifold.Orientation.PreservesAt.of_isPreconnected
            isPreconnected_univ (fun z _ => ((hφ.1 i).1.contMDiff.of_le (by simp)).contMDiffAt)
            (fun z _ => hb z) (mem_univ x) h (mem_univ y)) hA
        · exact h
      intro x
      show oE.PreservesAt o' (if A i then φ i ∘ mirror else φ i) x
      rw [if_pos hA]
      have hm : oE.PreservesAt (-oE) mirror x := by
        rcases Manifold.Orientation.preservesAt_or_neg oE oE (f := mirror) (x := x)
          (by rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]; exact mirror.bijective)
          with h | h
        · have := preservesAt_euclidean_iff.1 h
          rw [ContinuousLinearEquiv.fderiv, det_mirror] at this
          norm_num at this
        · exact h
      have h := (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hneg (mirror x))).comp hm
        (hd _) mirror.differentiableAt.mdifferentiableAt
      rwa [Manifold.Orientation.neg_neg] at h
    · show oE.Preserves o' (if A i then φ i ∘ mirror else φ i)
      rw [if_neg hA]
      exact not_not.1 hA
  choose ψ hψ hψ0 hplane hside hψe using exists_lift T hφ'
  set e := (Fintype.equivFin (Fin t × Bool)).symm
  have hψψ : Pairwise fun j k : Fin t × Bool => wrap (ψ j 0 - ψ k 0) ≠ 0 := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ hne h
    obtain ⟨m, n, hmn⟩ := wrap_eq_zero_iff.1 h
    have h1 : φ' i (endMap b 0) = φ' i' (endMap b' 0) := by
      rw [← (hψe (i, b)).self_of_nhds, ← (hψe (i', b')).self_of_nhds,
        eq_add_of_sub_eq hmn, add_comm (latticeVec m n), collarPoint_add_latticeVec]
      have := T.apply_add_int_mul 0 (collarPoint (ψ (i', b') 0)).1 m
        (collarPoint (ψ (i', b') 0)).2
      rw [← this]
      congr 1
      refine Prod.ext ?_ ?_ <;> simp [mul_comm]
    rcases eq_or_ne i i' with rfl | hii
    · have h2 := congrArg (· 2) ((hφ'.1 i).2 h1)
      cases b <;> cases b' <;> simp [endMap] at h2 hne
      all_goals linarith
    · exact Set.disjoint_left.1 (hφ'.2.1 hii) (mem_range_self (endMap b 0))
        (by rw [h1]; exact mem_range_self _)
  obtain ⟨D, hD, hDψ⟩ := exists_isCollarMove_forall_germ (fun j => ψ (e j))
    (fun j => endPoint (e j)) (fun j => hψ _) (fun j => hψ0 _) (fun j => hplane _)
    (fun j => hside _)
    (fun j => det_pos_of_lift o' T ho' (hφ'.1 _).1.contMDiff (hpos _) _ (hψ _).self_of_nhds
      (hψe _))
    (fun j k hjk => hψψ (e.injective.ne hjk)) (fun j => by simp [endPoint])
    (fun j k hjk => pairwise_endPoint t (e.injective.ne hjk))
  obtain ⟨E, hE, l, -⟩ := hD.exists_symm
  obtain ⟨T', hT', -, hT'c⟩ := exists_tube_move T hE
  refine ⟨T', φ', hT', hφ', himage, fun k => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective k
  filter_upwards [hDψ j, hψe (e j)] with u hu hu'
  rw [hT'c, ← hu, l, hu']

end Manifold3.TunnelFilling
