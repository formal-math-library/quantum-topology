import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.OuterParts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute
import Canon.Other.Proofs.Lemmas.Topology.LoopsOfComponents
import Canon.Other.Proofs.Lemmas.Topology.Plane.CrosscutHalves

/-!
# A half disc of the sheet lowers a frame

A half disc of a sheet beside a disc of a frame, with its straight side an arc in the disc and its
round side in the edge off the sutures, compresses the disc into two: the strip of the disc between
the arc and a near copy of it goes, and the half disc and its copy take its place. If on each side
of the arc the disc reaches a core or crosses the sutures twice, the new frame is lower in the
leading entries.

## Main definitions

* `Canon.Sutured.Frame.IsHalfDisc`

## Main results

* `Canon.Sutured.Frame.IsReroute.exists_leadingLT`
* `Canon.Sutured.Frame.IsHalfDisc.exists_of_eventuallyEq`
* `Canon.Sutured.Frame.IsHalfDisc.exists_sides`
* `Canon.Sutured.Frame.IsHalfDisc.exists_leadingLT`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- `f` is a half disc of the sheet of `φ` on the side `0 ≤ s * Im disc` of the disc `D`: off the
cores and the sutures, with the upper half circle in the disc, the lower one in the edge and
nothing else in discs or the edge, transversal to the disc and open in the sheet on that side. -/
structure Frame.IsHalfDisc (F : Frame O P) (φ : N → ℂ) (D : Set N) (s : ℝ) (f : ℂ → N) : Prop where
  mem_discs : D ∈ F.discs
  sign_eq : s = 1 ∨ s = -1
  isDiscMap : IsDiscMap f
  subset_sheet : f '' closedBall 0 1 ⊆ P.sheet φ
  inter_discSet : f '' closedBall 0 1 ∩ discSet P F.core F.disc =
    f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  arc_subset : f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ D
  inter_edge : f '' closedBall 0 1 ∩ P.edge = f '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0}
  core_neg : ∀ x ∈ f '' closedBall 0 1, ∀ i, F.core i x < 0
  off_sutures : Disjoint (f '' closedBall 0 1) P.sutures
  transverse : ∀ x ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun y => ((φ y).im, (F.disc y).im)) x)
  transverse_edge : ∀ x ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, (F.disc y).im)) x)
  eventually_mem : ∀ x ∈ f '' closedBall 0 1, x ∉ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} →
    ∀ᶠ y in 𝓝 x, y ∈ P.sheet φ → y ∈ f '' closedBall 0 1
  eventually_mem_arc : ∀ x ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, ∀ᶠ y in 𝓝 x,
    y ∈ P.sheet φ → (y ∈ f '' closedBall 0 1 ↔ 0 ≤ s * (F.disc y).im)

namespace Frame

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {F : Frame O P} {φ : N → ℂ} {D : Set N} {s : ℝ} {f : ℂ → N}

/-- A rerouting into two parts or more gives a frame that is lower in the leading entries. -/
theorem IsReroute.exists_leadingLT {b : N → ℝ} {B G X : Set N} (h : F.IsReroute b s D B G X)
    (hsplit : ¬ IsPreconnected (B ∪ G)) :
    ∃ F' : Frame O P,
      (∃ e : Fin F'.card ≃ Fin F.card, ∀ i, F'.core i = F.core (e i) ∧
        F'.label i = F.label (e i)) ∧
      LeadingLT O F'.leading F.leading := by
  obtain ⟨σ, -⟩ := h.exists_smoothed isOpen_univ (subset_univ G)
  refine ⟨σ.frame h, ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  have hlab : (Finset.univ.val.map (σ.frame h).label) = Finset.univ.val.map F.label := rfl
  rw [leading, leading, hlab]
  rcases σ.lt_or_single h with hc | ⟨hc, ht⟩ | h1
  · exact .right _ (.left _ _ hc)
  · rw [hc]
    exact .right _ (.right _ (.left _ _ ht))
  · obtain ⟨x, -, hx⟩ : B ∪ G ∈ connectedComponentIn (B ∪ G) '' (B ∪ G) := h1 ▸ rfl
    exact absurd (hx ▸ isPreconnected_connectedComponentIn) hsplit

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A differential followed by a surjective one is surjective. -/
private theorem surjective_mfderiv_post {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {G : N → V} {R : V → V'} {x : N}
    (L : V →L[ℝ] V') (hR : HasFDerivAt R L (G x)) (hL : Surjective L)
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V') (fun y => R (G y)) x) := by
  rw [show (fun y => R (G y)) = R ∘ G from rfl,
    (hR.hasMFDerivAt.comp x hG.hasMFDerivAt).mfderiv]
  exact hL.comp hs

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The differential of a pair. -/
private theorem mfderiv_pair_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : N → ℝ} {g : N → V} {x : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g x) {w : TangentSpace (𝓡 3) x} {c : ℝ} {v : V}
    (hw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w = c) (hw' : mfderiv (𝓡 3) 𝓘(ℝ, V) g x w = v) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (f y, g y)) x w = (c, v) := by
  have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (f y, g y)) x
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x).prod (mfderiv (𝓡 3) 𝓘(ℝ, V) g x)) :=
    ⟨hf.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  rw [hd.mfderiv]
  exact Prod.ext hw hw'

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A point of the circle right of the imaginary axis on the real axis is one. -/
private theorem eq_one_of_re_nonneg {z : ℂ} (h1 : ‖z‖ = 1) (hre : 0 ≤ z.re) (him : z.im = 0) :
    z = 1 := by
  refine Complex.ext ?_ (by simpa using him)
  have := (Complex.abs_re_eq_norm.2 him).trans h1
  rw [abs_of_nonneg hre] at this
  simpa using this

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- An embedding of a compact set takes its convex parts to contractible sets. -/
private theorem contractibleSpace_image_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → N} {C T : Set E} (hC : IsCompact C) (hg : ContinuousOn g C)
    (hi : InjOn g C) (hT : T ⊆ C) (hconv : Convex ℝ T) (hne : T.Nonempty) :
    ContractibleSpace (g '' T) := by
  have := hconv.contractibleSpace hne
  have := isCompact_iff_compactSpace.1 hC
  have he := ((continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding
    (injOn_iff_injective.1 hi)).isEmbedding.comp (IsEmbedding.inclusion hT)
  exact (he.toHomeomorph.trans (Homeomorph.setCongr (by
    ext y; simp [Set.inclusion]))).symm.toHomotopyEquiv.contractibleSpace

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
/-- Where two closed sets separate a set, a connected side is a component. -/
private theorem connectedComponentIn_eq_inter {U A C : Set N} (hA : IsClosed A) (hC : IsClosed C)
    (hU : U ⊆ A ∪ C) (hd : U ∩ (A ∩ C) = ∅) (hp : IsPreconnected (U ∩ A)) {x : N}
    (hx : x ∈ U ∩ A) : connectedComponentIn U x = U ∩ A := by
  refine Subset.antisymm (subset_inter (connectedComponentIn_subset _ _) ?_)
    (hp.subset_connectedComponentIn hx inter_subset_left)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    A C hA hC ((connectedComponentIn_subset _ _).trans hU)
      (subset_eq_empty (inter_subset_inter_left _ (connectedComponentIn_subset _ _)) hd))
        |>.resolve_right fun hsub => hd.subset ⟨hx.1, hx.2, hsub (mem_connectedComponentIn hx.1)⟩

/-- The upper half circle over the real axis. -/
private def upperPoint (t : ℝ) : ℂ :=
  ((1 - 2 * t : ℝ) : ℂ) + (Real.sqrt (1 - (1 - 2 * t) ^ 2) : ℂ) * Complex.I

private theorem upperPoint_spec :
    ContinuousOn upperPoint (Icc 0 1) ∧ InjOn upperPoint (Icc 0 1) ∧
      upperPoint '' Icc 0 1 = {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (upperPoint t).im := by
  refine ⟨Continuous.continuousOn (by unfold upperPoint; fun_prop), fun a _ a' _ he => ?_, ?_,
    fun t ht => ?_⟩
  · have := congrArg Complex.re he
    simpa [upperPoint] using this
  · ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      refine ⟨?_, by simp [upperPoint, Real.sqrt_nonneg]⟩
      rw [Complex.norm_def, Real.sqrt_eq_one]
      simp [upperPoint, Complex.normSq_apply, Real.mul_self_sqrt (sub_nonneg.2 h)]
      ring
    · rintro ⟨hw, him⟩
      have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw.le)
      have h1 : w.re * w.re + w.im * w.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
      refine ⟨(1 - w.re) / 2, ⟨by linarith, by linarith⟩, Complex.ext ?_ ?_⟩
      · simp [upperPoint]; ring
      · have : 1 - (1 - 2 * ((1 - w.re) / 2)) ^ 2 = w.im ^ 2 := by nlinarith
        simp only [upperPoint, this, Real.sqrt_sq him]
        simp
  · have : 0 < 1 - (1 - 2 * t) ^ 2 := by nlinarith [ht.1, ht.2]
    simpa [upperPoint] using Real.sqrt_pos.2 this

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Right of the imaginary axis the argument has the sign of the imaginary part. -/
private theorem arg_sign_iff {z : ℂ} (hz : 0 < z.re) (hs : s = 1 ∨ s = -1) :
    (0 ≤ s * Complex.arg z ↔ 0 ≤ s * z.im) ∧ (s * Complex.arg z = 0 ↔ z.im = 0) := by
  have h0 : Complex.arg z = 0 ↔ z.im = 0 := by
    simp [Complex.arg_eq_zero_iff, hz.le]
  refine ⟨?_, by rcases hs with rfl | rfl <;> simp [h0]⟩
  rcases hs with rfl | rfl
  · simp [Complex.arg_nonneg_iff]
  · rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, le_iff_lt_or_eq, h0,
      Complex.arg_neg_iff, ← le_iff_lt_or_eq]

/-- A short flow off the half disc, for `Im φ`, along which the discs are the arc. -/
private structure IsCollar (F : Frame O P) (φ : N → ℂ) (D : Set N) (f : ℂ → N) (s : ℝ)
    (Φ : ℝ → N → N) (q : N → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  continuous : Continuous fun p : ℝ × N => Φ p.1 p.2
  flow_zero : ∀ x, Φ 0 x = x
  flow_add : ∀ r t x, Φ (r + t) x = Φ r (Φ t x)
  continuous_level : Continuous q
  continuous_sheet : Continuous φ
  eventually_level : ∀ x ∈ discSet P F.core F.disc,
    ∀ᶠ y in 𝓝 x, q y = s * Complex.arg (F.disc y)
  mem_side : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c), Φ t x ∈ P.side
  value : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c), (φ (Φ t x)).im = t
  core_neg : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c), ∀ i, F.core i (Φ t x) < 0
  off_sutures : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c), Φ t x ∉ P.sutures
  height_eq_zero : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c),
    P.height (Φ t x) = 0 ↔ P.height x = 0
  level_nonneg : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c), 0 ≤ q (Φ t x)
  level_pos : ∀ x ∈ f '' closedBall 0 1, x ∉ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} →
    ∀ t ∈ Icc (-(2 * c)) (2 * c), 0 < q (Φ t x)
  mem_discSet : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c),
    Φ t x ∈ discSet P F.core F.disc ↔ x ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  mem_disc : ∀ x ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, ∀ t ∈ Icc (-(2 * c)) (2 * c), Φ t x ∈ D
  eventually_mem : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c),
    ∀ᶠ y in 𝓝 (Φ t x), y ∈ P.side → ∀ T ⊆ Icc (-(2 * c)) (2 * c),
      (y ∈ image2 Φ T (f '' closedBall 0 1) ↔ (φ y).im ∈ T ∧ 0 ≤ q y)
  regular : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c),
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) (Φ t x))
  transverse : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c), P.height (Φ t x) = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) (Φ t x))
  transverse_disc : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c),
    Φ t x ∈ discSet P F.core F.disc →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, (F.disc y).im)) (Φ t x))
  transverse_edge : ∀ x ∈ f '' closedBall 0 1, ∀ t ∈ Icc (-(2 * c)) (2 * c),
    Φ t x ∈ discSet P F.core F.disc → P.height (Φ t x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) (Φ t x))

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The upper half circle lies in the disc. -/
private theorem upper_subset : {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ closedBall (0 : ℂ) 1 :=
  fun _ hw => mem_closedBall_zero_iff.2 hw.1.le

/-- The half disc has a collar. -/
private theorem IsHalfDisc.exists_collar (h : F.IsHalfDisc φ D s f) (hφ : P.IsSheet φ) :
    ∃ Φ q c, IsCollar F φ D f s Φ q c := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set u : N → ℝ := fun y => (φ y).im
  set d : N → ℝ := fun y => (F.disc y).im
  set K : Set N := f '' closedBall 0 1
  set A : Set N := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := Complex.imCLM.contMDiff.comp hφ.contMDiff
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d := Complex.imCLM.contMDiff.comp F.contMDiff
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn h.isDiscMap.continuousOn
  have hAK : A ⊆ K := image_mono upper_subset
  have hAD : A ⊆ discSet P F.core F.disc :=
    fun x hx => F.subset_discSet h.mem_discs (h.arc_subset hx)
  have hKA : ∀ x ∈ K, x ∈ discSet P F.core F.disc → x ∈ A :=
    fun x hx hxd => h.inter_discSet.le ⟨hx, hxd⟩
  obtain ⟨τ⟩ := nonempty_rerouteTube (F := F) (b := u) h.sign_eq hu hK
    (fun x hx => (h.subset_sheet hx).1) h.core_neg h.off_sutures
    (fun x hx => (h.eventually_mem_arc x (hKA x hx.1 hx.2)).mono
      fun y hy hyK => (hy (h.subset_sheet hyK)).1 hyK)
    (fun x hx => hφ.regular x (h.subset_sheet hx).1 (h.subset_sheet hx).2)
    (fun x hx h0 => hφ.transverse x h0 (h.subset_sheet hx).2)
    (fun x hx => h.transverse x (hKA x hx.1 hx.2))
    (fun x hx => h.transverse_edge x (hKA x hx.1 hx.2))
  let σ : Bool → N → ℝ := fun j => bif j then d else P.height
  let Z : Bool → Set N := fun j => bif j then discSet P F.core F.disc else {x | P.height x = 0}
  have hσ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ j) := by
    rintro (_ | _); exacts [P.isCompactSide.contMDiff, hd]
  have hZ : ∀ j, IsClosed (Z j) := by
    rintro (_ | _)
    exacts [isClosed_eq P.isCompactSide.contMDiff.continuous continuous_const,
      F.isCompact_discSet.isClosed]
  let Ind : N → Prop := fun z => ∀ (c : ℝ) (v : Bool → ℝ), ∃ w,
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u z w = c ∧
      ∀ j, z ∈ Z j → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ j) z w = v j
  have hind : ∀ x ∈ K, Ind x := by
    intro x hx c v
    by_cases hxd : x ∈ discSet P F.core F.disc
    · by_cases h0 : P.height x = 0
      · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple (hmd P.isCompactSide.contMDiff x)
          (hmd hu x) (hmd hd x) (h.transverse_edge x (hKA x hx hxd) h0) (v false) c (v true)
        exact ⟨w, hw2, fun j _ => by cases j; exacts [hw1, hw3]⟩
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd hu x) (hmd hd x)
          (h.transverse x (hKA x hx hxd)) c (v true)
        refine ⟨w, hw1, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj h0, hw2]
    · by_cases h0 : P.height x = 0
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd P.isCompactSide.contMDiff x)
          (hmd hu x) (hφ.transverse x h0 (h.subset_sheet hx).2) (v false) c
        refine ⟨w, hw2, ?_⟩
        rintro (_ | _) hj
        exacts [hw1, absurd hj hxd]
      · obtain ⟨w, hw⟩ := exists_mfderiv_single
          (hφ.regular x (h.subset_sheet hx).1 (h.subset_sheet hx).2) c
        refine ⟨w, hw, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj h0, absurd hj hxd]
  have hΦ := τ.contMDiff_flow.continuous
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, Ind (τ.flow t x) :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      (hΦ.continuousAt.tendsto (x := ((0 : ℝ), x))).eventually
        (show ∀ᶠ z in 𝓝 (τ.flow 0 x), Ind z from
          (τ.flow_zero x).symm ▸ eventually_independent hu hσ hZ (hind x hx))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set c := min r τ.radius / 4
  have hc : 0 < c := by have := τ.radius_pos; positivity
  have hJr : ∀ t ∈ Icc (-(2 * c)) (2 * c), |t| ≤ τ.radius ∧ dist t 0 < r := fun t ht => by
    have h1 : |t| ≤ 2 * c := abs_le.2 ⟨ht.1, ht.2⟩
    have h2 := min_le_left r τ.radius
    have h3 := min_le_right r τ.radius
    have h4 : 4 * c = min r τ.radius := by simp only [c]; ring
    refine ⟨by linarith, ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith
  have hlev : ∀ x ∈ A, τ.level x = 0 := fun x hx => by
    rw [(τ.eventually_level x (hAD hx)).self_of_nhds, show F.disc x = 1 from (hAD hx).2,
      Complex.arg_one, mul_zero]
  have hlevA : ∀ x ∈ K, x ∉ A → 0 < τ.level x := fun x hx hxA =>
    τ.level_pos x hx fun hxd => hxA (hKA x hx hxd)
  have hval : ∀ x ∈ K, ∀ t, |t| ≤ τ.radius → u (τ.flow t x) = t := fun x hx t ht => by
    rw [τ.b_flow x (τ.subset_dom hx) t ht,
      show u x = 0 by simp [u, show φ x = 1 from (h.subset_sheet hx).2], zero_add]
  have hside : ∀ x ∈ K, ∀ t, |t| ≤ τ.radius → τ.flow t x ∈ P.side := fun x hx t ht =>
    (τ.height_flow x (τ.subset_dom hx) t ht).1.2 (h.subset_sheet hx).1
  have hdisc : ∀ x ∈ K, ∀ t ∈ Icc (-(2 * c)) (2 * c),
      (τ.flow t x ∈ discSet P F.core F.disc ↔ x ∈ A) := fun x hx t ht => by
    refine ⟨fun hz => by_contra fun hxA => ?_, fun hxA => by_contra fun hnot => ?_⟩
    · have := (τ.eventually_level _ hz).self_of_nhds
      rw [show F.disc (τ.flow t x) = 1 from hz.2, Complex.arg_one, mul_zero] at this
      exact ((τ.level_flow x (τ.subset_dom hx) t (hJr t ht).1).1.2 (hlevA x hx hxA)).ne' this
    have hγ : Continuous fun t => τ.flow t x := hΦ.comp (continuous_id.prodMk continuous_const)
    have hopen : ∀ e, τ.flow e x ∈ discSet P F.core F.disc →
        e ∈ interior {e | e ∈ Icc (-(2 * c)) (2 * c) →
          τ.flow e x ∈ discSet P F.core F.disc} := fun e hz => by
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hγ.continuousAt.eventually (τ.eventually_level _ hz),
        hγ.continuousAt.eventually ((isOpen_lt continuous_const
          (Complex.continuous_re.comp F.contMDiff.continuous)).mem_nhds
            (show (0 : ℝ) < (F.disc (τ.flow e x)).re by simp [show F.disc _ = 1 from hz.2]))]
        with e' hq hre he'
      have hoff : τ.flow e' x ∈ offCores P F.core := ⟨hside x hx e' (hJr e' he').1,
        fun i => ((τ.off x (τ.subset_dom hx) e' (hJr e' he').1).1 i).le⟩
      rw [(τ.level_flow x (τ.subset_dom hx) e' (hJr e' he').1).2.2 (hlev x hxA)] at hq
      exact ⟨hoff, eq_one_of_re_nonneg (F.norm_eq_one _ hoff) (le_of_lt hre)
        ((arg_sign_iff hre h.sign_eq).2.1 hq.symm)⟩
    obtain ⟨e, he, heS, heV⟩ := isPreconnected_Icc _
      {e | τ.flow e x ∉ discSet P F.core F.disc} isOpen_interior
      ((F.isCompact_discSet.isClosed.preimage hγ).isOpen_compl)
      (fun e _ => (em _).imp (hopen e) id)
      ⟨0, ⟨by linarith, by linarith⟩, hopen 0 ((τ.flow_zero x).symm ▸ hAD hxA)⟩ ⟨t, ht, hnot⟩
    exact heV (interior_subset heS he)
  refine ⟨τ.flow, τ.level, c, {
    pos := hc
    continuous := hΦ
    flow_zero := τ.flow_zero
    flow_add := τ.flow_add
    continuous_level := τ.contMDiff_level.continuous
    continuous_sheet := hφ.contMDiff.continuous
    eventually_level := τ.eventually_level
    mem_side := fun x hx t ht => hside x hx t (hJr t ht).1
    value := fun x hx t ht => hval x hx t (hJr t ht).1
    core_neg := fun x hx t ht => (τ.off x (τ.subset_dom hx) t (hJr t ht).1).1
    off_sutures := fun x hx t ht => (τ.off x (τ.subset_dom hx) t (hJr t ht).1).2
    height_eq_zero := fun x hx t ht => (τ.height_flow x (τ.subset_dom hx) t (hJr t ht).1).2
    level_nonneg := fun x hx t ht => ?_
    level_pos := fun x hx hxA t ht =>
      (τ.level_flow x (τ.subset_dom hx) t (hJr t ht).1).1.2 (hlevA x hx hxA)
    mem_discSet := hdisc
    mem_disc := fun x hx t ht => ?_
    eventually_mem := fun x hx t ht => ?_
    regular := fun x hx t ht v => ?_
    transverse := fun x hx t ht h0 => ?_
    transverse_disc := fun x hx t ht hz => ?_
    transverse_edge := fun x hx t ht hz h0 => ?_ }⟩
  · by_cases hxA : x ∈ A
    · exact ((τ.level_flow x (τ.subset_dom hx) t (hJr t ht).1).2.2 (hlev x hxA)).ge
    · exact ((τ.level_flow x (τ.subset_dom hx) t (hJr t ht).1).1.2 (hlevA x hx hxA)).le
  · rw [← F.eq_of_mem_discs h.mem_discs (h.arc_subset hx)]
    exact (isPreconnected_Icc.image _
      (hΦ.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
      ).subset_connectedComponentIn ⟨0, ⟨by linarith, by linarith⟩, τ.flow_zero x⟩
        (image_subset_iff.2 fun e he => (hdisc x (hAK hx) e he).2 hx) ⟨t, ht, rfl⟩
  · set z := τ.flow t x
    have hp : Tendsto (fun y => τ.flow (-u y) y) (𝓝 z) (𝓝 x) := by
      have := (hΦ.comp (hu.continuous.neg.prodMk continuous_id)).tendsto z
      simpa [z, comp_def, hval x hx t (hJr t ht).1, ← τ.flow_add, τ.flow_zero] using this
    have hre : ∀ᶠ p in 𝓝 x, 0 < (φ p).re :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show (0 : ℝ) < (φ x).re by simp [show φ x = 1 from (h.subset_sheet hx).2])
    have hfoot : ∀ᶠ p in 𝓝 x, p ∈ P.sheet φ → 0 ≤ τ.level p → p ∈ K := by
      by_cases hxA : x ∈ A
      · filter_upwards [h.eventually_mem_arc x hxA, τ.eventually_level x (hAD hxA),
          (isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)).mem_nhds
            (show (0 : ℝ) < (F.disc x).re by simp [show F.disc x = 1 from (hAD hxA).2])]
          with p hp hq hre' hps hp0
        exact (hp hps).2 ((arg_sign_iff hre' h.sign_eq).1.1 (hq ▸ hp0))
      · exact (h.eventually_mem x hx hxA).mono fun p hp hps _ => hp hps
    filter_upwards [hp.eventually (τ.isOpen_dom.mem_nhds (τ.subset_dom hx)), hp.eventually hre,
      hp.eventually hfoot] with y hdom hre' hy hys T hT
    refine ⟨?_, fun ⟨huT, hq⟩ => ⟨u y, huT, τ.flow (-u y) y, ?_, by
      rw [← τ.flow_add, add_neg_cancel, τ.flow_zero]⟩⟩
    · rintro ⟨e, he, a, ha, rfl⟩
      have her := (hJr e (hT he)).1
      refine ⟨show u (τ.flow e a) ∈ T by rw [hval a ha e her]; exact he, ?_⟩
      by_cases haA : a ∈ A
      · exact ((τ.level_flow a (τ.subset_dom ha) e her).2.2 (hlev a haA)).ge
      · exact ((τ.level_flow a (τ.subset_dom ha) e her).1.2 (hlevA a ha haA)).le
    · set p := τ.flow (-u y) y
      have her := (hJr _ (hT huT)).1
      have hpy : τ.flow (u y) p = y := by rw [← τ.flow_add, add_neg_cancel, τ.flow_zero]
      have hup : u p = 0 := by
        have := τ.b_flow p hdom _ her; rw [hpy] at this; linarith
      have hps : 0 ≤ P.height p := (τ.height_flow p hdom _ her).1.1 (by rw [hpy]; exact hys)
      refine hy ⟨hps, eq_one_of_re_nonneg (hφ.norm_eq_one p hps) hre'.le hup⟩ ?_
      have h2 := τ.level_flow p hdom _ her
      rw [hpy] at h2
      rcases hq.lt_or_eq with h' | h'
      exacts [(h2.1.1 h').le, (h2.2.1 h'.symm).ge]
  all_goals have hI := hball (hJr t ht).2 x hx
  · obtain ⟨w, hw, -⟩ := hI v fun _ => 0
    exact ⟨w, hw⟩
  · rintro ⟨a, b⟩
    obtain ⟨w, hw, hw'⟩ := hI b fun _ => a
    exact ⟨w, mfderiv_pair_apply (hmd P.isCompactSide.contMDiff _) (hmd hu _) (hw' false h0) hw⟩
  · rintro ⟨a, b⟩
    obtain ⟨w, hw, hw'⟩ := hI a fun _ => b
    exact ⟨w, mfderiv_pair_apply (hmd hu _) (hmd hd _) hw (hw' true hz)⟩
  · rintro ⟨a, b, b'⟩
    obtain ⟨w, hw, hw'⟩ := hI b fun j => bif j then b' else a
    exact ⟨w, mfderiv_pair_apply (hmd P.isCompactSide.contMDiff _)
      ((hmd hu _).prodMk_space (hmd hd _)) (hw' false h0)
      (mfderiv_pair_apply (hmd hu _) (hmd hd _) hw (hw' true hz))⟩

/-- The translates of the arc cut the disc into a lower and an upper half. -/
private theorem IsCollar.exists_halves {Φ : ℝ → N → N} {q : N → ℝ} {c : ℝ}
    (k : IsCollar F φ D f s Φ q c) (h : F.IsHalfDisc φ D s f) {t : ℝ}
    (ht : t ∈ Ioo (-(2 * c)) (2 * c)) :
    ∃ L R : Set N, (∀ S ∈ ({L, R} : Set (Set N)), IsCompact S ∧ ContractibleSpace S ∧
        IsPreconnected (S \ Φ t '' (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})) ∧
        ∃ p : ℂ → N, IsDiscMap p ∧ p '' closedBall 0 1 = S ∧
          p '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} = Φ t '' (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∧
          p '' sphere 0 1 = S ∩ {y | P.height y = 0 ∨ ∃ i, F.core i y = 0} ∪
            Φ t '' (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})) ∧
      L ∪ R = D ∧ L ∩ R = Φ t '' (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∧
      image2 Φ (Ico (-(2 * c)) t) (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ⊆ L ∧
      image2 Φ (Ioc t (2 * c)) (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ⊆ R := by
  set A : Set N := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  set K : Set N := f '' closedBall 0 1
  have htJ : t ∈ Icc (-(2 * c)) (2 * c) := Ioo_subset_Icc_self ht
  have hAK : A ⊆ K := image_mono upper_subset
  obtain ⟨hcu, hiu, huA, himu⟩ := upperPoint_spec
  have hup : MapsTo upperPoint (Icc 0 1) (closedBall 0 1) :=
    fun r hr => upper_subset (huA.subset ⟨r, hr, rfl⟩)
  have hflow : Function.Injective (Φ t) := fun a b hab => by
    simpa [← k.flow_add, k.flow_zero] using congrArg (Φ (-t)) hab
  set γ : ℝ → N := fun r => Φ t (f (upperPoint r))
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (k.continuous.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
      (h.isDiscMap.continuousOn.comp hcu hup)
  have hγi : InjOn γ (Icc 0 1) := fun a ha b hb hab =>
    hiu ha hb (h.isDiscMap.injOn (hup ha) (hup hb) (hflow hab))
  have hγA : γ '' Icc 0 1 = Φ t '' A := by
    simp only [A, ← huA, image_image, γ]
  have hAup : ∀ r ∈ Icc (0 : ℝ) 1, f (upperPoint r) ∈ A :=
    fun r hr => mem_image_of_mem f (huA.subset ⟨r, hr, rfl⟩)
  obtain ⟨g, hg, hgD, hrim⟩ := exists_param_rim h.mem_discs
  have hγD : MapsTo γ (Icc 0 1) (g '' closedBall 0 1) :=
    fun r hr => hgD ▸ k.mem_disc _ (hAup r hr) t htJ
  set e : ℝ → ℂ := invFunOn g (closedBall 0 1) ∘ γ
  have hge : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ closedBall (0 : ℂ) 1 ∧ g (e r) = γ r :=
    fun r hr => ⟨invFunOn_mem (hγD hr), invFunOn_eq (hγD hr)⟩
  have hends : ∀ r ∈ Icc (0 : ℝ) 1, (‖e r‖ = 1 ↔ (upperPoint r).im = 0) := fun r hr => by
    rw [hrim _ (mem_closedBall_zero_iff.1 (hge r hr).1), (hge r hr).2]
    have hw := huA.subset ⟨r, hr, rfl⟩
    refine Iff.trans ⟨fun hr' => hr'.resolve_right fun ⟨i, hi⟩ =>
      (k.core_neg _ (hAK (hAup r hr)) t htJ i).ne hi, .inl⟩ ?_
    rw [k.height_eq_zero _ (hAK (hAup r hr)) t htJ]
    refine ⟨fun h0 => ?_, fun h0 => (h.inter_edge.ge ⟨_, ⟨hw.1, h0.le⟩, rfl⟩).2⟩
    obtain ⟨w, hw', hwe⟩ := h.inter_edge.le ⟨hAK (hAup r hr), h0⟩
    rw [h.isDiscMap.injOn (mem_closedBall_zero_iff.2 hw'.1.le) (hup hr) hwe] at hw'
    exact le_antisymm hw'.2 hw.2
  have he : IsCrosscut e := by
    refine ⟨(continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn).comp
      hγc hγD, fun a ha b hb hab => hγi ha hb ?_, (hends 0 (by simp)).2 (by simp [upperPoint]),
      (hends 1 (by simp)).2 (by norm_num [upperPoint]), fun r hr => ?_⟩
    · rw [← (hge a ha).2, ← (hge b hb).2]; exact congrArg g hab
    · exact (mem_closedBall_zero_iff.1 (hge r (Ioo_subset_Icc_self hr)).1).lt_of_ne
        fun h1 => (himu r hr).ne' ((hends r (Ioo_subset_Icc_self hr)).1 h1)
  obtain ⟨H, hH, hHu, hHi⟩ := hg.exists_crosscut_halves he
  have hgA : g '' (e '' Icc 0 1) = Φ t '' A := by
    rw [image_image, ← hγA]
    exact image_congr fun r hr => (hge r hr).2
  rw [hgA] at hHi
  simp only [hgA] at hH
  rw [hgD] at hHu
  -- each side of the arc lies in one half
  have hAc : IsPreconnected A := by
    simp only [A, ← huA, image_image]
    exact isPreconnected_Icc.image _ (h.isDiscMap.continuousOn.comp hcu hup)
  have hseg : ∀ T ⊆ Icc (-(2 * c)) (2 * c), IsPreconnected T → t ∉ T →
      ∃ j, image2 Φ T A ⊆ H j := by
    intro T hT hTp htT
    have hsub : image2 Φ T A ⊆ H true ∪ H false := by
      rw [hHu]
      rintro _ ⟨r, hr, a, ha, rfl⟩
      exact k.mem_disc a ha r (hT hr)
    have hp : IsPreconnected (image2 Φ T A) := by
      rw [← image_prod]
      exact (hTp.prod hAc).image _ k.continuous.continuousOn
    have hd : image2 Φ T A ∩ (H true ∩ H false) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨r, hr, a, ha, rfl⟩, hy⟩
      rw [hHi] at hy
      obtain ⟨a', ha', hy⟩ := hy
      refine htT ?_
      rwa [← k.value a (hAK ha) r (hT hr), ← hy, k.value a' (hAK ha') t htJ] at hr
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hp _ _ (hH true).1.isClosed
      (hH false).1.isClosed hsub hd with hs | hs
    exacts [⟨true, hs⟩, ⟨false, hs⟩]
  obtain ⟨j, hj⟩ := hseg (Ico (-(2 * c)) t) (Ico_subset_Icc_self.trans
    (Icc_subset_Icc_right htJ.2)) isPreconnected_Ico (fun h' => h'.2.ne rfl)
  obtain ⟨j', hj'⟩ := hseg (Ioc t (2 * c)) (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_left htJ.1)) isPreconnected_Ioc (fun h' => h'.1.ne rfl)
  have hinter : ∀ j : Bool, H j ∩ H (!j) = Φ t '' A := by
    rintro (_ | _)
    exacts [(inter_comm _ _).trans hHi, hHi]
  have hjj' : j' = !j := by
    by_contra hne
    obtain rfl : j' = j := by cases j <;> cases j' <;> simp_all
    -- near the arc the disc is the flowed arc
    have ha0 : f (upperPoint 0) ∈ A := hAup 0 (by simp)
    have hz : Φ t (f (upperPoint 0)) ∈ H (!j') :=
      ((hinter j').ge (mem_image_of_mem _ ha0)).2
    have hu : Continuous fun y => (φ y).im :=
      Complex.continuous_im.comp k.continuous_sheet
    obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hyH, hyA⟩ := mem_closure_iff_nhds.1 ((hH (!j')).2.2.2.1 hz) _
      (((k.eventually_mem _ (hAK ha0) t htJ).and (k.eventually_level _
        ((k.mem_discSet _ (hAK ha0) t htJ).2 ha0))).and
        (hu.continuousAt.eventually (Ioo_mem_nhds
          (show -(2 * c) < (φ (Φ t (f (upperPoint 0)))).im by
            rw [k.value _ (hAK ha0) t htJ]; exact ht.1)
          (show (φ (Φ t (f (upperPoint 0)))).im < 2 * c by
            rw [k.value _ (hAK ha0) t htJ]; exact ht.2))))
    have hyD : y ∈ discSet P F.core F.disc :=
      F.subset_discSet h.mem_discs (hHu.subset (by cases j'; exacts [.inl hyH, .inr hyH]))
    rw [show F.disc y = 1 from hyD.2, Complex.arg_one, mul_zero] at hy2
    obtain ⟨r, hr, a, ha, rfl⟩ := (hy1 hyD.1.1 _ subset_rfl).2
      ⟨Ioo_subset_Icc_self hy3, hy2.ge⟩
    have haA : a ∈ A := (k.mem_discSet a ha r hr).1 hyD
    refine hyA ((hinter j').le ⟨?_, hyH⟩)
    rcases lt_trichotomy r t with hlt | rfl | hlt
    · exact hj ⟨r, ⟨hr.1, hlt⟩, a, haA, rfl⟩
    · exact ((hinter j').ge (mem_image_of_mem _ haA)).1
    · exact hj' ⟨r, ⟨hlt, hr.2⟩, a, haA, rfl⟩
  subst hjj'
  refine ⟨H j, H (!j), ?_, ?_, hinter j, hj, hj'⟩
  · have hsph : ∀ j, H j ∩ g '' sphere 0 1 =
        H j ∩ {y | P.height y = 0 ∨ ∃ i, F.core i y = 0} := fun j => by
      refine Subset.antisymm ?_ fun y hy => ⟨hy.1, ?_⟩
      · rintro _ ⟨hy, w, hw, rfl⟩
        exact ⟨hy, (hrim w (mem_sphere_zero_iff_norm.1 hw).le).1 (mem_sphere_zero_iff_norm.1 hw)⟩
      · obtain ⟨w, hw, rfl⟩ : y ∈ g '' closedBall 0 1 :=
          hgD ▸ hHu.subset (by cases j; exacts [.inr hy.1, .inl hy.1])
        exact mem_image_of_mem g (mem_sphere_zero_iff_norm.2
          ((hrim w (mem_closedBall_zero_iff.1 hw)).2 hy.2))
    have hS : ∀ j, IsCompact (H j) ∧ ContractibleSpace (H j) ∧
        IsPreconnected (H j \ Φ t '' A) ∧ ∃ p : ℂ → N, IsDiscMap p ∧
          p '' closedBall 0 1 = H j ∧ p '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} = Φ t '' A ∧
          p '' sphere 0 1 = H j ∩ {y | P.height y = 0 ∨ ∃ i, F.core i y = 0} ∪ Φ t '' A :=
      fun j => by
        obtain ⟨hc, hk, hp, -, hq⟩ := hH j
        exact ⟨hc, hk, hp, by simpa only [hsph, hgA] using hq⟩
    rintro S (rfl | rfl)
    exacts [hS j, hS (!j)]
  · cases j
    exacts [(union_comm _ _).trans hHu, hHu]

/-- The parts of the disc beside the strip of a collar. -/
private theorem IsCollar.exists_parts {Φ : ℝ → N → N} {q : N → ℝ} {c : ℝ}
    (k : IsCollar F φ D f s Φ q c) (h : F.IsHalfDisc φ D s f)
    (hsides : ∀ x ∈ D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im},
      (∃ i, (connectedComponentIn (D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) x ∩
        {y | F.core i y = 0}).Nonempty) ∨
        2 ≤ (connectedComponentIn (D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) x ∩
          P.sutures).ncard) :
    ∃ L R : Set N, (∀ S ∈ ({L, R} : Set (Set N)), IsCompact S ∧ ContractibleSpace S ∧ S ⊆ D ∧
        ((∃ i, (S ∩ {y | F.core i y = 0}).Nonempty) ∨ 2 ≤ (S ∩ P.sutures).ncard)) ∧
      Disjoint L R ∧
      (∀ a ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, ∀ r ∈ Icc (-(2 * c)) (2 * c),
        (Φ r a ∈ L ↔ r ≤ 0) ∧ (Φ r a ∈ R ↔ c ≤ r)) ∧
      D \ (L ∪ R) = image2 Φ (Ioo 0 c) (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∧
      ∀ x ∈ L ∪ R, x ∉ image2 Φ ({0, c} : Set ℝ) (f '' closedBall 0 1) →
        ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ L ∪ R := by
  set A : Set N := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  set K : Set N := f '' closedBall 0 1
  have hc := k.pos
  have hAK : A ⊆ K := image_mono upper_subset
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := ⟨f 1, mem_image_of_mem f ⟨by simp, by simp⟩⟩
  have h0 : Φ 0 '' A = A := by simp [funext k.flow_zero]
  obtain ⟨L, L', hL, hLu, hLi, hLlo, hLhi⟩ := k.exists_halves h
    (show (0 : ℝ) ∈ Ioo (-(2 * c)) (2 * c) from ⟨by linarith, by linarith⟩)
  obtain ⟨R', R, hR, hRu, hRi, hRlo, hRhi⟩ := k.exists_halves h
    (show c ∈ Ioo (-(2 * c)) (2 * c) from ⟨by linarith, by linarith⟩)
  obtain ⟨hLc, hLk, hLp, -⟩ := hL L (.inl rfl)
  obtain ⟨hL'c, -, hL'p, -⟩ := hL L' (.inr rfl)
  obtain ⟨hR'c, -⟩ := hR R' (.inl rfl)
  obtain ⟨hRc, hRk, -⟩ := hR R (.inr rfl)
  -- which half holds a flowed point of the arc
  have hside : ∀ {t : ℝ} {S S' : Set N}, t ∈ Icc (-(2 * c)) (2 * c) → S ∩ S' = Φ t '' A →
      image2 Φ (Ico (-(2 * c)) t) A ⊆ S → image2 Φ (Ioc t (2 * c)) A ⊆ S' →
      ∀ a ∈ A, ∀ r ∈ Icc (-(2 * c)) (2 * c), (Φ r a ∈ S ↔ r ≤ t) ∧ (Φ r a ∈ S' ↔ t ≤ r) := by
    intro t S S' ht hi hlo hhi a ha r hr
    have hon : Φ r a ∈ S → Φ r a ∈ S' → r = t := fun h1 h2 => by
      obtain ⟨a', ha', he⟩ := hi.le ⟨h1, h2⟩
      rw [← k.value a (hAK ha) r hr, ← he, k.value a' (hAK ha') t ht]
    rcases lt_trichotomy r t with hlt | rfl | hlt
    · have h1 := hlo ⟨r, ⟨hr.1, hlt⟩, a, ha, rfl⟩
      exact ⟨iff_of_true h1 hlt.le, iff_of_false (fun h2 => hlt.ne (hon h1 h2)) hlt.not_ge⟩
    · have := hi.ge (mem_image_of_mem _ ha)
      exact ⟨iff_of_true this.1 le_rfl, iff_of_true this.2 le_rfl⟩
    · have h2 := hhi ⟨r, ⟨hlt, hr.2⟩, a, ha, rfl⟩
      exact ⟨iff_of_false (fun h1 => hlt.ne' (hon h1 h2)) hlt.not_ge, iff_of_true h2 hlt.le⟩
  have hat0 := hside ⟨by linarith, by linarith⟩ hLi hLlo hLhi
  have hatc := hside ⟨by linarith, by linarith⟩ hRi hRlo hRhi
  rw [h0] at hLi hLp hL'p
  have hLD : L ⊆ D := hLu ▸ subset_union_left
  have hL'D : L' ⊆ D := hLu ▸ subset_union_right
  have hRD : R ⊆ D := hRu ▸ subset_union_right
  have hR'D : R' ⊆ D := hRu ▸ subset_union_left
  have hLAc : ∀ a ∈ A, Φ c a ∉ L := fun a ha hm => by
    linarith [(hat0 a ha c ⟨by linarith, by linarith⟩).1.1 hm]
  have hcJ : -c ∈ Icc (-(2 * c)) (2 * c) := ⟨by linarith, by linarith⟩
  have hx₁ : Φ (-c) a₀ ∈ L \ A := by
    refine ⟨(hat0 a₀ ha₀ _ hcJ).1.2 (by linarith), fun hm => ?_⟩
    have := (hat0 a₀ ha₀ _ hcJ).2.1 (hLi.ge hm).2
    linarith
  have hLR' : L ⊆ R' := by
    intro y hy
    by_cases hyA : y ∈ A
    · rw [← k.flow_zero y]
      exact (hatc y hyA 0 ⟨by linarith, by linarith⟩).1.2 hc.le
    have hd : L \ A ∩ (R' ∩ R) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨a, ha, rfl⟩ := hRi.le hz.2
      exact hLAc a ha hz.1.1
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hLp R' R hR'c.isClosed hRc.isClosed
      (sdiff_subset.trans (hLD.trans hRu.ge)) hd with hs | hs
    · exact hs ⟨hy, hyA⟩
    · have := (hatc a₀ ha₀ _ hcJ).2.1 (hs hx₁)
      linarith
  have hdisj : Disjoint L R := disjoint_left.2 fun y hyL hyR => by
    obtain ⟨a, ha, rfl⟩ := hRi.le ⟨hLR' hyL, hyR⟩
    exact hLAc a ha hyL
  have hband : ∀ {r : ℝ} {a}, r ∈ Icc (-(2 * c)) (2 * c) → a ∈ A →
      Φ r a ∈ L ∪ R ∪ image2 Φ (Ioo 0 c) A := fun {r a} hr ha => by
    rcases le_or_gt r 0 with h1 | h1
    · exact .inl (.inl ((hat0 a ha r hr).1.2 h1))
    rcases le_or_gt c r with h2 | h2
    exacts [.inl (.inr ((hatc a ha r hr).2.2 h2)), .inr ⟨r, ⟨h1, h2⟩, a, ha, rfl⟩]
  have hstrip : D \ (L ∪ R) = image2 Φ (Ioo 0 c) A := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    swap
    · rintro _ ⟨r, hr, a, ha, rfl⟩
      have hrJ : r ∈ Icc (-(2 * c)) (2 * c) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      refine ⟨k.mem_disc a ha r hrJ, fun hm => hm.elim (fun hm => ?_) fun hm => ?_⟩
      · linarith [hr.1, (hat0 a ha r hrJ).1.1 hm]
      · linarith [hr.2, (hatc a ha r hrJ).2.1 hm]
    by_contra hyS
    let S : Set N := L ∪ R ∪ image2 Φ (Icc 0 c) A
    have hSc : IsClosed S := by
      refine ((hLc.union hRc).union ?_).isClosed
      rw [← image_prod]
      have hA : IsCompact A := by
        simp only [A, ← upperPoint_spec.2.2.1, image_image]
        exact isCompact_Icc.image_of_continuousOn (h.isDiscMap.continuousOn.comp upperPoint_spec.1
          fun r hr => upper_subset (upperPoint_spec.2.2.1.subset ⟨r, hr, rfl⟩))
      exact (isCompact_Icc.prod hA).image k.continuous
    have hyS' : y ∉ S := fun hm => hm.elim hy.2 fun ⟨r, hr, a, ha, he⟩ => by
      subst he
      have := hband (r := r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ ha
      exact this.elim hy.2 hyS
    have hopen : ∀ z ∈ D, z ∈ interior {z | z ∈ D → z ∈ S} ∪ Sᶜ := fun z _ => by
      refine (em (z ∈ S)).imp (fun hzS => mem_interior_iff_mem_nhds.2 ?_) id
      by_cases h1 : z ∈ L'
      swap
      · filter_upwards [hL'c.isClosed.isOpen_compl.mem_nhds h1] with w hw hwD
        exact .inl (.inl ((hLu.ge hwD).resolve_right hw))
      by_cases h2 : z ∈ R'
      swap
      · filter_upwards [hR'c.isClosed.isOpen_compl.mem_nhds h2] with w hw hwD
        exact .inl (.inr ((hRu.ge hwD).resolve_left hw))
      obtain ⟨r, hr, a, ha, rfl⟩ : z ∈ image2 Φ (Icc 0 c) A := by
        rcases hzS with (hzL | hzR) | hz'
        · exact ⟨0, left_mem_Icc.2 hc.le, z, hLi.le ⟨hzL, h1⟩, k.flow_zero z⟩
        · obtain ⟨a, ha, rfl⟩ := hRi.le ⟨h2, hzR⟩
          exact ⟨c, right_mem_Icc.2 hc.le, a, ha, rfl⟩
        · exact hz'
      have hrJ : r ∈ Icc (-(2 * c)) (2 * c) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hu : Continuous fun w => (φ w).im := Complex.continuous_im.comp k.continuous_sheet
      filter_upwards [k.eventually_mem a (hAK ha) r hrJ,
        k.eventually_level _ ((k.mem_discSet a (hAK ha) r hrJ).2 ha),
        hu.continuousAt.eventually (Ioo_mem_nhds
          (show -(2 * c) < (φ (Φ r a)).im by rw [k.value a (hAK ha) r hrJ]; linarith [hr.1])
          (show (φ (Φ r a)).im < 2 * c by rw [k.value a (hAK ha) r hrJ]; linarith [hr.2]))]
        with w hw hq hwu hwD
      have hwd := F.subset_discSet h.mem_discs hwD
      rw [show F.disc w = 1 from hwd.2, Complex.arg_one, mul_zero] at hq
      obtain ⟨r', hr', a', ha', rfl⟩ := (hw hwd.1.1 _ subset_rfl).2
        ⟨Ioo_subset_Icc_self hwu, hq.ge⟩
      exact (hband hr' ((k.mem_discSet a' ha' r' hr').1 hwd)).imp id
        fun hm =>
        image2_subset Ioo_subset_Icc_self Subset.rfl hm
    have hstart : Φ (-c) a₀ ∈ interior {z | z ∈ D → z ∈ S} := by
      exact mem_interior_iff_mem_nhds.2 <| by
        filter_upwards [hL'c.isClosed.isOpen_compl.mem_nhds
          (fun hm => hx₁.2 (hLi.le ⟨hx₁.1, hm⟩))] with w hw hwD
        exact .inl (.inl ((hLu.ge hwD).resolve_right hw))
    obtain ⟨z, hzD, hzS, hzn⟩ := F.isPreconnected_of_mem_discs h.mem_discs
      (interior {z | z ∈ D → z ∈ S}) Sᶜ isOpen_interior hSc.isOpen_compl hopen
      ⟨Φ (-c) a₀, hLD hx₁.1, hstart⟩ ⟨y, hy.1, hyS'⟩
    exact hzn (interior_subset hzS hzD)
  have hsplit : L' \ A = (image2 Φ (Ioo 0 c) A ∪ R) := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ fun y hy => ?_)
    · by_cases hyLR : y ∈ L ∪ R
      · exact .inr (hyLR.resolve_left fun hyL => hy.2 (hLi.le ⟨hyL, hy.1⟩))
      · exact .inl (hstrip.le ⟨hL'D hy.1, hyLR⟩)
    · refine fun y hy => ?_
      have hy' := hstrip.ge hy
      exact ⟨(hLu.ge hy'.1).resolve_left fun hm => hy'.2 (.inl hm),
        fun hm => hy'.2 (.inl (hLi.ge hm).1)⟩
    · have hyL : y ∉ L := fun hm => disjoint_left.1 hdisj hm hy
      exact ⟨(hLu.ge (hRD hy)).resolve_left hyL, fun hm => hyL (hLi.ge hm).1⟩
  have hcomp : ∀ {x} {S S' : Set N}, IsCompact S → IsCompact S' → S ∪ S' = D → S ∩ S' = A →
      IsPreconnected (S \ A) → x ∈ S \ A → connectedComponentIn (D \ A) x = S \ A := by
    intro x S S' hS hS' hu hi hp hx
    have heq : (D \ A) ∩ S = S \ A := by
      ext y
      exact ⟨fun hy => ⟨hy.2, hy.1.2⟩, fun hy => ⟨⟨hu.subset (.inl hy.1), hy.2⟩, hy.1⟩⟩
    rw [← heq]
    refine connectedComponentIn_eq_inter hS.isClosed hS'.isClosed (sdiff_subset.trans hu.ge) ?_
      (heq ▸ hp) (heq ▸ hx)
    rw [hi]
    exact eq_empty_iff_forall_notMem.2 fun y hy => hy.1.2 hy.2
  refine ⟨L, R, ?_, hdisj, fun a ha r hr => ⟨(hat0 a ha r hr).1, (hatc a ha r hr).2⟩, hstrip,
    fun x hx hxG => ?_⟩
  · rintro S (rfl | rfl)
    · refine ⟨hLc, hLk, hLD, ?_⟩
      have := hsides _ ⟨hLD hx₁.1, hx₁.2⟩
      rw [hcomp hLc hL'c hLu hLi hLp hx₁] at this
      refine this.imp (fun ⟨i, y, hy, hyc⟩ => ⟨i, y, hy.1, hyc⟩) fun hn => hn.trans_eq ?_
      congr 1
      refine Subset.antisymm (inter_subset_inter_left _ sdiff_subset) fun y hy =>
        ⟨⟨hy.1, fun hyA => ?_⟩, hy.2⟩
      exact disjoint_left.1 h.off_sutures (hAK hyA) hy.2
    · refine ⟨hRc, hRk, hRD, ?_⟩
      have hx₂ : Φ c a₀ ∈ L' \ A :=
        hsplit.ge (.inr ((hatc a₀ ha₀ c ⟨by linarith, by linarith⟩).2.2 le_rfl))
      have := hsides _ ⟨hL'D hx₂.1, hx₂.2⟩
      rw [hcomp hL'c hLc ((union_comm _ _).trans hLu) ((inter_comm _ _).trans hLi) hL'p hx₂,
        hsplit] at this
      have hoff : ∀ y ∈ image2 Φ (Ioo 0 c) A, (∀ i, F.core i y < 0) ∧ y ∉ P.sutures := by
        rintro _ ⟨r, hr, a, ha, rfl⟩
        have hrJ : r ∈ Icc (-(2 * c)) (2 * c) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        exact ⟨k.core_neg a (hAK ha) r hrJ, k.off_sutures a (hAK ha) r hrJ⟩
      refine this.imp (fun ⟨i, y, hy, hyc⟩ => ⟨i, y,
        hy.resolve_left fun hm => ((hoff y hm).1 i).ne hyc, hyc⟩) fun hn => hn.trans_eq ?_
      rw [union_inter_distrib_right, eq_empty_iff_forall_notMem.2
        (fun y (hy : y ∈ image2 Φ (Ioo 0 c) A ∩ P.sutures) => (hoff y hy.1).2 hy.2), empty_union]
  · rcases hx with hx | hx
    · have hx' : x ∉ L' := fun hm =>
        hxG ⟨0, .inl rfl, x, hAK (hLi.le ⟨hx, hm⟩), k.flow_zero x⟩
      filter_upwards [hL'c.isClosed.isOpen_compl.mem_nhds hx'] with y hy hyD
      exact .inl ((hLu.ge hyD).resolve_right hy)
    · have hx' : x ∉ R' := fun hm => by
        obtain ⟨a, ha, rfl⟩ := hRi.le ⟨hm, hx⟩
        exact hxG ⟨c, .inr rfl, a, hAK ha, rfl⟩
      filter_upwards [hR'c.isClosed.isOpen_compl.mem_nhds hx'] with y hy hyD
      exact .inr ((hRu.ge hyD).resolve_left hy)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The product of the distances from two levels has the signs of the sides of the band. -/
private theorem mul_sub_iff {c r : ℝ} (hc : 0 < c) :
    (r * (r - c) = 0 ↔ r ∈ ({0, c} : Set ℝ)) ∧ (0 ≤ r * (r - c) ↔ r ≤ 0 ∨ c ≤ r) ∧
      (r * (r - c) ≤ 0 ↔ r ∈ Icc 0 c) := by
  refine ⟨by simp [sub_eq_zero], ⟨fun hh => ?_, fun hh => ?_⟩,
    ⟨fun hh => ⟨?_, ?_⟩, fun hh => by nlinarith [hh.1, hh.2]⟩⟩
  · by_contra! hn
    nlinarith [hn.1, hn.2]
  · rcases hh with hh | hh <;> nlinarith
  all_goals by_contra! hn; nlinarith

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The product is stationary at neither level. -/
private theorem hasFDerivAt_mul_sub (c r : ℝ) :
    HasFDerivAt (fun t : ℝ => t * (t - c)) ((2 * r - c) • ContinuousLinearMap.id ℝ ℝ) r := by
  refine ((hasFDerivAt_id r).mul ((hasFDerivAt_id r).sub_const c)).congr_fderiv ?_
  ext
  simp
  ring

/-- A collar and parts of the disc beside it give a rerouting into two. -/
private theorem IsCollar.exists_isReroute {Φ : ℝ → N → N} {q : N → ℝ} {c : ℝ}
    (k : IsCollar F φ D f s Φ q c) (h : F.IsHalfDisc φ D s f) (hφ : P.IsSheet φ)
    (hsides : ∀ x ∈ D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im},
      (∃ i, (connectedComponentIn (D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) x ∩
        {y | F.core i y = 0}).Nonempty) ∨
        2 ≤ (connectedComponentIn (D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) x ∩
          P.sutures).ncard) :
    ∃ (b : N → ℝ) (B G X : Set N), F.IsReroute b s D B G X ∧ ¬ IsPreconnected (B ∪ G) := by
  obtain ⟨L, R, hLR, hdisj, hmem, hstrip, hkept⟩ := k.exists_parts h hsides
  set A : Set N := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  set K : Set N := f '' closedBall 0 1
  obtain ⟨hLc, hLk, hLD, hLs⟩ := hLR L (.inl rfl)
  obtain ⟨hRc, hRk, hRD, hRs⟩ := hLR R (.inr rfl)
  have hc := k.pos
  have hAK : A ⊆ K := image_mono upper_subset
  set u : N → ℝ := fun y => (φ y).im
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := Complex.imCLM.contMDiff.comp hφ.contMDiff
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn h.isDiscMap.continuousOn
  have hendJ : ({0, c} : Set ℝ) ⊆ Icc (-(2 * c)) (2 * c) := by
    rintro r (rfl | rfl) <;> constructor <;> linarith
  have hinJ : Icc 0 c ⊆ Icc (-(2 * c)) (2 * c) := Icc_subset_Icc (by linarith) (by linarith)
  set G : Set N := image2 Φ ({0, c} : Set ℝ) K
  set X : Set N := image2 Φ (Icc 0 c) K
  set B : Set N := L ∪ R
  have hBD : B ⊆ D := union_subset hLD hRD
  have himage : ∀ {T : Set ℝ}, IsCompact T → IsCompact (image2 Φ T K) := fun hT => by
    rw [← image_prod]
    exact (hT.prod hK).image k.continuous
  have hGc : IsCompact G := himage (toFinite _).isCompact
  have hGX : G ⊆ X :=
    image2_subset (by rintro r (rfl | rfl) <;> constructor <;> linarith) subset_rfl
  have hB : ∀ x ∈ K, ∀ r ∈ Icc (-(2 * c)) (2 * c), Φ r x ∈ B → x ∈ A := fun x hx r hr hm =>
    (k.mem_discSet x hx r hr).1 (F.subset_discSet h.mem_discs (hBD hm))
  have hBG : ∀ {z}, z ∈ B ∩ G → ∃ r ∈ ({0, c} : Set ℝ), ∃ x ∈ A, Φ r x = z := by
    rintro _ ⟨hm, r, hr, x, hx, rfl⟩
    exact ⟨r, hr, x, hB x hx r (hendJ hr) hm, rfl⟩
  have hGB : ∀ {z}, z ∈ G \ B → ∃ r ∈ ({0, c} : Set ℝ), ∃ x ∈ K, x ∉ A ∧ Φ r x = z := by
    rintro _ ⟨⟨r, hr, x, hx, rfl⟩, hn⟩
    refine ⟨r, hr, x, hx, fun ha => hn ?_, rfl⟩
    rcases hr with rfl | rfl
    exacts [.inl ((hmem x ha _ (hendJ (.inl rfl))).1.2 le_rfl),
      .inr ((hmem x ha _ (hendJ (.inr rfl))).2.2 le_rfl)]
  have hoff : ∀ z ∈ X, (∀ i, F.core i z < 0) ∧ z ∈ P.side ∧ z ∉ P.sutures := by
    rintro _ ⟨r, hr, x, hx, rfl⟩
    exact ⟨k.core_neg x hx r (hinJ hr), k.mem_side x hx r (hinJ hr),
      k.off_sutures x hx r (hinJ hr)⟩
  have hstripX : D \ B ⊆ X := hstrip ▸ image2_subset Ioo_subset_Icc_self hAK
  have hsub : D \ B ∪ G ⊆ X := union_subset hstripX hGX
  -- near a point of the collar the level and the sign of the disc decide
  have hnear : ∀ x ∈ A, ∀ r ∈ Icc (-(2 * c)) (2 * c), ∀ᶠ y in 𝓝 (Φ r x),
      0 ≤ q y ↔ 0 ≤ s * (F.disc y).im := fun x hx r hr => by
    have hz := (k.mem_discSet x (hAK hx) r hr).2 hx
    filter_upwards [k.eventually_level _ hz,
      (isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)).mem_nhds
        (show (0 : ℝ) < (F.disc (Φ r x)).re by simp [show F.disc _ = 1 from hz.2])] with y hy hre
    rw [hy]
    exact (arg_sign_iff hre h.sign_eq).1
  have hpos : ∀ x ∈ K, x ∉ A → ∀ r ∈ Icc (-(2 * c)) (2 * c), ∀ᶠ y in 𝓝 (Φ r x), 0 < q y :=
    fun x hx hxA r hr => (isOpen_lt continuous_const k.continuous_level).mem_nhds
      (k.level_pos x hx hxA r hr)
  have hder : ∀ x ∈ K, ∀ r ∈ ({0, c} : Set ℝ), ∃ L : ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun t : ℝ => t * (t - c)) L (u (Φ r x)) ∧ Surjective L := fun x hx r hr => by
    refine ⟨_, hasFDerivAt_mul_sub c _, fun v => ⟨v / (2 * u (Φ r x) - c), ?_⟩⟩
    have : 2 * u (Φ r x) - c ≠ 0 := by
      rw [show u (Φ r x) = r from k.value x hx r (hendJ hr)]
      rcases hr with rfl | rfl <;> intro h' <;> linarith
    simp
    field_simp
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  -- the two new discs
  have hC : ∀ r ∈ ({0, c} : Set ℝ), ∀ S, IsCompact S → ContractibleSpace S → S ⊆ D →
      (∀ x ∈ A, Φ r x ∈ S) → ContractibleSpace ↥(S ∪ Φ r '' K) := fun r hr S hS hS' hSD hA => by
    have hflow : Function.Injective (Φ r) := fun a b hab => by
      simpa [← k.flow_add, k.flow_zero] using congrArg (Φ (-r)) hab
    have hg : IsDiscMap (Φ r ∘ f) :=
      ⟨(k.continuous.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
        h.isDiscMap.continuousOn, fun a ha b hb hab => h.isDiscMap.injOn ha hb (hflow hab)⟩
    rw [← image_comp]
    refine hg.contractibleSpace_union_upper hS.isClosed (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨w, hw, rfl⟩, hm⟩
      have := (k.mem_discSet (f w) (mem_image_of_mem f hw) r (hendJ hr)).1
        (F.subset_discSet h.mem_discs (hSD hm))
      obtain ⟨w', hw', he⟩ := this
      exact ⟨w', hw', congrArg (Φ r) he⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨mem_image_of_mem _ (upper_subset hw), hA _ (mem_image_of_mem f hw)⟩
  set C₁ : Set N := L ∪ Φ 0 '' K
  set C₂ : Set N := R ∪ Φ c '' K
  have hC₁ : ContractibleSpace C₁ := hC 0 (.inl rfl) L hLc hLk hLD fun x hx =>
    (hmem x hx _ (hendJ (.inl rfl))).1.2 le_rfl
  have hC₂ : ContractibleSpace C₂ := hC c (.inr rfl) R hRc hRk hRD fun x hx =>
    (hmem x hx _ (hendJ (.inr rfl))).2.2 le_rfl
  have hC₁c : IsClosed C₁ :=
    (hLc.union (hK.image (k.continuous.comp (continuous_const.prodMk continuous_id)))).isClosed
  have hC₂c : IsClosed C₂ :=
    (hRc.union (hK.image (k.continuous.comp (continuous_const.prodMk continuous_id)))).isClosed
  have hCd : C₁ ∩ C₂ = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro y ⟨hy₁ | ⟨x, hx, rfl⟩, hy₂⟩
    · rcases hy₂ with hy₂ | ⟨x, hx, rfl⟩
      · exact disjoint_left.1 hdisj hy₁ hy₂
      · have := (hmem x (hB x hx c (hendJ (.inr rfl)) (.inl hy₁)) c (hendJ (.inr rfl))).1.1 hy₁
        linarith
    · rcases hy₂ with hy₂ | ⟨x', hx', he⟩
      · have := (hmem x (hB x hx 0 (hendJ (.inl rfl)) (.inr hy₂)) 0 (hendJ (.inl rfl))).2.1 hy₂
        linarith
      · have := k.value x' hx' c (hendJ (.inr rfl))
        rw [he, k.value x hx 0 (hendJ (.inl rfl))] at this
        linarith
  have hU : B ∪ G = C₁ ∪ C₂ := by
    have hG' : G = Φ 0 '' K ∪ Φ c '' K := by
      simp only [G, insert_eq, image2_union_left, image2_singleton_left]
    rw [hG']
    exact union_union_union_comm _ _ _ _
  have hcomp : ∀ x ∈ B ∪ G, connectedComponentIn (B ∪ G) x = C₁ ∨
      connectedComponentIn (B ∪ G) x = C₂ := fun x hx => by
    have := @isPreconnected_iff_preconnectedSpace N _ C₁
    rw [hU] at hx ⊢
    rcases hx with hx | hx
    · have heq : (C₁ ∪ C₂) ∩ C₁ = C₁ := inter_eq_right.2 subset_union_left
      left
      rw [connectedComponentIn_eq_inter hC₁c hC₂c subset_rfl
        (by rw [hCd, inter_empty]) (by rw [heq]; exact this.2 inferInstance)
        (by rw [heq]; exact hx), heq]
    · have heq : (C₁ ∪ C₂) ∩ C₂ = C₂ := inter_eq_right.2 subset_union_right
      right
      rw [connectedComponentIn_eq_inter hC₂c hC₁c (union_comm C₁ C₂).le
        (by rw [inter_comm C₂, hCd, inter_empty])
        (by rw [heq]; exact isPreconnected_iff_preconnectedSpace.2 inferInstance)
        (by rw [heq]; exact hx), heq]
  refine ⟨fun y => u y * (u y - c), B, G, X, {
    mem_discs := h.mem_discs
    sign_eq := h.sign_eq
    contMDiff := hu.mul (hu.sub contMDiff_const)
    subset_disc := hBD
    isClosed_kept := (hLc.union hRc).isClosed
    core_neg := fun z hz => (hoff z (hsub hz)).1
    isCompact_patches := hGc
    patches_subset := fun z hz => (hoff z (hGX hz)).2.1
    inter_discSet := ?inter
    eventually_kept := fun x hx => hkept x hx.1 hx.2
    eventually_kept_arcs := ?keptArcs
    eventually_patches := ?patches
    eventually_patches_arcs := ?patchesArcs
    regular := ?regular
    transverse := ?transverse
    transverse_disc := ?transverseDisc
    transverse_edge := ?transverseEdge
    isClosed_swept := (himage isCompact_Icc).isClosed
    swept_subset := fun z hz => (hoff z hz).2.1
    subset_swept := hsub
    kept_inter_swept := ?keptSwept
    swept_off_sutures := disjoint_left.2 fun z hz => (hoff z hz).2.2
    eventually_swept := ?swept
    eventually_swept_disc := ?sweptDisc
    eventually_swept_patches := ?sweptPatches
    eventually_swept_arcs := ?sweptArcs
    simplyConnected_removed := ?removed
    subsingleton_patches := ?loops
    simplyConnected := ?simply
    two_le_crossings := ?crossings }, ?split⟩
  case inter =>
    rintro _ ⟨⟨r, hr, x, hx, rfl⟩, hz⟩
    have ha := (k.mem_discSet x hx r (hendJ hr)).1 hz
    rcases hr with rfl | rfl
    exacts [.inl ((hmem x ha _ (hendJ (.inl rfl))).1.2 le_rfl),
      .inr ((hmem x ha _ (hendJ (.inr rfl))).2.2 le_rfl)]
  case keptArcs =>
    intro z hz
    obtain ⟨r, hr, x, hx, rfl⟩ := hBG hz
    filter_upwards [k.eventually_mem x (hAK hx) r (hendJ hr),
      k.eventually_level _ ((k.mem_discSet x (hAK hx) r (hendJ hr)).2 hx),
      hu.continuous.continuousAt.eventually (Ioo_mem_nhds
        (show -(2 * c) < u (Φ r x) by
          rw [show u (Φ r x) = r from k.value x (hAK hx) r (hendJ hr)]
          rcases hr with rfl | rfl <;> linarith)
        (show u (Φ r x) < 2 * c by
          rw [show u (Φ r x) = r from k.value x (hAK hx) r (hendJ hr)]
          rcases hr with rfl | rfl <;> linarith))] with y hy hq hyu hyD
    have hyd := F.subset_discSet h.mem_discs hyD
    rw [show F.disc y = 1 from hyd.2, Complex.arg_one, mul_zero] at hq
    obtain ⟨e, he, a, ha, rfl⟩ := (hy hyd.1.1 _ subset_rfl).2 ⟨Ioo_subset_Icc_self hyu, hq.ge⟩
    have haA := (k.mem_discSet a ha e he).1 hyd
    rw [show u (Φ e a) = e from k.value a ha e he, (mul_sub_iff hc).2.1, mem_union,
      (hmem a haA e he).1, (hmem a haA e he).2]
  case patches =>
    intro z hz
    obtain ⟨r, hr, x, hx, hxA, rfl⟩ := hGB hz
    filter_upwards [k.eventually_mem x hx r (hendJ hr), hpos x hx hxA r (hendJ hr)]
      with y hy hq hys
    rw [hy hys _ hendJ, (mul_sub_iff hc).1, and_iff_left hq.le]
  case patchesArcs =>
    intro z hz
    obtain ⟨r, hr, x, hx, rfl⟩ := hBG hz
    filter_upwards [k.eventually_mem x (hAK hx) r (hendJ hr), hnear x hx r (hendJ hr)]
      with y hy hq hys
    rw [hy hys _ hendJ, (mul_sub_iff hc).1, hq]
  case regular =>
    rintro _ ⟨r, hr, x, hx, rfl⟩ h0
    obtain ⟨L', hL', hsur⟩ := hder x hx r hr
    have := surjective_mfderiv_post (G := u) L' hL' hsur (hmd hu _)
      (k.regular x hx r (hendJ hr))
    obtain ⟨w, hw⟩ := this 1
    rw [h0] at hw
    exact zero_ne_one (α := ℝ) hw
  case transverse =>
    rintro _ ⟨r, hr, x, hx, rfl⟩ h0
    obtain ⟨L', hL', hsur⟩ := hder x hx r hr
    exact surjective_mfderiv_post (G := fun y => (P.height y, u y))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap L')
      (HasFDerivAt.prodMap _ (hasFDerivAt_id (P.height (Φ r x))) hL')
      (surjective_id.prodMap hsur)
      ((hmd P.isCompactSide.contMDiff _).prodMk_space (hmd hu _))
      (k.transverse x hx r (hendJ hr) h0)
  case transverseDisc =>
    intro z hz
    obtain ⟨r, hr, x, hx, rfl⟩ := hBG hz
    obtain ⟨L', hL', hsur⟩ := hder x (hAK hx) r hr
    exact surjective_mfderiv_post (G := fun y => (u y, (F.disc y).im))
      (L'.prodMap (ContinuousLinearMap.id ℝ ℝ))
      (HasFDerivAt.prodMap _ hL' (hasFDerivAt_id ((F.disc (Φ r x)).im)))
      (hsur.prodMap surjective_id) ((hmd hu _).prodMk_space (hmd hd _))
      (k.transverse_disc x (hAK hx) r (hendJ hr)
        ((k.mem_discSet x (hAK hx) r (hendJ hr)).2 hx))
  case transverseEdge =>
    intro z hz h0
    obtain ⟨r, hr, x, hx, rfl⟩ := hBG hz
    obtain ⟨L', hL', hsur⟩ := hder x (hAK hx) r hr
    exact surjective_mfderiv_post (G := fun y => (P.height y, u y, (F.disc y).im))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (L'.prodMap (ContinuousLinearMap.id ℝ ℝ)))
      (HasFDerivAt.prodMap _ (hasFDerivAt_id (P.height (Φ r x)))
        (HasFDerivAt.prodMap _ hL' (hasFDerivAt_id ((F.disc (Φ r x)).im))))
      (surjective_id.prodMap (hsur.prodMap surjective_id))
      ((hmd P.isCompactSide.contMDiff _).prodMk_space ((hmd hu _).prodMk_space (hmd hd _)))
      (k.transverse_edge x (hAK hx) r (hendJ hr)
        ((k.mem_discSet x (hAK hx) r (hendJ hr)).2 hx) h0)
  case keptSwept =>
    rintro _ ⟨hm, r, hr, x, hx, rfl⟩
    refine ⟨r, ?_, x, hx, rfl⟩
    have ha := hB x hx r (hinJ hr) hm
    by_contra hne
    have hr' : r ∈ Ioo 0 c := ⟨hr.1.lt_of_ne fun h' => hne (.inl h'.symm),
      hr.2.lt_of_ne fun h' => hne (.inr h')⟩
    exact (hstrip.ge ⟨r, hr', x, ha, rfl⟩).2 hm
  case swept =>
    intro z hzs hzn
    by_cases hzX : z ∈ X
    · obtain ⟨r, hr, x, hx, rfl⟩ := hzX
      have hr' : r ∈ Ioo 0 c := ⟨hr.1.lt_of_ne fun h' => hzn (.inr ⟨r, .inl h'.symm, x, hx, rfl⟩),
        hr.2.lt_of_ne fun h' => hzn (.inr ⟨r, .inr h', x, hx, rfl⟩)⟩
      have hxA : x ∉ A := fun ha => hzn (.inl (hstrip.ge ⟨r, hr', x, ha, rfl⟩))
      filter_upwards [k.eventually_mem x hx r (hinJ hr), hpos x hx hxA r (hinJ hr),
        hu.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds
          (show u (Φ r x) ∈ Ioo 0 c by
            rw [show u (Φ r x) = r from k.value x hx r (hinJ hr)]; exact hr'))]
        with y hy hq hyu hys
      exact iff_of_true ((hy hys _ hinJ).2 ⟨Ioo_subset_Icc_self hyu, hq.le⟩)
        (mem_image2_of_mem hr hx)
    · filter_upwards [(himage isCompact_Icc).isClosed.isOpen_compl.mem_nhds hzX] with y hy _
      exact iff_of_false hy hzX
  case sweptDisc =>
    intro z hz
    obtain ⟨r, hr, x, hx, rfl⟩ := hstrip.le hz
    have hrJ := hinJ (Ioo_subset_Icc_self hr)
    filter_upwards [k.eventually_mem x (hAK hx) r hrJ, hnear x hx r hrJ,
      hu.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds
        (show u (Φ r x) ∈ Ioo 0 c by
          rw [show u (Φ r x) = r from k.value x (hAK hx) r hrJ]; exact hr))]
      with y hy hq hyu hys
    rw [hy hys _ hinJ, and_iff_right (Ioo_subset_Icc_self hyu), hq]
  case sweptPatches =>
    intro z hz
    obtain ⟨r, hr, x, hx, hxA, rfl⟩ := hGB hz
    filter_upwards [k.eventually_mem x hx r (hendJ hr), hpos x hx hxA r (hendJ hr)]
      with y hy hq hys
    rw [hy hys _ hinJ, (mul_sub_iff hc).2.2, and_iff_left hq.le]
  case sweptArcs =>
    intro z hz
    obtain ⟨r, hr, x, hx, rfl⟩ := hBG hz
    filter_upwards [k.eventually_mem x (hAK hx) r (hendJ hr), hnear x hx r (hendJ hr)]
      with y hy hq hys
    rw [hy hys _ hinJ, (mul_sub_iff hc).2.2, hq]
  case removed =>
    obtain ⟨hcu, hiu, huA, himu⟩ := upperPoint_spec
    have hup : MapsTo upperPoint (Icc 0 1) (closedBall 0 1) :=
      fun r hr => upper_subset (huA.subset ⟨r, hr, rfl⟩)
    let Ψ : ℝ × ℝ → N := fun p => Φ p.1 (f (upperPoint p.2))
    have hKup : ∀ t ∈ Icc (0 : ℝ) 1, f (upperPoint t) ∈ K :=
      fun t ht => mem_image_of_mem f (hup ht)
    have heq : Ψ '' (Ioo 0 c ×ˢ Ioo (0 : ℝ) 1) = (D \ B) ∩ {y | 0 < P.height y} := by
      rw [hstrip]
      ext y
      constructor
      · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
        have hrJ := hinJ (Ioo_subset_Icc_self hr)
        refine ⟨⟨r, hr, _, mem_image_of_mem f
          (huA.subset ⟨t, Ioo_subset_Icc_self ht, rfl⟩), rfl⟩, ?_⟩
        refine (show 0 ≤ P.height (Φ r (f (upperPoint t))) from
          k.mem_side _ (hKup t (Ioo_subset_Icc_self ht)) r hrJ).lt_of_ne fun h0 => ?_
        have h0' := (k.height_eq_zero _ (hKup t (Ioo_subset_Icc_self ht)) r hrJ).1 h0.symm
        obtain ⟨w, hw, hwe⟩ := h.inter_edge.le ⟨hKup t (Ioo_subset_Icc_self ht), h0'⟩
        rw [h.isDiscMap.injOn (mem_closedBall_zero_iff.2 hw.1.le)
          (hup (Ioo_subset_Icc_self ht)) hwe] at hw
        exact (himu t ht).not_ge hw.2
      · rintro ⟨⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩, hpos'⟩
        obtain ⟨t, ht, rfl⟩ := huA.ge hw
        refine ⟨(r, t), ⟨hr, ?_⟩, rfl⟩
        have hne : (upperPoint t).im ≠ 0 := fun h0 => by
          refine (show 0 < P.height (Φ r (f (upperPoint t))) from hpos').ne'
            ((k.height_eq_zero _ (hKup t ht) r (hinJ (Ioo_subset_Icc_self hr))).2
              (h.inter_edge.ge ⟨_, ⟨hw.1, h0.le⟩, rfl⟩).2)
        exact ⟨ht.1.lt_of_ne fun h' => hne (by subst h'; simp [upperPoint]),
          ht.2.lt_of_ne fun h' => hne (by subst h'; norm_num [upperPoint])⟩
    rw [← heq]
    have hΨi : InjOn Ψ (Icc 0 c ×ˢ Icc (0 : ℝ) 1) := fun p hp p' hp' he => by
      have hv : p.1 = p'.1 := by
        rw [← k.value _ (hKup _ hp.2) _ (hinJ hp.1), ← k.value _ (hKup _ hp'.2) _ (hinJ hp'.1)]
        exact congrArg u he
      refine Prod.ext hv (hiu hp.2 hp'.2 (h.isDiscMap.injOn (hup hp.2) (hup hp'.2) ?_))
      simp only [Ψ, ← hv] at he
      simpa [← k.flow_add, k.flow_zero] using congrArg (Φ (-p.1)) he
    have := contractibleSpace_image_convex (g := Ψ)
      ((isCompact_Icc (a := (0 : ℝ)) (b := c)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      (k.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
        ((h.isDiscMap.continuousOn.comp hcu hup).comp continuous_snd.continuousOn
          fun p hp => hp.2)))
      hΨi (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      ((convex_Ioo _ _).prod (convex_Ioo _ _))
      ⟨(c / 2, 1 / 2), ⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
    infer_instance
  case loops =>
    have hball : ∀ r ∈ ({0, c} : Set ℝ),
        (G \ B) ∩ {y | 0 < P.height y} ∩ {y | u y = r} = (Φ r ∘ f) '' ball 0 1 := fun r hr => by
      ext y
      constructor
      · rintro ⟨⟨hy, hpos'⟩, hyu⟩
        obtain ⟨r', hr', _, ⟨w, hw, rfl⟩, hxA, rfl⟩ := hGB hy
        have hwK := mem_image_of_mem f hw
        obtain rfl : r' = r := (k.value _ hwK r' (hendJ hr')).symm.trans hyu
        refine ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h1 => ?_), rfl⟩
        rcases le_total 0 w.im with him | him
        · exact hxA (mem_image_of_mem f ⟨h1, him⟩)
        · exact (show 0 < P.height (Φ r' (f w)) from hpos').ne'
            ((k.height_eq_zero _ hwK r' (hendJ hr')).2 (h.inter_edge.ge ⟨w, ⟨h1, him⟩, rfl⟩).2)
      · rintro ⟨w, hw, rfl⟩
        have hwb := ball_subset_closedBall hw
        have hwK := mem_image_of_mem f hwb
        have hnot : ∀ w', ‖w'‖ = 1 → f w' ≠ f w := fun w' h1 he => by
          rw [h.isDiscMap.injOn (mem_closedBall_zero_iff.2 h1.le) hwb he] at h1
          exact (mem_ball_zero_iff.1 hw).ne h1
        refine ⟨⟨⟨⟨r, hr, f w, hwK, rfl⟩, fun hm => ?_⟩, ?_⟩, k.value _ hwK r (hendJ hr)⟩
        · obtain ⟨w', hw', he⟩ := hB _ hwK r (hendJ hr) hm
          exact hnot w' hw'.1 he
        · refine (show 0 ≤ P.height (Φ r (f w)) from k.mem_side _ hwK r (hendJ hr)).lt_of_ne
            fun h0 => ?_
          obtain ⟨w', hw', he⟩ :=
            h.inter_edge.le ⟨hwK, (k.height_eq_zero _ hwK r (hendJ hr)).1 h0.symm⟩
          exact hnot w' hw'.1 he
    have hpiece : ∀ r ∈ ({0, c} : Set ℝ), ContractibleSpace ((Φ r ∘ f) '' ball 0 1) :=
      fun r hr => contractibleSpace_image_convex (isCompact_closedBall (0 : ℂ) 1)
        ((k.continuous.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
          h.isDiscMap.continuousOn)
        (fun a ha b hb hab => h.isDiscMap.injOn ha hb (by
          simpa [← k.flow_add, k.flow_zero] using congrArg (Φ (-r)) hab))
        ball_subset_closedBall (convex_ball _ _) ⟨0, mem_ball_self one_pos⟩
    intro x
    refine subsingleton_fundamentalGroup_of_components (fun y hy => ?_) x
    obtain ⟨r, hr, a, ha, -, hay⟩ := hGB hy.1
    have hyr : u y = r := hay ▸ k.value a ha r (hendJ hr)
    have hcover : (G \ B) ∩ {y | 0 < P.height y} ⊆
        {y | u y = r} ∪ ⋃ r' ∈ ({0, c} : Set ℝ) \ {r}, {y | u y = r'} := fun z hz => by
      obtain ⟨e, he, b, hb, -, rfl⟩ := hGB hz.1
      by_cases her : e = r
      · exact .inl (her ▸ k.value b hb e (hendJ he))
      · exact .inr (mem_biUnion (show e ∈ ({0, c} : Set ℝ) \ {r} from ⟨he, her⟩)
          (k.value b hb e (hendJ he)))
    have := hpiece r hr
    rw [connectedComponentIn_eq_inter (isClosed_eq hu.continuous continuous_const)
      ((toFinite _).isClosed_biUnion fun r' _ => isClosed_eq hu.continuous continuous_const) hcover
      ?_ ?_ ⟨hy, hyr⟩, hball r hr]
    · infer_instance
    · refine eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨-, hz, hz'⟩
      obtain ⟨r', hr', hz'⟩ := mem_iUnion₂.1 hz'
      exact hr'.2 (hz'.symm.trans hz)
    · rw [hball r hr]
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  case simply =>
    intro x hx
    rcases hcomp x hx with he | he <;> rw [he] <;> infer_instance
  case crossings =>
    intro x hx hcore
    have key : ∀ (S : Set N) (r : ℝ), r ∈ ({0, c} : Set ℝ) →
        ((∃ i, (S ∩ {y | F.core i y = 0}).Nonempty) ∨ 2 ≤ (S ∩ P.sutures).ncard) →
        connectedComponentIn (B ∪ G) x = S ∪ Φ r '' K →
        2 ≤ (connectedComponentIn (B ∪ G) x ∩ P.sutures).ncard := fun S r hr hS he => by
      rcases hS with ⟨i, y, hy, hy0⟩ | hS
      · exact absurd hy0 (disjoint_left.1 (hcore i) (he.ge (.inl hy)))
      rw [he, union_inter_distrib_right, show Φ r '' K ∩ P.sutures = ∅ from ?_, union_empty]
      · exact hS
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨a, ha, rfl⟩, hy⟩
      exact k.off_sutures a ha r (hendJ hr) hy
    exact (hcomp x hx).elim (key L 0 (.inl rfl) hLs) (key R c (.inr rfl) hRs)
  case split =>
    rw [hU]
    intro hp
    have hne : ∀ r, (Φ r '' K).Nonempty := fun r =>
      ⟨_, mem_image_of_mem _ (mem_image_of_mem f (mem_closedBall_self zero_le_one))⟩
    obtain ⟨y, -, hy⟩ := isPreconnected_closed_iff.1 hp C₁ C₂ hC₁c hC₂c subset_rfl
      ⟨_, .inl (.inr (hne 0).some_mem), .inr (hne 0).some_mem⟩
      ⟨_, .inr (.inr (hne c).some_mem), .inr (hne c).some_mem⟩
    exact hCd.subset hy

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A half disc is one also for a second frame that agrees with the first near the arc, if the
discs of the second meet it in the arc alone and its cores are negative on it. -/
theorem IsHalfDisc.exists_of_eventuallyEq (h : F.IsHalfDisc φ D s f) {F' : Frame O P}
    (hdisc : ∀ x ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, F'.disc =ᶠ[𝓝 x] F.disc)
    (hinter : f '' closedBall 0 1 ∩ discSet P F'.core F'.disc =
      f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hneg : ∀ x ∈ f '' closedBall 0 1, ∀ i, F'.core i x < 0) :
    ∃ D' : Set N, F'.IsHalfDisc φ D' s f := by
  obtain ⟨hcu, -, huA, -⟩ := upperPoint_spec
  have hA : f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ discSet P F'.core F'.disc :=
    hinter ▸ inter_subset_right
  have hpre : IsPreconnected (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) :=
    (huA ▸ isPreconnected_Icc.image _ hcu).image _ (h.isDiscMap.continuousOn.mono upper_subset)
  have h1 : f 1 ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := mem_image_of_mem f ⟨by simp, by simp⟩
  refine ⟨connectedComponentIn (discSet P F'.core F'.disc) (f 1), {
    h with
    mem_discs := mem_image_of_mem _ (hA h1)
    inter_discSet := hinter
    arc_subset := hpre.subset_connectedComponentIn h1 hA
    core_neg := hneg
    transverse := fun x hx => ?_
    transverse_edge := fun x hx h0 => ?_
    eventually_mem_arc := fun x hx => ?_ }⟩
  · have hev : (fun y => ((φ y).im, (F'.disc y).im)) =ᶠ[𝓝 x]
        fun y => ((φ y).im, (F.disc y).im) := (hdisc x hx).mono fun y hy => by
      show ((φ y).im, (F'.disc y).im) = _
      rw [hy]
    rw [hev.mfderiv_eq]
    exact h.transverse x hx
  · have hev : (fun y => (P.height y, (φ y).im, (F'.disc y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, (φ y).im, (F.disc y).im) := (hdisc x hx).mono fun y hy => by
      show (P.height y, (φ y).im, (F'.disc y).im) = _
      rw [hy]
    rw [hev.mfderiv_eq]
    exact h.transverse_edge x hx h0
  · filter_upwards [hdisc x hx, h.eventually_mem_arc x hx] with y hy hy'
    rwa [hy]

/-- The arc divides the disc into two discs, which `Im φ` tells apart near the arc. -/
theorem IsHalfDisc.exists_sides (h : F.IsHalfDisc φ D s f) (hφ : P.IsSheet φ) :
    ∃ L R : Set N, (∀ S ∈ ({L, R} : Set (Set N)),
        IsPreconnected (S \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∧
        ∃ p : ℂ → N, IsDiscMap p ∧ p '' closedBall 0 1 = S ∧
          p '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} = f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∧
          p '' sphere 0 1 = S ∩ {y | P.height y = 0 ∨ ∃ i, F.core i y = 0} ∪
            f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∧
      L ∪ R = D ∧ L ∩ R = f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∧
      ∀ a ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im},
        ∀ᶠ y in 𝓝 a, y ∈ D → (y ∈ L ↔ (φ y).im ≤ 0) ∧ (y ∈ R ↔ 0 ≤ (φ y).im) := by
  obtain ⟨Φ, q, c, k⟩ := h.exists_collar hφ
  set A : Set N := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hc := k.pos
  have hAK : A ⊆ f '' closedBall 0 1 := image_mono upper_subset
  have h0 : Φ 0 '' A = A := by simp [funext k.flow_zero]
  have htJ : (0 : ℝ) ∈ Icc (-(2 * c)) (2 * c) := ⟨by linarith, by linarith⟩
  obtain ⟨L, R, hS, hu, hi, hlo, hhi⟩ :=
    k.exists_halves h (show (0 : ℝ) ∈ Ioo (-(2 * c)) (2 * c) from ⟨by linarith, by linarith⟩)
  rw [h0] at hi
  refine ⟨L, R, fun S hSm => ?_, hu, hi, fun a ha => ?_⟩
  · obtain ⟨-, -, hp, hq⟩ := hS S hSm
    rw [h0] at hp hq
    exact ⟨hp, hq⟩
  filter_upwards [(k.flow_zero a) ▸ k.eventually_mem a (hAK ha) 0 htJ,
    k.eventually_level a (F.subset_discSet h.mem_discs (h.arc_subset ha)),
    (Complex.continuous_im.comp k.continuous_sheet).continuousAt.eventually
      (Ioo_mem_nhds (show -(2 * c) < (φ a).im by
        simp [show φ a = 1 from (h.subset_sheet (hAK ha)).2]; linarith)
      (show (φ a).im < 2 * c by
        simp [show φ a = 1 from (h.subset_sheet (hAK ha)).2]; linarith))] with y hy hq hyu hyD
  have hyd := F.subset_discSet h.mem_discs hyD
  rw [show F.disc y = 1 from hyd.2, Complex.arg_one, mul_zero] at hq
  obtain ⟨r, hr, b, hb, rfl⟩ := (hy hyd.1.1 _ subset_rfl).2 ⟨Ioo_subset_Icc_self hyu, hq.ge⟩
  have hbA := (k.mem_discSet b hb r hr).1 hyd
  rw [k.value b hb r hr]
  have honly : Φ r b ∈ L → Φ r b ∈ R → r = 0 := fun h1 h2 => by
    rw [← k.value b hb r hr]
    simp [show φ (Φ r b) = 1 from (h.subset_sheet (hAK (hi.subset ⟨h1, h2⟩))).2]
  rcases lt_trichotomy r 0 with hlt | rfl | hlt
  · have h1 := hlo ⟨r, ⟨hr.1, hlt⟩, b, hbA, rfl⟩
    exact ⟨iff_of_true h1 hlt.le, iff_of_false (fun h2 => hlt.ne (honly h1 h2)) hlt.not_ge⟩
  · rw [k.flow_zero]
    exact ⟨iff_of_true (hi.ge hbA).1 le_rfl, iff_of_true (hi.ge hbA).2 le_rfl⟩
  · have h2 := hhi ⟨r, ⟨hlt, hr.2⟩, b, hbA, rfl⟩
    exact ⟨iff_of_false (fun h1 => hlt.ne' (honly h1 h2)) hlt.not_ge, iff_of_true h2 hlt.le⟩

/-- A half disc of the sheet with the disc reaching a core or crossing the sutures twice on each
side of its arc gives a frame that is lower in the leading entries. -/
theorem IsHalfDisc.exists_leadingLT (h : F.IsHalfDisc φ D s f) (hφ : P.IsSheet φ)
    (hsides : ∀ x ∈ D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im},
      (∃ i, (connectedComponentIn (D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) x ∩
        {y | F.core i y = 0}).Nonempty) ∨
        2 ≤ (connectedComponentIn (D \ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) x ∩
          P.sutures).ncard) :
    ∃ F' : Frame O P,
      (∃ e : Fin F'.card ≃ Fin F.card, ∀ i, F'.core i = F.core (e i) ∧
        F'.label i = F.label (e i)) ∧
      LeadingLT O F'.leading F.leading := by
  obtain ⟨Φ, q, c, k⟩ := h.exists_collar hφ
  obtain ⟨b, B, G, X, hR, hsplit⟩ := k.exists_isReroute h hφ hsides
  exact hR.exists_leadingLT hsplit

end Frame

end Canon.Sutured

end
