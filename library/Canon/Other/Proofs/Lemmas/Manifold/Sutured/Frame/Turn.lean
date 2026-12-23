import Canon.Other.Proofs.Lemmas.Manifold.CurveCriticalValues
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Turn.DiscShift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CriticalOnLevel

/-!
# A frame in general position for a sheet

The discs of a frame turned by a small angle are those of a frame with the same cores and the same
measure. For almost every small angle a sheet that is transversal to the edges of the cores is
transversal to the turned discs, also where these reach the cores, and misses their crossings with
the sutures. Small turns keep the discs transversal to the levels of the height on compact parts
of the edges of the cores.

Route: a homeomorphism that keeps the piece, its parts and the cores carries the discs to the
turned ones. The bad angles are the critical values of the turn on the sheet, on its rim and on its
curves on the edges of the cores, and its values at the crossings of the rim with the sutures, null
sets all.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_null_turns`
* `Canon.Sutured.Frame.exists_generalPosition_of_transverse`
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} (F : Frame O P) {φ : N → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A homeomorphism of the manifold takes components to components. -/
private theorem image_components (T : N ≃ₜ N) {A B : Set N} (h : T '' A = B) :
    connectedComponentIn B '' B = (T '' ·) '' (connectedComponentIn A '' A) := by
  subst h
  rw [image_image, image_image]
  exact image_congr fun x hx => (T.image_connectedComponentIn hx).symm

/-- Three functions are independent where the pair of two of them and the third are. -/
private theorem surjective_triple {f g k : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x) (h : Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((f y, g y), k y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (f y, g y, k y)) x) := fun p => by
  obtain ⟨a, b, c⟩ := (show ℝ × ℝ × ℝ from p)
  obtain ⟨w, hw⟩ := h ((a, b), c)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1
    ((mfderiv_pair_apply (hf.prodMk_space hg) hk w).symm.trans hw)
  obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply hf hg w).symm.trans e1)
  exact ⟨w, (mfderiv_pair_apply hf (hg.prodMk_space hk) w).trans
    (Prod.ext e3 ((mfderiv_pair_apply hg hk w).trans (Prod.ext e4 e2)))⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- On the turned level an independent turn gives the imaginary part any value on a vector. -/
private theorem IndependentTurn.exists_im {x : N} {t : ℝ} (hI : F.IndependentTurn x)
    (ht : |t| < 1 / 4) (hx : turnedMap F.disc t x = 1) (p b c : ℝ) (d : Fin F.card → ℝ) :
    ∃ w : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turnedMap F.disc t y).im) x w = p ∧
      (P.height x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x w = b) ∧
      (x ∈ P.sutures → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x w = c) ∧
      ∀ i, F.core i x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x w = d i := by
  obtain ⟨w, hw, hrest⟩ := hI (p / (2 * π)) b c d
  refine ⟨w, ?_, hrest⟩
  rw [(hasMFDerivAt_im_turnedMap F.contMDiff ht hx).mfderiv]
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (F.disc y)) x
  have h : D w = p / (2 * π) := hw
  show 2 * π * D w = p
  rw [h]
  field_simp

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The frame with the turned discs, carried there by a homeomorphism that keeps all the rest. -/
private theorem exists_frame_of_shift {t : ℝ} (ht : |t| < 1 / 4) (T : N ≃ₜ N)
    (hside : ∀ x, 0 ≤ P.height (T x) ↔ 0 ≤ P.height x)
    (hedge : ∀ x, P.height (T x) = 0 ↔ P.height x = 0)
    (hcore : ∀ i x, (F.core i (T x) ≤ 0 ↔ F.core i x ≤ 0) ∧
      (F.core i (T x) = 0 ↔ F.core i x = 0))
    (hsut : ∀ x, T x ∈ P.sutures ↔ x ∈ P.sutures)
    (hset : T '' discSet P F.core F.disc = discSet P F.core (turnedMap F.disc t))
    (hI : ∀ x ∈ discSet P F.core (turnedMap F.disc t), F.IndependentTurn x) :
    ∃ F' : Frame O P, F'.measure = F.measure ∧ F'.disc = turnedMap F.disc t ∧
      discSet P F'.core F'.disc = discSet P F.core (turnedMap F.disc t) ∧
      ∃ e : Fin F'.card ≃ Fin F.card,
        ∀ i, F'.core i = F.core (e i) ∧ F'.label i = F.label (e i) := by
  set ψ := turnedMap F.disc t
  have hpos : ∀ x, 0 < P.height (T x) ↔ 0 < P.height x := fun x => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
    exact and_congr (hside x) (not_congr (eq_comm.trans ((hedge x).trans eq_comm)))
  have hneg : ∀ i x, F.core i (T x) < 0 ↔ F.core i x < 0 := fun i x => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
    exact and_congr (hcore i x).1 (not_congr (hcore i x).2)
  have hdisc : ∀ x, x ∈ offCores P F.core → (ψ (T x) = 1 ↔ F.disc x = 1) := fun x hx => by
    have hx' : T x ∈ offCores P F.core :=
      ⟨(hside x).2 hx.1, fun i => (hcore i x).1.2 (hx.2 i)⟩
    have h : T x ∈ discSet P F.core ψ ↔ x ∈ discSet P F.core F.disc := by
      rw [← hset]; exact T.injective.mem_set_image
    exact ⟨fun h1 => (h.1 ⟨hx', h1⟩).2, fun h1 => (h.2 ⟨hx, h1⟩).2⟩
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := contMDiff_turnedMap F.contMDiff t
  have him : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x := fun x =>
    (Complex.imCLM.contMDiff.comp hψ).mdifferentiableAt (by simp)
  have hh : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x := fun x =>
    P.isCompactSide.contMDiff.mdifferentiableAt (by simp)
  have hσ : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.sign x := fun x =>
    P.contMDiff_sign.mdifferentiableAt (by simp)
  have hk : ∀ i x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x := fun i x =>
    (F.isStage i).isCompactSide.contMDiff.mdifferentiableAt (by simp)
  have hcompT : ∀ x ∈ discSet P F.core ψ, ∃ y ∈ discSet P F.core F.disc, T y = x :=
    fun x hx => hset.superset hx
  have hregions : T '' {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y ≠ 1} =
      {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ ψ y ≠ 1} := by
    ext x
    obtain ⟨y, rfl⟩ := T.surjective x
    rw [T.injective.mem_set_image]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨(hpos y).2 h0, fun i => (hneg i y).2 (h1 i),
        fun h => h2 ((hdisc y ⟨h0.le, fun i => (h1 i).le⟩).1 h)⟩
    · rintro ⟨h0, h1, h2⟩
      have hy0 := (hpos y).1 h0
      have hy1 := fun i => (hneg i y).1 (h1 i)
      exact ⟨hy0, hy1, fun h => h2 ((hdisc y ⟨hy0.le, fun i => (hy1 i).le⟩).2 h)⟩
  let F' : Frame O P :=
    { F with
      disc := ψ
      contMDiff := hψ
      norm_eq_one := fun x hx => by
        show ‖F.disc x * _‖ = 1
        rw [norm_mul, F.norm_eq_one x hx, Circle.norm_coe, mul_one]
      regular := fun x hx h0 => by
        obtain ⟨w, hw, -⟩ := (hI x hx).exists_im F ht hx.2 1 0 0 0
        rw [h0] at hw
        exact zero_ne_one (α := ℝ) hw
      transverse_edge := fun x hx h0 p => by
        obtain ⟨a, b⟩ := (show ℝ × ℝ from p)
        obtain ⟨w, hw, hb, -⟩ := (hI x hx).exists_im F ht hx.2 b a 0 0
        exact ⟨w, (mfderiv_pair_apply (hh x) (him x) w).trans (Prod.ext (hb h0) hw)⟩
      transverse_sutures := fun x hx h0 hs p => by
        obtain ⟨a, b, c⟩ := (show ℝ × ℝ × ℝ from p)
        obtain ⟨w, hw, hb, hc, -⟩ := (hI x hx).exists_im F ht hx.2 c a b 0
        exact ⟨w, (mfderiv_pair_apply (hh x) ((hσ x).prodMk_space (him x)) w).trans
          (Prod.ext (hb h0) ((mfderiv_pair_apply (hσ x) (him x) w).trans
            (Prod.ext (hc ⟨h0, hs⟩) hw)))⟩
      transverse_core := fun i x hx hi p => by
        obtain ⟨a, b⟩ := (show ℝ × ℝ from p)
        obtain ⟨w, hw, -, -, hd⟩ := (hI x hx).exists_im F ht hx.2 b 0 0 fun _ => a
        exact ⟨w, (mfderiv_pair_apply (hk i x) (him x) w).trans (Prod.ext (hd i hi) hw)⟩
      transverse_mouth := fun i x hx h0 hi p => by
        obtain ⟨a, b, c⟩ := (show ℝ × ℝ × ℝ from p)
        obtain ⟨w, hw, hb, -, hd⟩ := (hI x hx).exists_im F ht hx.2 c a 0 fun _ => b
        exact ⟨w, (mfderiv_pair_apply (hh x) ((hk i x).prodMk_space (him x)) w).trans
          (Prod.ext (hb h0) ((mfderiv_pair_apply (hk i x) (him x) w).trans
            (Prod.ext (hd i hi) hw)))⟩
      isDisc := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hcompT x hx
        obtain ⟨e⟩ := F.isDisc y hy
        rw [← hset, ← T.image_connectedComponentIn hy]
        exact ⟨(T.image _).symm.trans e⟩
      simplyConnected := fun x h0 hkx hx => by
        obtain ⟨y, hy, rfl⟩ := hregions.superset (show x ∈ _ from ⟨h0, hkx, hx⟩)
        rw [← hregions, ← T.image_connectedComponentIn hy]
        have := F.simplyConnected y hy.1 hy.2.1 hy.2.2
        exact (T.image _).symm.toHomotopyEquiv.simplyConnectedSpace
      isPreconnected_collar := fun i => by
        convert (F.isPreconnected_collar i).image T T.continuous.continuousOn using 1
        ext x
        obtain ⟨y, rfl⟩ := T.surjective x
        rw [T.injective.mem_set_image]
        have hoff : F.core i y = 0 → 0 < P.height y → y ∈ offCores P F.core := fun h h0 =>
          ⟨h0.le, fun j => by
            by_cases hji : j = i
            · exact hji ▸ h.le
            · exact le_of_not_gt fun hj => (F.disjoint hji).le_bot ⟨hj.le, h.ge⟩⟩
        constructor
        · rintro ⟨h0, h1, h2⟩
          have hy0 := (hpos y).1 h0
          have hy1 := (hcore i y).2.1 h1
          exact ⟨hy0, hy1, fun h => h2 ((hdisc y (hoff hy1 hy0)).2 h)⟩
        · rintro ⟨h0, h1, h2⟩
          exact ⟨(hpos y).2 h0, (hcore i y).2.2 h1, fun h => h2 ((hdisc y (hoff h1 h0)).1 h)⟩
      isPreconnected_bottom := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hcompT x hx
        rw [← hset, ← T.image_connectedComponentIn hy]
        convert (F.isPreconnected_bottom y hy).image T T.continuous.continuousOn using 1
        rw [image_inter T.injective]
        congr 1
        ext z
        obtain ⟨v, rfl⟩ := T.surjective z
        rw [T.injective.mem_set_image]
        exact exists_congr fun i => (hcore i v).2
      two_le_crossings := fun x hx hd => by
        obtain ⟨y, hy, rfl⟩ := hcompT x hx
        rw [← hset, ← T.image_connectedComponentIn hy] at hd ⊢
        refine (F.two_le_crossings y hy fun i => disjoint_left.2 fun v hv hv' =>
          disjoint_left.1 (hd i) (mem_image_of_mem T hv) ((hcore i v).2.2 hv')).trans_eq ?_
        rw [← ncard_image_of_injective _ T.injective, image_inter T.injective]
        congr 2
        ext z
        obtain ⟨v, rfl⟩ := T.surjective z
        rw [T.injective.mem_set_image]
        exact (hsut v).symm }
  refine ⟨F', ?_, rfl, rfl, Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩
  -- the measure is natural
  have hinj : Injective (T '' · : Set N → Set N) := T.injective.image_injective
  have hinter : ∀ A : Set N, T '' A ∩ P.sutures = T '' (A ∩ P.sutures) := fun A => by
    rw [image_inter T.injective]
    congr 1
    ext z
    obtain ⟨v, rfl⟩ := T.surjective z
    rw [T.injective.mem_set_image]
    exact hsut v
  have hcard : ∀ A : Set N, (T '' A ∩ P.sutures).ncard = (A ∩ P.sutures).ncard := fun A => by
    rw [hinter, ncard_image_of_injective _ T.injective]
  have hdiscs : F'.discs = (T '' ·) '' F.discs := image_components T hset
  have hsq : F'.squares = (T '' ·) '' F.squares := by
    ext E
    show E ∈ F'.discs ∧ (∃ i, (E ∩ {y | F.core i y = 0}).Nonempty) ↔ _
    rw [hdiscs]
    constructor
    · rintro ⟨⟨D, hD, rfl⟩, i, z, ⟨v, hv, rfl⟩, hz⟩
      exact ⟨D, ⟨hD, i, v, hv, (hcore i v).2.1 hz⟩, rfl⟩
    · rintro ⟨D, ⟨hD, i, v, hv, hv0⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hD, i, T v, mem_image_of_mem T hv, (hcore i v).2.2 hv0⟩
  have hfree : F'.freeDiscs = (T '' ·) '' F.freeDiscs := by
    show F'.discs \ F'.squares = _
    rw [hdiscs, hsq, ← image_sdiff hinj]
    rfl
  have hposD : F'.posDiscs = (T '' ·) '' F.posDiscs := by
    ext E
    show E ∈ F'.freeDiscs ∧ 2 < (E ∩ P.sutures).ncard ↔ _
    rw [hfree]
    constructor
    · rintro ⟨⟨D, hD, rfl⟩, h⟩
      exact ⟨D, ⟨hD, (hcard D).symm ▸ h⟩, rfl⟩
    · rintro ⟨D, ⟨hD, h⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hD, (hcard D).symm ▸ h⟩
  have hregs : F'.regions = (T '' ·) '' F.regions := image_components T hregions
  have hposR : F'.posRegions = (T '' ·) '' F.posRegions := by
    ext E
    show E ∈ F'.regions ∧ (∃ D ∈ F'.posDiscs, (closure E ∩ D).Nonempty) ↔ _
    rw [hregs, hposD]
    constructor
    · rintro ⟨⟨R, hR, rfl⟩, _, ⟨D, hD, rfl⟩, h⟩
      rw [← T.image_closure, ← image_inter T.injective, image_nonempty] at h
      exact ⟨R, ⟨hR, D, hD, h⟩, rfl⟩
    · rintro ⟨R, ⟨hR, D, hD, h⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hR, T '' D, mem_image_of_mem _ hD, ?_⟩
      rw [← T.image_closure, ← image_inter T.injective]
      exact h.image T
  have hsum : ∀ (A : Set (Set N)) (f : ℕ → ℕ),
      ∑ᶠ E ∈ (T '' ·) '' A, f (E ∩ P.sutures).ncard = ∑ᶠ D ∈ A, f (D ∩ P.sutures).ncard :=
    fun A f => (finsum_mem_image hinj.injOn).trans (finsum_mem_congr rfl fun D _ => by rw [hcard])
  have htot : F'.total = F.total := by
    show ∑ᶠ E ∈ F'.freeDiscs, _ = _
    rw [hfree]
    exact hsum _ fun k => k - 2
  have hcol : F'.collarIndex = F.collarIndex := by
    show ∑ᶠ E ∈ F'.squares, _ = _
    rw [hsq]
    exact hsum _ id
  simp only [measure, hcol, htot, hposD, hposR, hfree, ← image_sdiff hinj,
    ncard_image_of_injective _ hinj]
  rfl

variable [SigmaCompactSpace N]

omit [T2Space N] in
/-- The turns at which a sheet is not in general position are a null set. -/
theorem _root_.Canon.Sutured.Piece.IsSheet.exists_null_turns (hφ : P.IsSheet φ) {u : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) :
    ∃ B : Set ℝ, volume B = 0 ∧ ∀ x, 0 ≤ P.height x → φ x = 1 → u x ∉ B →
      x ∉ P.sutures ∧
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, u y)) x) ∧
      (P.height x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, u y)) x)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hh := fun x => P.isCompactSide.contMDiff.mdifferentiableAt (n := ∞) (x := x) (by simp)
  have him := fun x => hφ.contMDiff_im.mdifferentiableAt (n := ∞) (x := x) (by simp)
  have hud := fun x => hu.mdifferentiableAt (n := ∞) (x := x) (by simp)
  -- critical values on the sheet
  set S : Set N := {x | x ∈ univ ∧ (φ x).im = 0 ∧ (∃ z : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z ≠ (0 : ℝ)) ∧
    ∀ z : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z = (0 : ℝ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x z = (0 : ℝ)}
  have hS : volume (u '' S) = 0 := volume_image_critical_onLevel_space_eq_zero isOpen_univ
    hu.contMDiffOn hφ.contMDiff_im
  -- critical values on the rim
  set f : N → ℝ × ℝ := fun y => (P.height y, (φ y).im)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ f :=
    P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im
  have hR := volume_image_dependent_eq_zero hf hu
  -- the crossings of the rim with the sutures
  have hfin : (P.sutures ∩ φ ⁻¹' {1}).Finite := by
    refine ((P.isCompact_sutures.inter_right
      (isClosed_singleton.preimage hφ.contMDiff.continuous)).finite ?_)
    refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_
    obtain ⟨e, hpe, he⟩ := exists_submersionChart
      (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hφ.contMDiff_im))
      (hφ.transverse_sutures p hp.1.1 hp.1.2 hp.2) (k := 0) (by simp)
    refine ⟨e.source, e.open_source, ext fun q => ⟨fun hq => ?_, ?_⟩⟩
    · refine e.injOn hq.1 hpe (Prod.ext ?_ (Subsingleton.elim _ _))
      rw [he q hq.1, he p hpe]
      simp [hq.2.1.1, hq.2.1.2, hp.1.1, hp.1.2, show φ q = 1 from hq.2.2, show φ p = 1 from hp.2]
    · rintro rfl
      exact ⟨hpe, hp⟩
  refine ⟨u '' S ∪ u '' {x | f x = 0 ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f x) ∧
      ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (f y, u y)) x)} ∪
    u '' (P.sutures ∩ φ ⁻¹' {1}), measure_union_null (measure_union_null hS hR)
      ((hfin.image u).measure_zero volume), fun x hx h1 hB => ?_⟩
  rw [mem_union, mem_union, not_or, not_or] at hB
  obtain ⟨⟨hB1, hB2⟩, hB3⟩ := hB
  have hrim : P.height x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, u y)) x) := fun h0 =>
    surjective_triple (hh x) (him x) (hud x) (by_contra fun hn =>
      hB2 ⟨x, ⟨by simp [f, h0, h1], hφ.transverse x h0 h1, hn⟩, rfl⟩)
  refine ⟨fun hs => hB3 ⟨x, ⟨hs, h1⟩, rfl⟩, ?_, hrim⟩
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  obtain ⟨z, hz⟩ : ∃ z, A z ≠ 0 := by
    by_contra! hall
    exact hφ.regular x hx h1 (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv, hv'⟩ : ∃ v, A v = 0 ∧ B v ≠ 0 := by
    by_contra! hall
    exact hB1 ⟨x, ⟨mem_univ x, by simp [h1], ⟨z, hz⟩, hall⟩, rfl⟩
  intro p
  obtain ⟨a, b⟩ := (show ℝ × ℝ from p)
  refine ⟨(a / A z) • z + ((b - a / A z * B z) / B v) • v,
    (mfderiv_pair_apply (him x) (hud x) _).trans (Prod.ext ?_ ?_)⟩
  · show A _ = a
    rw [map_add, map_smul, map_smul, hv, smul_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ hz]
  · show B _ = b
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hv']
    ring

/-- **General position.** A frame has one with the same cores and labels and the same measure to
whose discs a sheet transversal to the edges of the cores is transversal, also on these, and whose
crossings with the sutures it misses. Where on given compact sets the discs, the cores and the
height are independent, so are the new discs. -/
theorem exists_generalPosition_of_transverse (hφ : P.IsSheet φ) {K : Fin F.card → Set N}
    (hK : ∀ i, IsCompact (K i))
    (hKtr : ∀ i, ∀ x ∈ K i, F.disc x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, F.core i y, (F.disc y).im)) x))
    (hcores : ∀ i x, 0 ≤ P.height x → F.core i x = 0 → φ x = 1 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, F.core i y)) x)) :
    ∃ F' : Frame O P, F'.measure = F.measure ∧
      (∃ e : Fin F'.card ≃ Fin F.card,
        (∀ i, F'.core i = F.core (e i) ∧ F'.label i = F.label (e i)) ∧
        ∀ i, ∀ x ∈ K (e i), x ∈ discSet P F'.core F'.disc → Surjective
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun y => (P.height y, F'.core i y, (F'.disc y).im)) x)) ∧
      (∀ x ∈ discSet P F'.core F'.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((φ y).im, (F'.disc y).im)) x)) ∧
      (∀ x ∈ discSet P F'.core F'.disc, P.height x = 0 → φ x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, (φ y).im, (F'.disc y).im)) x)) ∧
      (∀ i, ∀ x ∈ discSet P F'.core F'.disc, F'.core i x = 0 → φ x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => ((φ y).im, F'.core i y, (F'.disc y).im)) x)) ∧
      ∀ x ∈ discSet P F'.core F'.disc, x ∈ P.sutures → φ x ≠ 1 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨u, hu, huV⟩ := F.exists_turn_extension
  obtain ⟨B₀, hB₀, hgood⟩ := hφ.exists_null_turns hu
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  -- critical values on the curves of the sheet on the edges of the cores
  set C : Fin F.card → Set ℝ := fun i => u '' {x | ((φ x).im, F.core i x) = 0 ∧
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, F.core i y)) x) ∧
    ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (((φ y).im, F.core i y), u y)) x)}
  have hC : volume (⋃ i, C i) = 0 := measure_iUnion_null fun i =>
    volume_image_dependent_eq_zero (hφ.contMDiff_im.prodMk_space (hk i)) hu
  set B := B₀ ∪ ⋃ i, C i
  have hB : volume B = 0 := measure_union_null hB₀ hC
  -- small turns miss what is not independent on the given sets
  set bad : Fin F.card → Set N := fun i => (K i ∩ {x | 1 / 2 ≤ (F.disc x).re}) \
    {x | ∀ᶠ y in 𝓝 x,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (P.height z, F.core i z, u z)) y)}
  have hbad : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (Circle.exp (2 * π * t) : ℂ) ∉ F.disc '' bad i := by
    refine eventually_all.2 fun i => ?_
    have hc : IsCompact (bad i) := ((hK i).inter_right (isClosed_le continuous_const
      (Complex.continuous_re.comp F.contMDiff.continuous))).diff isOpen_setOfPred_eventually_nhds
    have hcont : Continuous fun t : ℝ => (Circle.exp (2 * π * t) : ℂ) := by fun_prop
    refine (hcont.tendsto 0).eventually
      ((hc.image F.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds ?_)
    simp only [mul_zero, Circle.exp_zero, Circle.coe_one, mem_compl_iff]
    rintro ⟨x, ⟨⟨hxK, -⟩, hxV⟩, hx1⟩
    have hxd := P.isCompactSide.contMDiff.mdifferentiableAt (x := x) (n := ∞) (by simp)
    have hxk := (hk i).mdifferentiableAt (x := x) (n := ∞) (by simp)
    have hxu := hu.mdifferentiableAt (x := x) (n := ∞) (by simp)
    have hxm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x :=
      (Complex.imCLM.contMDiff.comp F.contMDiff).mdifferentiableAt (by simp)
    refine hxV (eventually_surjective_mfderiv
      (P.isCompactSide.contMDiff.prodMk_space ((hk i).prodMk_space hu)) fun p => ?_)
    obtain ⟨a, b, c⟩ := (show ℝ × ℝ × ℝ from p)
    obtain ⟨w, hw⟩ := hKtr i x hxK hx1 (a, b, 2 * π * c)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply hxd (hxk.prodMk_space hxm) w).symm.trans hw)
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply hxk hxm w).symm.trans e2)
    refine ⟨w, (mfderiv_pair_apply hxd (hxk.prodMk_space hxu) w).trans
      (Prod.ext e1 ((mfderiv_pair_apply hxk hxu w).trans (Prod.ext e3 ?_)))⟩
    have him0 : (fun y => (turnedMap F.disc 0 y).im) = fun y => (F.disc y).im := by
      funext y; simp [turnedMap]
    have h0t : |(0 : ℝ)| < 1 / 4 := by norm_num
    rw [← him0, (hasMFDerivAt_im_turnedMap F.contMDiff h0t
      (turnedMap_eq_one_iff.2 (by simpa using hx1))).mfderiv] at e4
    rw [(huV x (by rw [hx1]; norm_num)).mfderiv_eq]
    exact mul_left_cancel₀ Real.two_pi_pos.ne' e4
  obtain ⟨r, hr, hev⟩ := Metric.eventually_nhds_iff.1 (F.eventually_discShift.and hbad)
  obtain ⟨t, ⟨ht0, htr⟩, htB⟩ : ∃ t ∈ Ioo 0 (min r (1 / 8)), t ∉ B := by
    by_contra! hall
    have := measure_mono_null (fun t ht => hall t ht) hB
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at this
    exact (lt_min hr (by norm_num)).not_ge this
  obtain ⟨htr, ht8⟩ := lt_min_iff.1 htr
  have ht : |t| < 1 / 4 := by rw [abs_of_pos ht0]; linarith
  have htB₀ : t ∉ B₀ := fun h => htB (.inl h)
  obtain ⟨⟨T, hside, hedge, hcore, hsut, -, hset, hI⟩, htbad⟩ :=
    hev (show dist t 0 < r by rwa [Real.dist_eq, sub_zero, abs_of_pos ht0])
  obtain ⟨F', hm, hdisc, hset', e, he⟩ :=
    F.exists_frame_of_shift ht T hside hedge hcore hsut hset hI
  have him : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x := fun x =>
    hφ.contMDiff_im.mdifferentiableAt (by simp)
  have hud : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x := fun x =>
    hu.mdifferentiableAt (by simp)
  have hh : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x := fun x =>
    P.isCompactSide.contMDiff.mdifferentiableAt (by simp)
  have hψ : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F'.disc y).im) x := fun x =>
    (Complex.imCLM.contMDiff.comp F'.contMDiff).mdifferentiableAt (by simp)
  -- on a turned disc the turn is `t`, and the new disc map moves with it
  have hu' : ∀ x ∈ discSet P F'.core F'.disc, u x = t ∧
      ∀ (w : TangentSpace (𝓡 3) x) (c : ℝ), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = c →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F'.disc y).im) x w = (2 * π * c : ℝ) := by
    intro x hx
    rw [hset'] at hx
    have h1 : F.disc x = (Circle.exp (2 * π * t) : ℂ) := turnedMap_eq_one_iff.1 hx.2
    have hre : 1 / 2 < (F.disc x).re := by
      rw [h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have hb : 2 * π * t < 1 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
      have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * t)
      nlinarith [Real.pi_pos, mul_pos Real.two_pi_pos ht0]
    refine ⟨((huV x hre).eq_of_nhds.trans (by rw [h1, turn_exp (ht.trans (by norm_num))])),
      fun w c hw => ?_⟩
    rw [(huV x hre).mfderiv_eq] at hw
    rw [hdisc, (hasMFDerivAt_im_turnedMap F.contMDiff ht hx.2).mfderiv]
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (F.disc y)) x
    show 2 * π * D w = 2 * π * c
    rw [show D w = c from hw]
  have hπ := Real.two_pi_pos.ne'
  refine ⟨F', hm, ⟨e, he, fun i x hxK hx p => ?_⟩, fun x hx h1 p => ?_, fun x hx h0 h1 p => ?_,
    fun i x hx hi h1 p => ?_, fun x hx hs h1 => ?_⟩
  · obtain ⟨hut, hud'⟩ := hu' x hx
    rw [(he i).1]
    have hkd := (hk (e i)).mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [hset'] at hx
    have hd1 : F.disc x = (Circle.exp (2 * π * t) : ℂ) := turnedMap_eq_one_iff.1 hx.2
    have hre : 1 / 2 ≤ (F.disc x).re := by
      rw [hd1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have hb : 2 * π * t < 1 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
      have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * t)
      nlinarith [Real.pi_pos, mul_pos Real.two_pi_pos ht0]
    have hsurj := (not_not.1 fun hn => htbad (e i) ⟨x, ⟨⟨hxK, hre⟩, hn⟩, hd1⟩ :
      ∀ᶠ y in 𝓝 x, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (P.height z, F.core (e i) z, u z)) y)).self_of_nhds
    obtain ⟨a, b, c⟩ := (show ℝ × ℝ × ℝ from p)
    obtain ⟨w, hw⟩ := hsurj (a, b, c / (2 * π))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply (hh x) (hkd.prodMk_space (hud x)) w).symm.trans hw)
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply hkd (hud x) w).symm.trans e2)
    refine ⟨w, (mfderiv_pair_apply (hh x) (hkd.prodMk_space (hψ x)) w).trans
      (Prod.ext e1 ((mfderiv_pair_apply hkd (hψ x) w).trans (Prod.ext e3 ?_)))⟩
    exact (hud' w _ e4).trans (mul_div_cancel₀ c hπ)
  · obtain ⟨hut, hud'⟩ := hu' x hx
    obtain ⟨a, b⟩ := (show ℝ × ℝ from p)
    obtain ⟨w, hw⟩ := (hgood x hx.1.1 h1 (hut.symm ▸ htB₀)).2.1 (a, b / (2 * π))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply (him x) (hud x) w).symm.trans hw)
    refine ⟨w, (mfderiv_pair_apply (him x) (hψ x) w).trans (Prod.ext e1 ?_)⟩
    exact (hud' w _ e2).trans (mul_div_cancel₀ b hπ)
  · obtain ⟨hut, hud'⟩ := hu' x hx
    obtain ⟨a, b, c⟩ := (show ℝ × ℝ × ℝ from p)
    obtain ⟨w, hw⟩ := (hgood x hx.1.1 h1 (hut.symm ▸ htB₀)).2.2 h0 (a, b, c / (2 * π))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply (hh x) ((him x).prodMk_space (hud x)) w).symm.trans hw)
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply (him x) (hud x) w).symm.trans e2)
    refine ⟨w, (mfderiv_pair_apply (hh x) ((him x).prodMk_space (hψ x)) w).trans
      (Prod.ext e1 ((mfderiv_pair_apply (him x) (hψ x) w).trans (Prod.ext e3 ?_)))⟩
    exact (hud' w _ e4).trans (mul_div_cancel₀ c hπ)
  · obtain ⟨hut, hud'⟩ := hu' x hx
    rw [(he i).1] at hi ⊢
    have hkd := (hk (e i)).mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hsurj := surjective_triple (him x) hkd (hud x) (by_contra fun hn => htB (.inr
      (mem_iUnion.2 ⟨e i, x, ⟨by simp [h1, hi], hcores (e i) x hx.1.1 hi h1, hn⟩, hut⟩)))
    obtain ⟨a, b, c⟩ := (show ℝ × ℝ × ℝ from p)
    obtain ⟨w, hw⟩ := hsurj (a, b, c / (2 * π))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply (him x) (hkd.prodMk_space (hud x)) w).symm.trans hw)
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply hkd (hud x) w).symm.trans e2)
    refine ⟨w, (mfderiv_pair_apply (him x) (hkd.prodMk_space (hψ x)) w).trans
      (Prod.ext e1 ((mfderiv_pair_apply hkd (hψ x) w).trans (Prod.ext e3 ?_)))⟩
    exact (hud' w _ e4).trans (mul_div_cancel₀ c hπ)
  · exact (hgood x hx.1.1 h1 ((hu' x hx).1.symm ▸ htB₀)).1 hs

end Canon.Sutured.Frame

end
