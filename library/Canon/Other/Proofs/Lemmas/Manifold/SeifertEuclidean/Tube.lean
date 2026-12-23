import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.Covering
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fibred solid tori in Euclidean space

An embedded solid torus in `ℝ³` has open interior, by invariance of domain, and every fibre of a
Seifert fibration of an open set of `ℝ³` is the core of a fibred solid torus inside any given
neighbourhood of it.

## Main results

* `Canon.SeifertEuclidean.isOpen_image_openPart_of_manifoldInterior`,
  `Canon.SeifertEuclidean.isOpen_image_openPart`
* `Canon.SeifertEuclidean.exists_tube_of_manifoldInterior`, `Canon.SeifertEuclidean.exists_tube`
-/

noncomputable section

open Set Topology Filter Metric

namespace Canon.SeifertEuclidean

/-- Three-dimensional Euclidean space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {φ : SolidTorus → Space}

/-- The disc coordinate of a point of the image of a solid torus. -/
def discCoord (φ : SolidTorus → Space) (x : Space) : ℂ :=
  ((Function.invFun φ x).2 : ℂ)

/-- The circle coordinate of a point of the image of a solid torus. -/
def circleCoord (φ : SolidTorus → Space) (x : Space) : Circle :=
  (Function.invFun φ x).1

/-- The inverse of an embedded solid torus is continuous on its image. -/
theorem continuousOn_invFun (hφ : IsEmbedding φ) :
    ContinuousOn (Function.invFun φ) (range φ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hφ.toHomeomorph.symm.continuous).congr fun x => ?_
  obtain ⟨t, ht⟩ := x.2
  have hx : x = hφ.toHomeomorph t := Subtype.ext ht.symm
  rw [domRestrict_apply, ← ht, Function.leftInverse_invFun hφ.injective t, hx,
    Homeomorph.symm_apply_apply]

/-- An embedded solid torus in a manifold without boundary has open interior, by invariance of
domain. -/
theorem isOpen_image_openPart_of_manifoldInterior {M : Type*} [TopologicalSpace M]
    (hM : manifoldInterior 3 M = univ) {φ : SolidTorus → M} (hc : Continuous φ)
    (hinj : InjOn φ SolidTorus.openPart) : IsOpen (φ '' SolidTorus.openPart) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective t.1
  let W : Set Space := {v | |v 0 - s| < 1} ∩ {v | ‖(⟨v 1, v 2⟩ : ℂ)‖ < 1}
  let g : Space → SolidTorus := fun v => (Circle.exp (v 0),
    ⟨((max 1 ‖(⟨v 1, v 2⟩ : ℂ)‖)⁻¹ : ℝ) * (⟨v 1, v 2⟩ : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _⟩)
  have hplane : Continuous fun v : Space => (⟨v 1, v 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((EuclideanSpace.proj (1 : Fin 3)).continuous).prodMk
        (EuclideanSpace.proj (2 : Fin 3)).continuous)
  have hzero : Continuous fun v : Space => v 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hW : IsOpen W := (isOpen_lt (hzero.sub continuous_const).abs continuous_const).inter
    (isOpen_lt hplane.norm continuous_const)
  have hgW : ∀ v ∈ W, ((g v).2 : ℂ) = ⟨v 1, v 2⟩ := fun v hv => by
    have h : ‖(⟨v 1, v 2⟩ : ℂ)‖ ≤ 1 := (hv.2 : ‖(⟨v 1, v 2⟩ : ℂ)‖ < 1).le
    simp [g, max_eq_left h]
  have hgo : MapsTo g W SolidTorus.openPart := fun v hv => by
    simp only [SolidTorus.openPart, mem_ofPred_eq, hgW v hv]
    exact hv.2
  have hgc : ContinuousOn g W := by
    refine (Circle.exp.continuous.comp hzero).continuousOn.prodMk ?_
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (hplane.continuousOn.congr fun v hv => ?_)
    exact hgW v hv
  have hgi : InjOn g W := fun v hv v' hv' h => by
    have h2 : (⟨v 1, v 2⟩ : ℂ) = ⟨v' 1, v' 2⟩ := by rw [← hgW v hv, ← hgW v' hv', h]
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h :)
    have hj0 : j = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h3 : |v 0 - v' 0| = |(j : ℝ)| * (2 * Real.pi) := by
        rw [hj, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos]
      have h4 := abs_sub_le (v 0) s (v' 0)
      rw [abs_sub_comm s (v' 0)] at h4
      have hv1 : |v 0 - s| < 1 := hv.1
      have hv1' : |v' 0 - s| < 1 := hv'.1
      nlinarith [Real.pi_gt_three]
    rw [Complex.mk.injEq] at h2
    refine PiLp.ext fun i => ?_
    fin_cases i
    exacts [by simpa [hj0] using hj, h2.1, h2.2]
  obtain ⟨c, hct⟩ : φ t ∈ manifoldInterior 3 M := hM ▸ mem_univ _
  set W' : Set Space := W ∩ (φ ∘ g) ⁻¹' c.source
  have hW' : IsOpen W' := (hc.comp_continuousOn hgc).isOpen_inter_preimage hW c.open_source
  have hopen : IsOpen ((c ∘ φ ∘ g) '' W') := isOpen_image_of_continuousOn_injOn hW'
    (c.continuousOn.comp ((hc.comp_continuousOn hgc).mono inter_subset_left) fun v hv => hv.2)
    (c.injOn.comp ((hinj.comp hgi hgo).mono inter_subset_left) fun v hv => hv.2)
  have himage : (φ ∘ g) '' W' = c.symm '' ((c ∘ φ ∘ g) '' W') := by
    rw [← image_comp]
    exact image_congr fun v hv => (c.left_inv hv.2).symm
  refine ⟨(φ ∘ g) '' W', (image_comp φ g W').trans_subset (image_mono
      ((image_mono inter_subset_left).trans hgo.image_subset)),
    himage ▸ c.isOpen_image_symm_of_subset_target hopen ?_,
    !₂[s, (t.2 : ℂ).re, (t.2 : ℂ).im], ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact c.map_source hv.2
  · have hmem : !₂[s, (t.2 : ℂ).re, (t.2 : ℂ).im] ∈ W :=
      ⟨by simp, by simpa [SolidTorus.openPart] using ht⟩
    refine ⟨hmem, ?_⟩
    suffices g !₂[s, (t.2 : ℂ).re, (t.2 : ℂ).im] = t by simpa [this] using hct
    refine Prod.ext ?_ (Subtype.ext ((hgW _ hmem).trans ?_))
    · simp [g, hs]
    · simp
  · have hmem : !₂[s, (t.2 : ℂ).re, (t.2 : ℂ).im] ∈ W :=
      ⟨by simp, by simpa [SolidTorus.openPart] using ht⟩
    refine congrArg φ (Prod.ext ?_ (Subtype.ext ((hgW _ hmem).trans ?_)))
    · simp [g, hs]
    · simp

/-- An embedded solid torus in space has open interior, by invariance of domain. -/
theorem isOpen_image_openPart (hc : Continuous φ) (hinj : InjOn φ SolidTorus.openPart) :
    IsOpen (φ '' SolidTorus.openPart) :=
  isOpen_image_openPart_of_manifoldInterior manifoldInterior_eq_univ_of_chartedSpace hc hinj

/-- A neighbourhood of the core of a continuous solid torus contains a thinner solid torus. -/
theorem exists_radius_mem {M : Type*} [TopologicalSpace M] {φ : SolidTorus → M}
    (hc : Continuous φ) {O : Set M} (hO : IsOpen O)
    (hcore : ∀ z, φ (SolidTorus.core z) ∈ O) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t : SolidTorus, ‖(t.2 : ℂ)‖ ≤ r → φ t ∈ O := by
  let c : ClosedDisc := ⟨0, by simp⟩
  obtain ⟨U, V, -, hVo, hU, hV, hUV⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := c)) (hO.preimage hc) (by rintro ⟨z, w⟩ ⟨-, rfl⟩; exact hcore z)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVo c (hV rfl)
  refine ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, min_le_right _ _, fun t ht =>
    hUV ⟨hU trivial, hball ?_⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
  linarith [min_le_left (r / 2) 1]

/-- The preimage of an interior point of the image of a solid torus is not on the boundary. -/
theorem norm_lt_one_of_mem_interior {M : Type*} [TopologicalSpace M] {φ : SolidTorus → M}
    (hφ : IsEmbedding φ) {t : SolidTorus} (ht : φ t ∈ interior (range φ))
    (hM : φ t ∈ manifoldInterior 3 M) : ‖(t.2 : ℂ)‖ < 1 := by
  obtain ⟨c, hc⟩ := hM
  have hV : IsOpen (φ ⁻¹' interior (range φ)) := isOpen_interior.preimage hφ.continuous
  have : Nonempty (φ ⁻¹' interior (range φ) : Set SolidTorus) := ⟨⟨t, ht⟩⟩
  have he : IsOpenEmbedding fun v : (φ ⁻¹' interior (range φ) : Set SolidTorus) => φ v :=
    ⟨hφ.comp IsEmbedding.subtypeVal, by
      rw [range_comp' φ, Subtype.range_coe, image_preimage_eq_inter_range,
        inter_eq_left.2 interior_subset]
      exact isOpen_interior⟩
  have hint : t ∈ manifoldInterior 3 SolidTorus :=
    ⟨((hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      (he.toOpenPartialHomeomorph _)).trans c, by
        refine ⟨by simpa using ht, ?_⟩
        have hcoe := (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).right_inv
          (x := t) (by simpa using ht)
        simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hcoe
        simpa [hcoe] using hc⟩
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 t.2.2) fun h1 => ?_
  exact (mem_manifoldBoundary_solidTorus_iff t).2 h1 hint

/-- The solid torus thinned by a factor. -/
def thin (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (t : SolidTorus) : SolidTorus :=
  (t.1, ⟨r * (t.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_mul hr1 (mem_closedBall_zero_iff.1 t.2.2) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)⟩)

/-- Every fibre of a Seifert fibration of a manifold without boundary is the core of a fibred
solid torus inside any given neighbourhood of it. -/
theorem exists_tube_of_manifoldInterior {M : Type*} [TopologicalSpace M] [T2Space M]
    (hM : manifoldInterior 3 M = univ) {F : Set (Set M)} (hF : IsSeifertFibration F)
    {C : Set M} (hC : C ∈ F) {O : Set M} (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ (p : ℤ) (k : ℕ) (φ : SolidTorus → M), 0 < k ∧ IsCoprime p (k : ℤ) ∧ IsEmbedding φ ∧
      range φ ⊆ O ∧ range (φ ∘ SolidTorus.core) = C ∧
      ∀ t, φ '' fibredSolidTorusFiber p k t ∈ F := by
  obtain ⟨p, k, φ, hk, hpk, hφ, hn, hfib⟩ := hF.2.2 C hC
  obtain ⟨y, hy⟩ := Setoid.nonempty_of_mem_partition hF.1 hC
  have hyint := subset_interior_iff_mem_nhdsSet.2 hn hy
  obtain ⟨⟨z₀, w₀⟩, rfl⟩ := interior_subset hyint
  have hw1 : ‖(w₀ : ℂ)‖ < 1 :=
    norm_lt_one_of_mem_interior hφ (t := (z₀, w₀)) hyint (hM ▸ mem_univ _)
  have hCeq : φ '' fibredSolidTorusFiber p k (z₀, w₀) = C :=
    (hF.1.2 _).unique ⟨hfib _, mem_image_of_mem φ (self_mem_fibredSolidTorusFiber _)⟩ ⟨hC, hy⟩
  by_cases hw : (w₀ : ℂ) = 0
  · have h0 : ((z₀, w₀) : SolidTorus) = SolidTorus.core z₀ := Prod.ext rfl (Subtype.ext hw)
    rw [h0, fibredSolidTorusFiber_core hk, ← range_comp] at hCeq
    obtain ⟨r, hr, hr1, hrO⟩ := exists_radius_mem hφ.continuous hO fun z =>
      hCO (hCeq ▸ ⟨z, rfl⟩)
    have hcomm : ∀ (u : Circle) (w : SolidTorus),
        thin r hr.le hr1 (u ^ k * w.1, rotateDisc (u ^ (-p)) w.2) =
          (u ^ k * (thin r hr.le hr1 w).1, rotateDisc (u ^ (-p)) (thin r hr.le hr1 w).2) :=
      fun u w => Prod.ext rfl (Subtype.ext (by simp [thin, coe_rotateDisc, mul_left_comm]))
    have hthin : Continuous (thin r hr.le hr1) := by unfold thin; fun_prop
    have hinj : Function.Injective (thin r hr.le hr1) := fun a b h => by
      refine Prod.ext (congrArg Prod.fst h :) (Subtype.ext (mul_left_cancel₀
        (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne')
        (congrArg (fun t : SolidTorus => ((t.2 : ClosedDisc) : ℂ)) h)))
    refine ⟨p, k, φ ∘ thin r hr.le hr1, hk, hpk,
      ((hφ.continuous.comp hthin).isClosedEmbedding (hφ.injective.comp hinj)).isEmbedding, ?_, ?_,
      fun t => ?_⟩
    · rintro _ ⟨t, rfl⟩
      refine hrO _ ?_
      simp only [thin, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 t.2.2)
    · rw [← hCeq]
      congr 1
      funext z
      exact congrArg φ (Prod.ext rfl (Subtype.ext (by simp [thin, SolidTorus.core])))
    · rw [image_comp]
      convert hfib (thin r hr.le hr1 t) using 2
      ext y
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, (hcomm u t).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨_, ⟨u, rfl⟩, hcomm u t⟩
  · -- a neighbouring fibre turns `k` times: choose it as the core of a product tube
    have hwpos : 0 < ‖(w₀ : ℂ)‖ := norm_pos_iff.2 hw
    obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ c : ℂ, c ^ k = 1 → c ≠ 1 → δ ≤ ‖c - 1‖ := by
      have hfin : {c : ℂ | c ^ k = 1 ∧ c ≠ 1}.Finite :=
        ((Polynomial.nthRoots k (1 : ℂ)).toFinset.finite_toSet).subset fun c hc => by
          simpa [Polynomial.mem_nthRoots hk] using hc.1
      rcases {c : ℂ | c ^ k = 1 ∧ c ≠ 1}.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun c h1 h2 =>
          ((eq_empty_iff_forall_notMem.1 he) c ⟨h1, h2⟩).elim⟩
      · obtain ⟨c, hc, hmin⟩ := exists_min_image _ (fun c => ‖c - 1‖) hfin hne
        exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 hc.2), fun c h1 h2 => hmin c ⟨h1, h2⟩⟩
    let wind : Circle × ClosedDisc → SolidTorus := fun t =>
      (t.1 ^ k * z₀, rotateDisc (t.1 ^ (-p)) t.2)
    have hwind : Continuous wind := (((continuous_pow k).comp continuous_fst).mul
      continuous_const).prodMk (continuous_rotateDisc.comp
        (((continuous_zpow (-p)).comp continuous_fst).prodMk continuous_snd))
    obtain ⟨S, V, -, hVo, hS, hV, hUV⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := w₀)) (hO.preimage (hφ.continuous.comp hwind)) (by
        rintro ⟨u, w⟩ ⟨-, rfl⟩
        exact hCO (hCeq ▸ mem_image_of_mem φ (mem_fibredSolidTorusFiber.2 ⟨u, rfl, rfl⟩)))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVo w₀ (hV rfl)
    have hwgap : 0 < 1 - ‖(w₀ : ℂ)‖ := sub_pos.2 hw1
    set ρ := min (min (1 / 4) (1 - ‖(w₀ : ℂ)‖)) (min (δ / 8) (ε / 4))
    have hρ0 : 0 < ρ := lt_min (lt_min (by norm_num) hwgap) (lt_min (by positivity) (by positivity))
    have hρ4 : ρ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hρ1 : ρ ≤ 1 - ‖(w₀ : ℂ)‖ := (min_le_left _ _).trans (min_le_right _ _)
    have hρδ : ρ ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hρε : ρ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨c, hcn⟩ : ∃ c : ℂ, ‖c‖ = ρ * ‖(w₀ : ℂ)‖ := ⟨((ρ * ‖(w₀ : ℂ)‖ : ℝ) : ℂ), by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]⟩
    have hmul : ∀ w : ClosedDisc, ‖c * (w : ℂ)‖ ≤ ρ * ‖(w₀ : ℂ)‖ := fun w => by
      rw [norm_mul, hcn]
      exact mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.1 w.2)
    have hbound : ∀ w : ClosedDisc, ‖(w₀ : ℂ) + c * w‖ ≤ 1 := fun w => by
      refine (norm_add_le _ _).trans ?_
      have h1 : ρ * ‖(w₀ : ℂ)‖ ≤ ρ := mul_le_of_le_one_right hρ0.le hw1.le
      have h2 := hmul w
      linarith
    let move : ClosedDisc → ClosedDisc := fun w =>
      ⟨(w₀ : ℂ) + c * w, mem_closedBall_zero_iff.2 (hbound w)⟩
    have hmove : Continuous move := (continuous_const.add
      (continuous_const.mul continuous_subtype_val)).subtype_mk _
    have hnear : ∀ w, ‖((move w : ClosedDisc) : ℂ) - w₀‖ ≤ ρ * ‖(w₀ : ℂ)‖ := fun w => by
      simp only [move, add_sub_cancel_left]
      exact hmul w
    let ψ : SolidTorus → M := fun t => φ (wind (t.1, move t.2))
    have hψ : Continuous ψ :=
      hφ.continuous.comp (hwind.comp (continuous_fst.prodMk (hmove.comp continuous_snd)))
    have hinj : Function.Injective ψ := by
      rintro ⟨a, w⟩ ⟨b, w'⟩ h
      have h' := hφ.injective h
      have h1 : a ^ k = b ^ k := mul_right_cancel (congrArg Prod.fst h' :)
      have h2 : ((a ^ (-p) : Circle) : ℂ) * (move w : ℂ) =
          ((b ^ (-p) : Circle) : ℂ) * (move w' : ℂ) :=
        congrArg (fun t : SolidTorus => (t.2 : ℂ)) h'
      set u : Circle := a * b⁻¹ with hu
      have hu1 : u ^ k = 1 := by rw [hu, mul_pow, inv_pow, h1, mul_inv_cancel]
      have hab : a = u * b := by rw [hu, inv_mul_cancel_right]
      have hdiff : (((u ^ (-p) : Circle) : ℂ) - 1) * (move w : ℂ) =
          (move w' : ℂ) - (move w : ℂ) := by
        rw [hab, mul_zpow, Circle.coe_mul] at h2
        apply mul_left_cancel₀ (Circle.coe_ne_zero (b ^ (-p)))
        linear_combination h2
      have hc1 : ((u ^ (-p) : Circle) : ℂ) = 1 := by
        by_contra hne
        have hck : ((u ^ (-p) : Circle) : ℂ) ^ k = 1 := by
          rw [← Circle.coe_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu1,
            one_zpow, Circle.coe_one]
        have hd := hgap _ hck hne
        have hn := congrArg norm hdiff
        rw [norm_mul] at hn
        have t1 := norm_sub_le_norm_sub_add_norm_sub (move w' : ℂ) (w₀ : ℂ) (move w : ℂ)
        rw [norm_sub_rev (w₀ : ℂ)] at t1
        have t2 := norm_sub_norm_le (w₀ : ℂ) ((move w : ClosedDisc) : ℂ)
        rw [norm_sub_rev] at t2
        have hlow : ‖(w₀ : ℂ)‖ / 2 ≤ ‖((move w : ClosedDisc) : ℂ)‖ := by
          nlinarith [hnear w, mul_le_mul_of_nonneg_right hρ4 hwpos.le]
        nlinarith [hnear w, hnear w', mul_le_mul hd hlow (by positivity) (norm_nonneg _),
          mul_le_mul_of_nonneg_right hρδ hwpos.le, mul_pos hδ hwpos]
      have hup : u ^ p = 1 := by
        have : (u ^ (-p) : Circle) = 1 := Circle.ext (by simpa using hc1)
        rwa [zpow_neg, inv_eq_one] at this
      have hone : u = 1 := by
        obtain ⟨m, n, hmn⟩ := hpk
        calc u = u ^ (m * p + n * (k : ℤ)) := by rw [hmn, zpow_one]
          _ = 1 := by rw [zpow_add, zpow_mul', zpow_mul', hup, zpow_natCast, hu1]; simp
      rw [hone, one_mul] at hab
      subst hab
      refine Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (a := c) ?_ ?_))
      · exact fun h0 => (mul_pos hρ0 hwpos).ne' (by rw [← hcn, h0, norm_zero])
      · have := mul_left_cancel₀ (Circle.coe_ne_zero _) h2
        simpa [move] using this
    refine ⟨0, 1, ψ, one_pos, ⟨0, 1, by norm_num⟩, (hψ.isClosedEmbedding hinj).isEmbedding, ?_, ?_,
      fun t => ?_⟩
    · rintro _ ⟨t, rfl⟩
      refine hUV ⟨hS trivial, hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have := mem_closedBall_zero_iff.1 w₀.2
      nlinarith [hnear t.2, mul_le_mul hρε this hwpos.le (by positivity)]
    · rw [← hCeq]
      ext y
      simp only [mem_range, mem_image, mem_fibredSolidTorusFiber]
      have h0 : ∀ z : Circle, ψ (SolidTorus.core z) = φ (wind (z, w₀)) := fun z => by
        have : move (SolidTorus.core z).2 = w₀ := Subtype.ext (by simp [move, SolidTorus.core])
        exact congrArg (fun w => φ (wind (z, w))) this
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨wind (z, w₀), ⟨z, rfl, rfl⟩, (h0 z).symm⟩
      · rintro ⟨v, ⟨z, h1, h2⟩, rfl⟩
        exact ⟨z, (h0 z).trans (congrArg φ (Prod.ext h1 h2))⟩
    · convert hfib (wind (t.1, move t.2)) using 1
      ext y
      simp only [mem_image, mem_fibredSolidTorusFiber]
      constructor
      · rintro ⟨v, ⟨a, h1, h2⟩, rfl⟩
        refine ⟨wind (v.1, move v.2), ⟨a, ?_, ?_⟩, rfl⟩
        · simp only [wind]
          rw [← h1, pow_one, mul_pow, mul_assoc]
        · simp only [wind]
          rw [← h1, pow_one, ← h2, ← rotateDisc_mul, mul_zpow, neg_zero, zpow_zero,
            rotateDisc_one]
      · rintro ⟨v, ⟨a, h1, h2⟩, rfl⟩
        refine ⟨(a * t.1, t.2), ⟨a, by rw [pow_one], by simp [rotateDisc_one]⟩,
          congrArg φ (Prod.ext ?_ ?_)⟩
        · simp only [wind]
          rw [← h1, mul_pow, mul_assoc]
        · simp only [wind]
          rw [← h2, ← rotateDisc_mul, mul_zpow]

/-- An open set of space has no boundary. -/
theorem manifoldInterior_eq_univ {U : Set Space} (hU : IsOpen U) :
    manifoldInterior 3 U = univ :=
  eq_univ_of_forall fun x =>
    have : Nonempty U := ⟨x⟩
    ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩

/-- Every fibre of a Seifert fibration of an open set of space is the core of a fibred solid torus
inside any given neighbourhood of it. -/
theorem exists_tube {U : Set Space} (hU : IsOpen U) {F : Set (Set U)} (hF : IsSeifertFibration F)
    {C : Set U} (hC : C ∈ F) {O : Set U} (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ (p : ℤ) (k : ℕ) (φ : SolidTorus → U), 0 < k ∧ IsCoprime p (k : ℤ) ∧ IsEmbedding φ ∧
      range φ ⊆ O ∧ range (φ ∘ SolidTorus.core) = C ∧
      ∀ t, φ '' fibredSolidTorusFiber p k t ∈ F :=
  exists_tube_of_manifoldInterior (manifoldInterior_eq_univ hU) hF hC hO hCO

end Canon.SeifertEuclidean

end
