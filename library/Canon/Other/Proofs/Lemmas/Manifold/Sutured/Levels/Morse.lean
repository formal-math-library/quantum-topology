import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.MorseNudge
import Canon.Other.Proofs.Lemmas.Manifold.RaiseFamily
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.MorseLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath

/-!
# A function made Morse on a sheet in a slab

A sheet without critical points of a function on its rim in a slab is moved, along a path of sheets
constant about the edge, to one on which the function has finitely many critical values in the
slab, off a given finite set and in a given open set outside which there was none, all of them
Morse. The slab is first widened to one with regular ends by the theorem of Morse and Sard.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_morse_motion`, `Canon.Sutured.Piece.IsSheet.exists_morse`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A surface in an open part of a manifold is one in the manifold. -/
theorem IsSurfaceIn.comp_subtypeVal {O : TopologicalSpace.Opens N} {ι : Y → O}
    (hι : IsSurfaceIn ι) : IsSurfaceIn fun y => (ι y : N) := by
  classical
  refine ⟨hι.isManifold, IsEmbedding.subtypeVal.comp hι.isEmbedding,
    contMDiff_subtype_val.comp hι.contMDiff, fun y => ?_⟩
  obtain ⟨V, r, hV, hy, hr, hrι⟩ := hι.exists_retraction y
  refine ⟨Subtype.val '' V, fun x => if h : x ∈ O then r ⟨x, h⟩ else y,
    O.2.isOpenMap_subtype_val _ hV, mem_image_of_mem _ hy, ?_, fun w hw => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine (contMDiffAt_subtype_iff.1 ?_).contMDiffWithinAt
    refine (hr.contMDiffAt (hV.mem_nhds hx)).congr_of_eventuallyEq (.of_forall fun u => ?_)
    simp only [dif_pos u.2]
  · obtain ⟨x, hx, h⟩ := hw
    obtain rfl : x = ι w := Subtype.ext h
    simp only [dif_pos (ι w).2]
    exact hrι w hx

omit [IsManifold (𝓡 3) ∞ N] in
/-- A diffeomorphism of the manifold carries a surface in it to one. -/
theorem IsSurfaceIn.comp_diffeomorph {ι : Y → N} (hι : IsSurfaceIn ι)
    (Θ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : IsSurfaceIn (Θ ∘ ι) := by
  refine ⟨hι.isManifold, Θ.toHomeomorph.isEmbedding.comp hι.isEmbedding,
    Θ.contMDiff.comp hι.contMDiff, fun y => ?_⟩
  obtain ⟨V, r, hV, hy, hr, hrι⟩ := hι.exists_retraction y
  refine ⟨Θ.symm ⁻¹' V, r ∘ Θ.symm, hV.preimage Θ.symm.contMDiff.continuous,
    by simpa using hy, hr.comp Θ.symm.contMDiff.contMDiffOn fun x hx => hx, fun w hw => ?_⟩
  simp only [mem_preimage, comp_apply, Diffeomorph.symm_apply_apply] at hw ⊢
  exact hrι w hw

/-- A non-degenerate critical point of the restriction of a function to the zeros of `q` is read in
coordinates about it in which `q` is the last. -/
private theorem exists_chart_of_nondegenerate {ι : Y → N} (hι : IsSurfaceIn ι) {q z : N → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) {O : Set N}
    (hO : IsOpen O) (hιO : range ι = O ∩ q ⁻¹' {0}) {y : Y}
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q (ι y) ≠ 0)
    (hnd : IsNondegenerateCriticalPoint (𝓡 2) (z ∘ ι) y) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N, (0, 0) ∈ e.source ∧
      e (0, 0) = ι y ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ e.symm e.target ∧
      (∀ p ∈ e.source, q (e p) = p.2) ∧
      ∀ u, (∀ v, fderiv ℝ (fderiv ℝ fun w => z (e (w, 0))) 0 u v = 0) → u = 0 := by
  have := hι.isManifold
  have hy : ι y ∈ O ∩ q ⁻¹' {0} := hιO ▸ mem_range_self y
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q (ι y) v ≠ (0 : ℝ) := by
    by_contra! hall
    exact hreg (ContinuousLinearMap.ext hall)
  obtain ⟨ψ, hψy, hψO, hψq, hψs, hψs'⟩ :=
    Chartwise.exists_levelCoordinates hO hq.contMDiffOn hy.1 hv
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Complex.finrank_real_complex]; simp)
  have : Nonempty Y := ⟨y⟩
  have hflat : ∀ w, ι w ∈ ψ.source → (L.symm (L (ψ (ι w)).1), (0 : ℝ)) = ψ (ι w) := fun w hw =>
    Prod.ext (L.symm_apply_apply _) <| by
      rw [hψq _ hw]
      exact ((hιO ▸ mem_range_self w : ι w ∈ O ∩ q ⁻¹' {0}).2).symm
  set T := {u : EuclideanSpace ℝ (Fin 2) | (L.symm u, (0 : ℝ)) ∈ ψ.target}
  have hσ : ∀ u ∈ T, ι (invFun ι (ψ.symm (L.symm u, 0))) = ψ.symm (L.symm u, 0) := fun u hu => by
    refine invFun_eq (hιO.symm ▸ ⟨hψO (ψ.map_target hu), ?_⟩ : ψ.symm (L.symm u, 0) ∈ range ι)
    show q _ = 0
    rw [← hψq _ (ψ.map_target hu), ψ.right_inv hu]
  have hplane : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℝ) ∞
      fun u : EuclideanSpace ℝ (Fin 2) => (L.symm u, (0 : ℝ)) :=
    (L.symm.contDiff.prodMk contDiff_const).contMDiff
  have hsm : ContMDiffOn (𝓡 2) (𝓡 3) ∞ (fun u => ψ.symm (L.symm u, 0)) T :=
    hψs'.comp hplane.contMDiffOn fun u hu => hu
  have hfst : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 2) ∞ fun p : ℂ × ℝ => L p.1 :=
    (L.contDiff.comp contDiff_fst).contMDiff
  let c : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun w => L (ψ (ι w)).1
      invFun := fun u => invFun ι (ψ.symm (L.symm u, 0))
      source := ι ⁻¹' ψ.source
      target := T
      map_source' := fun w hw => by
        show _ ∈ ψ.target
        rw [hflat w hw]
        exact ψ.map_source hw
      map_target' := fun u hu => by
        show ι _ ∈ ψ.source
        rw [hσ u hu]
        exact ψ.map_target hu
      left_inv' := fun w hw => hι.isEmbedding.injective <| by
        rw [hσ _ (by show _ ∈ ψ.target; rw [hflat w hw]; exact ψ.map_source hw), hflat w hw,
          ψ.left_inv hw]
      right_inv' := fun u hu => by rw [hσ u hu, ψ.right_inv hu, L.apply_symm_apply]
      open_source := ψ.open_source.preimage hι.contMDiff.continuous
      open_target := ψ.open_target.preimage (L.symm.continuous.prodMk continuous_const)
      continuousOn_toFun := L.continuous.comp_continuousOn (continuous_fst.comp_continuousOn
        (ψ.continuousOn.comp hι.contMDiff.continuous.continuousOn fun _ hw => hw))
      continuousOn_invFun := hι.isEmbedding.isInducing.continuousOn_iff.2
        (hsm.continuousOn.congr fun u hu => hσ u hu) }
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Y :=
    c.mem_maximalAtlas_of_contMDiffOn
      ((hfst.comp_contMDiffOn (hψs.comp hι.contMDiff.contMDiffOn fun _ hw => hw)).congr
        fun _ _ => rfl)
      fun u hu => (hι.contMDiffAt_of_comp_o
        ((hsm.contMDiffAt (c.open_target.mem_nhds hu)).congr_of_eventuallyEq
          (eventually_of_mem (c.open_target.mem_nhds hu) fun u hu => hσ u hu))).contMDiffWithinAt
  set u₀ := c y with hu₀
  have hu₀T : u₀ ∈ c.target := c.map_source hψy
  have hψ₀ : (L.symm u₀, (0 : ℝ)) = ψ (ι y) := hflat y hψy
  obtain ⟨-, hnd'⟩ := (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas hc hψy hnd.1 hnd.2.1).1
    hnd
  have hce : (z ∘ ι) ∘ (c.extend (𝓡 2)).symm = (z ∘ ι) ∘ c.symm ∧ c.extend (𝓡 2) y = u₀ := by
    simp [hu₀]
  rw [hce.1, hce.2] at hnd'
  let A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₜ (ℂ × ℝ) :=
    ((Homeomorph.addRight u₀).trans L.symm.toHomeomorph).prodCongr (Homeomorph.refl ℝ)
  have hA : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (L.symm (p.1 + u₀), p.2) :=
    (L.symm.contDiff.comp (contDiff_fst.add contDiff_const)).prodMk contDiff_snd
  have hA' : ContDiff ℝ ∞ fun p : ℂ × ℝ => (L p.1 + -u₀, p.2) :=
    ((L.contDiff.comp contDiff_fst).add contDiff_const).prodMk contDiff_snd
  refine ⟨A.toOpenPartialHomeomorph.trans ψ.symm, ?_, ?_, ?_, ?_, fun p hp => ?_, fun u hu => ?_⟩
  · refine ⟨trivial, ?_⟩
    show A (0, 0) ∈ ψ.target
    rw [show A (0, 0) = (L.symm (0 + u₀), (0 : ℝ)) from rfl, zero_add, hψ₀]
    exact ψ.map_source hψy
  · show ψ.symm (L.symm (0 + u₀), (0 : ℝ)) = ι y
    rw [zero_add, hψ₀, ψ.left_inv hψy]
  · exact hψs'.comp hA.contMDiff.contMDiffOn fun p hp => hp.2
  · exact hA'.contMDiff.comp_contMDiffOn (hψs.mono fun x hx => hx.1)
  · show q (ψ.symm (L.symm (p.1 + u₀), p.2)) = p.2
    exact (hψq _ (ψ.map_target hp.2)).symm.trans (congrArg Prod.snd (ψ.right_inv hp.2))
  · have hev : (fun w => z ((A.toOpenPartialHomeomorph.trans ψ.symm) (w, 0))) =ᶠ[𝓝 0]
        fun w => ((z ∘ ι) ∘ c.symm) (w + u₀) := by
      have ht : Tendsto (fun w => w + u₀) (𝓝 0) (𝓝 u₀) := by
        simpa using (continuous_add_const u₀).tendsto 0
      filter_upwards [ht.eventually (c.open_target.mem_nhds hu₀T)] with w hw
      exact congrArg z (hσ _ hw).symm
    refine hnd' u fun v => ?_
    have h := hu v
    rw [hev.fderiv.fderiv_eq,
      show fderiv ℝ (fun w => ((z ∘ ι) ∘ c.symm) (w + u₀)) =
        fun w => fderiv ℝ ((z ∘ ι) ∘ c.symm) (w + u₀) from funext fun w => fderiv_comp_add_right u₀,
      fderiv_comp_add_right, zero_add] at h
    exact h

/-- A smooth function on a surface has a value without critical points in every interval. -/
private theorem exists_regular_value_Ioo [IsManifold (𝓡 2) ∞ Y] [SecondCountableTopology Y]
    {f : Y → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {c d : ℝ} (hcd : c < d) :
    ∃ t ∈ Ioo c d, ∀ y, f y = t → ¬ IsCriticalPoint (𝓡 2) f y := by
  have hdc : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  obtain ⟨t, ht, hreg⟩ := exists_regularValue (f := fun y => (d - c)⁻¹ * (f y - c))
    (contMDiff_const.mul (hf.sub contMDiff_const))
  refine ⟨c + t * (d - c), ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, fun y hy hc => ?_⟩
  obtain ⟨w, hw, hne⟩ := hreg y (show (d - c)⁻¹ * (f y - c) = t by
    rw [hy, add_sub_cancel_left, mul_comm t, ← mul_assoc, inv_mul_cancel₀ hdc, one_mul])
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) w
  have hd : HasFDerivAt (f ∘ e.symm) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (e y) := by
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) 2 f y := hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    have h := (isCriticalPoint_iff_fderiv_extend_eq_zero (IsManifold.chart_mem_maximalAtlas w) hw
      BoundarylessManifold.isInteriorPoint h2).1 hc
    have hce : f ∘ (e.extend (𝓡 2)).symm = f ∘ e.symm ∧ e.extend (𝓡 2) y = e y := by simp
    rw [hce.1, hce.2] at h
    rw [← h]
    exact ((contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn contMDiffOn_chart_symm)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hw)) |>.differentiableAt (by simp)).hasFDerivAt
  exact hne (((hd.sub_const c).const_mul (d - c)⁻¹).fderiv.trans (smul_zero _))

omit [IsManifold (𝓡 3) ∞ N] in
/-- A function restricted to the zeros of another is regular exactly where the pair is. -/
private theorem not_isCriticalPoint_iff {ι : Y → N} (hι : IsSurfaceIn ι) {q z : N → ℝ}
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hq0 : ∀ w, q (ι w) = 0) {y : Y} (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q (ι y) ≠ 0) :
    ¬ IsCriticalPoint (𝓡 2) (z ∘ ι) y ↔
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (q x, z x)) (ι y)) := by
  refine Iff.trans ?_ (hι.surjective_mfderiv_comp_iff ((hq _).mdifferentiableAt (by simp)) hq0 hd
    ((hz _).mdifferentiableAt (by simp)))
  constructor
  · intro h
    exact LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (z ∘ ι) y).toLinearMap)
      fun h0 => h ⟨((hz.comp hι.contMDiff) y).mdifferentiableAt (by simp),
        ContinuousLinearMap.coe_injective h0⟩
  · intro h hc
    obtain ⟨u, hu⟩ := h (1 : ℝ)
    rw [hc.2] at hu
    exact (zero_ne_one : (0 : ℝ) ≠ 1) hu

namespace Piece.IsSheet

variable {P : Piece N} {φ : N → ℂ} {z : N → ℝ}

/-- The sheet is a surface where the piece is open and the real part of the value positive. -/
private theorem exists_isSurfaceIn (hφ : P.IsSheet φ) (V : TopologicalSpace.Opens N)
    (hV : ∀ x ∈ V, 0 < P.height x ∧ 0 < (φ x).re) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {x : V // (φ x).im = 0},
      IsSurfaceIn fun y : {x : V // (φ x).im = 0} => (y.1 : N) := by
  have hq := hφ.contMDiff_im
  have hqV : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : V => (φ x).im := hq.comp contMDiff_subtype_val
  obtain ⟨cs, hι⟩ := exists_isSurfaceIn_zeros hqV fun x h0 hd =>
    hφ.regular x (hV x x.2).1.le (hφ.eq_one_of_im_eq_zero (hV x x.2).1.le h0 (hV x x.2).2.le) <|
      ContinuousLinearMap.ext fun u => by
        have h := (((hq x).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
          ((contMDiff_subtype_val (U := V) x).mdifferentiableAt (by simp :
            (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt).mfderiv
        rw [mfderiv_subtypeVal_opens] at h
        exact (DFunLike.congr_fun (h.symm.trans hd) u).trans rfl
  exact ⟨cs, hι.comp_subtypeVal⟩

/-- A sheet without critical points of `z` at the boundary of a slab is moved inside the slab to
one with finitely many, non-degenerate ones there, at values in an open set outside which there was
none and off a given finite set. -/
private theorem exists_morse_position [T2Space N] [CompactSpace N] (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {a b : ℝ}
    (hzr : ∀ x ∈ P.side, z x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0)
    (hbd : ∀ x ∈ P.sheet φ, z x ∈ Icc a b → (P.height x = 0 ∨ z x = a ∨ z x = b) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x))
    {O₁ : Set ℝ} (hO₁ : IsOpen O₁) (hout : ∀ x ∈ P.sheet φ, z x ∈ Icc a b \ O₁ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x))
    {A : Set ℝ} (hA : A.Finite) :
    ∃ (Θ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (U C : Set N),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => (Θ p.1).symm p.2) ∧
      (∀ x, Θ 0 x = x) ∧ IsOpen U ∧ {x | P.height x ≤ 0 ∨ z x ∉ Ioo a b} ⊆ U ∧
      (∀ s, ∀ x ∈ U, Θ s x = x) ∧ (∀ s, P.IsSheet (φ ∘ (Θ s).symm)) ∧
      C.Finite ∧ MapsTo z C ((Ioo a b ∩ O₁) \ A) ∧
      ∀ x ∈ P.sheet (φ ∘ (Θ 1).symm), z x ∈ Icc a b →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (((φ ∘ (Θ 1).symm) y).im, z y)) x) ∨
        x ∈ C ∧ ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N,
          (0, 0) ∈ e.source ∧ e (0, 0) = x ∧
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) ∞ e e.source ∧
          ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ e.symm e.target ∧
          (∀ p ∈ e.source, ((φ ∘ (Θ 1).symm) (e p)).im = p.2) ∧
          ∀ u, (∀ v, fderiv ℝ (fderiv ℝ fun w => z (e (w, 0))) 0 u v = 0) → u = 0 := by
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im := hφ.contMDiff_im
  set q := fun y => (φ y).im
  have hH := P.continuous_height
  have hre : Continuous fun x => (φ x).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  set O : Set N := {x | 0 < P.height x ∧ 0 < (φ x).re ∧ z x ∈ Ioo a b}
  have hO : IsOpen O := (isOpen_lt continuous_const hH).inter
    ((isOpen_lt continuous_const hre).inter (isOpen_Ioo.preimage hz.continuous))
  let Oo : TopologicalSpace.Opens N := ⟨O, hO⟩
  have hOq : ∀ x ∈ O, q x = 0 → φ x = 1 := fun x hx h =>
    hφ.eq_one_of_im_eq_zero hx.1.le h hx.2.1.le
  obtain ⟨cs, hι⟩ := hφ.exists_isSurfaceIn Oo fun x hx => ⟨hx.1, hx.2.1⟩
  let Y := {x : Oo // q x = 0}
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y := cs
  set ι : Y → N := fun y => y.1.1
  replace hι : IsSurfaceIn ι := hι
  have := hι.isManifold
  have hrange : range ι = O ∩ q ⁻¹' {0} :=
    Subset.antisymm (range_subset_iff.2 fun y => ⟨y.1.2, y.2⟩) fun x hx =>
      ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩
  have hmemY : ∀ x ∈ P.sheet φ, 0 < P.height x → z x ∈ Ioo a b → x ∈ range ι :=
    fun x hx hh hzx => hrange ▸ ⟨⟨hh, by rw [hx.2]; norm_num, hzx⟩,
      show (φ x).im = 0 by rw [hx.2]; rfl⟩
  -- critical points of the restriction
  have hcritical : ∀ (Θ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (y : Y), P.IsSheet (φ ∘ Θ.symm) →
      0 ≤ P.height (Θ (ι y)) →
      (¬ IsCriticalPoint (𝓡 2) (z ∘ Θ ∘ ι) y ↔ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun x => (((φ ∘ Θ.symm) x).im, z x)) (Θ (ι y)))) := fun Θ y hs hy0 =>
    not_isCriticalPoint_iff (hι.comp_diffeomorph Θ) hz hs.contMDiff_im
      (fun w => by
        show ((φ ∘ Θ.symm) (Θ (ι w))).im = 0
        rw [comp_apply, Θ.symm_apply_apply]
        exact w.2)
      (hs.regular _ hy0 (by
        show φ (Θ.symm (Θ (ι y))) = 1
        rw [Θ.symm_apply_apply]
        exact hOq _ y.1.2 y.2))
  -- the critical set
  set m : N → ℝ := fun x => min (P.height x) (min (z x - a) (b - z x))
  have hm : Continuous m := hH.min ((hz.continuous.sub continuous_const).min
    (continuous_const.sub hz.continuous))
  set Kc : Set N := (P.side ∩ (φ ⁻¹' {1} ∩ z ⁻¹' Icc a b)) ∩
    {x | ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (q y, z y)) x)}
  have hKc : IsCompact Kc := (P.isCompact_side.inter_right
    ((isClosed_singleton.preimage hφ.contMDiff.continuous).inter
      (isClosed_Icc.preimage hz.continuous))).inter_right <| isOpen_compl_iff.1 <|
        isOpen_iff_mem_nhds.2 fun x hx =>
          (eventually_surjective_mfderiv_prod hq hz (not_not.1 hx)).mono fun y hy => not_not.2 hy
  obtain ⟨r₀, hr₀, hKr₀⟩ := hKc.exists_forall_le' hm.continuousOn (a := 0) fun x hx => by
    obtain ⟨⟨hs, h1, hzx⟩, hns⟩ := hx
    have := fun h => hns (hbd x ⟨hs, h1⟩ hzx h)
    refine lt_min ?_ (lt_min ?_ ?_)
    · exact hs.lt_of_ne' fun h => this (.inl h)
    · exact sub_pos.2 (hzx.1.lt_of_ne fun h => this (.inr (.inl h.symm)))
    · exact sub_pos.2 (hzx.2.lt_of_ne fun h => this (.inr (.inr h)))
  have hKO : z '' Kc ⊆ O₁ := image_subset_iff.2 fun x hx => by_contra fun h =>
    hx.2 (hout x ⟨hx.1.1, hx.1.2.1⟩ ⟨hx.1.2.2, h⟩)
  obtain ⟨ρ₀, hρ₀, hρO⟩ :=
    (hKc.image hz.continuous).exists_cthickening_subset_open hO₁ hKO
  set ρ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  set r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hmem : ∀ x, r ≤ m x → 0 < P.height x ∧ z x ∈ Ioo a b := fun x hx => by
    simp only [m, le_min_iff] at hx
    exact ⟨hr.trans_le hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  set W : Set N := {x | r < m x} ∩ z ⁻¹' Metric.thickening ρ (z '' Kc)
  have hW : IsOpen W := (isOpen_lt continuous_const hm).inter
    (Metric.isOpen_thickening.preimage hz.continuous)
  set C₀ : Set N := P.side ∩ ({x | r ≤ m x} ∩ z ⁻¹' Metric.cthickening ρ (z '' Kc))
  have hC₀ : IsCompact C₀ := P.isCompact_side.inter_right ((isClosed_le continuous_const hm).inter
    (Metric.isClosed_cthickening.preimage hz.continuous))
  set L : Set Y := ι ⁻¹' Kc
  set L' : Set Y := ι ⁻¹' (C₀ ∩ φ ⁻¹' {1})
  have hLc : IsCompact L := hι.isEmbedding.isInducing.isCompact_iff.2 <| by
    rw [image_preimage_eq_of_subset fun x hx => ?_]
    · exact hKc
    · have := hmem x ((half_le_self hr₀.le).trans (hKr₀ x hx))
      exact hmemY x ⟨hx.1.1, hx.1.2.1⟩ this.1 this.2
  have hL'c : IsCompact L' := hι.isEmbedding.isInducing.isCompact_iff.2 <| by
    rw [image_preimage_eq_of_subset fun x hx => ?_]
    · exact hC₀.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)
    · exact hmemY x ⟨hx.1.1, hx.2⟩ (hmem x hx.1.2.1).1 (hmem x hx.1.2.1).2
  have hLW : ι '' L ⊆ W := image_subset_iff.2 fun y hy =>
    ⟨(half_lt_self hr₀).trans_le (hKr₀ _ hy),
      Metric.self_subset_thickening hρ _ (mem_image_of_mem z hy)⟩
  have hWC : W ⊆ C₀ := fun x hx => ⟨(hmem x (le_of_lt hx.1)).1.le, show r ≤ m x from le_of_lt hx.1,
    Metric.thickening_subset_cthickening ρ _ hx.2⟩
  have hWL : ι ⁻¹' W ⊆ L' := fun y hy => ⟨hWC hy, hOq _ y.1.2 y.2⟩
  have hreg : ∀ y ∉ L, ¬ IsCriticalPoint (𝓡 2) (z ∘ ι) y := fun y hy =>
    (hcritical (Diffeomorph.refl _ _ _) y hφ y.1.2.1.le).2 <| not_not.1 fun h =>
      hy ⟨⟨y.1.2.1.le, hOq _ y.1.2 y.2, Ioo_subset_Icc_self y.1.2.2.2⟩, h⟩
  -- the nudge
  obtain ⟨v, hv, η, hη, hraise⟩ := exists_raise_family hz hC₀ fun x hx =>
    hzr x hx.1 (Ioo_subset_Icc_self (hmem x hx.2.1).2)
  obtain ⟨d, hd, hdW, hdη, hmorse, hfin, -, hval⟩ := exists_small_morse_nudge hι.contMDiff
    hι.isEmbedding.injective hι.injective_mfderiv hz hv hW hLW hWL hL'c hLc hreg hA (lt_min hη hρ)
  have hdC : ∀ x ∉ C₀, d x = 0 := fun x hx => by_contra fun h =>
    hx (hWC (hdW (subset_tsupport _ h)))
  obtain ⟨Θ, hΘs, hΘ0, hΘfix, hΘ1⟩ := hraise d hd hdC fun x =>
    ⟨(hdη x).1.trans_le (min_le_left _ _), (hdη x).2.trans_le (min_le_left _ _)⟩
  have hfix : ∀ s, ∀ x ∈ C₀ᶜ, Θ s x = x := fun s x hx => hΘfix s x (hdC x hx)
  have hsub : {x | P.height x ≤ 0 ∨ z x ∉ Ioo a b} ⊆ C₀ᶜ := fun x hx hxC =>
    hx.elim (fun h => h.not_gt (hmem x hxC.2.1).1) fun h => h (hmem x hxC.2.1).2
  have hU : IsOpen C₀ᶜ := hC₀.isClosed.isOpen_compl
  have hsheet : ∀ s, P.IsSheet (φ ∘ (Θ s).symm) := fun s =>
    hφ.comp_symm (Θ s) hU (fun x hx => hsub (.inl hx)) (hfix s)
  have hin : ∀ y : Y, 0 < P.height (Θ 1 (ι y)) ∧ z (Θ 1 (ι y)) ∈ Ioo a b := fun y => by
    by_cases h : P.height (Θ 1 (ι y)) ≤ 0 ∨ z (Θ 1 (ι y)) ∉ Ioo a b
    · have e : Θ 1 (ι y) = ι y := (Θ 1).injective (hfix 1 _ (hsub h))
      rw [e]
      exact ⟨y.1.2.1, y.1.2.2.2⟩
    · rwa [not_or, not_le, not_not] at h
  have hf : (fun y => z (ι y) + d (ι y)) = z ∘ Θ 1 ∘ ι := funext fun y => (hΘ1 _).symm
  rw [hf] at hmorse hfin hval
  refine ⟨Θ, C₀ᶜ, (Θ 1 ∘ ι) '' {y | IsCriticalPoint (𝓡 2) (z ∘ Θ 1 ∘ ι) y}, hΘs, hΘ0, hU, hsub,
    hfix, hsheet, hfin.image _, ?_, fun x hx hzx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨(hin y).2, hρO ?_⟩, ?_⟩
    · have hyρ : z (ι y) ∈ Metric.cthickening ρ (z '' Kc) := (hval y hy).1.1.2.2
      rw [show z ((Θ 1 ∘ ι) y) = z (ι y) + d (ι y) from hΘ1 _,
        show ρ₀ = ρ + ρ from (add_halves ρ₀).symm]
      refine Metric.cthickening_cthickening_subset hρ.le hρ.le _
        (Metric.mem_cthickening_of_dist_le _ (z (ι y)) ρ _ hyρ ?_)
      rw [Real.dist_eq, add_sub_cancel_left]
      exact ((hdη _).1.trans_le (min_le_right _ _)).le
    · have h := (hval y hy).2
      rwa [← hΘ1] at h
  by_cases hxU : P.height x = 0 ∨ z x = a ∨ z x = b
  · left
    have hxU' : x ∈ C₀ᶜ := hsub (hxU.imp le_of_eq fun h h' =>
      h.elim (fun e => h'.1.ne' e) fun e => h'.2.ne e)
    have hev : (φ ∘ (Θ 1).symm) =ᶠ[𝓝 x] φ := eventually_of_mem (hU.mem_nhds hxU') fun y hy =>
      congrArg φ ((congrArg (Θ 1).symm (hfix 1 y hy).symm).trans ((Θ 1).symm_apply_apply y))
    have hev' : (fun y => (((φ ∘ (Θ 1).symm) y).im, z y)) =ᶠ[𝓝 x] fun y => (q y, z y) :=
      hev.mono fun y hy => Prod.ext (congrArg Complex.im hy) rfl
    rw [hev'.mfderiv_eq]
    exact hbd x ⟨hx.1, (hev.self_of_nhds).symm.trans hx.2⟩ hzx hxU
  simp only [not_or] at hxU
  have hxh : 0 < P.height x := hx.1.lt_of_ne' hxU.1
  have hxz : z x ∈ Ioo a b := ⟨hzx.1.lt_of_ne' hxU.2.1, hzx.2.lt_of_ne hxU.2.2⟩
  set p := (Θ 1).symm x with hp
  have hp' : 0 < P.height p ∧ z p ∈ Ioo a b := by
    by_cases h : p ∈ C₀
    · exact hmem p h.2.1
    · have h' := hfix 1 p h
      rw [hp, (Θ 1).apply_symm_apply, ← hp] at h'
      rw [← h']
      exact ⟨hxh, hxz⟩
  obtain ⟨y, hy⟩ := hmemY p ⟨hp'.1.le, hx.2⟩ hp'.1 hp'.2
  have hxy : Θ 1 (ι y) = x := by rw [hy, hp, (Θ 1).apply_symm_apply]
  subst hxy
  by_cases hcr : IsCriticalPoint (𝓡 2) (z ∘ Θ 1 ∘ ι) y
  swap
  · exact .inl ((hcritical (Θ 1) y (hsheet 1) hx.1).1 hcr)
  refine .inr ⟨⟨y, hcr, rfl⟩, ?_⟩
  refine exists_chart_of_nondegenerate (hι.comp_diffeomorph (Θ 1)) (hsheet 1).contMDiff_im
    ((Θ 1).toHomeomorph.isOpenMap O hO) ?_ ((hsheet 1).regular _ hx.1 hx.2) (hmorse.2 y hcr)
  ext w
  simp only [range_comp, hrange, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff,
    comp_apply]
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, by simpa using hu'⟩
  · rintro ⟨⟨u, hu, rfl⟩, hw⟩
    exact ⟨u, ⟨hu, by simpa using hw⟩, rfl⟩

/-- A motion, fixed about the outside of the piece, makes `z` on the sheet Morse in the slab, with
critical values off a finite set and in a given open set outside which there was none. -/
theorem exists_morse_motion [T2Space N] [CompactSpace N] (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {a b : ℝ}
    (hzreg : ∀ x ∈ P.side, z x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0)
    (hrim : ∀ x ∈ P.rim φ, z x ∈ Icc a b →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x))
    {O : Set ℝ} (hO : IsOpen O) (hreg : ∀ x ∈ P.sheet φ, z x ∈ Icc a b \ O →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x))
    (T : Finset ℝ) :
    ∃ (Θ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (U : Set N) (S : Finset ℝ),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => (Θ p.1).symm p.2) ∧
      (∀ x, Θ 0 x = x) ∧ IsOpen U ∧ {x | P.height x ≤ 0} ⊆ U ∧
      (∀ s, ∀ x ∈ U, Θ s x = x) ∧ (∀ s, P.IsSheet (φ ∘ (Θ s).symm)) ∧
      (S : Set ℝ) ⊆ O ∩ Ioo a b ∧ Disjoint S T ∧
      (∀ c ∈ Icc a b, P.IsMorseLevel (φ ∘ (Θ 1).symm) z c) ∧
      ∀ x ∈ P.sheet (φ ∘ (Θ 1).symm), z x ∈ Icc a b \ (S : Set ℝ) →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ ((Θ 1).symm y)).im, z y)) x) := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨fun _ => Diffeomorph.refl _ _ _, univ, ∅, contMDiff_snd, fun _ => rfl, isOpen_univ,
      subset_univ _, fun _ _ _ => rfl, fun _ => hφ, by simp, by simp,
      fun c hc => absurd (hc.1.trans hc.2) hba.not_ge,
      fun x _ hx => absurd (hx.1.1.trans hx.1.2) hba.not_ge⟩
  have hq := hφ.contMDiff_im
  -- the slab is good a little beyond its ends
  set G₁ : Set N := interior {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0}
  set G₂ : Set N := interior {x | x ∈ P.rim φ →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x)}
  have hrimc : IsClosed (P.rim φ) :=
    (isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)
  have hgood : ∀ x ∈ P.side, z x ∈ Icc a b → x ∈ G₁ ∩ G₂ := fun x hx hzx => by
    refine ⟨mem_interior_iff_mem_nhds.2 (eventually_mfderiv_ne_zero hz (hzreg x hx hzx)),
      mem_interior_iff_mem_nhds.2 ?_⟩
    by_cases hr : x ∈ P.rim φ
    · exact (eventually_surjective_mfderiv_prod hq hz (hrim x hr hzx)).mono fun y hy _ => hy
    · exact mem_of_superset (hrimc.isOpen_compl.mem_nhds hr) fun y hy h => absurd h hy
  have hB : IsClosed (z '' (P.side \ (G₁ ∩ G₂))) :=
    ((P.isCompact_side.diff (isOpen_interior.inter isOpen_interior)).image hz.continuous).isClosed
  have hdisj : ∀ t ∈ Icc a b, t ∈ (z '' (P.side \ (G₁ ∩ G₂)))ᶜ := by
    rintro _ ht ⟨x, hx, rfl⟩
    exact hx.2 (hgood x hx.1 ht)
  obtain ⟨ρa, hρa, hA⟩ :=
    Metric.isOpen_iff.1 hB.isOpen_compl a (hdisj a ⟨le_rfl, hab⟩)
  obtain ⟨ρb, hρb, hB'⟩ :=
    Metric.isOpen_iff.1 hB.isOpen_compl b (hdisj b ⟨hab, le_rfl⟩)
  -- regular ends
  let V : TopologicalSpace.Opens N := ⟨{x | 0 < P.height x ∧ 0 < (φ x).re},
    (isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))⟩
  obtain ⟨cs, hι⟩ := hφ.exists_isSurfaceIn V fun x hx => hx
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {x : V // (φ x).im = 0} := cs
  have := hι.isManifold
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : SecondCountableTopology {x : V // (φ x).im = 0} :=
    hι.isEmbedding.secondCountableTopology
  obtain ⟨a', ha', hca⟩ := exists_regular_value_Ioo (hz.comp hι.contMDiff)
    (show a - ρa < a by linarith)
  obtain ⟨b', hb', hcb⟩ := exists_regular_value_Ioo (hz.comp hι.contMDiff)
    (show b < b + ρb by linarith)
  have hgood' : ∀ x ∈ P.side, z x ∈ Icc a' b' → x ∈ G₁ ∩ G₂ := fun x hx hzx => by
    by_contra hG
    have hz' : z x ∈ z '' (P.side \ (G₁ ∩ G₂)) := mem_image_of_mem z ⟨hx, hG⟩
    rcases lt_or_ge (z x) a with h | h
    · exact hA (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ha'.1, hzx.1],
        by linarith⟩) hz'
    rcases le_or_gt (z x) b with h' | h'
    · exact hdisj _ ⟨h, h'⟩ hz'
    · exact hB' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith,
        by linarith [hb'.2, hzx.2]⟩) hz'
  -- the motion
  obtain ⟨Θ, U, C, hΘs, hΘ0, hU, hUsub, hfix, hsheet, hC, hCz, hmorse⟩ :=
    hφ.exists_morse_position hz (fun x hx hzx =>
      interior_subset (s := {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0}) (hgood' x hx hzx).1)
      (fun x hx hzx h => by
        by_cases hh : P.height x = 0
        · exact interior_subset (hgood' x hx.1 hzx).2 ⟨hh, hx.2⟩
        have hxV : x ∈ V := ⟨hx.1.lt_of_ne' hh, by rw [hx.2]; norm_num⟩
        set y : {x : V // (φ x).im = 0} := ⟨⟨x, hxV⟩, by show (φ x).im = 0; rw [hx.2]; rfl⟩
        refine (not_isCriticalPoint_iff hι hz hq (fun w => w.2) (y := y)
          (hφ.regular x hx.1 hx.2)).1 ?_
        rcases h.resolve_left hh with e | e
        · exact hca y e
        · exact hcb y e)
      (hO.union (isOpen_Iio.union (isOpen_Ioi (a := b))) : IsOpen (O ∪ (Iio a ∪ Ioi b)))
      (fun x hx hzx => by
        simp only [Set.mem_sdiff, mem_union, mem_Iio, mem_Ioi, not_or, not_lt] at hzx
        exact hreg x hx ⟨⟨hzx.2.2.1, hzx.2.2.2⟩, hzx.2.1⟩)
      (T.finite_toSet.union (Set.toFinite {a, b}))
  have hmem : ∀ x ∈ C, z x ∈ Icc a b → z x ∈ (O ∩ Ioo a b) \ (T : Set ℝ) := fun x hx hzx => by
    obtain ⟨⟨-, hO'⟩, hA'⟩ := hCz hx
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hA'
    simp only [mem_union, mem_Iio, mem_Ioi] at hO'
    exact ⟨⟨hO'.resolve_right fun h => h.elim hzx.1.not_gt hzx.2.not_gt,
      hzx.1.lt_of_ne' hA'.2.1, hzx.2.lt_of_ne hA'.2.2⟩, hA'.1⟩
  set S := ((hC.image z).inter_of_left (Icc a b)).toFinset
  have hS : (S : Set ℝ) = z '' C ∩ Icc a b := Finite.coe_toFinset _
  refine ⟨Θ, U, S, hΘs, hΘ0, hU, fun x hx => hUsub (.inl hx), hfix, hsheet, ?_, ?_,
    fun c hc x hx hxc => ?_, fun x hx hzx => ?_⟩
  · rw [hS]
    rintro _ ⟨⟨x, hx, rfl⟩, hzx⟩
    exact (hmem x hx hzx).1
  · refine Finset.disjoint_left.2 fun t ht hT => ?_
    obtain ⟨⟨x, hx, rfl⟩, hzx⟩ := hS ▸ Finset.mem_coe.2 ht
    exact (hmem x hx hzx).2 hT
  · exact (hmorse x hx (by rw [hxc]; exact ⟨ha'.2.le.trans hc.1, hc.2.trans hb'.1.le⟩)).imp_right
      fun h => h.2
  · refine (hmorse x hx ⟨ha'.2.le.trans hzx.1.1, hzx.1.2.trans hb'.1.le⟩).resolve_right fun h => ?_
    exact hzx.2 (hS.symm ▸ ⟨mem_image_of_mem z h.1, hzx.1⟩)

/-- A path of sheets, constant about the edge, makes `z` on the sheet Morse in the slab, with
critical values off a finite set and in a given open set outside which there was none. -/
theorem exists_morse [T2Space N] [CompactSpace N] (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {a b : ℝ}
    (hzreg : ∀ x ∈ P.side, z x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0)
    (hrim : ∀ x ∈ P.rim φ, z x ∈ Icc a b →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x))
    {O : Set ℝ} (hO : IsOpen O) (hreg : ∀ x ∈ P.sheet φ, z x ∈ Icc a b \ O →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x))
    (T : Finset ℝ) :
    ∃ (Φ : ℝ → N → ℂ) (S : Finset ℝ), P.IsSheetPath Φ ∧ Φ 0 = φ ∧
      (∃ U, IsOpen U ∧ P.edge ⊆ U ∧ ∀ u, EqOn (Φ u) φ U) ∧
      (S : Set ℝ) ⊆ O ∩ Ioo a b ∧ Disjoint S T ∧
      (∀ c ∈ Icc a b, P.IsMorseLevel (Φ 1) z c) ∧
      ∀ x ∈ P.sheet (Φ 1), z x ∈ Icc a b \ (S : Set ℝ) →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((Φ 1 y).im, z y)) x) := by
  obtain ⟨Θ, U, S, hΘs, hΘ0, hU, hUsub, hfix, hsheet, h⟩ :=
    hφ.exists_morse_motion hz hzreg hrim hO hreg T
  exact ⟨fun u => φ ∘ (Θ u).symm, S, ⟨hφ.contMDiff.comp hΘs, fun u _ => hsheet u⟩,
    funext fun x => congrArg φ
      ((congrArg (Θ 0).symm (hΘ0 x).symm).trans ((Θ 0).symm_apply_apply x)),
    ⟨U, hU, fun x hx => hUsub (le_of_eq hx), fun u x hx =>
      congrArg φ ((congrArg (Θ u).symm (hfix u x hx).symm).trans ((Θ u).symm_apply_apply x))⟩, h⟩

end Piece.IsSheet

end Canon.Sutured

end
