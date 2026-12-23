/-
A lifted surface meets a plane over a cusp in one rim line.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.CuspPlane

/-!
# One rim line in a plane over a cusp

Suppose that each straight arc of the boundary that is free of the surface inside and joins two
points of one lifted surface joins two points of one lifted rim. Then a plane over a cusp that
holds the lifted rims through its points meets each lifted surface in one lifted rim at most.
Otherwise two lines of one lifted surface would lie beside each other, and a segment of a direction
without periods between them would be such an arc.

## Main definitions and results

* `Manifold3.Hyperbolisation.HasRimBigons S B`.
* `Manifold3.Hyperbolisation.IsCuspPlane.mem_component_of_mem`
-/

noncomputable section

open Set Function Topology Filter Complex Jordan
open scoped Real

namespace Manifold3.Hyperbolisation

/-- In every universal cover a stretch over `B` that projects injectively, is free of the lifts of
`S` inside and joins two points of one lifted component of `S` joins two points of one lifted
component of `S ∩ B`. -/
def HasRimBigons {M : Type} [TopologicalSpace M] (S B : Set M) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] (p : W → M), Canon.IsUniversalCover p →
    ∀ Γ : ℝ → W, Continuous Γ → ∀ t t', t < t' → InjOn (p ∘ Γ) (Icc t t') →
      MapsTo Γ (Icc t t') (p ⁻¹' B) → (∀ u ∈ Ioo t t', p (Γ u) ∉ S) → p (Γ t) ∈ S →
        Γ t' ∈ connectedComponentIn (p ⁻¹' S) (Γ t) →
          Γ t' ∈ connectedComponentIn (p ⁻¹' (S ∩ B)) (Γ t)

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {p : W → M} {B : Set M}
  {φ : C(ℂ, W)} {G : AddSubgroup ℂ}

/-- **A small neighbourhood in the plane of a point of a lifted rim.** The rim line cuts it into
the part over the positive and the part over the negative side of the collar, both connected. -/
theorem exists_plane_sides {C : Canon.TwoSidedCut M} (hC : IsRimmedCut C B) (hp : IsCoveringMap p)
    (hφ : IsCuspPlane p B φ G) {z : ℂ} (hz : p (φ z) ∈ C.surface) {E : Set W}
    (hE : E ∈ 𝓝 (φ z)) :
    ∃ (U : Set ℂ) (A A' : Set ℂ), U ∈ 𝓝 z ∧ IsPreconnected A ∧ IsPreconnected A' ∧
      (∀ y ∈ A, φ y ∈ E ∧ p (φ y) ∈ C.collar '' {q | 0 < q.2}) ∧
      (∀ y ∈ A', φ y ∈ E ∧ p (φ y) ∈ C.collar '' {q | q.2 < 0}) ∧
      ∀ y ∈ U, φ y ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ B)) (φ z) ∨
        p (φ y) ∉ C.surface ∧ y ∈ A ∪ A' := by
  obtain ⟨R₀, hR₀, hrange⟩ := hφ.isOpen_image univ isOpen_univ
  obtain ⟨Φ, hzΦ, hΦ⟩ := hp.isLocalHomeomorph (φ z)
  set O := Φ.source ∩ R₀ ∩ interior E
  have hO : IsOpen O := (Φ.open_source.inter hR₀).inter isOpen_interior
  have hzO : φ z ∈ O := ⟨⟨hzΦ, (hrange.le ⟨z, mem_univ z, rfl⟩).2⟩, mem_interior_iff_mem_nhds.2 hE⟩
  obtain ⟨U, hU, hzU, hUN, hUr, hpos, hneg, hline, -⟩ := hC.exists_sides ⟨hz, hφ.mem z⟩
    ((Φ.isOpen_image_of_subset_source hO fun y hy => hy.1.1).mem_nhds
      ⟨φ z, hzO, (congrFun hΦ (φ z)).symm⟩)
  have hsec : ∀ x ∈ U ∩ B, Φ.symm x ∈ O ∧ p (Φ.symm x) = x ∧ x ∈ Φ.target := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hUN hx
    rw [Φ.left_inv hy.1.1]
    exact ⟨hy, congrFun hΦ y, Φ.map_source hy.1.1⟩
  have hin : ∀ x ∈ U ∩ B, Φ.symm x ∈ range φ := fun x hx => by
    obtain ⟨y, -, hy⟩ := hrange.ge ⟨show p _ ∈ B by rw [(hsec x hx).2.1]; exact hx.2,
      (hsec x hx).1.1.2⟩
    exact ⟨y, hy⟩
  have hback : ∀ y, φ y ∈ O → Φ.symm (p (φ y)) = φ y := fun y hy => by
    rw [congrFun hΦ (φ y)]
    exact Φ.left_inv hy.1.1
  have hpre : ∀ P : Set M, IsPreconnected (U ∩ B ∩ P) →
      IsPreconnected (φ ⁻¹' (Φ.symm '' (U ∩ B ∩ P))) := fun P hP => by
    rw [← hφ.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · exact hP.image _ (Φ.continuousOn_symm.mono fun x hx => (hsec x hx.1).2.2)
    · rintro _ ⟨x, hx, rfl⟩
      exact hin x hx.1
  have hmem : ∀ P : Set M, ∀ y ∈ φ ⁻¹' (Φ.symm '' (U ∩ B ∩ P)), φ y ∈ E ∧ p (φ y) ∈ P := by
    rintro P y ⟨x, hx, hxy⟩
    rw [← hxy, (hsec x hx.1).2.1]
    exact ⟨interior_subset (hsec x hx.1).1.2, hx.2⟩
  refine ⟨φ ⁻¹' (O ∩ p ⁻¹' U), _, _, ?_, hpre _ hpos, hpre _ hneg, hmem _, hmem _, fun y hy => ?_⟩
  · exact ((hO.inter (hU.preimage hp.continuous)).preimage φ.continuous).mem_nhds ⟨hzO, hzU⟩
  have hyUB : p (φ y) ∈ U ∩ B := ⟨hy.2, hφ.mem y⟩
  by_cases hyS : p (φ y) ∈ C.surface
  · refine Or.inl ((hline.image Φ.symm (Φ.continuousOn_symm.mono fun x hx =>
      (hsec x hx.1).2.2)).subset_connectedComponentIn
      ⟨p (φ z), ⟨⟨hzU, hφ.mem z⟩, hz⟩, hback z hzO⟩ ?_ ⟨_, ⟨hyUB, hyS⟩, hback y hy.1⟩)
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, (hsec x hx.1).2.1]
    exact ⟨hx.2, hx.1.2⟩
  · refine Or.inr ⟨hyS, ?_⟩
    rcases (collar_sides C).2.2.2.le ⟨hUr hy.2, hyS⟩ with h | h
    · exact Or.inl ⟨_, ⟨hyUB, h⟩, hback y hy.1⟩
    · exact Or.inr ⟨_, ⟨hyUB, h⟩, hback y hy.1⟩

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- **One lifted rim of each lifted surface in the plane.** -/
theorem IsCuspPlane.mem_component_of_mem
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    {C : Canon.TwoSidedCut M} (hC : IsRimmedCut C B) (hbig : HasRimBigons C.surface B)
    (hp : Canon.IsUniversalCover p) (hφ : IsCuspPlane p B φ G)
    (hsub : ∀ z, p (φ z) ∈ C.surface →
      connectedComponentIn (p ⁻¹' (C.surface ∩ B)) (φ z) ⊆ range φ)
    {z z' : ℂ} (hz : p (φ z) ∈ C.surface)
    (hT : φ z' ∈ connectedComponentIn (p ⁻¹' C.surface) (φ z)) :
    φ z' ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ B)) (φ z) := by
  classical
  have := Canon.locallyPathConnectedSpace_of_isLocalHomeomorph
    hp.isCoveringMap.isLocalHomeomorph
  by_contra hout
  obtain ⟨F₀, v, hF₀c, hv, hv0, hF₀p, hF₀i, hF₀r⟩ :=
    hφ.exists_line hC hp.isCoveringMap hz (hsub z hz)
  obtain ⟨L, N, hN, hLN, hL, hLaxis, hLI⟩ := hφ.exists_normalised hv hv0
  let ψ : ℂ → W := fun y => φ (L y)
  have hψ : Continuous ψ := φ.continuous.comp L.continuous
  let Λ : ℂ → Set ℂ := fun y => ψ ⁻¹' connectedComponentIn (p ⁻¹' (C.surface ∩ B)) (ψ y)
  have hΛmem : ∀ y, p (ψ y) ∈ C.surface → y ∈ Λ y := fun y hy =>
    mem_connectedComponentIn ⟨hy, hφ.mem _⟩
  have hΛeq : ∀ y y', y' ∈ Λ y → Λ y' = Λ y := fun y y' hy => by
    simp only [Λ, connectedComponentIn_eq (show ψ y' ∈ _ from hy)]
  have hΛS : ∀ y y', y' ∈ Λ y → p (ψ y') ∈ C.surface ∧
      connectedComponentIn (p ⁻¹' C.surface) (ψ y') =
        connectedComponentIn (p ⁻¹' C.surface) (ψ y) := fun y y' hy =>
    ⟨(connectedComponentIn_subset (p ⁻¹' (C.surface ∩ B)) _ hy).1, (connectedComponentIn_eq
      (connectedComponentIn_mono _ (preimage_mono inter_subset_left) hy)).symm⟩
  -- the periods
  have hper : ∀ (s t : ℂ) (n : ℤ), t = s + n * (2 * π * I) → L t - L s ∈ G := fun s t n h => by
    rw [← map_sub, h, add_sub_cancel_left, ← zsmul_eq_mul, map_zsmul]
    exact G.zsmul_mem hL n
  have hvert : ∀ (F : ℝ → ℂ) (w : ℂ), Continuous F → w ≠ 0 → L w ∈ G → w.re = 0 →
      (∀ t, F (t + 1) = F t + w) → (∀ s t, L (F t) - L (F s) ∈ G → ∃ n : ℤ, t = s + n) →
      ∃ F' : ℝ → ℂ, Continuous F' ∧ range F' = range F ∧
        (∀ t, F' (t + 1) = F' t + 2 * π * I) ∧
        ∀ s t, cexp (F' s) = cexp (F' t) → ∃ n : ℤ, t = s + n := by
    intro F w hF hw hwG hre hFp hFi
    have hwI : w = (w.im : ℂ) * I := Complex.ext (by simpa using hre) (by simp)
    obtain ⟨k, hk⟩ := hLI w.im (hwI ▸ hwG)
    have hexp : ∀ s t, cexp (F s) = cexp (F t) → ∃ n : ℤ, t = s + n := fun s t h => by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
      exact hFi s t (hper _ _ (-n) (by push_cast; linear_combination -hn))
    exact Jordan.exists_reparam_period hF
      (k := k) (fun h => hw (by rw [hwI, hk, h]; simp))
      (fun t => by rw [hFp, hwI, hk]; push_cast; ring) hexp
  -- the line through the first point
  obtain ⟨F₁, hF₁, hF₁r, hF₁p, hF₁i⟩ := hvert (fun t => L.symm (F₀ t)) (L.symm v) (by fun_prop)
    (fun h => hv0 (L.symm.injective (h.trans (map_zero L.symm).symm)))
    (by rwa [L.apply_symm_apply]) (by rw [← hLN, L.symm_apply_apply]; simp)
    (fun t => by rw [hF₀p, map_add]) (fun s t h => hF₀i s t (by simpa using h))
  set y₀ := L.symm z
  have hy₀ : ψ y₀ = φ z := congrArg φ (L.apply_symm_apply z)
  have hF₁Λ : range F₁ = Λ y₀ := by
    ext y
    rw [hF₁r]
    show _ ↔ ψ y ∈ connectedComponentIn _ (ψ y₀)
    rw [hy₀]
    constructor
    · rintro ⟨t, rfl⟩
      show φ (L (L.symm (F₀ t))) ∈ _
      rw [L.apply_symm_apply]
      exact hF₀r.le (mem_range_self t)
    · intro hy
      obtain ⟨t, ht⟩ := hF₀r.ge hy
      exact ⟨t, (congrArg L.symm ht).trans (L.symm_apply_apply y)⟩
  obtain ⟨hJ₀, hJ₀0, hJ₀pre⟩ := isJordanCurve_exp_line hF₁ hF₁p hF₁i
  have hbdd : ∃ R, ∀ y ∈ Λ y₀, |y.re| ≤ R := by
    have hper : Periodic (fun t => |(F₁ t).re|) 1 := fun t => by
      simp only [hF₁p]; simp
    obtain ⟨R, hR⟩ := (hper.compact_of_continuous one_ne_zero (by fun_prop)).bddAbove
    refine ⟨R, fun y hy => ?_⟩
    obtain ⟨t, rfl⟩ := hF₁Λ.ge hy
    exact hR (mem_range_self t)
  -- all lines have the period
  have hlines : ∀ y, p (ψ y) ∈ C.surface → ∃ F : ℝ → ℂ, Continuous F ∧ range F = Λ y ∧
      (∀ t, F (t + 1) = F t + 2 * π * I) ∧
        ∀ s t, cexp (F s) = cexp (F t) → ∃ n : ℤ, t = s + n := by
    intro y hy
    obtain ⟨G₀, u, hGc, hu, hu0, hGp, hGi, hGr⟩ :=
      hφ.exists_line hC hp.isCoveringMap (show p (φ (L y)) ∈ _ from hy) (hsub _ hy)
    set F := fun t => L.symm (G₀ t)
    set w := L.symm u
    have hFr : range F = Λ y := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        show φ (L (L.symm (G₀ t))) ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ B)) (φ (L y))
        rw [L.apply_symm_apply]
        exact hGr.le (mem_range_self t)
      · intro hx
        obtain ⟨t, ht⟩ := hGr.ge hx
        exact ⟨t, (congrArg L.symm ht).trans (L.symm_apply_apply x)⟩
    have hFp : ∀ t, F (t + 1) = F t + w := fun t => by simp only [F, w, hGp, map_add]
    have hre : w.re = 0 := by
      by_contra hre
      have hFn : ∀ (n : ℤ) (t : ℝ), F (t + n) = F t + n * w := fun n t => by
        have h : Periodic (fun t : ℝ => F t - t * w) 1 := fun t => by
          simp only [hFp]
          push_cast
          ring
        have := h.int_mul n t
        simp only [mul_one] at this
        push_cast at this
        linear_combination this
      have hgo : ∀ a R : ℝ, ∃ n : ℤ, R < a + n * w.re ∧ ∃ m : ℤ, a + m * w.re < R := fun a R => by
        rcases lt_or_gt_of_ne hre with h | h
        · obtain ⟨n, hn⟩ := exists_int_lt ((R - a) / w.re)
          obtain ⟨m, hm⟩ := exists_int_gt ((R - a) / w.re)
          rw [lt_div_iff_of_neg h] at hn
          rw [div_lt_iff_of_neg h] at hm
          exact ⟨n, by linarith, m, by linarith⟩
        · obtain ⟨n, hn⟩ := exists_int_gt ((R - a) / w.re)
          obtain ⟨m, hm⟩ := exists_int_lt ((R - a) / w.re)
          rw [div_lt_iff₀ h] at hn
          rw [lt_div_iff₀ h] at hm
          exact ⟨n, by linarith, m, by linarith⟩
      have hFre : ∀ (n : ℤ) (t : ℝ), (F (t + n)).re = (F t).re + n * w.re := fun n t => by
        rw [hFn]; simp
      obtain ⟨_, ⟨t, rfl⟩, htJ⟩ := exists_exp_mem_of_unbounded hJ₀ hJ₀0
        (isPreconnected_range (show Continuous F by fun_prop))
        (fun R => by
          obtain ⟨-, -, m, hm⟩ := hgo (F 0).re R
          exact ⟨_, mem_range_self _, (hFre m 0).trans_lt hm⟩)
        (fun R => by
          obtain ⟨n, hn, -⟩ := hgo (F 0).re R
          exact ⟨_, mem_range_self _, hn.trans_eq (hFre n 0).symm⟩)
      have hmeet : F t ∈ Λ y₀ := hF₁Λ ▸ hJ₀pre.le htJ
      obtain ⟨R, hR⟩ := hbdd
      obtain ⟨n, hn, -⟩ := hgo (F t).re R
      have : F (t + n) ∈ Λ y₀ := by
        rw [← hΛeq _ _ hmeet, hΛeq _ _ (hFr.le (mem_range_self t))]
        exact hFr.le (mem_range_self _)
      have := (le_abs_self _).trans (hR _ this)
      rw [hFre] at this
      linarith
    obtain ⟨F', hF', hrg, hp', hi'⟩ := hvert F w (by fun_prop)
      (fun h => hu0 (L.symm.injective (h.trans (map_zero L.symm).symm)))
      (by rwa [L.apply_symm_apply]) hre hFp (fun s t h => hGi s t (by simpa [F] using h))
    exact ⟨F', hF', hrg.trans hFr, hp', hi'⟩
  -- the curves and their labels
  let κ := {K : Set ℂ // ∃ y, p (ψ y) ∈ C.surface ∧ K = Λ y}
  have hK : ∀ k : κ, ∃ F : ℝ → ℂ, Continuous F ∧ range F = k.1 ∧
      IsJordanCurve (cexp '' k.1) ∧ 0 ∈ inside (cexp '' k.1) ∧ cexp ⁻¹' (cexp '' k.1) = k.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨F, hF, hFr, hFp, hFi⟩ := hlines y hy
    obtain ⟨h1, h2, h3⟩ := isJordanCurve_exp_line hF hFp hFi
    rw [range_comp' cexp F, hFr] at h1 h2 h3
    exact ⟨F, hF, hFr, h1, h2, h3⟩
  have hKmem : ∀ (k : κ) (y : ℂ), cexp y ∈ cexp '' k.1 → k.1 = Λ y ∧ p (ψ y) ∈ C.surface := by
    intro k y hy
    obtain ⟨F, -, -, -, -, hpre⟩ := hK k
    obtain ⟨x, hx, hkx⟩ := k.2
    have : y ∈ Λ x := hkx ▸ hpre.le hy
    exact ⟨hkx.trans (hΛeq _ _ this).symm, (hΛS _ _ this).1⟩
  let label : κ → Set W := fun k => connectedComponentIn (p ⁻¹' C.surface) (ψ k.2.choose)
  have hlabel : ∀ (k : κ) (y : ℂ), cexp y ∈ cexp '' k.1 →
      label k = connectedComponentIn (p ⁻¹' C.surface) (ψ y) := fun k y hy =>
    ((hΛS k.2.choose y (k.2.choose_spec.2 ▸ (hKmem k y hy).1.symm ▸
      hΛmem y (hKmem k y hy).2)).2).symm
  -- the sides
  have hside : ∀ w, p w ∈ C.surface → ∃ σ : W → Prop,
      (∀ x ∉ connectedComponentIn (p ⁻¹' C.surface) w, ∀ᶠ y in 𝓝 x, σ y ↔ σ x) ∧
      ∀ x ∈ connectedComponentIn (p ⁻¹' C.surface) w, ∀ᶠ y in 𝓝 x,
        (p y ∈ C.collar '' {q | 0 < q.2} → σ y) ∧ (p y ∈ C.collar '' {q | q.2 < 0} → ¬ σ y) := by
    intro w hw
    obtain ⟨σ, hσ, hnear⟩ := C.exists_lifted_sides hp w hloc (hp.pieceAt w C.surface w hw)
    have hT := C.connectedComponentIn_preimage_surface hp w hw
    refine ⟨σ, fun x hx => hσ x (hT ▸ hx), fun x hx => (hnear x (hT ▸ hx)).mono fun y hy =>
      ⟨?_, ?_⟩⟩
    all_goals
      rintro ⟨q, hq, hqy⟩
      have hr : p y ∈ range C.collar := ⟨q, hqy⟩
      have hh : C.height y hr = q.2 := congrArg Prod.snd (C.isOpenEmbedding.injective
        ((C.collar_coord ⟨_, hr⟩).trans hqy.symm))
      have hns : p y ∉ C.surface := fun h => by
        rw [← hqy] at h
        have := C.collar_mem_surface_iff.1 h
        exact absurd hq (by simp [this])
    · exact (hy hr hns).2 (hh.symm ▸ hq)
    · exact fun hσy => lt_asymm (hh ▸ (hy hr hns).1 hσy : 0 < q.2) hq
  choose side hside₁ hside₂ using hside
  let σ : Set W → ℂ → Prop := fun i y =>
    ∀ h : ∃ w, p w ∈ C.surface ∧ connectedComponentIn (p ⁻¹' C.surface) w = i,
      side h.choose h.choose_spec.1 (ψ y)
  have hσeq : ∀ i y w, ∀ hw : p w ∈ C.surface, connectedComponentIn (p ⁻¹' C.surface) w = i →
      ∃ h : ∃ w, p w ∈ C.surface ∧ connectedComponentIn (p ⁻¹' C.surface) w = i,
        σ i y ↔ side h.choose h.choose_spec.1 (ψ y) := fun i y w hw hi =>
    ⟨⟨w, hw, hi⟩, fun hy => hy _, fun hy _ => hy⟩
  have hnbhd : ∀ y, p (ψ y) ∈ C.surface → ∀ E ∈ 𝓝 (ψ y), ∃ (U A A' : Set ℂ), U ∈ 𝓝 y ∧
      IsPreconnected A ∧ IsPreconnected A' ∧
      (∀ x ∈ A, ψ x ∈ E ∧ p (ψ x) ∈ C.collar '' {q | 0 < q.2}) ∧
      (∀ x ∈ A', ψ x ∈ E ∧ p (ψ x) ∈ C.collar '' {q | q.2 < 0}) ∧
      ∀ x ∈ U, x ∈ Λ y ∨ p (ψ x) ∉ C.surface ∧ x ∈ A ∪ A' := fun y hy E hE => by
    obtain ⟨U, A, A', hU, hA, hA', hAm, hA'm, hUA⟩ :=
      exists_plane_sides hC hp.isCoveringMap hφ (show p (φ (L y)) ∈ _ from hy) hE
    refine ⟨L ⁻¹' U, L ⁻¹' A, L ⁻¹' A', L.continuous.continuousAt.preimage_mem_nhds hU,
      L.toHomeomorph.isPreconnected_preimage.2 hA, L.toHomeomorph.isPreconnected_preimage.2 hA',
      fun x hx => hAm _ hx, fun x hx => hA'm _ hx, fun x hx => hUA _ hx⟩
  -- two lines of one label
  have hz'S : p (φ z') ∈ C.surface := connectedComponentIn_subset (p ⁻¹' C.surface) _ hT
  let k₀ : κ := ⟨Λ y₀, y₀, by rw [hy₀]; exact hz, rfl⟩
  let k₁ : κ := ⟨Λ (L.symm z'), L.symm z', by
    rw [show ψ (L.symm z') = φ z' from congrArg φ (L.apply_symm_apply z')]; exact hz'S, rfl⟩
  have hy₁ : ψ (L.symm z') = φ z' := congrArg φ (L.apply_symm_apply z')
  have hmem₀ : cexp y₀ ∈ cexp '' k₀.1 := ⟨y₀, hΛmem y₀ (by rw [hy₀]; exact hz), rfl⟩
  have hmem₁ : cexp (L.symm z') ∈ cexp '' k₁.1 :=
    ⟨_, hΛmem _ (by rw [hy₁]; exact hz'S), rfl⟩
  have hne : k₀ ≠ k₁ := fun h => by
    refine hout ?_
    rw [← hy₀, ← hy₁]
    show L.symm z' ∈ Λ y₀
    rw [show Λ y₀ = Λ (L.symm z') from congrArg Subtype.val h]
    exact hΛmem _ (by rw [hy₁]; exact hz'S)
  obtain ⟨a, b, l, l', hab, hla, hlb, hll, hlab, hfree⟩ := Jordan.exists_free_segment
    (κ := κ) (J := fun k => cexp '' k.1) (fun k => let ⟨_, _, _, h, _, _⟩ := hK k; h)
    (fun k => let ⟨_, _, _, _, h, _⟩ := hK k; h)
    (fun k k' hkk => disjoint_left.2 fun _ ⟨x, hx, hxe⟩ hx' => hkk (Subtype.ext
      ((hKmem k x ⟨x, hx, rfl⟩).1.trans (hKmem k' x (hxe.symm ▸ hx')).1.symm)))
    (fun a b => by
      have hnb : ∀ x : ℝ, ∃ V ∈ 𝓝 x,
          {k : κ | ∃ y ∈ V, cexp (y : ℝ) ∈ cexp '' k.1}.Subsingleton := by
        intro x
        by_cases hx : p (ψ x) ∈ C.surface
        · obtain ⟨U, A, A', hU, -, -, -, -, hUA⟩ := hnbhd x hx univ univ_mem
          refine ⟨_, Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hU, ?_⟩
          have hone : ∀ k : κ, (∃ y ∈ ofReal ⁻¹' U, cexp (y : ℝ) ∈ cexp '' k.1) → k.1 = Λ x := by
            rintro k ⟨y, hy, hyk⟩
            obtain ⟨hk, hyS⟩ := hKmem k _ hyk
            rcases hUA _ hy with h | h
            · exact hk.trans (hΛeq _ _ h)
            · exact absurd hyS h.1
          exact fun k hk k' hk' => Subtype.ext ((hone k hk).trans (hone k' hk').symm)
        · refine ⟨{y : ℝ | p (ψ y) ∉ C.surface}, (C.isCompact.isClosed.isOpen_compl.preimage
            (hp.isCoveringMap.continuous.comp (hψ.comp Complex.continuous_ofReal))).mem_nhds hx,
            fun k hk => ?_⟩
          obtain ⟨y, hy, hyk⟩ := hk
          exact absurd (hKmem k _ hyk).2 hy
      choose V hV hVs using hnb
      obtain ⟨t, -, ht⟩ := isCompact_Icc.elim_nhds_subcover V (fun x _ => hV x)
      refine (t.finite_toSet.biUnion fun x _ => (hVs x).finite).subset ?_
      rintro k ⟨y, hy, hyk⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_biUnion hx ⟨y, hyx, hyk⟩)
    (fun k => by
      obtain ⟨F, hF, hFr, -, -, hpre⟩ := hK k
      rw [hpre, ← hFr]
      exact isPreconnected_range hF)
    (label := label) (σ := σ)
    (fun i y hy => by
      by_cases hi : ∃ w, p w ∈ C.surface ∧ connectedComponentIn (p ⁻¹' C.surface) w = i
      · have hnot : ψ y ∉ connectedComponentIn (p ⁻¹' C.surface) hi.choose := fun hyT => by
          have hyS : p (ψ y) ∈ C.surface := connectedComponentIn_subset (p ⁻¹' C.surface) _ hyT
          refine hy ⟨Λ y, y, hyS, rfl⟩ ⟨y, hΛmem y hyS, rfl⟩ ?_
          rw [hlabel _ y ⟨y, hΛmem y hyS, rfl⟩, ← connectedComponentIn_eq hyT, hi.choose_spec.2]
        filter_upwards [hψ.continuousAt.eventually (hside₁ _ hi.choose_spec.1 _ hnot)] with x hx
        exact ⟨fun h _ => hx.1 (h hi), fun h _ => hx.2 (h hi)⟩
      · exact Eventually.of_forall fun x => iff_of_true (fun h => absurd h hi) fun h => absurd h hi)
    (fun k y hy => by
      obtain ⟨hk, hyS⟩ := hKmem k y hy
      have hi : ∃ w, p w ∈ C.surface ∧ connectedComponentIn (p ⁻¹' C.surface) w = label k :=
        ⟨ψ y, hyS, (hlabel k y hy).symm⟩
      have hyT : ψ y ∈ connectedComponentIn (p ⁻¹' C.surface) hi.choose := by
        rw [hi.choose_spec.2, hlabel k y hy]
        exact mem_connectedComponentIn hyS
      obtain ⟨U, A, A', hU, hA, hA', hAm, hA'm, hUA⟩ :=
        hnbhd y hyS _ (hside₂ _ hi.choose_spec.1 _ hyT)
      obtain ⟨-, -, -, hJk, -, -⟩ := hK k
      have hσA : ∀ x ∈ A, σ (label k) x := fun x hx _ => (hAm x hx).1.1 (hAm x hx).2
      have hσA' : ∀ x ∈ A', ¬ σ (label k) x := fun x hx h => (hA'm x hx).1.2 (hA'm x hx).2 (h hi)
      have hsidesA : ∀ A₁ : Set ℂ, IsPreconnected A₁ → (∀ x ∈ A₁, p (ψ x) ∉ C.surface) →
          (∀ x ∈ A₁, cexp x ∈ inside (cexp '' k.1)) ∨
            ∀ x ∈ A₁, cexp x ∈ outside (cexp '' k.1) := fun A₁ hA₁ hoff =>
        (isPreconnected_iff_subset_of_disjoint.1 hA₁ _ _
          (hJk.isOpen_inside.preimage Complex.continuous_exp)
          (hJk.isOpen_outside.preimage Complex.continuous_exp)
          (fun x hx => mem_inside_or_mem_outside fun h => hoff x hx (hKmem k x h).2)
          (by rw [← preimage_inter, (disjoint_inside_outside _).inter_eq, preimage_empty,
            inter_empty])).imp (fun h x hx => h hx) fun h x hx => h hx
      have hoffS : ∀ A₁ : Set ℂ, (∀ x ∈ A₁, p (ψ x) ∈ C.collar '' {q | 0 < q.2} ∪
          C.collar '' {q | q.2 < 0}) → ∀ x ∈ A₁, p (ψ x) ∉ C.surface := fun A₁ h x hx =>
        ((collar_sides C).2.2.2.ge (h x hx)).2
      have hcl : ∀ P : Set ℂ, frontier P = cexp '' k.1 → Disjoint P (cexp '' k.1) →
          ∃ x ∈ A ∪ A', cexp x ∈ P := fun P hP hd => by
        obtain ⟨x, hxU, hxP⟩ := mem_closure_iff_nhds.1
          (Complex.isOpenMap_exp.preimage_closure_subset_closure_preimage
            (show y ∈ cexp ⁻¹' closure P from frontier_subset_closure (hP.ge hy))) U hU
        refine ⟨x, ((hUA x hxU).resolve_left fun h => hd.le_bot ⟨hxP, x, hk ▸ h, rfl⟩).2, hxP⟩
      obtain ⟨xi, hxi, hxin⟩ := hcl _ hJk.frontier_inside (disjoint_inside _)
      obtain ⟨xo, hxo, hxout⟩ := hcl _ hJk.frontier_outside (disjoint_outside _)
      have hio : ∀ x, cexp x ∈ inside (cexp '' k.1) → cexp x ∉ outside (cexp '' k.1) :=
        fun x h h' => (disjoint_inside_outside _).le_bot ⟨h, h'⟩
      rcases hsidesA A hA (hoffS A fun x hx => Or.inl (hAm x hx).2) with hAi | hAo <;>
        rcases hsidesA A' hA' (hoffS A' fun x hx => Or.inr (hA'm x hx).2) with hA'i | hA'o
      · exact absurd hxout (hio xo (hxo.elim (hAi xo) (hA'i xo)))
      · refine ⟨True, Filter.mem_of_superset hU fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
        all_goals
          rcases hUA x hx with hl | ⟨-, hxA | hxA⟩
        · exact absurd h ((disjoint_inside _).notMem_of_mem_right ⟨x, hk ▸ hl, rfl⟩)
        · exact iff_true_intro (hσA x hxA)
        · exact absurd h (fun h => hio x h (hA'o x hxA))
        · exact absurd h ((disjoint_outside _).notMem_of_mem_right ⟨x, hk ▸ hl, rfl⟩)
        · exact absurd h (hio x (hAi x hxA))
        · exact iff_of_false (hσA' x hxA) (by simp)
      · refine ⟨False, Filter.mem_of_superset hU fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
        all_goals
          rcases hUA x hx with hl | ⟨-, hxA | hxA⟩
        · exact absurd h ((disjoint_inside _).notMem_of_mem_right ⟨x, hk ▸ hl, rfl⟩)
        · exact absurd h (fun h => hio x h (hAo x hxA))
        · exact iff_of_false (hσA' x hxA) id
        · exact absurd h ((disjoint_outside _).notMem_of_mem_right ⟨x, hk ▸ hl, rfl⟩)
        · exact iff_of_true (hσA x hxA) id
        · exact absurd h (hio x (hA'i x hxA))
      · exact absurd (hxi.elim (hAo xi) (hA'o xi)) (hio xi hxin))
    (fun i k k' y y' hki hlk hy hy' => by
      by_cases hi : ∃ w, p w ∈ C.surface ∧ connectedComponentIn (p ⁻¹' C.surface) w = i
      · have heq : side hi.choose hi.choose_spec.1 (ψ y) ↔
            side hi.choose hi.choose_spec.1 (ψ y') := by
          have := isPreconnected_iff_preconnectedSpace.1
            (isPreconnected_connectedComponentIn (F := p ⁻¹' C.surface) (x := ψ y))
          have hlc : IsLocallyConstant fun x : connectedComponentIn (p ⁻¹' C.surface) (ψ y) =>
              side hi.choose hi.choose_spec.1 x.1 :=
            (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
              (continuous_subtype_val.continuousAt.eventually (hside₁ _ hi.choose_spec.1 _
                fun hx => hki (by
                  rw [hlabel k y hy, connectedComponentIn_eq x.2, ← connectedComponentIn_eq hx,
                    hi.choose_spec.2]))).mono fun _ h => propext h
          refine iff_of_eq (hlc.apply_eq_of_preconnectedSpace
            ⟨ψ y, mem_connectedComponentIn (hKmem k y hy).2⟩ ⟨ψ y', ?_⟩)
          rw [← hlabel k y hy, ← hlk, hlabel k' y' hy']
          exact mem_connectedComponentIn (hKmem k' y' hy').2
        exact ⟨fun h _ => heq.1 (h hi), fun h _ => heq.2 (h hi)⟩
      · exact iff_of_true (fun h => absurd h hi) fun h => absurd h hi)
    hne (by rw [hlabel k₀ y₀ hmem₀, hlabel k₁ _ hmem₁, hy₀, hy₁, connectedComponentIn_eq hT])
  -- the segment is an arc
  refine hll (Subtype.ext ?_)
  have hSa := hKmem l a hla
  have hSb := hKmem l' b hlb
  have hres := hbig W p hp (fun t => ψ t) (hψ.comp Complex.continuous_ofReal) a b hab
    (fun s _ t _ hst => by
      have : L ((t - s : ℝ) : ℂ) ∈ G := by
        rw [ofReal_sub, map_sub]
        exact (hφ.eq_iff _ _).1 hst
      linarith [hLaxis _ this])
    (fun t _ => hφ.mem _)
    (fun t ht h => hfree t ht ⟨Λ t, t, h, rfl⟩ ⟨t, hΛmem t h, rfl⟩) hSa.2
    (by rw [← hlabel l a hla, hlab, hlabel l' b hlb]; exact mem_connectedComponentIn hSb.2)
  rw [hSa.1, hSb.1]
  exact (hΛeq _ _ hres).symm

end Manifold3.Hyperbolisation

end
