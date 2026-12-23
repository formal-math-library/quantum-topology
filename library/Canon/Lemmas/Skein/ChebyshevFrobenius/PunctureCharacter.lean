/-
Characters take the same value on all small loops around one puncture.
-/
import Canon.Surface.Punctured
import Canon.Surface.PeripheralAround
import Canon.CharacterVariety.Character
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Matrix.TraceFinTwo
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureDisc
import Canon.Lemmas.Surface.TypeCompact

/-!
# Loops around a puncture and characters

Two simple closed curves of a punctured surface that go around the same puncture, each being the
boundary circle of an embedded closed disc which contains this puncture and no other, are freely
homotopic up to their direction: the disc of the second, shrunk towards the puncture, lies in the
open disc of the first, and the region between a Jordan curve and a round circle around it is an
annulus.  Hence the elements of the fundamental group that represent them are conjugate up to
inversion, and every `SL₂(ℂ)`-character takes the same value on them.

## Main results

* `Skein.KCF.exists_homotopic_of_discs`: the boundary circle of the second disc is homotopic, in
  the punctured surface, to an injective loop with the same image as the boundary circle of the
  first.
* `Skein.KCF.character_eq_of_isPeripheralLoopAround_of_nhds`: the equality of the values of a
  character, given that the images of the open discs are neighbourhoods of the puncture.
* `Skein.KCF.character_eq_of_isPeripheralLoopAround`: the same for a punctured surface, where
  invariance of domain gives the neighbourhoods.
-/

open Metric Set

namespace Skein.KCF

section Lift

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- A continuous map with values in the image of an embedding factors through the embedding by a
continuous map. -/
theorem exists_continuousMap_comp_eq (hι : Topology.IsEmbedding ι) {Y : Type*}
    [TopologicalSpace Y] {F : Y → Sbar} (hF : Continuous F) (hmem : ∀ y, F y ∈ range ι) :
    ∃ F' : C(Y, S), ∀ y, ι (F' y) = F y := by
  let e : S ≃ₜ range ι := hι.toHomeomorph
  refine ⟨⟨fun y => e.symm ⟨F y, hmem y⟩, e.symm.continuous.comp (hF.subtype_mk hmem)⟩,
    fun y => ?_⟩
  have h1 : (e (e.symm ⟨F y, hmem y⟩) : Sbar) = F y := by
    rw [Homeomorph.apply_symm_apply]
  exact h1

/-- Two maps of the circle to the source of an embedding are homotopic when their images under
the embedding are joined by a homotopy inside the image of the embedding. -/
theorem homotopic_of_isEmbedding (hι : Topology.IsEmbedding ι) {γ₀ γ₁ : C(Circle, S)}
    {F : unitInterval × Circle → Sbar} (hF : Continuous F) (hmem : ∀ p, F p ∈ range ι)
    (h0 : ∀ z, F (0, z) = ι (γ₀ z)) (h1 : ∀ z, F (1, z) = ι (γ₁ z)) : γ₀.Homotopic γ₁ := by
  obtain ⟨F', hF'⟩ := exists_continuousMap_comp_eq hι hF hmem
  exact ⟨⟨F', fun z => hι.injective ((hF' _).trans (h0 z)),
    fun z => hι.injective ((hF' _).trans (h1 z))⟩⟩

end Lift

section Center

variable {X : Type*} [TopologicalSpace X]

/-- A homeomorphism of the plane that fixes every point of norm at least one maps the closed
unit disc to itself, and the open unit disc to itself. -/
theorem norm_apply_of_fix {U : ℂ ≃ₜ ℂ} (hU : ∀ z, 1 ≤ ‖z‖ → U z = z) (z : ℂ) :
    (‖z‖ ≤ 1 → ‖U z‖ ≤ 1) ∧ (‖z‖ < 1 → ‖U z‖ < 1) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · by_contra hcon
    rw [not_le] at hcon
    have h2 : U z = z := U.injective (hU _ hcon.le)
    rw [h2] at hcon
    exact absurd hz (not_le.2 hcon)
  · by_contra hcon
    rw [not_lt] at hcon
    have h2 : U z = z := U.injective (hU _ hcon)
    rw [h2] at hcon
    exact absurd hz (not_lt.2 hcon)

/-- An embedded closed disc can be parametrised anew so that a given point of it off the
boundary circle is the image of the centre: the new embedding agrees with the old one on the
unit circle, it has the same image, and the open disc has the same image. -/
theorem exists_isEmbedding_center {f : ↥(closedBall (0 : ℂ) 1) → X}
    (hf : Topology.IsEmbedding f) {v : X} (hv : v ∈ range f)
    (hvC : v ∉ f '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ f₀ : ↥(closedBall (0 : ℂ) 1) → X, Topology.IsEmbedding f₀ ∧
      (∀ z : ↥(closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → f₀ z = f z) ∧ range f₀ = range f ∧
      f₀ ⟨0, mem_closedBall_self zero_le_one⟩ = v ∧
      f₀ '' {z | ‖(z : ℂ)‖ < 1} = f '' {z | ‖(z : ℂ)‖ < 1} := by
  obtain ⟨w, rfl⟩ := hv
  have hw1 : ‖(w : ℂ)‖ < 1 :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2) fun h => hvC ⟨w, h, rfl⟩
  obtain ⟨T, hTfix, hTw⟩ := Jordan.exists_homeomorph_center hw1
  have hSfix : ∀ z, 1 ≤ ‖z‖ → T.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hTfix z hz]
  let τ : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(closedBall (0 : ℂ) 1) :=
    { toFun := fun z => ⟨T.symm z, mem_closedBall_zero_iff.2
        ((norm_apply_of_fix hSfix z).1 (mem_closedBall_zero_iff.1 z.2))⟩
      invFun := fun z => ⟨T z, mem_closedBall_zero_iff.2
        ((norm_apply_of_fix hTfix z).1 (mem_closedBall_zero_iff.1 z.2))⟩
      left_inv := fun z => Subtype.ext (T.apply_symm_apply z)
      right_inv := fun z => Subtype.ext (T.symm_apply_apply z)
      continuous_toFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (T.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hτ : ∀ z, ((τ z : ↥(closedBall (0 : ℂ) 1)) : ℂ) = T.symm z := fun _ => rfl
  have hτs : ∀ z, ((τ.symm z : ↥(closedBall (0 : ℂ) 1)) : ℂ) = T z := fun _ => rfl
  refine ⟨f ∘ τ, hf.comp τ.isEmbedding, fun z hz => ?_, ?_, ?_, ?_⟩
  · show f (τ z) = f z
    congr 1
    exact Subtype.ext ((hτ z).trans (hSfix z hz.ge))
  · rw [range_comp, τ.surjective.range_eq, image_univ]
  · show f (τ ⟨0, _⟩) = f w
    congr 1
    apply Subtype.ext
    rw [hτ]
    show T.symm 0 = w
    rw [Homeomorph.symm_apply_eq, hTw]
  · rw [image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      show ‖((τ y : ↥(closedBall (0 : ℂ) 1)) : ℂ)‖ < 1
      rw [hτ]
      exact (norm_apply_of_fix hSfix y).2 hy
    · intro hz
      refine ⟨τ.symm z, ?_, τ.apply_symm_apply z⟩
      show ‖((τ.symm z : ↥(closedBall (0 : ℂ) 1)) : ℂ)‖ < 1
      rw [hτs]
      exact (norm_apply_of_fix hTfix z).2 hz

end Center

section Discs

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- **Two discs around one puncture.**  Let `ι` embed `S` in the space `Sbar`, and let
`f`, `f'` embed the closed unit disc in `Sbar`, each with the point `v` as the image of the
centre and as the only point outside the image of `ι`, the image of the open disc under `f`
being a neighbourhood of `v`.  Then the boundary circle of `f'`, as a loop `β'` of `S`, is
homotopic in `S` to an injective loop with the same image as the boundary circle `β` of `f`. -/
theorem exists_homotopic_of_discs (hι : Topology.IsEmbedding ι) {v : Sbar}
    {f f' : ↥(closedBall (0 : ℂ) 1) → Sbar} (hf : Topology.IsEmbedding f)
    (hf' : Topology.IsEmbedding f') (hfV : range f ∩ (range ι)ᶜ = {v})
    (hfV' : range f' ∩ (range ι)ᶜ = {v})
    (hf0 : f ⟨0, mem_closedBall_self zero_le_one⟩ = v)
    (hf0' : f' ⟨0, mem_closedBall_self zero_le_one⟩ = v)
    (hnhds : f '' {z | ‖(z : ℂ)‖ < 1} ∈ nhds v) {β β' : C(Circle, S)}
    (hβ : ∀ ζ : Circle, ι (β ζ) = f ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩)
    (hβ' : ∀ ζ : Circle, ι (β' ζ) = f' ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩) :
    ∃ β₁ : C(Circle, S), Function.Injective β₁ ∧ range β₁ = range β ∧ β'.Homotopic β₁ := by
  classical
  have hmemC : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ∃ ζ : Circle, (ζ : ℂ) = z := fun z hz =>
    ⟨⟨z, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_iff_norm,
        sub_zero]
      exact hz⟩, rfl⟩
  -- the points of the discs off the centres lie in the image of `ι`
  have hmemι : ∀ g : ↥(closedBall (0 : ℂ) 1) → Sbar, Function.Injective g →
      range g ∩ (range ι)ᶜ = {v} → g ⟨0, mem_closedBall_self zero_le_one⟩ = v →
      ∀ z : ↥(closedBall (0 : ℂ) 1), (z : ℂ) ≠ 0 → g z ∈ range ι := by
    intro g hg hgV hg0 z hz
    by_contra hcon
    have h1 : g z ∈ range g ∩ (range ι)ᶜ := ⟨mem_range_self z, hcon⟩
    rw [hgV, mem_singleton_iff, ← hg0] at h1
    exact hz (congrArg Subtype.val (hg h1))
  -- a small disc of `f'` inside the open disc of `f`
  have hpre : f' ⁻¹' (f '' {z | ‖(z : ℂ)‖ < 1}) ∈
      nhds (⟨0, mem_closedBall_self zero_le_one⟩ : ↥(closedBall (0 : ℂ) 1)) :=
    hf'.continuous.continuousAt (by rw [hf0']; exact hnhds)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨ε, hε, hεε₀, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ε < 1 :=
    ⟨min (ε₀ / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have hsc : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → ‖(ε : ℂ) * z‖ ≤ ε := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.1 hz)
  have hscB : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → (ε : ℂ) * z ∈ closedBall (0 : ℂ) 1 :=
    fun z hz => mem_closedBall_zero_iff.2 ((hsc z hz).trans hε1.le)
  have hψmem : ∀ z : ↥(closedBall (0 : ℂ) 1),
      f' ⟨(ε : ℂ) * z, hscB z z.2⟩ ∈ f '' {z | ‖(z : ℂ)‖ < 1} := fun z => by
    apply hball
    rw [mem_ball, Subtype.dist_eq, dist_zero_right]
    exact (hsc z z.2).trans_lt hεε₀
  -- the small disc of `f'` in the coordinates of `f`
  let ef : ↥(closedBall (0 : ℂ) 1) ≃ₜ range f := hf.toHomeomorph
  let θ : ↥(closedBall (0 : ℂ) 1) → ↥(closedBall (0 : ℂ) 1) := fun z =>
    ef.symm ⟨f' ⟨(ε : ℂ) * z, hscB z z.2⟩, image_subset_range _ _ (hψmem z)⟩
  have hθc : Continuous θ := ef.symm.continuous.comp
    ((hf'.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)).subtype_mk
      _)
  have hfθ : ∀ z, f (θ z) = f' ⟨(ε : ℂ) * z, hscB z z.2⟩ := fun z => by
    have h1 : (ef (θ z) : Sbar) = f' ⟨(ε : ℂ) * z, hscB z z.2⟩ := by
      show (ef (ef.symm _) : Sbar) = _
      rw [Homeomorph.apply_symm_apply]
    exact h1
  have hθi : Function.Injective θ := fun x y hxy => by
    have h1 : f' ⟨(ε : ℂ) * x, hscB x x.2⟩ = f' ⟨(ε : ℂ) * y, hscB y y.2⟩ := by
      rw [← hfθ x, ← hfθ y, hxy]
    have h2 : (ε : ℂ) * x = (ε : ℂ) * y := congrArg Subtype.val (hf'.injective h1)
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') h2)
  have hθlt : ∀ z, ‖(θ z : ℂ)‖ < 1 := fun z => by
    obtain ⟨y, hy, hyz⟩ := hψmem z
    have h1 : θ z = y := hf.injective ((hfθ z).trans hyz.symm)
    rw [h1]
    exact hy
  have hθ0 : θ ⟨0, mem_closedBall_self zero_le_one⟩ = ⟨0, mem_closedBall_self zero_le_one⟩ := by
    apply hf.injective
    rw [hfθ, hf0, ← hf0']
    congr 1
    exact Subtype.ext (mul_zero _)
  let φ : ℂ → ℂ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (θ ⟨z, hz⟩ : ℂ) else 0
  have hφ : ∀ z : ↥(closedBall (0 : ℂ) 1), φ z = θ z := fun z => dif_pos z.2
  have hφc : ContinuousOn φ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (closedBall (0 : ℂ) 1).domRestrict φ = fun z => (θ z : ℂ) := funext fun z => hφ z
    rw [h1]
    exact continuous_subtype_val.comp hθc
  have hφi : InjOn φ (closedBall 0 1) := by
    intro x hx y hy hxy
    have h1 : θ ⟨x, hx⟩ = θ ⟨y, hy⟩ := Subtype.ext (by rw [← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩]; exact hxy)
    exact congrArg Subtype.val (hθi h1)
  have hφlt : ∀ z ∈ closedBall (0 : ℂ) 1, ‖φ z‖ < 1 := fun z hz => by
    rw [hφ ⟨z, hz⟩]
    exact hθlt _
  have hφ0 : φ 0 = 0 := by
    rw [hφ ⟨0, mem_closedBall_self zero_le_one⟩, hθ0]
  -- its boundary is a Jordan curve around the origin, inside the unit circle
  let J : Circle → ℂ := fun ζ => φ ζ
  have hJc : Continuous J := hφc.comp_continuous continuous_subtype_val hmemC
  have hJi : Function.Injective J := fun x y hxy =>
    Circle.coe_injective (hφi (hmemC x) (hmemC y) hxy)
  have hJr : range J = φ '' sphere 0 1 := by
    rw [← Jordan.range_coe_circle, ← range_comp]
    rfl
  have hin : Jordan.inside (range J) = φ '' ball 0 1 := by
    rw [hJr]
    exact Jordan.inside_image_sphere hφc hφi
  have h0in : (0 : ℂ) ∈ Jordan.inside (range J) := by
    rw [hin]
    exact ⟨0, mem_ball_self one_pos, hφ0⟩
  have hopen : IsOpen (Jordan.inside (range J)) :=
    Jordan.isOpen_inside (isCompact_range hJc).isClosed
  obtain ⟨a, ha, hab⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds h0in)
  have hb : range J ⊆ ball 0 1 := by
    rintro _ ⟨ζ, rfl⟩
    exact mem_ball_zero_iff.2 (hφlt ζ (hmemC ζ))
  obtain ⟨G, hGc, hGi, hGimg, hGJ, hGs⟩ := Jordan.exists_annulus_map_outer hJc hJi ha hab hb
  -- the annulus between the curve and the unit circle, as a product
  let A : Set ℂ := closedBall 0 1 \ Jordan.inside (range J)
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) 1).diff hopen
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  have hGmem : ∀ z : A, (G z).2 ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 : G z ∈ G '' A := mem_image_of_mem G z.2
    rw [hGimg] at h1
    exact h1.2
  let Gs : A → Circle × unitInterval := fun z => ((G z).1, ⟨(G z).2, hGmem z⟩)
  have hGsc : Continuous Gs := by
    have h1 : Continuous fun z : A => G z := continuousOn_iff_continuous_domRestrict.1 hGc
    exact (continuous_fst.comp h1).prodMk ((continuous_snd.comp h1).subtype_mk _)
  have hGsi : Function.Injective Gs := fun x y hxy => by
    have e1 : (G x).1 = (G y).1 := congrArg (fun p : Circle × unitInterval => p.1) hxy
    have e2 : (G x).2 = (G y).2 := congrArg (fun p : Circle × unitInterval => (p.2 : ℝ)) hxy
    exact Subtype.ext (hGi x.2 y.2 (Prod.ext e1 e2))
  have hGss : Function.Surjective Gs := fun p => by
    have h1 : (p.1, (p.2 : ℝ)) ∈ G '' A := by
      rw [hGimg]
      exact ⟨mem_univ _, p.2.2⟩
    obtain ⟨z, hz, hzp⟩ := h1
    have e1 : (G z).1 = p.1 := congrArg Prod.fst hzp
    have e2 : (G z).2 = p.2 := congrArg Prod.snd hzp
    exact ⟨⟨z, hz⟩, Prod.ext e1 (Subtype.ext e2)⟩
  let E : A ≃ₜ Circle × unitInterval :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Gs ⟨hGsi, hGss⟩) hGsc
  have hE : ∀ z : A, E z = Gs z := fun _ => rfl
  have hA0 : (0 : ℂ) ∉ A := fun h => h.2 h0in
  have hAB : ∀ z : A, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => z.2.1
  -- the homotopy across the annulus
  let F : unitInterval × Circle → Sbar := fun p => f ⟨(E.symm (p.2, p.1) : ℂ), hAB _⟩
  have hFc : Continuous F := hf.continuous.comp ((continuous_subtype_val.comp
    (E.symm.continuous.comp (continuous_snd.prodMk continuous_fst))).subtype_mk _)
  have hFmem : ∀ p, F p ∈ range ι := fun p =>
    hmemι f hf.injective hfV hf0 _ fun h => hA0 (by rw [← h]; exact (E.symm (p.2, p.1)).2)
  have hJA : ∀ ζ : Circle, J ζ ∈ A := fun ζ =>
    ⟨ball_subset_closedBall (hb (mem_range_self ζ)),
      fun h => Jordan.inside_subset_compl h (mem_range_self ζ)⟩
  have hEJ : ∀ ζ : Circle, E.symm (ζ, 0) = ⟨J ζ, hJA ζ⟩ := fun ζ => by
    rw [Homeomorph.symm_apply_eq, hE]
    have e1 : ζ = (G (J ζ)).1 := by rw [hGJ]
    have e2 : (0 : ℝ) = (G (J ζ)).2 := by rw [hGJ]
    exact Prod.ext e1 (Subtype.ext e2)
  have hF0 : ∀ ζ : Circle, F (0, ζ) = f' ⟨(ε : ℂ) * ζ, hscB ζ (hmemC ζ)⟩ := fun ζ => by
    have h1 : (⟨(E.symm (ζ, 0) : ℂ), hAB _⟩ : ↥(closedBall (0 : ℂ) 1)) = θ ⟨ζ, hmemC ζ⟩ :=
      Subtype.ext (by rw [hEJ]; exact hφ ⟨ζ, hmemC ζ⟩)
    show f ⟨(E.symm (ζ, 0) : ℂ), hAB _⟩ = _
    rw [h1, hfθ]
  have hsphA : ∀ z : ℂ, ‖z‖ = 1 → z ∈ A := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 hz.le, fun h => by
      rw [hin] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact absurd hz (hφlt y (ball_subset_closedBall hy)).ne⟩
  have hE1 : ∀ ζ : Circle, ‖((E.symm (ζ, 1) : A) : ℂ)‖ = 1 := fun ζ => by
    have h2 : Gs (E.symm (ζ, 1)) = (ζ, 1) := E.apply_symm_apply _
    have h1 : G (E.symm (ζ, 1)) ∈ G '' sphere 0 1 := by
      rw [hGs]
      exact ⟨mem_univ _, congrArg (fun p : Circle × unitInterval => (p.2 : ℝ)) h2⟩
    obtain ⟨y, hy, hyz⟩ := h1
    have h3 : y = E.symm (ζ, 1) :=
      hGi (hsphA y (mem_sphere_zero_iff_norm.1 hy)) (E.symm (ζ, 1)).2 hyz
    rw [← h3]
    exact mem_sphere_zero_iff_norm.1 hy
  have hsurj : ∀ z : ℂ, ‖z‖ = 1 → ∃ ζ : Circle, ((E.symm (ζ, 1) : A) : ℂ) = z := fun z hz => by
    have h1 : G z ∈ G '' sphere 0 1 := mem_image_of_mem G (mem_sphere_zero_iff_norm.2 hz)
    rw [hGs] at h1
    refine ⟨(G z).1, ?_⟩
    have h2 : E ⟨z, hsphA z hz⟩ = ((G z).1, 1) := by
      rw [hE]
      exact Prod.ext rfl (Subtype.ext h1.2)
    rw [← h2, Homeomorph.symm_apply_apply]
  obtain ⟨c', hc'⟩ := exists_continuousMap_comp_eq hι (F := fun ζ : Circle => F (0, ζ))
    (hFc.comp (continuous_const.prodMk continuous_id)) fun ζ => hFmem _
  obtain ⟨β₁, hβ₁⟩ := exists_continuousMap_comp_eq hι (F := fun ζ : Circle => F (1, ζ))
    (hFc.comp (continuous_const.prodMk continuous_id)) fun ζ => hFmem _
  refine ⟨β₁, fun x y hxy => ?_, ?_, ?_⟩
  · have h1 : F (1, x) = F (1, y) := by rw [← hβ₁ x, ← hβ₁ y, hxy]
    have h2 : ((E.symm (x, 1) : A) : ℂ) = E.symm (y, 1) :=
      congrArg (fun z : ↥(closedBall (0 : ℂ) 1) => (z : ℂ)) (hf.injective h1)
    exact congrArg Prod.fst (E.symm.injective (Subtype.ext h2))
  · apply hι.injective.image_injective
    rw [← range_comp, ← range_comp]
    ext y
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨ζ₀, hζ₀⟩ := hcirc _ (hE1 ζ)
      refine ⟨ζ₀, ?_⟩
      show ι (β ζ₀) = ι (β₁ ζ)
      rw [hβ, hβ₁]
      show f ⟨_, _⟩ = f ⟨_, _⟩
      congr 1
      exact Subtype.ext hζ₀
    · rintro ⟨ζ, rfl⟩
      obtain ⟨ζ', hζ'⟩ := hsurj ζ (Circle.norm_coe ζ)
      refine ⟨ζ', ?_⟩
      show ι (β₁ ζ') = ι (β ζ)
      rw [hβ, hβ₁]
      show f ⟨_, _⟩ = f ⟨_, _⟩
      congr 1
      exact Subtype.ext hζ'
  · have hs : ∀ t : unitInterval, 0 < 1 - (t : ℝ) + t * ε ∧ 1 - (t : ℝ) + t * ε ≤ 1 := fun t =>
      ⟨by nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hε1.le)],
        by nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 hε1.le)]⟩
    have hKB : ∀ p : unitInterval × Circle,
        ((1 - (p.1 : ℝ) + p.1 * ε : ℝ) : ℂ) * (p.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun p => by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hs p.1).1.le]
      exact (hs p.1).2
    let K : unitInterval × Circle → Sbar := fun p =>
      f' ⟨((1 - (p.1 : ℝ) + p.1 * ε : ℝ) : ℂ) * (p.2 : ℂ), hKB p⟩
    have hKc : Continuous K := hf'.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    have hKmem : ∀ p, K p ∈ range ι := fun p =>
      hmemι f' hf'.injective hfV' hf0' _
        (mul_ne_zero (Complex.ofReal_ne_zero.2 (hs p.1).1.ne') (Circle.coe_ne_zero p.2))
    have hK0 : ∀ ζ : Circle, K (0, ζ) = ι (β' ζ) := fun ζ => by
      rw [hβ']
      show f' ⟨_, _⟩ = f' ⟨_, _⟩
      congr 1
      apply Subtype.ext
      simp
    have hK1 : ∀ ζ : Circle, K (1, ζ) = ι (c' ζ) := fun ζ => by
      rw [hc', hF0]
      show f' ⟨_, _⟩ = f' ⟨_, _⟩
      congr 1
      apply Subtype.ext
      simp
    exact (homotopic_of_isEmbedding hι hKc hKmem hK0 hK1).trans
      (homotopic_of_isEmbedding hι hFc hFmem (fun z => (hc' z).symm) fun z => (hβ₁ z).symm)

end Discs

section Character

/-- An `SL₂(ℂ)`-character takes the same value on two elements of a group that are conjugate, or
of which one is conjugate to the inverse of the other. -/
theorem character_eq_of_isConj_or_isConj_inv {G : Type*} [Group G] {r : G → ℂ}
    (hr : r ∈ CharacterVariety.characterSet G) {g g' : G}
    (h : IsConj g g' ∨ IsConj g g'⁻¹) : r g = r g' := by
  obtain ⟨ρ, rfl⟩ := hr
  have hconj : ∀ a b : G, IsConj a b →
      CharacterVariety.character ρ a = CharacterVariety.character ρ b := by
    intro a b hab
    obtain ⟨c, rfl⟩ := isConj_iff.1 hab
    have e : ρ (c * a * c⁻¹) = ρ c * ρ a * (ρ c)⁻¹ := by rw [map_mul, map_mul, map_inv]
    show Matrix.trace (ρ a).1 = Matrix.trace (ρ (c * a * c⁻¹)).1
    rw [e, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  have hinv : ∀ a : G, CharacterVariety.character ρ a⁻¹ = CharacterVariety.character ρ a := by
    intro a
    simp only [CharacterVariety.character, map_inv, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.trace_adjugate_fin_two]
  rcases h with h | h
  · exact hconj g g' h
  · rw [hconj g g'⁻¹ h, hinv]

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [T2Space Sbar]
  {ι : S → Sbar}

/-- **Characters on the loops around a puncture.**  Let `ι` embed `S` in the Hausdorff space
`Sbar`, and let `v` be a point outside its image such that every embedded closed disc with `v`
off its boundary circle has the image of the open disc as a neighbourhood of `v`.  If two
injective loops of `S` are both the boundary circles of embedded closed discs of `Sbar` that
meet the complement of the image of `ι` in `v` alone, then every `SL₂(ℂ)`-character of the
fundamental group of `S` takes the same value on the elements that represent the two loops. -/
theorem character_eq_of_isPeripheralLoopAround_of_nhds (hι : Topology.IsEmbedding ι) {v : Sbar}
    (hnhds : ∀ f : ↥(closedBall (0 : ℂ) 1) → Sbar, Topology.IsEmbedding f → v ∈ range f →
      v ∉ f '' {z | ‖(z : ℂ)‖ = 1} → f '' {z | ‖(z : ℂ)‖ < 1} ∈ nhds v)
    (γ γ' : C(Circle, S)) (hinj : Function.Injective γ) (hinj' : Function.Injective γ')
    (hγ : Surface.IsPeripheralLoopAround (range ι)ᶜ v (ι '' range γ))
    (hγ' : Surface.IsPeripheralLoopAround (range ι)ᶜ v (ι '' range γ'))
    {x₀ : S} {h h' : FundamentalGroup S x₀} (hh : FundamentalGroup.RepresentsLoop h γ)
    (hh' : FundamentalGroup.RepresentsLoop h' γ') {r : FundamentalGroup S x₀ → ℂ}
    (hr : r ∈ CharacterVariety.characterSet (FundamentalGroup S x₀)) : r h = r h' := by
  have : T2Space S := hι.t2Space
  have hmemC : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ∃ ζ : Circle, (ζ : ℂ) = z := fun z hz =>
    ⟨⟨z, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_iff_norm,
        sub_zero]
      exact hz⟩, rfl⟩
  -- the boundary circle of a disc centred at the puncture, as a loop of `S`
  have key : ∀ (c : C(Circle, S)) (f : ↥(closedBall (0 : ℂ) 1) → Sbar),
      Topology.IsEmbedding f → f '' {z | ‖(z : ℂ)‖ = 1} = ι '' range c →
      range f ∩ (range ι)ᶜ = {v} → v ∉ ι '' range c →
      ∃ (f₀ : ↥(closedBall (0 : ℂ) 1) → Sbar) (β : C(Circle, S)), Topology.IsEmbedding f₀ ∧
        range f₀ ∩ (range ι)ᶜ = {v} ∧ f₀ ⟨0, mem_closedBall_self zero_le_one⟩ = v ∧
        f₀ '' {z | ‖(z : ℂ)‖ < 1} ∈ nhds v ∧ (∀ ζ : Circle, ι (β ζ) = f₀ ⟨ζ, hmemC ζ⟩) ∧
        Function.Injective β ∧ range β = range c := by
    intro c f hf hfC hfV hvC
    have hvf : v ∈ range f := ((Set.ext_iff.1 hfV v).2 rfl).1
    have hvC' : v ∉ f '' {z | ‖(z : ℂ)‖ = 1} := by rw [hfC]; exact hvC
    obtain ⟨f₀, hf₀, hf₀C, hf₀r, hf₀0, hf₀b⟩ := exists_isEmbedding_center hf hvf hvC'
    have hmem : ∀ ζ : Circle, f₀ ⟨ζ, hmemC ζ⟩ ∈ range ι := fun ζ => by
      have h1 : f₀ ⟨ζ, hmemC ζ⟩ ∈ f '' {z | ‖(z : ℂ)‖ = 1} :=
        ⟨⟨ζ, hmemC ζ⟩, Circle.norm_coe ζ, (hf₀C _ (Circle.norm_coe ζ)).symm⟩
      rw [hfC] at h1
      exact image_subset_range _ _ h1
    have hcont : Continuous fun ζ : Circle => f₀ ⟨ζ, hmemC ζ⟩ :=
      hf₀.continuous.comp (continuous_subtype_val.subtype_mk _)
    obtain ⟨β, hβ⟩ := exists_continuousMap_comp_eq hι hcont hmem
    refine ⟨f₀, β, hf₀, by rw [hf₀r]; exact hfV, hf₀0, by rw [hf₀b]; exact hnhds f hf hvf hvC',
      hβ, fun x y hxy => ?_, ?_⟩
    · have h1 : f₀ ⟨x, hmemC x⟩ = f₀ ⟨y, hmemC y⟩ := by rw [← hβ x, ← hβ y, hxy]
      exact Circle.coe_injective
        (congrArg (fun z : ↥(closedBall (0 : ℂ) 1) => (z : ℂ)) (hf₀.injective h1))
    · apply hι.injective.image_injective
      rw [← hfC, ← range_comp]
      ext y
      constructor
      · rintro ⟨ζ, rfl⟩
        exact ⟨⟨ζ, hmemC ζ⟩, Circle.norm_coe ζ,
          (hf₀C _ (Circle.norm_coe ζ)).symm.trans (hβ ζ).symm⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨ζ, hζ⟩ := hcirc z hz
        refine ⟨ζ, ?_⟩
        show ι (β ζ) = f z
        rw [hβ, hf₀C _ (Circle.norm_coe ζ)]
        congr 1
        exact Subtype.ext hζ
  obtain ⟨hvC, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 hγ
  obtain ⟨hvC', f', hf', hfC', hfV'⟩ := Surface.isPeripheralLoopAround_iff.1 hγ'
  obtain ⟨f₀, β, hf₀, hf₀V, hf₀0, hf₀n, hβ, hβi, hβr⟩ := key γ f hf hfC hfV hvC
  obtain ⟨f₀', β', hf₀', hf₀V', hf₀0', -, hβ', hβi', hβr'⟩ := key γ' f' hf' hfC' hfV' hvC'
  obtain ⟨β₁, hβ₁i, hβ₁r, hhom⟩ :=
    exists_homotopic_of_discs hι hf₀ hf₀' hf₀V hf₀V' hf₀0 hf₀0' hf₀n hβ hβ'
  -- an element that represents the loop `β'`, hence `β₁`, hence `γ` up to inversion
  obtain ⟨k, hk, hkβ'⟩ : ∃ k, (k = h' ∨ k = h'⁻¹) ∧ FundamentalGroup.RepresentsLoop k β' := by
    rcases hh'.of_range_eq hinj' hβi' hβr'.symm with h1 | h1
    exacts [⟨h', Or.inl rfl, h1⟩, ⟨h'⁻¹, Or.inr rfl, h1⟩]
  have hkβ₁ : FundamentalGroup.RepresentsLoop k β₁ := hkβ'.of_homotopic hhom
  refine character_eq_of_isConj_or_isConj_inv hr ?_
  rcases hkβ₁.of_range_eq hβ₁i hinj (hβ₁r.trans hβr) with h1 | h1 <;> rcases hk with rfl | rfl
  · exact Or.inl (hh.isConj h1)
  · exact Or.inr (hh.isConj h1)
  · exact Or.inr (hh.isConj h1)
  · rw [inv_inv] at h1
    exact Or.inl (hh.isConj h1)

/-- **Characters on the small loops around a puncture of a surface.**  In a punctured surface,
two injective loops around the same puncture, each the boundary circle of an embedded closed
disc of the closed surface that contains this puncture and no other, are freely homotopic up to
their direction; so every `SL₂(ℂ)`-character of the fundamental group takes the same value on
the elements that represent them. -/
theorem character_eq_of_isPeripheralLoopAround {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {g s : ℕ} (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s)
    {v : Sbar} (γ γ' : C(Circle, S)) (hinj : Function.Injective γ)
    (hinj' : Function.Injective γ')
    (hγ : Surface.IsPeripheralLoopAround (range ι)ᶜ v (ι '' range γ))
    (hγ' : Surface.IsPeripheralLoopAround (range ι)ᶜ v (ι '' range γ'))
    {x₀ : S} {h h' : FundamentalGroup S x₀} (hh : FundamentalGroup.RepresentsLoop h γ)
    (hh' : FundamentalGroup.RepresentsLoop h' γ') {r : FundamentalGroup S x₀ → ℂ}
    (hr : r ∈ CharacterVariety.characterSet (FundamentalGroup S x₀)) : r h = r h' := by
  have : T2Space Sbar := hS.1.t2Space
  exact character_eq_of_isPeripheralLoopAround_of_nhds hS.2.1.isEmbedding
    (fun f hf hvf hvC => image_ball_mem_nhds hS.1 hf hvf hvC) γ γ' hinj hinj' hγ hγ' hh hh' hr

end Character

end Skein.KCF
