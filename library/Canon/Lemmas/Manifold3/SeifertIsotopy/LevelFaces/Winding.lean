/-
The faces beside the arcs on one side and the winding of their cycles.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Side

/-!
# The faces beside the arcs on a side

Along a lifted arc the germs of the surface in the open solid torus lie in one face, and the face
does not change at an end, where the arc is followed by the next one on this side. A map of the
complement of the graph to the circle that winds `m` times as often as the solid torus and has a
logarithm on the face gives every lifted point an offset, constant along the arcs; going round a
cycle of `k` arcs and `j` periods changes it by `m (q j + t k)`, which is therefore zero.

## Main definitions

* `Manifold3.SeifertIsotopy.sideTrace`: the trace of the surface in the cover.
* `Manifold3.SeifertIsotopy.IsAdjacentFace`: the face beside an arc on a side.

## Main results

* `Manifold3.SeifertIsotopy.IsGraphSide.exists_isAdjacentFace`
* `Manifold3.SeifertIsotopy.IsGraphSide.isAdjacentFace_of_mem_closure`
* `Manifold3.SeifertIsotopy.IsGraphSide.winding_eq_zero`
-/

noncomputable section

open Set Function Topology Filter Port Surface
open scoped unitInterval Real

namespace Manifold3.SeifertIsotopy

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

/-- The points of the open cover over the surface. -/
def sideTrace (j : C(S, M)) (Φ : C(SolidTorus, M)) : Set Cover :=
  coverMap ⁻¹' (openSolidTorus ∩ Φ ⁻¹' range j)

/-- The face `f` lies beside the arc `l` all along it. -/
def IsAdjacentFace (j : C(S, M)) (Φ : C(SolidTorus, M)) (b : ℤ → C(I, Cover)) (l : ℤ)
    (f : Set S) : Prop :=
  ∀ s, ∀ᶠ x in 𝓝[sideTrace j Φ] b l s, Φ (coverMap x) ∈ j '' f

theorem mem_sideTrace_shift_iff {k : ℤ} {x : Cover} :
    shift k x ∈ sideTrace j Φ ↔ x ∈ sideTrace j Φ := by
  rw [sideTrace, mem_preimage, mem_preimage, coverMap_shift]

/-- Germs are carried along by translations. -/
theorem eventually_sideTrace_shift {k : ℤ} {x₀ : Cover} {p : Cover → Prop} :
    (∀ᶠ x in 𝓝[sideTrace j Φ] shift k x₀, p x) ↔
      ∀ᶠ x in 𝓝[sideTrace j Φ] x₀, p (shift k x) := by
  have hpre : shift k ⁻¹' sideTrace j Φ = sideTrace j Φ :=
    Set.ext fun x => mem_sideTrace_shift_iff
  have himg : shift k '' sideTrace j Φ = sideTrace j Φ := by
    conv_lhs => rw [← hpre]
    exact (shift k).image_preimage _
  rw [show 𝓝[sideTrace j Φ] shift k x₀ = map (shift k) (𝓝[sideTrace j Φ] x₀) by
    rw [(shift k).isEmbedding.map_nhdsWithin_eq, himg], eventually_map]

namespace IsGraphSide

variable [T2Space M] [T2Space S] [NeZero n] (h : IsGraphSide j P c U Φ b sh q t)
  (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
include h hP hj hends

/-- Small connected neighbourhoods of the trace at a lifted point. -/
theorem exists_cover_nhds (l : ℤ) (s : I) {N : Set Cover} (hN : N ∈ 𝓝 (b l s)) :
    ∃ W ⊆ N, IsOpen W ∧ b l s ∈ W ∧ IsPreconnected (W ∩ sideTrace j Φ) ∧
      (W ∩ sideTrace j Φ).Nonempty := by
  obtain ⟨φ, hφ, hφe⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph (b l s).1
  set ψ : OpenPartialHomeomorph Cover SolidTorus :=
    φ.prod (OpenPartialHomeomorph.refl ClosedDisc)
  have hψe : ∀ x, ψ x = coverMap x := fun x => by
    show (φ x.1, x.2) = (Circle.exp x.1, x.2)
    rw [hφe]
  have hψs : b l s ∈ ψ.source := ⟨hφ, mem_univ _⟩
  have hN' : ψ '' (interior N ∩ ψ.source) ∈ 𝓝 (coverMap (b l s)) := by
    rw [← hψe]
    exact (ψ.isOpen_image_of_subset_source (isOpen_interior.inter ψ.open_source)
      inter_subset_right).mem_nhds (mem_image_of_mem ψ ⟨mem_interior_iff_mem_nhds.2 hN, hψs⟩)
  obtain ⟨W, hW, hWo, hwW, hc, hne⟩ := h.exists_isPreconnected_nhds hP hj hends l s hN'
  refine ⟨interior N ∩ ψ.source ∩ coverMap ⁻¹' W, fun x hx => interior_subset hx.1.1,
    (isOpen_interior.inter ψ.open_source).inter (hWo.preimage coverMap.continuous),
    ⟨⟨mem_interior_iff_mem_nhds.2 hN, hψs⟩, hwW⟩, ?_⟩
  have hback : interior N ∩ ψ.source ∩ coverMap ⁻¹' W ∩ sideTrace j Φ =
      ψ.symm '' (W ∩ openSolidTorus ∩ Φ ⁻¹' range j) := by
    ext x
    constructor
    · rintro ⟨⟨⟨-, hxs⟩, hxW⟩, hx1, hx2⟩
      exact ⟨coverMap x, ⟨⟨hxW, hx1⟩, hx2⟩, by rw [← hψe, ψ.left_inv hxs]⟩
    · rintro ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hW hw1
      rw [ψ.left_inv hx.2]
      rw [hψe] at hw1 hw2 hw3
      exact ⟨⟨hx, hw1⟩, hw2, hw3⟩
  rw [hback]
  exact ⟨hc.image _ (ψ.continuousOn_symm.mono fun w hw => by
    obtain ⟨x, hx, rfl⟩ := hW hw.1.1
    exact ψ.map_source hx.2), hne.image _⟩

theorem neBot_sideTrace (l : ℤ) (s : I) : (𝓝[sideTrace j Φ] b l s).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
  intro N hN
  obtain ⟨W, hW, -, -, -, hne⟩ := h.exists_cover_nhds hP hj hends l s hN
  exact hne.mono (inter_subset_inter_left _ hW)

omit hP hj [NeZero n] [T2Space M] [T2Space S] in
/-- The points of the surface in the trace are off the graph. -/
theorem notMem_graph_of_mem_sideTrace {x : Cover} (hx : x ∈ sideTrace j Φ) {y : S}
    (hy : j y = Φ (coverMap x)) : y ∉ graph P c := fun hyG =>
  h.notMem_of_mem_graph hyG hends (hy ▸ h.image_eq.le (mem_image_of_mem Φ hx.1))

omit hP [NeZero n] [T2Space M] [T2Space S] in
/-- A connected part of the trace lies in one face. -/
theorem exists_face_of_isPreconnected {A : Set Cover} (hA : IsPreconnected A)
    (hne : A.Nonempty) (hsub : A ⊆ sideTrace j Φ) :
    ∃ y ∈ (graph P c)ᶜ, ∀ x ∈ A, Φ (coverMap x) ∈ j '' connectedComponentIn (graph P c)ᶜ y := by
  set Y : Set S := j ⁻¹' ((fun x => Φ (coverMap x)) '' A)
  have hYim : j '' Y = (fun x => Φ (coverMap x)) '' A := image_preimage_eq_of_subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hsub hx).2)
  have hYG : Y ⊆ (graph P c)ᶜ := fun y ⟨x, hx, hxy⟩ =>
    h.notMem_graph_of_mem_sideTrace hends (hsub hx) hxy.symm
  have hYc : IsPreconnected Y := hj.isInducing.isPreconnected_image.1
    (hYim ▸ hA.image _ (Φ.continuous.comp coverMap.continuous).continuousOn)
  obtain ⟨y, hy⟩ : Y.Nonempty := image_nonempty.1 (hYim ▸ hne.image _)
  refine ⟨y, hYG hy, fun x hx => ?_⟩
  obtain ⟨z, hz, hzx⟩ := hYim.ge (mem_image_of_mem _ hx)
  exact ⟨z, hYc.subset_connectedComponentIn hy hYG hz, hzx⟩

/-- **Each arc has a face beside it.** -/
theorem exists_isAdjacentFace (l : ℤ) :
    ∃ y ∈ (graph P c)ᶜ, IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y) := by
  classical
  choose W hWN hWo hbW hWc hWne using fun s => h.exists_cover_nhds hP hj hends l s univ_mem
  choose y hy hyf using fun s => h.exists_face_of_isPreconnected hj hends (hWc s) (hWne s)
    inter_subset_right
  set F : I → Set S := fun s => connectedComponentIn (graph P c)ᶜ (y s)
  have hloc : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).2 fun s => by
    filter_upwards [(b l).continuous.continuousAt.preimage_mem_nhds ((hWo s).mem_nhds (hbW s))]
      with s' hs'
    have := h.neBot_sideTrace hP hj hends l s'
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := Filter.nonempty_of_mem (f := 𝓝[sideTrace j Φ] b l s')
      (inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds ((hWo s).mem_nhds hs'))
        (mem_nhdsWithin_of_mem_nhds ((hWo s').mem_nhds (hbW s')))) self_mem_nhdsWithin)
    obtain ⟨z, hz, hzx⟩ := hyf s x ⟨hx1, hx⟩
    obtain ⟨z', hz', hzx'⟩ := hyf s' x ⟨hx2, hx⟩
    obtain rfl := hj.injective (hzx.trans hzx'.symm)
    exact (connectedComponentIn_eq hz').trans (connectedComponentIn_eq hz).symm
  refine ⟨y 0, hy 0, fun s => ?_⟩
  rw [show connectedComponentIn (graph P c)ᶜ (y 0) = F s from hloc.apply_eq_of_preconnectedSpace 0 s]
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hWo s).mem_nhds (hbW s)), self_mem_nhdsWithin]
    with x hx hx' using hyf s x ⟨hx, hx'⟩

/-- The face beside an arc is one. -/
theorem isAdjacentFace_unique {l : ℤ} {y y' : S}
    (h₁ : IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y))
    (h₂ : IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y')) :
    connectedComponentIn (graph P c)ᶜ y = connectedComponentIn (graph P c)ᶜ y' := by
  have := h.neBot_sideTrace hP hj hends l 0
  obtain ⟨x, ⟨z, hz, hzx⟩, z', hz', hzx'⟩ := ((h₁ 0).and (h₂ 0)).exists
  obtain rfl := hj.injective (hzx.trans hzx'.symm)
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

omit hP hj hends [NeZero n] [T2Space M] [T2Space S] in
/-- The same face lies beside the next period. -/
theorem isAdjacentFace_add {l : ℤ} {f : Set S} (hf : IsAdjacentFace j Φ b l f) :
    IsAdjacentFace j Φ b (l + n) f := fun s => by
  rw [h.period, eventually_sideTrace_shift]
  simpa [coverMap_shift] using hf s

/-- The same face lies beside the next arc on the side. -/
theorem isAdjacentFace_next {l : ℤ} {y : S}
    (hf : IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y)) :
    IsAdjacentFace j Φ b (l + sh) (connectedComponentIn (graph P c)ᶜ y) := by
  obtain ⟨y', -, hy'⟩ := h.exists_isAdjacentFace hP hj hends (l + sh)
  have h₁ := hf 1
  rw [h.glue, eventually_sideTrace_shift] at h₁
  simp only [coverMap_shift] at h₁
  have := h.neBot_sideTrace hP hj hends (l + sh) 0
  obtain ⟨x, ⟨z, hz, hzx⟩, z', hz', hzx'⟩ := (h₁.and (hy' 0)).exists
  obtain rfl := hj.injective (hzx.trans hzx'.symm)
  rwa [(connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm]

omit [NeZero n] [T2Space S] in
/-- A face that reaches an interior point of an arc from inside the side lies beside it. -/
theorem isAdjacentFace_of_mem_closure [NeZero n] [T2Space S] {l : ℤ} {s : I} (h0 : 0 < s)
    (h1 : s < 1) {y : S}
    (hcl : c l s ∈ closure (connectedComponentIn (graph P c)ᶜ y ∩ j ⁻¹' U)) :
    IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y) := by
  obtain ⟨y', hy', hf⟩ := h.exists_isAdjacentFace hP hj hends l
  suffices connectedComponentIn (graph P c)ᶜ y = connectedComponentIn (graph P c)ᶜ y' by rwa [this]
  obtain ⟨W, hW, hWo, hbW⟩ : ∃ W, (∀ x ∈ W ∩ sideTrace j Φ,
      Φ (coverMap x) ∈ j '' connectedComponentIn (graph P c)ᶜ y') ∧ IsOpen W ∧ b l s ∈ W := by
    obtain ⟨W, hWo, hbW, hW⟩ := mem_nhdsWithin.1 (hf s)
    exact ⟨W, fun x hx => hW hx, hWo, hbW⟩
  set V : Set M := (Φ '' (coverMap '' W)ᶜ)ᶜ
  have hV : IsOpen V :=
    ((isOpenMap_coverMap W hWo).isClosed_compl.isCompact.image Φ.continuous).isClosed.isOpen_compl
  have hlV : j (c l s) ∈ V := fun ⟨x, hx, hxs⟩ =>
    hx ⟨_, hbW, (h.fibre_arc l s h0 h1 x hxs).symm⟩
  obtain ⟨z, hzV, hz, hzU⟩ := mem_closure_iff.1 hcl _ (hV.preimage j.continuous) hlV
  obtain ⟨w, hw, hwz⟩ := h.image_eq.ge hzU
  obtain ⟨x, hxW, rfl⟩ : w ∈ coverMap '' W := by_contra fun hh => hzV ⟨w, hh, hwz⟩
  obtain ⟨z', hz', hzz'⟩ := hW x ⟨hxW, hw, z, hwz.symm⟩
  obtain rfl := hj.injective (hzz'.trans hwz)
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

/-- **The cycles of a face that is a disc in homology do not wind.** If on the face a map to the
circle of degree `m ≠ 0` on the side has a logarithm, then `q jc + t k = 0` for a cycle of `k`
arcs and `jc` periods beside it. -/
theorem winding_eq_zero {l : ℤ} {f : Set S} {y : S} (hfy : f = connectedComponentIn (graph P c)ᶜ y)
    (hf : IsAdjacentFace j Φ b l f) (g : S → Circle) {m : ℤ} (hm : m ≠ 0) {R : SolidTorus → ℝ}
    (hR : ContinuousOn R openSolidTorus)
    (hg : ∀ (x : Cover) (z : S), coverMap x ∈ openSolidTorus → j z = Φ (coverMap x) →
      g z = Circle.exp (m * x.1 + R (coverMap x)))
    (L : C(↥f, ℝ)) (hL : ∀ z : ↥f, Circle.exp (L z) = g z) {k : ℕ} {jc : ℤ}
    (hk : (k : ℤ) * sh = n * jc) : q * jc + t * k = 0 := by
  classical
  -- the offset
  let D : Cover → ℝ := fun x =>
    if hx : ∃ z : ↥f, j z = Φ (coverMap x) then L hx.choose - m * x.1 - R (coverMap x) else 0
  have hD : ∀ (z : ↥f) (x : Cover), j z = Φ (coverMap x) →
      D x = L z - m * x.1 - R (coverMap x) := fun z x hz => by
    have he : ∃ z : ↥f, j z = Φ (coverMap x) := ⟨z, hz⟩
    simp only [D, dif_pos he]
    rw [Subtype.ext (hj.injective (he.choose_spec.trans hz.symm))]
  -- the shifts of the offset
  have hshift : ∀ (i : ℤ) (x : Cover), Φ (coverMap x) ∈ j '' f →
      D (shift i x) = D x - m * i * (2 * π) := fun i x ⟨z, hz, hzx⟩ => by
    rw [hD ⟨z, hz⟩ x hzx, hD ⟨z, hz⟩ (shift i x) (by rw [coverMap_shift]; exact hzx), coverMap_shift,
      shift_apply]
    ring
  -- it is locally constant in the germs
  have hconst : ∀ (l : ℤ), IsAdjacentFace j Φ b l f → ∀ s, ∃ O : ℝ, ∃ W, IsOpen W ∧ b l s ∈ W ∧
      ∀ x ∈ W ∩ sideTrace j Φ, Φ (coverMap x) ∈ j '' f ∧ D x = O := by
    intro l hl s
    obtain ⟨W₀, hW₀o, hbW₀, hW₀⟩ := mem_nhdsWithin.1 (hl s)
    obtain ⟨W, hWW₀, hWo, hbW, hWc, x₀, hx₀⟩ :=
      h.exists_cover_nhds hP hj hends l s (hW₀o.mem_nhds hbW₀)
    have hmem : ∀ x ∈ W ∩ sideTrace j Φ, Φ (coverMap x) ∈ j '' f :=
      fun x hx => hW₀ ⟨hWW₀ hx.1, hx.2⟩
    refine ⟨D x₀, W, hWo, hbW, fun x hx => ⟨hmem x hx, ?_⟩⟩
    -- continuity
    have hz : ContinuousOn D (W ∩ sideTrace j Φ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hmem' : ∀ x : ↥(W ∩ sideTrace j Φ), Φ (coverMap x) ∈ j '' f := fun x => hmem x x.2
      let e : ↥f ≃ₜ ↥(j '' f) := hj.homeomorphImage f
      let Z : ↥(W ∩ sideTrace j Φ) → ↥f := fun x => e.symm ⟨Φ (coverMap x), hmem' x⟩
      have hZ : Continuous Z := e.symm.continuous.comp
        ((Φ.continuous.comp (coverMap.continuous.comp continuous_subtype_val)).subtype_mk _)
      have heq : (W ∩ sideTrace j Φ).domRestrict D =
          fun x => L (Z x) - m * (x : Cover).1 - R (coverMap x) := funext fun x =>
        hD (Z x) x (congrArg Subtype.val (e.apply_symm_apply ⟨Φ (coverMap x), hmem' x⟩))
      rw [heq]
      refine ((L.continuous.comp hZ).sub (continuous_const.mul
        (continuous_fst.comp continuous_subtype_val))).sub ?_
      exact hR.comp_continuous (coverMap.continuous.comp continuous_subtype_val) fun x => x.2.2.1
    have hint : ∀ x ∈ W ∩ sideTrace j Φ, ∃ i : ℤ, D x = i * (2 * π) := fun x hx => by
      obtain ⟨z, hzf, hzx⟩ := hmem x hx
      have h1 := hL ⟨z, hzf⟩
      rw [hg x z hx.2.1 hzx, Circle.exp_eq_exp] at h1
      obtain ⟨i, hi⟩ := h1
      exact ⟨i, by rw [hD ⟨z, hzf⟩ x hzx]; linarith⟩
    obtain ⟨i, hi⟩ := hint x hx
    obtain ⟨i', hi'⟩ := hint x₀ hx₀
    by_contra hne
    have hlt : i ≠ i' := fun he => hne (by rw [hi, hi', he])
    have key : ∀ a b : ℤ, a < b → (a : ℝ) * (2 * π) ∈ D '' (W ∩ sideTrace j Φ) →
        (b : ℝ) * (2 * π) ∈ D '' (W ∩ sideTrace j Φ) → False := fun a b hab ha hb => by
      obtain ⟨x', hx', he⟩ := (hWc.image D hz).Icc_subset ha hb (show ((a : ℝ) + 1 / 2) * (2 * π) ∈
        Icc ((a : ℝ) * (2 * π)) ((b : ℝ) * (2 * π)) from by
          have : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
          constructor <;> nlinarith [Real.pi_pos])
      obtain ⟨i'', hi''⟩ := hint x' hx'
      rw [he] at hi''
      have h2 : (2 * i'' : ℤ) = 2 * a + 1 := by
        have := mul_right_cancel₀ Real.two_pi_pos.ne' hi''
        exact_mod_cast (show (2 * (i'' : ℝ)) = 2 * a + 1 by linarith)
      omega
    rcases lt_or_gt_of_ne hlt with hl' | hl'
    · exact key i i' hl' ⟨x, hx, hi⟩ ⟨x₀, hx₀, hi'⟩
    · exact key i' i hl' ⟨x₀, hx₀, hi'⟩ ⟨x, hx, hi⟩
  -- constant along an arc
  have harc : ∀ l, IsAdjacentFace j Φ b l f →
      ∃ O : ℝ, ∀ s, ∀ᶠ x in 𝓝[sideTrace j Φ] b l s, Φ (coverMap x) ∈ j '' f ∧ D x = O := by
    intro l hl
    choose O W hWo hbW hW using hconst l hl
    have hloc : IsLocallyConstant O := (IsLocallyConstant.iff_eventually_eq O).2 fun s => by
      filter_upwards [(b l).continuous.continuousAt.preimage_mem_nhds ((hWo s).mem_nhds (hbW s))]
        with s' hs'
      have := h.neBot_sideTrace hP hj hends l s'
      obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := Filter.nonempty_of_mem (f := 𝓝[sideTrace j Φ] b l s')
        (inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds ((hWo s).mem_nhds hs'))
          (mem_nhdsWithin_of_mem_nhds ((hWo s').mem_nhds (hbW s')))) self_mem_nhdsWithin)
      exact ((hW s' x ⟨hx2, hx⟩).2.symm.trans (hW s x ⟨hx1, hx⟩).2)
    refine ⟨O 0, fun s => ?_⟩
    rw [hloc.apply_eq_of_preconnectedSpace 0 s]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hWo s).mem_nhds (hbW s)), self_mem_nhdsWithin]
      with x hx hx' using hW s x ⟨hx, hx'⟩
  have hadj : ∀ i : ℕ, IsAdjacentFace j Φ b (l + i * sh) f := fun i => by
    induction i with
    | zero => simpa using hf
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hfy]
      exact h.isAdjacentFace_next hP hj hends (hfy ▸ ih)
  choose O hO using fun i => harc _ (hadj i)
  -- one step
  have hstep : ∀ i, O i = O (i + 1) - m * t * (2 * π) := fun i => by
    have h1 := hO i 1
    rw [h.glue, eventually_sideTrace_shift] at h1
    have h2 := hO (i + 1) 0
    rw [show l + ((i + 1 : ℕ) : ℤ) * sh = l + (i : ℤ) * sh + sh by push_cast; ring] at h2
    have := h.neBot_sideTrace hP hj hends (l + (i : ℤ) * sh + sh) 0
    obtain ⟨x, ⟨hx1, hx1'⟩, hx2, hx2'⟩ := (h1.and h2).exists
    rw [← hx1', hshift t x hx2, hx2']
  have hO' : O k = O 0 + k * (m * t * (2 * π)) := by
    have : ∀ i : ℕ, O i = O 0 + i * (m * t * (2 * π)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih => push_cast; linarith [hstep i]
    exact this k
  -- round the cycle
  obtain ⟨i, hi⟩ : ∃ i : ℤ, ∀ s, b (l + (k : ℤ) * sh) s = shift i (b l s) := by
    rw [hk, mul_comm]
    exact h.exists_shift_period l jc
  have hperiod : i = q * jc := by
    have hp : ∀ jc : ℤ, b (l + jc * n) 0 = shift (q * jc) (b l 0) := fun jc => by
      induction jc using Int.induction_on with
      | zero => simp [shift_zero]
      | succ a ih =>
        rw [add_mul, one_mul, ← add_assoc, h.period, ih, shift_shift]
        congr 2
        ring
      | pred a ih =>
        have e := h.period (l + (-(a : ℤ) - 1) * n) 0
        rw [show l + (-(a : ℤ) - 1) * n + n = l + -(a : ℤ) * n by ring, ih] at e
        apply (shift q).injective
        rw [← e, shift_shift]
        congr 2
        ring
    have h1 := hi 0
    rw [hk, mul_comm (n : ℤ) jc, hp jc, shift_apply, shift_apply, Prod.mk.injEq, add_right_inj,
      mul_left_inj' Real.two_pi_pos.ne', Int.cast_inj] at h1
    exact h1.1.symm
  have h1 := hO k 0
  rw [hi, eventually_sideTrace_shift] at h1
  have h0 := hO 0 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  have := h.neBot_sideTrace hP hj hends l 0
  obtain ⟨x, ⟨-, hx'⟩, hx0, hx0'⟩ := (h1.and h0).exists
  rw [hshift i x hx0, hx0', hO', hperiod] at hx'
  push_cast at hx'
  have h3 : (m : ℝ) * (q * jc + t * k) * (2 * π) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (by exact_mod_cast h5) hm
    · exact_mod_cast h5
  · exact absurd h4 Real.two_pi_pos.ne'

end IsGraphSide

end Manifold3.SeifertIsotopy

end
