/-
The node and leaf forms of a member, made constant near the cores.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.NodeComponents
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubeCutoff
import Canon.Lemmas.Manifold3.KKT.Universality.Surplus.SectorLeafForms
import Canon.Lemmas.Manifold3.KKT.Universality.Surplus.Surplus

/-!
# The forms of a member near its cores

On a tube of a link which agrees on the closed unit discs with the solid tori of the places, the
node forms and the leaf forms of a member differ by the differentials of functions supported in
the solid tori of radius `2a` from forms which are constant on those of radius `a`: the meridian
form on the own torus of a slot, `±dt / 2π` on that of its partner, `dt / 2π` on the own torus of
a leaf, and zero on the others.  As a whole row of the triple product of a member vanishes on
every solid torus, the triple product does not change.  Read on the planar model the new leaf
forms are leaf forms again.

## Main results

* `Manifold3.KKT.Node.exists_cutoff_nodeForm`, `.exists_cutoff_leafForm`: the functions.
* `Manifold3.KKT.Node.det_memberForm_sub`: the triple product.
* `Manifold3.KKT.NormalForm.IsLeafForms.sub_fderiv`,
  `Manifold3.KKT.NormalForm.sectorForm_sub_fderiv_planeMap`: the forms in the model.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function Clasper
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.Node

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {γ : Set M} {o : Manifold.Orientation (𝓡 3) M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {c : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → Fin n}
  (hT : ∀ x t w, ‖w‖ ≤ 1 →
    T (c x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
include h hT

omit [T2Space M] in
/-- The components of different places are different. -/
theorem injective_component : Injective c := by
  intro x y e
  have hp : placeTube χ discCompress x (0, 0) = placeTube χ discCompress y (0, 0) := by
    rw [placeTube_eq x 0 (by simp), placeTube_eq y 0 (by simp), ← hT x 0 0 (by simp),
      ← hT y 0 0 (by simp), e]
  exact (h.eq_of_placeTube_eq isDiscCompression_discCompress hp).1

/-- **The node form made constant near the cores.**  It is the meridian form on the own solid
torus, `±dt / 2π` on that of the partner and zero on the others. -/
theorem exists_cutoff_nodeForm (v : Fin nn) (k : Fin 3) {a : ℝ} (ha : 0 < a) (ha1 : 2 * a < 1) :
    ∃ f : M → ℝ, (∀ y ∈ (nodeCore χ v k)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y) ∧
      (∀ y, (∀ x, y ∉ T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) → f y = 0) ∧
      (∀ x, (∀ t w, ‖w‖ < 1 → T (c x) (t, w) ∈ (nodeCore χ v k)ᶜ →
          Manifold.angularForm (𝓡 3) (nodeWinding χ v k) (T (c x) (t, w)) = 0) →
        ∀ y ∈ T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)), f y = 0) ∧
      ∀ x t w, ‖w‖ < a → (w ≠ 0 ∨ x ≠ Sum.inr (Sum.inr (v, k))) → ∀ u : ℝ × ℂ,
        (Manifold.angularForm (𝓡 3) (nodeWinding χ v k) (T (c x) (t, w)) -
            Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) f) (T (c x) (t, w)))
            ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (c x)) (t, w) u] =
          (if x = Sum.inr (Sum.inr (v, k)) then 1 else 0) / (2 * Real.pi) * (u.2 / w).im +
            (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
                (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
              (if twist (ends x).1 then 1 else -1) else 0) / (2 * Real.pi) * u.1 := by
  obtain ⟨hs, hd⟩ := isSmoothFormOn_closed_nodeForm h v k
  have hmem : ∀ x t (w : ℂ), x ≠ Sum.inr (Sum.inr (v, k)) →
      T (c x) (t, w) ∈ (nodeCore χ v k)ᶜ := by
    intro x t w hx
    rw [nodeCore_eq_range hT]
    rintro ⟨t', ht'⟩
    rw [← T.core] at ht'
    exact hx (injective_component h hT (T.injective ht').1).symm
  obtain ⟨f, hfs, hf0, hfZ, hfv⟩ := T.exists_cutoff (J := range c) hs hd
    (fun i _ t w hw _ => tube_notMem_nodeCore_of_ne_zero hT v k i t hw) (fun i hi => by
      obtain ⟨x, rfl⟩ := hi
      by_cases hx : x = Sum.inr (Sum.inr (v, k))
      · refine Or.inr fun t hmem' => ?_
        rw [hx, nodeCore_eq_range hT] at hmem'
        exact hmem' ⟨t, rfl⟩
      · exact Or.inl fun t => by rw [← T.core]; exact hmem x t 0 hx) ha ha1
  refine ⟨f, hfs, fun y hy => hf0 y (by rintro i ⟨x, rfl⟩; exact hy x),
    fun x hx => hfZ _ ⟨x, rfl⟩ hx, fun x t w hw hwx u => ?_⟩
  have hwU : T (c x) (t, w) ∈ (nodeCore χ v k)ᶜ :=
    hwx.elim (fun hw0 => tube_notMem_nodeCore_of_ne_zero hT v k _ t hw0) (hmem x t w)
  rw [hfv _ ⟨x, rfl⟩ t w hw hwU u, loopIntegral_meridian_tube h hT v k x 0 ha,
    loopIntegral_parallel_tube h hT v k x (w := (a : ℂ)) (by exact_mod_cast ha.ne')]

/-- **The leaf form made constant near the cores.**  It is `dt / 2π` on the own solid torus and
zero on the others. -/
theorem exists_cutoff_leafForm (l : Fin nl) {a : ℝ} (ha : 0 < a) (ha1 : 2 * a < 1) :
    ∃ g : M → ℝ, (∀ y ∈ ⋃ d, χ d '' chartDomain d, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) ∧
      (∀ y, (∀ x, y ∉ T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) → g y = 0) ∧
      (∀ x, (∀ t w, ‖w‖ < 1 → T (c x) (t, w) ∈ ⋃ d, χ d '' chartDomain d →
          Manifold.angularForm (𝓡 3) (leafWinding χ l) (T (c x) (t, w)) = 0) →
        ∀ y ∈ T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)), g y = 0) ∧
      ∀ x t w, ‖w‖ < a → ∀ u : ℝ × ℂ,
        (Manifold.angularForm (𝓡 3) (leafWinding χ l) (T (c x) (t, w)) -
            Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) g) (T (c x) (t, w)))
            ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (c x)) (t, w) u] =
          (if x = Sum.inl l then 1 else 0) / (2 * Real.pi) * u.1 := by
  set N : Set M := ⋃ d, χ d '' chartDomain d with hN
  have hNo : IsOpen N := h.isOpen_iUnion_image
  obtain ⟨hs, hd⟩ := Manifold.isSmoothFormOn_closed_angularForm (I := 𝓡 3)
    (norm_leafWinding (χ := χ) l) hNo fun y hy => contMDiffAt_leafWinding h l hy
  have hin : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → T (c x) (t, w) ∈ N := fun x t w hw => by
    rw [hT x t w hw]
    exact mem_iUnion.2 ⟨_, _,
      slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two), rfl⟩
  obtain ⟨g, hgs, hg0, hgZ, hgv⟩ := T.exists_cutoff (J := range c) hs hd
    (by rintro i ⟨x, rfl⟩ t w - hw; exact hin x t w hw.le)
    (by rintro i ⟨x, rfl⟩; exact Or.inl fun t => T.core (c x) t ▸ hin x t 0 (by simp)) ha ha1
  refine ⟨g, hgs, fun y hy => hg0 y (by rintro i ⟨x, rfl⟩; exact hy x),
    fun x hx => hgZ _ ⟨x, rfl⟩ hx, fun x t w hw u => ?_⟩
  rw [hgv _ ⟨x, rfl⟩ t w hw (hin x t w (by linarith)) u]
  set F := placeTube χ discCompress x with hF
  have hsm : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F p := fun p =>
    h.contMDiff_placeTube isDiscCompression_discCompress x p
  have hFN : ∀ p, F p ∈ N := fun p => mem_iUnion.2 ⟨_, mem_image_of_mem _
    (slotRot_stdTube_mem_chartDomain_of_norm_le_two x p.1
      (isDiscCompression_discCompress.2.2.1 p.2))⟩
  have ha' : ‖(a : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; linarith
  have heq : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → T (c x) (t, z) = F (t, z) := fun t z hz => by
    rw [hF, placeTube_eq x t hz, hT x t z hz]
  have hnorm : ∀ s : ℝ, ‖(a : ℂ) * Complex.exp (s * Complex.I)‖ ≤ 1 := fun s => by
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcirc : ∀ r : ℂ, ContDiff ℝ 1 fun s : ℝ =>
      ((0, r * Complex.exp (s * Complex.I)) : ℝ × ℂ) := fun r =>
    contDiff_const.prodMk (contDiff_const.mul
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))
  obtain ⟨kp, km⟩ := loopIntegral_leafWinding_tube h l x
  rw [funext fun s : ℝ => (placeTube_eq (χ := χ) x s (w := 1) (by simp)).symm] at kp
  rw [funext fun s : ℝ => (placeTube_eq (χ := χ) x 0 (w := Complex.exp ((s : ℂ) * Complex.I))
    (Complex.norm_exp_ofReal_mul_I s).le).symm] at km
  have hp : Manifold.loopIntegral (fun s : ℝ => T (c x) (s, (a : ℂ)))
      (Manifold.angularForm (𝓡 3) (leafWinding χ l)) = if x = Sum.inl l then 1 else 0 := by
    rw [funext fun s : ℝ => heq s a ha']
    exact (Manifold.loopIntegral_eq_of_convex isOpen_univ convex_univ (fun p _ => hsm p)
      (fun p _ => hFN p) hs hd (v := (2 * Real.pi, 0)) (fun p _ => mem_univ _)
      (fun p _ => by
        rw [show p + ((2 * Real.pi, 0) : ℝ × ℂ) = (p.1 + 2 * Real.pi, p.2) by simp [Prod.ext_iff]]
        exact placeTube_add_two_pi χ discCompress x p.1 p.2)
      (a := fun s : ℝ => (s, (a : ℂ))) (b := fun s : ℝ => (s, (1 : ℂ)))
      (contDiff_id.prodMk contDiff_const) (fun s => mem_univ _) (by simp)
      (contDiff_id.prodMk contDiff_const) (fun s => mem_univ _) (by simp)).trans kp
  have hm : Manifold.loopIntegral (fun s : ℝ => T (c x) (0, a * Complex.exp (s * Complex.I)))
      (Manifold.angularForm (𝓡 3) (leafWinding χ l)) = 0 := by
    rw [funext fun s : ℝ => heq 0 _ (hnorm s)]
    exact (Manifold.loopIntegral_eq_of_convex isOpen_univ convex_univ (fun p _ => hsm p)
      (fun p _ => hFN p) hs hd (v := 0) (fun p _ => mem_univ _) (fun p _ => by rw [add_zero])
      (a := fun s : ℝ => ((0 : ℝ), (a : ℂ) * Complex.exp (s * Complex.I)))
      (b := fun s : ℝ => ((0 : ℝ), Complex.exp ((s : ℂ) * Complex.I)))
      (hcirc a) (fun s => mem_univ _) (by simp [Complex.exp_two_pi_mul_I])
      (by simpa using hcirc 1) (fun s => mem_univ _)
      (by simp [Complex.exp_two_pi_mul_I])).trans km
  rw [hp, hm, zero_div, zero_mul, zero_add]

/-- **The cut-offs do not change the triple product of a member.**  All places are the three
slots of the node `v` and their leaves `l k`; the functions are supported in the solid tori of
radius `2a` and vanish on those on which the form they correct does. -/
theorem det_memberForm_sub {v : Fin nn} {l : Fin 3 → Fin nl}
    (hl : ∀ k, (ends (Sum.inl (l k))).1 = (ends (Sum.inr (Sum.inr (v, k)))).1)
    (hall : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, ∃ k, x = Sum.inl (l k) ∨ x = Sum.inr (Sum.inr (v, k))) {a : ℝ} (ha1 : 2 * a < 1)
    {f g : Fin 3 → M → ℝ}
    (hf0 : ∀ k y, (∀ x, y ∉ T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) → f k y = 0)
    (hg0 : ∀ k y, (∀ x, y ∉ T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) → g k y = 0)
    (hfZ : ∀ k x, (∀ t w, ‖w‖ < 1 → T (c x) (t, w) ∈ (nodeCore χ v k)ᶜ →
        Manifold.angularForm (𝓡 3) (nodeWinding χ v k) (T (c x) (t, w)) = 0) →
      ∀ y ∈ T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)), f k y = 0)
    (hgZ : ∀ k x, (∀ t w, ‖w‖ < 1 → T (c x) (t, w) ∈ ⋃ d, χ d '' chartDomain d →
        Manifold.angularForm (𝓡 3) (leafWinding χ (l k)) (T (c x) (t, w)) = 0) →
      ∀ y ∈ T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)), g k y = 0)
    (s : Fin 3 → ℝ) (y : M) (u : Fin 3 → TangentSpace (𝓡 3) y) :
    Matrix.det (Matrix.of fun i j => memberForm χ v l s y i (u j) -
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (g i) y (u j)) -
        s i * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (f i) y (u j))) =
      Matrix.det (Matrix.of fun i j => memberForm χ v l s y i (u j)) := by
  set C := fun x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 =>
    T (c x) '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))
  have hC : ∀ x, IsClosed (C x) := fun x => T.isClosed_image_closedBall (c x) _
  have hflat : ∀ {F : M → ℝ} (W : Set M), IsOpen W → y ∈ W → (∀ z ∈ W, F z = 0) →
      ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) F y v) = 0 := fun {F} W hW hyW h0 v => by
    have he : F =ᶠ[𝓝 y] fun _ => (0 : ℝ) := eventually_of_mem (hW.mem_nhds hyW) h0
    show mfderiv (𝓡 3) 𝓘(ℝ) F y v = (0 : ℝ)
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  by_cases hy : ∃ x, y ∈ C x
  · obtain ⟨x, hyx⟩ := hy
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hyx
    have hw' : ‖w‖ < 1 := lt_of_le_of_lt (by simpa using hw) ha1
    obtain ⟨b, hb⟩ := hall x
    obtain ⟨k, hk⟩ := exists_memberForm_eq_zero_tube h hl b x hb
    set W : Set M := (⋃ x' : {x' // x' ≠ x}, C x')ᶜ
    have hW : IsOpen W :=
      (isClosed_iUnion_of_finite fun x' : {x' // x' ≠ x} => hC x').isOpen_compl
    have hyW : T (c x) (t, w) ∈ W := by
      simp only [W, mem_compl_iff, mem_iUnion, not_exists]
      rintro ⟨x', hne⟩ ⟨p, -, he⟩
      exact hne (injective_component h hT (T.injective he).1)
    have hsplit : ∀ z ∈ W, z ∈ C x ∨ ∀ x', z ∉ C x' := fun z hz => by
      by_contra hcon
      push Not at hcon
      obtain ⟨hzx, x', hx'⟩ := hcon
      exact hz (mem_iUnion.2 ⟨⟨x', fun e => hzx (e ▸ hx')⟩, hx'⟩)
    have hf : ∀ z ∈ W, f k z = 0 := fun z hz => (hsplit z hz).elim
      (hfZ k x (fun t w hw _ => by rw [hT x t w hw.le]; exact (hk t w hw).2) z) (hf0 k z)
    have hg : ∀ z ∈ W, g k z = 0 := fun z hz => (hsplit z hz).elim
      (hgZ k x (fun t w hw _ => by rw [hT x t w hw.le]; exact (hk t w hw).1) z) (hg0 k z)
    have hrow : ∀ j, memberForm χ v l s (T (c x) (t, w)) k (u j) = 0 := fun j => by
      rw [memberForm, hT x t w hw'.le, (hk t w hw').1, (hk t w hw').2]
      simp
    rw [Matrix.det_eq_zero_of_row_eq_zero k fun j => ?_,
      Matrix.det_eq_zero_of_row_eq_zero k fun j => ?_]
    · exact hrow j
    · simp only [Matrix.of_apply, hrow j, hflat W hW hyW hf, hflat W hW hyW hg]
      simp
  · push Not at hy
    have hW : IsOpen (⋃ x, C x)ᶜ := (isClosed_iUnion_of_finite hC).isOpen_compl
    have hyW : y ∈ (⋃ x, C x)ᶜ := by simpa using hy
    have hzero : ∀ z ∈ (⋃ x, C x)ᶜ, ∀ x, z ∉ C x := fun z hz x hx => hz (mem_iUnion.2 ⟨x, hx⟩)
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.of_apply,
      hflat _ hW hyW fun z hz => hf0 i z (hzero z hz),
      hflat _ hW hyW fun z hz => hg0 i z (hzero z hz)]
    simp

end Manifold3.KKT.Node

namespace Manifold3.KKT.NormalForm

/-- Leaf forms less the differentials of functions smooth on the model are leaf forms. -/
theorem IsLeafForms.sub_fderiv {θ : Fin 3 → ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ} (hθ : IsLeafForms θ)
    {g : Fin 3 → ℝ × ℂ → ℝ} (hg : ∀ k, ∀ p ∈ planeModel, ContDiffAt ℝ ∞ (g k) p) :
    IsLeafForms fun k p => θ k p - fderiv ℝ (g k) p where
  smooth k p hp := (hθ.smooth k p hp).sub ((hg k p hp).fderiv_right (by simp))
  potential k p hp := by
    obtain ⟨f, hf⟩ := hθ.potential k p hp
    refine ⟨f - g k, ?_⟩
    filter_upwards [hf, isOpen_planeModel.mem_nhds hp] with q hq hqm
    exact hq.sub ((hg k q hqm).differentiableAt (by simp)).hasFDerivAt
  period k a := by
    set γ := leafLoop a with hγ
    have hγs : ContDiff ℝ ∞ γ := contDiff_loop _ _
    have hγd : Continuous (deriv γ) := hγs.continuous_deriv (by simp)
    have hmem : ∀ u, γ u ∈ planeModel := fun u => leafLoop_mem a u
    have hθc : Continuous fun u => θ k (γ u) (deriv γ u) :=
      (continuous_iff_continuousAt.2 fun u =>
        (hθ.smooth k _ (hmem u)).continuousAt.comp hγs.continuous.continuousAt).clm_apply hγd
    have hgc : Continuous fun u => fderiv ℝ (g k) (γ u) (deriv γ u) :=
      (continuous_iff_continuousAt.2 fun u =>
        ((hg k _ (hmem u)).fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt.comp
          hγs.continuous.continuousAt).clm_apply hγd
    have hexact : (∫ u in (0 : ℝ)..1, fderiv ℝ (g k) (γ u) (deriv γ u)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g k ∘ γ)
        (fun u _ => ((hg k _ (hmem u)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
          (hγs.differentiable (by simp) u).hasDerivAt) (hgc.intervalIntegrable 0 1)]
      have h1 : γ 1 = γ 0 := by
        have := loop_add_one (leafCentre a) (-slotDir a) 0
        rwa [zero_add] at this
      simp only [comp_apply, h1, sub_self]
    show (∫ u in (0 : ℝ)..1, (θ k (γ u) (deriv γ u) - fderiv ℝ (g k) (γ u) (deriv γ u))) = _
    rw [intervalIntegral.integral_sub (hθc.intervalIntegrable 0 1) (hgc.intervalIntegrable 0 1),
      hexact, sub_zero, hθ.period k a]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {n : Fin nn} {leafAt : Fin 3 → Fin nl}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
  (hslot : ∀ k, (ends (Sum.inl (leafAt k))).1 = (ends (Sum.inr (Sum.inr (n, k)))).1)
  (htwist : ∀ k, twist (ends (Sum.inr (Sum.inr (n, k)))).1 = false)
include h hslot htwist

/-- **The leaf forms less the differentials of functions, in the model of an untwisted
Y-graph**: leaf forms, which are the pull-backs. -/
theorem sectorForm_sub_fderiv_planeMap {g : Fin 3 → M → ℝ}
    (hg : ∀ k, ∀ y ∈ ⋃ d, χ d '' chartDomain d, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (g k) y) :
    IsLeafForms (fun k p =>
        sectorForm k p - fderiv ℝ (g k ∘ planeMap ends twist χ n leafAt) p) ∧
      ∀ k, ∀ p ∈ planeModel, ∀ u : ℝ × ℂ,
        (Manifold.angularForm (𝓡 3) (Node.leafWinding χ (leafAt k))
              (planeMap ends twist χ n leafAt p) -
            Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) (g k))
              (planeMap ends twist χ n leafAt p))
            ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (planeMap ends twist χ n leafAt) p u] =
          sectorForm k p u - fderiv ℝ (g k ∘ planeMap ends twist χ n leafAt) p u := by
  set F := planeMap ends twist χ n leafAt with hF
  have hN : ∀ p ∈ planeModel, F p ∈ ⋃ d, χ d '' chartDomain d := by
    intro p hp
    rcases mem_nodeDomain_or_farStrip hp with hn | ⟨j, hj⟩
    · exact mem_iUnion.2 ⟨Sum.inr (Sum.inr n), p, hn, (planeMap_eq_node _ _ _ _ _ hn).symm⟩
    · exact mem_iUnion.2
        ⟨Sum.inl (leafAt j), _, leafCoord_mem_leafDomain _ hj, (planeMap_eq_leaf h hslot hj).symm⟩
  have hgF : ∀ k, ∀ p ∈ planeModel, ContDiffAt ℝ ∞ (g k ∘ F) p := fun k p hp =>
    contMDiffAt_iff_contDiffAt.1 ((hg k _ (hN p hp)).comp p (contMDiffAt_planeMap h hslot hp))
  refine ⟨isLeafForms_sectorForm.sub_fderiv hgF, fun k p hp u => ?_⟩
  have hd := mfderiv_comp p ((hg k _ (hN p hp)).mdifferentiableAt (by simp))
    ((contMDiffAt_planeMap h hslot hp).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  rw [ContinuousAlternatingMap.sub_apply,
    angularForm_leafWinding_planeMap h hslot htwist k hp u,
    Manifold.extDeriv_zeroForm_apply (hg k _ (hN p hp)), hd]
  rfl

end Manifold3.KKT.NormalForm

end
