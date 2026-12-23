/-
A nowhere vanishing section that spans every fibre trivialises a real vector bundle.
-/
import Canon.Lemmas.RelativeCohomology.BundleSection
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Line bundles with a nowhere vanishing section

A continuous section of a real vector bundle that spans every fibre identifies the bundle with
the trivial line bundle: the map `(b, v) ↦ v • s b` is a homeomorphism of the total spaces.  It
covers the identity of the base, and it is a linear isomorphism on each fibre.

* `Bundle.continuous_of_smul_section`: the coordinate of a vector along the section depends
  continuously on the vector.
* `Bundle.trivialLineHomeomorph`: the homeomorphism, with `trivialLineHomeomorph_proj` and
  `trivialLineHomeomorph_snd_eq_zero_iff`.
-/

universe u v

open Topology

namespace Bundle

variable {B : Type u} {F : Type v} {E : B → Type u} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- Let `s` be a continuous nowhere vanishing section of a real vector bundle.  A function `c` on
the total space such that every vector `y` is `c y • s` is continuous. -/
theorem continuous_of_smul_section {s : ∀ b, E b}
    (hs : Continuous fun b => (⟨b, s b⟩ : TotalSpace F E)) (h0 : ∀ b, s b ≠ 0)
    {c : TotalSpace F E → ℝ} (hc : ∀ y : TotalSpace F E, c y • s y.proj = y.2) :
    Continuous c := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  let e := trivializationAt F E y₀.proj
  have hb₀ : y₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E y₀.proj
  have hy₀ : y₀ ∈ e.source := e.mem_source.2 hb₀
  have hσ0 : (e ⟨y₀.proj, s y₀.proj⟩).2 ≠ 0 := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ _ hb₀]
    exact fun h => h0 y₀.proj ((ContinuousLinearEquiv.map_eq_zero_iff _).1 h)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hσ0)
  have hcont1 : ContinuousOn (fun y : TotalSpace F E => ℓ (e y).2) e.source :=
    ℓ.continuous.comp_continuousOn (continuous_snd.comp_continuousOn e.continuousOn)
  have hcont2 : ContinuousOn (fun y : TotalSpace F E => ℓ (e ⟨y.proj, s y.proj⟩).2) e.source :=
    hcont1.comp (hs.comp (FiberBundle.continuous_proj F E)).continuousOn fun y hy =>
      e.mem_source.2 (show y.proj ∈ e.baseSet from e.mem_source.1 hy)
  have key : ∀ y ∈ e.source, ℓ (e y).2 = c y * ℓ (e ⟨y.proj, s y.proj⟩).2 := by
    intro y hy
    have hb : y.proj ∈ e.baseSet := e.mem_source.1 hy
    have hy' := hc y
    obtain ⟨b, z⟩ := y
    change c ⟨b, z⟩ • s b = z at hy'
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ b hb z,
      e.apply_eq_prod_continuousLinearEquivAt ℝ b hb (s b)]
    conv_lhs => rw [← hy']
    simp only [map_smul, smul_eq_mul]
  have hne : ℓ (e ⟨y₀.proj, s y₀.proj⟩).2 ≠ 0 := by
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hσ0
  have h1 : ContinuousAt
      (fun y : TotalSpace F E => ℓ (e y).2 / ℓ (e ⟨y.proj, s y.proj⟩).2) y₀ :=
    (hcont1.continuousAt (e.open_source.mem_nhds hy₀)).div
      (hcont2.continuousAt (e.open_source.mem_nhds hy₀)) hne
  refine h1.congr ?_
  filter_upwards [e.open_source.mem_nhds hy₀,
    (hcont2.continuousAt (e.open_source.mem_nhds hy₀)).eventually_ne hne] with y hy hy2
  rw [key y hy, mul_div_cancel_right₀ _ hy2]

/-- **A spanning section trivialises a line bundle.**  For a continuous nowhere vanishing section
`s` of a real vector bundle that spans every fibre, the map `(b, v) ↦ v • s b` from the total
space of the trivial line bundle is a homeomorphism onto the total space of the bundle. -/
noncomputable def trivialLineHomeomorph (s : ∀ b, E b)
    (hs : Continuous fun b => (⟨b, s b⟩ : TotalSpace F E)) (h0 : ∀ b, s b ≠ 0)
    (hspan : ∀ b (w : E b), ∃ t : ℝ, t • s b = w) :
    TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) ≃ₜ TotalSpace F E where
  toFun x := ⟨x.proj, (x.2 : Fin 1 → ℝ) 0 • s x.proj⟩
  invFun y := ⟨y.proj, fun _ => (hspan y.proj y.2).choose⟩
  left_inv x := by
    obtain ⟨b, v⟩ := x
    have h := (hspan b ((v : Fin 1 → ℝ) 0 • s b)).choose_spec
    have h2 : ((hspan b ((v : Fin 1 → ℝ) 0 • s b)).choose - (v : Fin 1 → ℝ) 0) • s b = 0 := by
      rw [sub_smul, h, sub_self]
    have h3 := (smul_eq_zero.1 h2).resolve_right (h0 b)
    refine congrArg (TotalSpace.mk b) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact sub_eq_zero.1 h3
  right_inv y := by
    obtain ⟨b, w⟩ := y
    exact congrArg (TotalSpace.mk b) (hspan b w).choose_spec
  continuous_toFun := by
    have h1 : Continuous fun x : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) =>
        (x.2 : Fin 1 → ℝ) 0 :=
      (continuous_apply 0).comp
        (continuous_snd.comp (Trivial.isInducing_toProd B (Fin 1 → ℝ)).continuous)
    have h2 : Continuous fun x : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) =>
        (⟨x.proj, s x.proj⟩ : TotalSpace F E) :=
      hs.comp (FiberBundle.continuous_proj (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))
    exact (continuous_fiberSMul F E).comp (h1.prodMk h2)
  continuous_invFun := by
    refine (Trivial.isInducing_toProd B (Fin 1 → ℝ)).continuous_iff.2 ?_
    exact (FiberBundle.continuous_proj F E).prodMk (continuous_pi fun _ =>
      continuous_of_smul_section hs h0 fun y => (hspan y.proj y.2).choose_spec)

variable (s : ∀ b, E b) (hs : Continuous fun b => (⟨b, s b⟩ : TotalSpace F E))
  (h0 : ∀ b, s b ≠ 0) (hspan : ∀ b (w : E b), ∃ t : ℝ, t • s b = w)

/-- The trivialisation by a spanning section covers the identity of the base. -/
theorem trivialLineHomeomorph_proj (x : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) :
    (trivialLineHomeomorph s hs h0 hspan x).proj = x.proj :=
  rfl

/-- The trivialisation by a spanning section sends the vectors that are not zero, and only
those, to vectors that are not zero. -/
theorem trivialLineHomeomorph_snd_eq_zero_iff
    (x : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) :
    (trivialLineHomeomorph s hs h0 hspan x).2 = 0 ↔ x.2 = 0 := by
  change (x.2 : Fin 1 → ℝ) 0 • s x.proj = 0 ↔ x.2 = 0
  rw [smul_eq_zero, or_iff_left (h0 x.proj)]
  constructor
  · intro h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro h
    rw [h]
    rfl

end Bundle
