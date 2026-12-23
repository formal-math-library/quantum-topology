/-
The glueing isomorphism at one adapted curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Injective
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Sections

/-!
# The glueing isomorphism at one curve

Along a smooth path of curves plumbed from one curve, with parameters filling `(0, t₀)`, let each
family of vacua at the curve have horizontal sewn forms, let evaluation of sections be bijective,
and let a section have one value on all curves plumbed with one parameter.  Then sewing defines an
isomorphism of the products of the sections of the labels at the node with the sections of the
glued surface, at every parameter in `(0, t₀)`.

## Main results

* `FarTopology.ConformalBlocks.exists_section_hasSum`: the section sewn from vacua at the curve.
* `FarTopology.ConformalBlocks.exists_equiv_isSewnAt`: the isomorphism.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT ModularFunctor Filter

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The vacua at one curve of all the labels at the node. -/
abbrev NodeVacua (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K)
    (c : PointedCurve S m) : Type :=
  ∀ μ, vacua hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))

/-- The form `φ` is the sum of the series sewn from the vacua `Ψ` at the parameter `t`, on all
compatible tensors. -/
def IsSewnForm (G : S.Glueing p q g S') (γ : SewingFamily hN K) (h : ℂ → ℂ) (t : ℝ)
    (l : S'.points → LevelLabel hN K) (c : PointedCurve S m) (Ψ : NodeVacua G l c)
    (φ : Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m)) : Prop :=
  ∀ (u' : ∀ i, slModule hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
    (u : ∀ μ i, slModule hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)),
    (∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
        (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u μ (Sum.inl x)) =
          u' (Sum.inl y)) →
    (∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k)) →
      HasSum (fun i : LevelLabel hN K × ℕ => sewingCoefficient h i.1.weight t i.2 *
        (Ψ i.1).1 (sewingTensor G γ l i.1 i.2 (u i.1))) (φ (PiTensorProduct.tprod ℂ u'))

variable {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {h : ℂ → ℂ}
  {c : PointedCurve S m} {t : ℝ} {l : S'.points → LevelLabel hN K}

/-- The sewn form is unique. -/
theorem IsSewnForm.eq {Ψ : NodeVacua G l c}
    {φ φ' : Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m)}
    (H : IsSewnForm G γ h t l c Ψ φ) (H' : IsSewnForm G γ h t l c Ψ φ') : φ = φ' :=
  PiTensorProduct.ext <| MultilinearMap.ext fun u' => by
    obtain ⟨u, hu, hk⟩ := exists_compatible_tensor G l u'
    exact (H u' u hu hk).unique (H' u' u hu hk)

/-- Sums of sewn forms are sewn. -/
theorem IsSewnForm.add {Ψ Ψ' : NodeVacua G l c}
    {φ φ' : Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m)}
    (H : IsSewnForm G γ h t l c Ψ φ) (H' : IsSewnForm G γ h t l c Ψ' φ') :
    IsSewnForm G γ h t l c (Ψ + Ψ') (φ + φ') := fun u' u hu hk => by
  have := (H u' u hu hk).add (H' u' u hu hk)
  exact this.congr_fun fun i => mul_add _ _ _

/-- Multiples of sewn forms are sewn. -/
theorem IsSewnForm.smul {Ψ : NodeVacua G l c}
    {φ : Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m)}
    (H : IsSewnForm G γ h t l c Ψ φ) (r : ℂ) :
    IsSewnForm G γ h t l c (r • Ψ) (r • φ) := fun u' u hu hk => by
  have := (H u' u hu hk).mul_left r
  exact this.congr_fun fun i => mul_left_comm _ _ _

variable {path : ℝ → PointedCurve S' m} {τ : ℝ → ℝ}
  (hc : PointedCurve.IsSmoothPath path)
  (hex : ∀ r, ∃ V ℓ σ, PointedCurve.IsMotion path r V ℓ ∧ IsNormalisedConnectionAt (path r) σ)
  (hev : ∀ (c' : PointedCurve S' m) (l : S'.points → LevelLabel hN K),
    Function.Bijective (fun Φ : sectionSpace (MarkedSurface.Labeled.mk S' l) =>
      (⟨Φ.1 m c', Φ.2.1 m c'⟩ :
        vacua hN c' (labelWeight (MarkedSurface.Labeled.mk S' l)))))
  (hsewn : ∀ l (Ψ : NodeVacua G l c),
    ∃ F, (∀ r, F r ∈ vacua hN (path r) (labelWeight (MarkedSurface.Labeled.mk S' l))) ∧
      IsHorizontal hN path (labelWeight (MarkedSurface.Labeled.mk S' l)) F ∧
      ∀ r, IsSewnForm G γ h (τ r) l c Ψ (F r))

include hc hex hev hsewn

/-- **The section sewn from vacua at the curve**: its values along the path are the sums of the
series. -/
theorem exists_section_hasSum (l : S'.points → LevelLabel hN K) (Ψ : NodeVacua G l c) :
    ∃ Φ : sectionSpace (MarkedSurface.Labeled.mk S' l),
      ∀ r, IsSewnForm G γ h (τ r) l c Ψ (Φ.1 m (path r)) := by
  obtain ⟨F, hFv, hF, hsum⟩ := hsewn l Ψ
  obtain ⟨Φ, hΦ⟩ := exists_section_eq_of_isHorizontal hc hex
    (fun r _ _ e => (hev (path r) l).1 (Subtype.ext e))
    (fun r φ hφ => ((hev (path r) l).2 ⟨φ, hφ⟩).imp fun _ e => congrArg Subtype.val e) hFv hF
  exact ⟨Φ, fun r => by rw [hΦ r]; exact hsum r⟩

variable {t₀ : ℝ} (ht₀ : 0 < t₀)
  (hcover : ∀ t ∈ Set.Ioo 0 t₀, ∃ r, τ r = t)
  (hpl : ∀ r, PointedCurve.IsPlumbed G c (τ r) (path r))
  (hevS : ∀ l : S.points → LevelLabel hN K,
    Function.Bijective (fun Φ : sectionSpace (MarkedSurface.Labeled.mk S l) =>
      (⟨Φ.1 m c, Φ.2.1 m c⟩ : vacua hN c (labelWeight (MarkedSurface.Labeled.mk S l)))))
  (hsame : ∀ (t : ℝ) (c₁ c₂ : PointedCurve S' m), PointedCurve.IsPlumbed G c t c₁ →
    PointedCurve.IsPlumbed G c t c₂ → ∀ (l : S'.points → LevelLabel hN K)
      (Φ : sectionSpace (MarkedSurface.Labeled.mk S' l)),
      Φ.1 m c₁ = Φ.1 m c₂)
  (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
  (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
  (hh : IsSewingFactor h)
  (hle : ∀ l : S'.points → LevelLabel hN K, ∃ r,
    Module.finrank ℂ (vacua hN (path r) (labelWeight (MarkedSurface.Labeled.mk S' l))) ≤
      Module.finrank ℂ (NodeVacua G l c))

include ht₀ hcover hpl hevS hsame hγ hp hh hle

/-- **The glueing isomorphism at one curve.**  Each section of the glued surface is sewn, at
every parameter of the interval, from its image. -/
theorem exists_equiv_isSewnAt :
    ∃ E : ∀ l : S'.points → LevelLabel hN K,
        sectionSpace (MarkedSurface.Labeled.mk S' l) ≃ₗ[ℂ]
          ∀ μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label l μ)),
      ∀ t ∈ Set.Ioo 0 t₀, ∀ l Φ,
        IsSewnAt G γ h t l c Φ.1 fun μ => (E l Φ μ).1 := by
  have hinj' : ∀ l r, Function.Injective fun Φ : sectionSpace (MarkedSurface.Labeled.mk S' l) =>
      Φ.1 m (path r) := fun l r _ _ e => (hev (path r) l).1 (Subtype.ext e)
  -- the sewn section, linearly in the vacua
  choose T hT using fun l => exists_section_hasSum hc hex hev hsewn l
  let Tl : ∀ l, NodeVacua G l c →ₗ[ℂ] sectionSpace (MarkedSurface.Labeled.mk S' l) := fun l =>
    { toFun := T l
      map_add' := fun Ψ Ψ' => hinj' l 0 <|
        (hT l (Ψ + Ψ') 0).eq ((hT l Ψ 0).add (hT l Ψ' 0))
      map_smul' := fun r Ψ => hinj' l 0 <| (hT l (r • Ψ) 0).eq ((hT l Ψ 0).smul r) }
  -- it is injective, as sewing is
  have hTinj : ∀ l, Function.Injective (Tl l) := fun l => by
    rw [injective_iff_map_eq_zero]
    intro Ψ hΨ
    have h0 : ∀ r, IsSewnForm G γ h (τ r) l c Ψ 0 := fun r => by
      have := hT l Ψ r
      rwa [show T l Ψ = 0 from hΨ] at this
    have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, h t ≠ 0 :=
      ((hh.1.continuousAt.tendsto.comp (by simpa using Complex.continuous_ofReal.tendsto 0)
        ).mono_left nhdsWithin_le_nhds).eventually_ne (by rw [hh.2]; exact one_ne_zero)
    refine funext fun μ => Subtype.ext (eq_zero_of_hasSum_sewingTensor G γ hγ c hp l
      (fun μ => (Ψ μ).1) (fun μ => (Ψ μ).2) (fun u' u hu hk => ?_) μ)
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r, τ r = t :=
      eventually_of_mem (Ioo_mem_nhdsGT ht₀) hcover
    filter_upwards [hne, hevent] with t ht hr
    obtain ⟨r, rfl⟩ := hr
    have hs := ((h0 r) u' u hu hk).mul_left (h (τ r))⁻¹
    rw [LinearMap.zero_apply, mul_zero] at hs
    refine hs.congr_fun fun i => ?_
    rw [sewingCoefficient]
    field_simp
    exact mul_comm _ _
  -- and onto, as the dimension is at most that of the vacua at the curve
  have hfin : ∀ l : S'.points → LevelLabel hN K, FiniteDimensional ℂ (NodeVacua G l c) :=
    fun l =>
      haveI := fun μ : LevelLabel hN K => finiteDimensional_vacua hN c
        (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))
      inferInstance
  have hfinS : ∀ l : S'.points → LevelLabel hN K,
      FiniteDimensional ℂ (sectionSpace (MarkedSurface.Labeled.mk S' l)) := fun l =>
    finite_flatSections_of_injective (path 0) (hinj' l 0)
  have hTsurj : ∀ l, Function.Surjective (Tl l) := fun l => by
    obtain ⟨r, hr⟩ := hle l
    rw [← (LinearEquiv.ofBijective
      ((sectionForm hN _ (path r)).codRestrict (vacua hN (path r) _) fun Φ => Φ.2.1 m (path r))
      (hev (path r) l)).finrank_eq] at hr
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective (hTinj l)) hr)).1 (hTinj l)
  let ev : ∀ l μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label l μ)) ≃ₗ[ℂ]
      vacua hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) := fun l μ =>
    LinearEquiv.ofBijective
      ((sectionForm hN _ c).codRestrict (vacua hN c _) fun Φ => Φ.2.1 m c) (hevS (G.label l μ))
  refine ⟨fun l => ((LinearEquiv.piCongrRight (ev l)).trans
    (LinearEquiv.ofBijective (Tl l) ⟨hTinj l, hTsurj l⟩)).symm, fun t ht l Φ c' hc' u' u hu hk => ?_⟩
  obtain ⟨r, rfl⟩ := hcover t ht
  set E := (LinearEquiv.piCongrRight (ev l)).trans
    (LinearEquiv.ofBijective (Tl l) ⟨hTinj l, hTsurj l⟩)
  obtain ⟨Ψ, rfl⟩ := E.surjective Φ
  rw [E.symm_apply_apply, hsame (τ r) c' (path r) hc' (hpl r)]
  exact hT l (LinearEquiv.piCongrRight (ev l) Ψ) r u' u hu hk

end FarTopology.ConformalBlocks
