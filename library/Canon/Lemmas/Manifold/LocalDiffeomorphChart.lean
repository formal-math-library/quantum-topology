/-
Partial homeomorphisms from injective local diffeomorphisms, and the structures they intertwine.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Injective local diffeomorphisms as partial homeomorphisms

A map that is injective on an open set and a local diffeomorphism at its points is there a partial
homeomorphism, smooth both ways.  So two such partial homeomorphisms that agree where both are
defined combine, when their images meet only in the image of that set.  A map that is determined
near a point by its composite with a local diffeomorphism intertwines the endomorphisms that the
two maps intertwine.

## Main results

* `Manifold.exists_openPartialHomeomorph_of_injOn`: the partial homeomorphism.
* `Manifold.exists_openPartialHomeomorph_union`: two of them combined.
* `Manifold.mfderiv_intertwines_of_comp_eq`: intertwining passes through a local diffeomorphism.
-/

open Set Filter Topology
open scoped Manifold

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}

/-- A partial homeomorphism that is smooth both ways is a local diffeomorphism at the points of
its source; any field of scalars. -/
theorem isLocalDiffeomorphAt_of_symm_contMDiffOn (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn I J n e e.source) (he' : ContMDiffOn J I n e.symm e.target) {x : M}
    (hx : x ∈ e.source) : IsLocalDiffeomorphAt I J n e x :=
  ⟨{ toPartialEquiv := e.toPartialEquiv
     open_source := e.open_source
     open_target := e.open_target
     contMDiffOn_toFun := he
     contMDiffOn_invFun := he' }, hx, fun _ _ => rfl⟩

/-- **An injective local diffeomorphism is a partial homeomorphism**, smooth both ways. -/
theorem exists_openPartialHomeomorph_of_injOn [Nonempty M] {f : M → N} {U : Set M} (hU : IsOpen U)
    (hinj : InjOn f U) (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I J n f x) :
    ∃ e : OpenPartialHomeomorph M N, e.source = U ∧ e.target = f '' U ∧ ⇑e = f ∧
      ContMDiffOn I J n e e.source ∧ ContMDiffOn J I n e.symm e.target := by
  have hc : ContinuousOn f U := fun x hx => (hf x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hloc : ∀ x ∈ U, ∀ V ∈ 𝓝 x, f '' V ∈ 𝓝 (f x) := by
    intro x hx V hV
    obtain ⟨Φ, hxΦ, hΦ⟩ := hf x hx
    rw [hΦ hxΦ]
    refine mem_of_superset (Φ.toOpenPartialHomeomorph.image_mem_nhds hxΦ
      (inter_mem hV (Φ.open_source.mem_nhds hxΦ))) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, hΦ hy.2⟩
  have hopen : IsOpenMap (U.domRestrict f) := by
    intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨x, hx⟩, hxV, rfl⟩
    have h := hloc x hx _ ((hU.isOpenMap_subtype_val V hV).mem_nhds ⟨_, hxV, rfl⟩)
    rwa [image_image] at h
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv hc hopen hU
  refine ⟨e, rfl, rfl, rfl, fun x hx => (hf x hx).contMDiffAt.contMDiffWithinAt, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ((hf x hx).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have h1 : (hf x hx).localInverse (f x) = x :=
    (hf x hx).localInverse_left_inv (hf x hx).localInverse_mem_target
  filter_upwards [(hf x hx).localInverse_eventuallyEq_right,
    (hf x hx).localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (by rw [h1]; exact hU.mem_nhds hx)] with y hy hyU
  simp only [Function.comp_apply, id] at hy
  calc e.symm y = e.symm (e ((hf x hx).localInverse y)) := by rw [show e _ = y from hy]
    _ = _ := e.left_inv hyU

/-- **Two partial homeomorphisms combine** when they agree where both are defined and every
common value is taken there. -/
theorem exists_openPartialHomeomorph_union [Nonempty M] (e₁ e₂ : OpenPartialHomeomorph M N)
    (h₁ : ContMDiffOn I J n e₁ e₁.source) (h₁' : ContMDiffOn J I n e₁.symm e₁.target)
    (h₂ : ContMDiffOn I J n e₂ e₂.source) (h₂' : ContMDiffOn J I n e₂.symm e₂.target)
    (heq : ∀ x ∈ e₁.source, x ∈ e₂.source → e₁ x = e₂ x)
    (himg : ∀ y ∈ e₁.target, y ∈ e₂.target → e₁.symm y ∈ e₂.source) :
    ∃ e : OpenPartialHomeomorph M N, e.source = e₁.source ∪ e₂.source ∧
      e.target = e₁.target ∪ e₂.target ∧ EqOn e e₁ e₁.source ∧ EqOn e e₂ e₂.source ∧
      ContMDiffOn I J n e e.source ∧ ContMDiffOn J I n e.symm e.target := by
  classical
  set f : M → N := e₁.source.piecewise e₁ e₂ with hfdef
  have hf₁ : EqOn f e₁ e₁.source := piecewise_eqOn _ _ _
  have hf₂ : EqOn f e₂ e₂.source := fun x hx => by
    by_cases hx₁ : x ∈ e₁.source
    · exact (hf₁ hx₁).trans (heq x hx₁ hx)
    · exact piecewise_eq_of_notMem _ _ _ hx₁
  have hinj₀ : ∀ a ∈ e₁.source, ∀ b ∈ e₂.source, f a = f b → a = b := by
    intro a ha b hb h
    rw [hf₁ ha, hf₂ hb] at h
    have h2 : e₁ a ∈ e₂.target := by rw [h]; exact e₂.map_source hb
    have ha₂ : a ∈ e₂.source := by
      have := himg _ (e₁.map_source ha) h2
      rwa [e₁.left_inv ha] at this
    exact e₂.injOn ha₂ hb ((heq a ha ha₂).symm.trans h)
  have hinj : InjOn f (e₁.source ∪ e₂.source) := by
    rintro a (ha | ha) b (hb | hb) h
    · exact e₁.injOn ha hb (by rwa [hf₁ ha, hf₁ hb] at h)
    · exact hinj₀ a ha b hb h
    · exact (hinj₀ b hb a ha h.symm).symm
    · exact e₂.injOn ha hb (by rwa [hf₂ ha, hf₂ hb] at h)
  obtain ⟨e, hs, ht, hef, hsm, hsm'⟩ := exists_openPartialHomeomorph_of_injOn
    (I := I) (J := J) (n := n) (e₁.open_source.union e₂.open_source) hinj (by
      rintro x (hx | hx)
      · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
          (isLocalDiffeomorphAt_of_symm_contMDiffOn e₁ h₁ h₁' hx)
          ((hf₁.symm).eventuallyEq_of_mem (e₁.open_source.mem_nhds hx))
      · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
          (isLocalDiffeomorphAt_of_symm_contMDiffOn e₂ h₂ h₂' hx)
          ((hf₂.symm).eventuallyEq_of_mem (e₂.open_source.mem_nhds hx)))
  refine ⟨e, hs, ?_, hef ▸ hf₁, hef ▸ hf₂, hsm, hsm'⟩
  rw [ht, image_union, hf₁.image_eq, hf₂.image_eq, e₁.image_source_eq_target,
    e₂.image_source_eq_target]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {K : ModelWithCorners 𝕜 E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- **Intertwining passes through a local diffeomorphism**: if `ψ ∘ j` is `g` near `w` and the
derivatives of `j` and of `g` intertwine `a` with `b` and with `c`, that of `ψ` intertwines `b`
with `c`. -/
theorem mfderiv_intertwines_of_comp_eq {j : M → N} {g : M → P} {ψ : N → P} {w : M}
    (hj : MDifferentiableAt I J j w) (hψ : MDifferentiableAt J K ψ (j w))
    (hs : Function.Surjective (mfderiv I J j w)) (h : ψ ∘ j =ᶠ[𝓝 w] g)
    {a : E → E} {b : F → F} {c : E' → E'} (hjab : ∀ v : E, mfderiv I J j w (a v) = b (mfderiv I J j w v))
    (hgac : ∀ v : E, mfderiv I K g w (a v) = c (mfderiv I K g w v)) (u : F) :
    mfderiv J K ψ (j w) (b u) = c (mfderiv J K ψ (j w) u) := by
  obtain ⟨v, rfl⟩ := hs u
  have key : ∀ v : E, mfderiv J K ψ (j w) (mfderiv I J j w v) = mfderiv I K g w v := fun v => by
    rw [← h.mfderiv_eq, mfderiv_comp w hψ hj]
    rfl
  exact (congrArg (mfderiv J K ψ (j w)) (hjab v).symm).trans
    ((key _).trans ((hgac v).trans (congrArg c (key v).symm)))

end Manifold
