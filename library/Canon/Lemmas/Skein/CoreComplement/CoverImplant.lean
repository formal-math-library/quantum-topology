/-
Implanting self-maps of a vector space into a manifold along a covering with a lattice of
periods.
-/
import Canon.Lemmas.Skein.CoverBand
import Canon.Lemmas.Skein.Wall.AmbientBridge

/-!
# Implanting equivariant maps along a covering

Let `π : V → M` be a map from a normed space onto an open set of a manifold whose fibres are the
cosets of an additive subgroup `Γ` of `V` and which is a local diffeomorphism, for instance a
tube around a closed curve, with `Γ` the integer multiples of the period.  A self-map `h` of `V`
which commutes with the translations by `Γ` defines a self-map of `M`: read `h` through `π` on
the range of `π`, and take the identity elsewhere.  Unlike `Manifold.implantOn`, the
parametrisation is not injective, and the map `h` need not have compact support: it is enough
that it is the identity outside the translates of a compact set.

## Main definitions and results

* `Skein.CoreComplement.coverImplant π h`: the implanted map;
  `Skein.CoreComplement.coverImplant_apply`: it sends `π z` to `π (h z)`.
* `Skein.CoreComplement.isInteriorDiffeotopy_coverImplant`: the implants of a smooth family of
  equivariant injective local diffeomorphisms, which starts at the identity and moves only the
  translates of a compact set, form an interior diffeotopy.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.CoreComplement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Classical in
/-- The self-map of `M` which on the range of `π` reads as the self-map `h` of the vector space,
`π z ↦ π (h z)`, and which is the identity outside the range.  It is meant for maps `h` which
commute with the translations by the periods of `π`. -/
def coverImplant (π : V → M) (h : V → V) (x : M) : M :=
  if x ∈ range π then π (h (invFun π x)) else x

variable {π : V → M} {Γ : AddSubgroup V}

omit [TopologicalSpace M] [NormedSpace ℝ V] in
/-- Outside the range of `π` the implanted map is the identity. -/
theorem coverImplant_of_notMem (h : V → V) {x : M} (hx : x ∉ range π) :
    coverImplant π h x = x :=
  if_neg hx

omit [TopologicalSpace M] [NormedSpace ℝ V] in
/-- The implanted map sends `π z` to `π (h z)`, when `h` commutes with the translations by the
periods of `π`. -/
theorem coverImplant_apply (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ) {h : V → V}
    (hh : ∀ z, ∀ γ ∈ Γ, h (z + γ) = h z + γ) (z : V) : coverImplant π h (π z) = π (h z) := by
  rw [coverImplant, if_pos (mem_range_self z)]
  have h1 : π (invFun π (π z)) = π z := invFun_eq ⟨z, rfl⟩
  have h2 : invFun π (π z) - z ∈ Γ := (hfib _ _).1 h1
  have h3 : h (invFun π (π z)) = h z + (invFun π (π z) - z) := by
    have := hh z _ h2
    rwa [add_sub_cancel] at this
  rw [h3]
  exact (hfib _ _).2 (by simpa using h2)

omit [TopologicalSpace M] [NormedSpace ℝ V] in
/-- The implanted map preserves the range of `π`. -/
theorem coverImplant_mem_range_iff (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ) {h : V → V}
    (hh : ∀ z, ∀ γ ∈ Γ, h (z + γ) = h z + γ) {x : M} :
    coverImplant π h x ∈ range π ↔ x ∈ range π := by
  constructor
  · intro hx
    by_contra hno
    rw [coverImplant_of_notMem h hno] at hx
    exact hno hx
  · rintro ⟨z, rfl⟩
    rw [coverImplant_apply hfib hh]
    exact mem_range_self _

omit [TopologicalSpace M] [NormedSpace ℝ V] in
/-- The implant of an injective equivariant map is injective. -/
theorem injective_coverImplant (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ) {h : V → V}
    (hh : ∀ z, ∀ γ ∈ Γ, h (z + γ) = h z + γ) (hinj : Injective h) :
    Injective (coverImplant π h) := by
  intro x y hxy
  by_cases hx : x ∈ range π
  · have hy : y ∈ range π := by
      rw [← coverImplant_mem_range_iff hfib hh, ← hxy, coverImplant_mem_range_iff hfib hh]
      exact hx
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨z', rfl⟩ := hy
    rw [coverImplant_apply hfib hh, coverImplant_apply hfib hh] at hxy
    have h1 : h z - h z' ∈ Γ := (hfib _ _).1 hxy
    have h2 : h (z' + (h z - h z')) = h z := by
      rw [hh z' _ h1]
      abel
    have h3 : z' + (h z - h z') = z := hinj h2
    refine (hfib _ _).2 ?_
    have h4 : z - z' = h z - h z' := sub_eq_of_eq_add' h3.symm
    rw [h4]
    exact h1
  · have hy : y ∉ range π := by
      rw [← coverImplant_mem_range_iff hfib hh, ← hxy, coverImplant_mem_range_iff hfib hh]
      exact hx
    rwa [coverImplant_of_notMem h hx, coverImplant_of_notMem h hy] at hxy

omit [TopologicalSpace M] [NormedSpace ℝ V] in
/-- Outside the image of a set `C` whose translates contain all the points moved by `h`, the
implanted map is the identity. -/
theorem coverImplant_of_notMem_image (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ) {h : V → V}
    (hh : ∀ z, ∀ γ ∈ Γ, h (z + γ) = h z + γ) {C : Set V}
    (hid : ∀ z, (∀ γ ∈ Γ, z + γ ∉ C) → h z = z) {x : M} (hx : x ∉ π '' C) :
    coverImplant π h x = x := by
  by_cases hxr : x ∈ range π
  · obtain ⟨z, rfl⟩ := hxr
    rw [coverImplant_apply hfib hh, hid z]
    intro γ hγ hC
    refine hx ⟨z + γ, hC, (hfib _ _).2 ?_⟩
    simpa using hγ
  · exact coverImplant_of_notMem h hxr

/-- Near a point `π z₀` the implanted map is the given map read through `π` and a local inverse
of `π`. -/
theorem coverImplant_eventuallyEq (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ)
    (hπ : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ π z) {h : V → V}
    (hh : ∀ z, ∀ γ ∈ Γ, h (z + γ) = h z + γ) (z₀ : V) :
    coverImplant π h =ᶠ[𝓝 (π z₀)] fun y => π (h ((hπ z₀).localInverse y)) := by
  filter_upwards [(hπ z₀).localInverse.open_source.mem_nhds (hπ z₀).localInverse_mem_source]
    with y hy
  have h1 : π ((hπ z₀).localInverse y) = y := (hπ z₀).localInverse_right_inv hy
  conv_lhs => rw [← h1]
  exact coverImplant_apply hfib hh _

variable [T2Space M]

/-- The implant of a smooth family of equivariant self-maps of the vector space, each the
identity outside the translates of the compact set `C`, is smooth in the parameter and the point
together. -/
theorem contMDiff_coverImplant (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ)
    (hπ : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ π z) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {h : P × V → V} (hs : ContDiff ℝ ∞ h)
    (hh : ∀ u z, ∀ γ ∈ Γ, h (u, z + γ) = h (u, z) + γ) {C : Set V} (hC : IsCompact C)
    (hid : ∀ u z, (∀ γ ∈ Γ, z + γ ∉ C) → h (u, z) = z) :
    ContMDiff (𝓘(ℝ, P).prod I) I ∞
      (fun p : P × M => coverImplant π (fun z => h (p.1, z)) p.2) := by
  have hCc : IsClosed (π '' C) :=
    (hC.image_of_continuousOn fun z _ =>
      (hπ z).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  intro p
  by_cases hp : p.2 ∈ range π
  · obtain ⟨z₀, hz₀⟩ := hp
    set σ := (hπ z₀).localInverse with hσ
    have hσz : σ (π z₀) = z₀ := (hπ z₀).localInverse_left_inv (hπ z₀).localInverse_mem_target
    have hg : ContMDiffAt I 𝓘(ℝ, V) ∞ σ p.2 := by
      rw [← hz₀]
      exact (hπ z₀).localInverse_contMDiffAt
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun r : P × M => σ r.2) p :=
      hg.comp p contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × V) ∞ (fun r : P × M => (r.1, σ r.2)) p :=
      contMDiffAt_fst.prodMk_space h1
    have h3 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun r : P × M => h (r.1, σ r.2)) p :=
      hs.contMDiff.contMDiffAt.comp p h2
    have h4 : ContMDiffAt (𝓘(ℝ, P).prod I) I ∞ (fun r : P × M => π (h (r.1, σ r.2))) p :=
      ContMDiffAt.comp p (hπ _).contMDiffAt h3
    refine h4.congr_of_eventuallyEq ?_
    have hmem : (univ : Set P) ×ˢ σ.source ∈ 𝓝 p := by
      refine (isOpen_univ.prod (hπ z₀).localInverse.open_source).mem_nhds ⟨mem_univ _, ?_⟩
      rw [← hz₀]
      exact (hπ z₀).localInverse_mem_source
    filter_upwards [hmem] with r hr
    have h5 : π (σ r.2) = r.2 := (hπ z₀).localInverse_right_inv hr.2
    conv_lhs => rw [← h5]
    exact coverImplant_apply hfib (hh r.1) _
  · have hp' : p.2 ∉ π '' C := fun ⟨z, _, hzp⟩ => hp ⟨z, hzp⟩
    have hmem : (univ : Set P) ×ˢ (π '' C)ᶜ ∈ 𝓝 p :=
      (isOpen_univ.prod hCc.isOpen_compl).mem_nhds ⟨mem_univ _, hp'⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r hr
    exact coverImplant_of_notMem_image hfib (hh r.1) (hid r.1) hr.2

/-- The implant of an equivariant map which is a local diffeomorphism at every point and the
identity outside the translates of the compact set `C` is a local diffeomorphism at every
point. -/
theorem isLocalDiffeomorphAt_coverImplant (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ)
    (hπ : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ π z) {h : V → V}
    (hh : ∀ z, ∀ γ ∈ Γ, h (z + γ) = h z + γ)
    (hl : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ h z) {C : Set V} (hC : IsCompact C)
    (hid : ∀ z, (∀ γ ∈ Γ, z + γ ∉ C) → h z = z) (x : M) :
    IsLocalDiffeomorphAt I I ∞ (coverImplant π h) x := by
  by_cases hx : x ∈ range π
  · obtain ⟨z, rfl⟩ := hx
    have h1 : IsLocalDiffeomorphAt I 𝓘(ℝ, V) ∞ (hπ z).localInverse (π z) :=
      (hπ z).localInverse_isLocalDiffeomorphAt
    have hz' : (hπ z).localInverse (π z) = z :=
      (hπ z).localInverse_left_inv (hπ z).localInverse_mem_target
    have h2 : IsLocalDiffeomorphAt I 𝓘(ℝ, V) ∞ (h ∘ (hπ z).localInverse) (π z) :=
      IsLocalDiffeomorphAt.comp 𝓘(ℝ, V) V h1 (g := h) (by rw [hz']; exact hl z)
    have h3 : IsLocalDiffeomorphAt I I ∞ (π ∘ (h ∘ (hπ z).localInverse)) (π z) :=
      IsLocalDiffeomorphAt.comp I M h2 (g := π) (hπ _)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
    exact (coverImplant_eventuallyEq hfib hπ hh z).symm
  · have hx' : x ∉ π '' C := fun ⟨z, _, hzx⟩ => hx ⟨z, hzx⟩
    have hCc : IsClosed (π '' C) :=
      (hC.image_of_continuousOn fun z _ =>
        (hπ z).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    have hid' : IsLocalDiffeomorphAt I I ∞ (id : M → M) x :=
      (Diffeomorph.refl I M ∞).isLocalDiffeomorph x
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hid' ?_
    filter_upwards [hCc.isOpen_compl.mem_nhds hx'] with y hy
    exact (coverImplant_of_notMem_image hfib hh hid hy).symm

/-- **Implanted diffeotopies along a covering.**  Let `π : V → M` be a local diffeomorphism with
values in the interior of `M` whose fibres are the cosets of `Γ`, and let `h (u, ·)` be a smooth
family of injective local diffeomorphisms of the vector space which commute with the
translations by `Γ`, are the identity outside the translates of a compact set, and start at the
identity.  Then the implanted maps form an interior diffeotopy of `M`. -/
theorem isInteriorDiffeotopy_coverImplant (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ)
    (hπ : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ π z) (hint : ∀ z, I.IsInteriorPoint (π z))
    {h : ℝ × V → V} (hs : ContDiff ℝ ∞ h)
    (hh : ∀ u z, ∀ γ ∈ Γ, h (u, z + γ) = h (u, z) + γ) {C : Set V} (hC : IsCompact C)
    (hid : ∀ u z, (∀ γ ∈ Γ, z + γ ∉ C) → h (u, z) = z) (h0 : ∀ z, h (0, z) = z)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective fun z => h (u, z))
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
      IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun z => h (u, z)) z) :
    IsInteriorDiffeotopy I fun u => coverImplant π fun z => h (u, z) := by
  refine ⟨contMDiff_coverImplant hfib hπ hs hh hC hid, ?_,
    fun u hu => injective_coverImplant hfib (hh u) (hinj u hu), fun u hu x => ?_,
    fun u hu x hx => ?_⟩
  · funext x
    by_cases hx : x ∈ range π
    · obtain ⟨z, rfl⟩ := hx
      show coverImplant π (fun z => h (0, z)) (π z) = π z
      rw [coverImplant_apply hfib (hh 0), h0]
    · exact coverImplant_of_notMem _ hx
  · exact ((isLocalDiffeomorphAt_coverImplant hfib hπ (hh u) (hl u hu) hC (hid u)
      x).mfderivToContinuousLinearEquiv (by simp)).injective
  · have hxr : x ∈ range π := by
      by_contra hxr
      exact hx (coverImplant_of_notMem _ hxr)
    obtain ⟨z, rfl⟩ := hxr
    refine ⟨hint z, ?_⟩
    rw [coverImplant_apply hfib (hh u)]
    exact hint _

end Skein.CoreComplement
