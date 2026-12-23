import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RegularExclusion
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cohomology in one degree and a map with acyclic kernel

A chain map with acyclic kernel that maps the chains of one degree and those of the preceding one
onto the corresponding chains induces a bijection on cohomology in that degree, as soon as
homogeneous elements of the kernel have homogeneous preimages there.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The cycles in `P₀` modulo the boundaries of `P₁`. -/
abbrev PartHomology (d : V →ₗ[k] V) (P₀ P₁ : Submodule k V) : Type _ :=
  ↥(P₀ ⊓ LinearMap.ker d) ⧸ (P₁.map d).comap (P₀ ⊓ LinearMap.ker d).subtype

/-- The conditions under which `Φ` induces a bijection from the cohomology of `P₀, P₁` to that of
`Q₀, Q₁`: it is a chain map with acyclic kernel and maps the parts onto the parts, and a boundary
in `P₀` or of `P₀` from the kernel is one from the kernel in the right part. -/
structure IsPartExclusion (d : V →ₗ[k] V) (e : W →ₗ[k] W) (Φ : V →ₗ[k] W) (P₀ P₁ : Submodule k V)
    (Q₀ Q₁ : Submodule k W) : Prop where
  d_d : ∀ v, d (d v) = 0
  comm : ∀ v, Φ (d v) = e (Φ v)
  acyclic : HasAcyclicKernel d Φ
  map_part : P₀.map Φ = Q₀
  map_prev : P₁.map Φ = Q₁
  d_prev : ∀ v ∈ P₁, d v ∈ P₀
  lift_prev : ∀ u, Φ u = 0 → d u ∈ P₀ → ∃ u' ∈ P₁, Φ u' = 0 ∧ d u' = d u
  lift_part : ∀ u, Φ u = 0 → d u ∈ P₀.map d → ∃ u' ∈ P₀, Φ u' = 0 ∧ d u' = d u

variable {d : V →ₗ[k] V} {e : W →ₗ[k] W} {Φ : V →ₗ[k] W} {P₀ P₁ : Submodule k V}
  {Q₀ Q₁ : Submodule k W}

lemma IsPartExclusion.mapsTo (h : IsPartExclusion d e Φ P₀ P₁ Q₀ Q₁) {x : V}
    (hx : x ∈ P₀ ⊓ LinearMap.ker d) : Φ x ∈ Q₀ ⊓ LinearMap.ker e :=
  ⟨h.map_part ▸ Submodule.mem_map_of_mem hx.1,
    (h.comm x).symm.trans (by rw [(hx.2 : d x = 0), map_zero])⟩

/-- The map that the exclusion induces on cohomology. -/
def IsPartExclusion.homologyMap (h : IsPartExclusion d e Φ P₀ P₁ Q₀ Q₁) :
    PartHomology d P₀ P₁ →ₗ[k] PartHomology e Q₀ Q₁ :=
  Submodule.mapQ _ _ (Φ.restrict fun _ hx => h.mapsTo hx) fun _ ⟨y, hy, hyx⟩ =>
    ⟨Φ y, h.map_prev ▸ Submodule.mem_map_of_mem hy,
      (h.comm y).symm.trans (congrArg Φ hyx)⟩

lemma IsPartExclusion.homologyMap_bijective (h : IsPartExclusion d e Φ P₀ P₁ Q₀ Q₁) :
    Function.Bijective h.homologyMap := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨⟨x, hx₀, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
    obtain ⟨z, hz, rfl⟩ : y ∈ P₁.map Φ := h.map_prev.symm ▸ hy
    obtain ⟨u, hu, hux⟩ := h.acyclic (x - d z) (by rw [map_sub, (hx : d x = 0), h.d_d, sub_zero])
      (by rw [map_sub, h.comm, hyx]; exact sub_self _)
    obtain ⟨u', hu', -, hu''⟩ := h.lift_prev u hu (hux ▸ sub_mem hx₀ (h.d_prev z hz))
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨z + u', add_mem hz hu', ?_⟩
    rw [map_add, hu'', hux, add_sub_cancel]
    rfl
  · intro z
    obtain ⟨⟨y, hy₀, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨x, hx, rfl⟩ : y ∈ P₀.map Φ := h.map_part.symm ▸ hy₀
    obtain ⟨u, hu, hux⟩ := h.acyclic (d x) (h.d_d x) (by rw [h.comm]; exact hy)
    obtain ⟨u', hu', hΦu, hdu⟩ := h.lift_part u hu (hux ▸ Submodule.mem_map_of_mem hx)
    refine ⟨Submodule.Quotient.mk ⟨x - u', sub_mem hx hu', ?_⟩, ?_⟩
    · show d (x - u') = 0
      rw [map_sub, hdu, hux, sub_self]
    · exact congrArg Submodule.Quotient.mk (Subtype.ext (show Φ (x - u') = Φ x by
        rw [map_sub, hΦu, sub_zero]))

/-- The bijection that the exclusion induces on cohomology. -/
def IsPartExclusion.homologyEquiv (h : IsPartExclusion d e Φ P₀ P₁ Q₀ Q₁) :
    PartHomology d P₀ P₁ ≃ₗ[k] PartHomology e Q₀ Q₁ :=
  LinearEquiv.ofBijective h.homologyMap h.homologyMap_bijective

/-- The value of the bijection on the class of a cycle. -/
theorem IsPartExclusion.homologyEquiv_mk (h : IsPartExclusion d e Φ P₀ P₁ Q₀ Q₁)
    (x : ↥(P₀ ⊓ LinearMap.ker d)) :
    h.homologyEquiv (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨Φ x, h.mapsTo x.2⟩ :=
  rfl

/-- The conditions hold if projections to the parts commute with the two differentials and with
a surjective chain map with acyclic kernel. -/
theorem isPartExclusion_of_projection {π₀ π₁ π₂ : V →ₗ[k] V} {π₀' π₁' : W →ₗ[k] W}
    (hd : ∀ v, d (d v) = 0) (hcomm : ∀ v, Φ (d v) = e (Φ v)) (hacyc : HasAcyclicKernel d Φ)
    (hΦ : Function.Surjective Φ)
    (h₀ : ∀ v, π₀ v ∈ P₀) (h₀f : ∀ v ∈ P₀, π₀ v = v) (h₀' : ∀ v, Φ (π₀ v) = π₀' (Φ v))
    (h₁ : ∀ v, π₁ v ∈ P₁) (h₁f : ∀ v ∈ P₁, π₁ v = v) (h₁' : ∀ v, Φ (π₁ v) = π₁' (Φ v))
    (hm₀ : ∀ y, π₀' y ∈ Q₀) (hf₀ : ∀ y ∈ Q₀, π₀' y = y)
    (hm₁ : ∀ y, π₁' y ∈ Q₁) (hf₁ : ∀ y ∈ Q₁, π₁' y = y)
    (hd₁ : ∀ v, d (π₁ v) = π₀ (d v)) (hd₀ : ∀ v, d (π₀ v) = π₂ (d v))
    (h₂f : ∀ v ∈ P₀, π₂ (d v) = d v) :
    IsPartExclusion d e Φ P₀ P₁ Q₀ Q₁ where
  d_d := hd
  comm := hcomm
  acyclic := hacyc
  map_part := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [← h₀f x hx, h₀']
      exact hm₀ _
    · obtain ⟨x, rfl⟩ := hΦ y
      exact ⟨π₀ x, h₀ x, by rw [h₀', hf₀ _ hy]⟩
  map_prev := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [← h₁f x hx, h₁']
      exact hm₁ _
    · obtain ⟨x, rfl⟩ := hΦ y
      exact ⟨π₁ x, h₁ x, by rw [h₁', hf₁ _ hy]⟩
  d_prev v hv := by
    rw [← h₁f v hv, hd₁]
    exact h₀ _
  lift_prev u hu hdu :=
    ⟨π₁ u, h₁ u, by rw [h₁', hu, map_zero], by rw [hd₁, h₀f _ hdu]⟩
  lift_part u hu hdu := by
    refine ⟨π₀ u, h₀ u, by rw [h₀', hu, map_zero], ?_⟩
    obtain ⟨x, hx, hxu⟩ := hdu
    rw [hd₀, ← hxu, h₂f x hx]

end Canon.LinkHomology.KhovanovRozansky
