/-
The local sign of an injective continuous map between surfaces, read in planar charts.
-/
import Canon.Lemmas.Knot.PlanarPart
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarSignConstant

/-!
# Local signs in planar charts

A planar chart of a topological space is a homeomorphism between an open subset of the space and
an open subset of the plane `ℂ` (an `OpenPartialHomeomorph` into `ℂ`).  A continuous injective
map `f` between two spaces, read in a planar chart `Φ` of its domain and a planar chart `Ψ` of
its codomain, is an injective continuous map `Ψ ∘ f ∘ Φ.symm` of an open set of the plane, so it
has a local sign at each point (`Complex.localSign`).  This file records how that sign depends
on the two charts: a change of either chart multiplies it by the local sign of the change of
charts.

## Main definitions and results

* `Complex.localSign_eq_of_isPreconnected`: the local sign of an injective continuous map of an
  open set of the plane is constant on preconnected sets.
* `OpenPartialHomeomorph.planarDom Φ Ψ f`: the open set of the plane on which `f` is read in
  the charts `Φ` and `Ψ`.
* `OpenPartialHomeomorph.localSign_planarRead_codomain`,
  `OpenPartialHomeomorph.localSign_planarRead_domain`: the change of the chart of the codomain,
  and of the domain.
-/

open Set Topology

namespace Complex

/-- The local sign of an injective continuous map of an open set of the plane is constant on
every preconnected subset of that open set. -/
theorem localSign_eq_of_isPreconnected {g : ℂ → ℂ} {U S : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) (hS : IsPreconnected S) (hSU : S ⊆ U) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) : localSign g x = localSign g y := by
  refine hS.induction₂ (fun a b => localSign g a = localSign g b) (fun a ha => ?_)
    (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h => h.symm) hx hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_localSign_eq hU hc hi (hSU ha))]
    with b hb
  exact hb.symm

end Complex

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {Φ Φ' : OpenPartialHomeomorph X ℂ} {Ψ Ψ' : OpenPartialHomeomorph Y ℂ} {f : X → Y} {x : X}

/-- The set of the plane on which a map `f`, read in the planar charts `Φ` of its domain and
`Ψ` of its codomain, is defined. -/
def planarDom (Φ : OpenPartialHomeomorph X ℂ) (Ψ : OpenPartialHomeomorph Y ℂ) (f : X → Y) :
    Set ℂ :=
  Φ.target ∩ Φ.symm ⁻¹' (f ⁻¹' Ψ.source)

/-- The domain of a continuous map read in planar charts is open. -/
theorem isOpen_planarDom (hf : Continuous f) : IsOpen (planarDom Φ Ψ f) :=
  Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target (Ψ.open_source.preimage hf)

/-- A continuous map read in planar charts is continuous. -/
theorem continuousOn_planarRead (hf : Continuous f) :
    ContinuousOn (Ψ ∘ f ∘ Φ.symm) (planarDom Φ Ψ f) :=
  Ψ.continuousOn.comp (hf.comp_continuousOn (Φ.continuousOn_symm.mono inter_subset_left))
    fun _ hz => hz.2

/-- An injective map read in planar charts is injective. -/
theorem injOn_planarRead (hi : Function.Injective f) :
    InjOn (Ψ ∘ f ∘ Φ.symm) (planarDom Φ Ψ f) := by
  intro z₁ hz₁ z₂ hz₂ h
  exact Φ.symm.injOn hz₁.1 hz₂.1 (hi (Ψ.injOn hz₁.2 hz₂.2 h))

/-- The coordinates of a point lie in the domain of the map read in planar charts. -/
theorem mem_planarDom (hx : x ∈ Φ.source) (hfx : f x ∈ Ψ.source) : Φ x ∈ planarDom Φ Ψ f :=
  ⟨Φ.map_source hx, by show f (Φ.symm (Φ x)) ∈ Ψ.source; rwa [Φ.left_inv hx]⟩

/-- **Change of the chart of the codomain.**  The local sign of an injective continuous map read
in planar charts is multiplied by the local sign of the change of charts when the chart of the
codomain is changed. -/
theorem localSign_planarRead_codomain (hf : Continuous f) (hi : Function.Injective f)
    (hx : x ∈ Φ.source) (hfx : f x ∈ Ψ.source) (hfx' : f x ∈ Ψ'.source) :
    Complex.localSign (Ψ' ∘ f ∘ Φ.symm) (Φ x) =
      Complex.localSign (Ψ' ∘ Ψ.symm) (Ψ (f x)) * Complex.localSign (Ψ ∘ f ∘ Φ.symm) (Φ x) := by
  have hev : (Ψ' ∘ f ∘ Φ.symm) =ᶠ[𝓝 (Φ x)] (Ψ' ∘ Ψ.symm) ∘ (Ψ ∘ f ∘ Φ.symm) := by
    filter_upwards [(isOpen_planarDom (Ψ := Ψ) hf).mem_nhds (mem_planarDom hx hfx)] with z hz
    show Ψ' (f (Φ.symm z)) = Ψ' (Ψ.symm (Ψ (f (Φ.symm z))))
    rw [Ψ.left_inv hz.2]
  have hval : (Ψ ∘ f ∘ Φ.symm) (Φ x) = Ψ (f x) := by
    show Ψ (f (Φ.symm (Φ x))) = Ψ (f x)
    rw [Φ.left_inv hx]
  have hT : ContinuousOn (Ψ' ∘ Ψ.symm) (Ψ.symm.trans Ψ').source := (Ψ.symm.trans Ψ').continuousOn
  have hTi : InjOn (Ψ' ∘ Ψ.symm) (Ψ.symm.trans Ψ').source := (Ψ.symm.trans Ψ').injOn
  have hmem : Ψ (f x) ∈ (Ψ.symm.trans Ψ').source :=
    ⟨Ψ.map_source hfx, by show Ψ.symm (Ψ (f x)) ∈ Ψ'.source; rwa [Ψ.left_inv hfx]⟩
  rw [Complex.localSign_congr hev, Complex.localSign_comp (g := Ψ ∘ f ∘ Φ.symm)
    (k := Ψ' ∘ Ψ.symm) (isOpen_planarDom hf) (continuousOn_planarRead hf) (injOn_planarRead hi)
    (Ψ.symm.trans Ψ').open_source hT hTi (mem_planarDom hx hfx) (by rw [hval]; exact hmem),
    hval]

/-- **Change of the chart of the domain.**  The local sign of an injective continuous map read
in planar charts is multiplied by the local sign of the change of charts when the chart of the
domain is changed. -/
theorem localSign_planarRead_domain (hf : Continuous f) (hi : Function.Injective f)
    (hx : x ∈ Φ.source) (hx' : x ∈ Φ'.source) (hfx : f x ∈ Ψ.source) :
    Complex.localSign (Ψ ∘ f ∘ Φ'.symm) (Φ' x) =
      Complex.localSign (Ψ ∘ f ∘ Φ.symm) (Φ x) * Complex.localSign (Φ ∘ Φ'.symm) (Φ' x) := by
  have hmem : Φ' x ∈ (Φ'.symm.trans Φ).source :=
    ⟨Φ'.map_source hx', by show Φ'.symm (Φ' x) ∈ Φ.source; rwa [Φ'.left_inv hx']⟩
  have hev : (Ψ ∘ f ∘ Φ'.symm) =ᶠ[𝓝 (Φ' x)] (Ψ ∘ f ∘ Φ.symm) ∘ (Φ ∘ Φ'.symm) := by
    filter_upwards [(Φ'.symm.trans Φ).open_source.mem_nhds hmem] with z hz
    have hz2 : Φ'.symm z ∈ Φ.source := hz.2
    show Ψ (f (Φ'.symm z)) = Ψ (f (Φ.symm (Φ (Φ'.symm z))))
    rw [Φ.left_inv hz2]
  have hval : (Φ ∘ Φ'.symm) (Φ' x) = Φ x := by
    show Φ (Φ'.symm (Φ' x)) = Φ x
    rw [Φ'.left_inv hx']
  have hT : ContinuousOn (Φ ∘ Φ'.symm) (Φ'.symm.trans Φ).source := (Φ'.symm.trans Φ).continuousOn
  have hTi : InjOn (Φ ∘ Φ'.symm) (Φ'.symm.trans Φ).source := (Φ'.symm.trans Φ).injOn
  rw [Complex.localSign_congr hev, Complex.localSign_comp (g := Φ ∘ Φ'.symm)
    (k := Ψ ∘ f ∘ Φ.symm) (Φ'.symm.trans Φ).open_source hT hTi (isOpen_planarDom (Ψ := Ψ) hf)
    (continuousOn_planarRead hf) (injOn_planarRead hi) hmem
    (by rw [hval]; exact mem_planarDom hx hfx), hval]

end OpenPartialHomeomorph
