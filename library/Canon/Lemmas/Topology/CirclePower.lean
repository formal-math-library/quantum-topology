/-
Power maps of the circle: parallel fibres and roots of maps to the circle.
-/
import Canon.Lemmas.Topology.CirclePower.Core
import Canon.Lemmas.Surface.PuncturedDisc
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.CircleFibre
import Canon.Lemmas.Topology.CirclePower.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Power maps of the circle and multiples of a class

Facts in Mathlib's terms about a continuous map `f` from a space `N` to the unit circle and the
power maps `z ↦ z ^ n` of the circle.  They give the two halves of the rule that a fibre of a
map in the class `n φ` is `n` parallel fibres of a map in the class `φ`.

## Local trivialisations and coverings

* `Bundle.Trivialization.exists_of_homeomorph_preimage`: a homeomorphism `f⁻¹(U) ≃ U × F` over
  an open set `U` is a local trivialisation.
* `Bundle.Trivialization.exists_comp`: composition of local trivialisations.
* `IsCoveringMap.exists_homeomorph_preimage_of_comp`: if `p ∘ g` is a product over an open set,
  for a covering map `p`, then `g` is a product near every point over that set.

## The circle

* `Circle.moebius`: the Möbius transformations of the unit disc, as homeomorphisms of the
  circle; `Circle.moebius_ne_neg`: they never send a point to its antipode, so they are
  homotopic to the identity; `Circle.exists_homeomorph_expanding`: one of them sends the
  complement of a given small arc around `u` into a given small arc around `-u`.
* `Circle.norm_pow_sub_pow_le`, `Circle.lt_norm_add_of_norm_pow_add_lt`: roots of nearby
  points.
* `Circle.card_zpow_preimage`: every point of the circle has exactly `n` roots of order `n`.
* `Circle.isCoveringMap_zpow_natCast`: the power map is a covering map.
* `Circle.exists_trivialization_zpow_comp`: **parallel fibres.** If a fibre `S` of `f` has a
  product neighbourhood, some map in the class of `f ^ n` has a fibre with a product
  neighbourhood that is a product of `S` and a set of `n` points.
* `Circle.exists_zpow_eq_of_fundamentalGroupEquiv_map`: **roots of maps.** A map whose winding
  numbers are all divisible by `n` is an `n`-th power;
  `Circle.exists_zpow_eq_and_homeomorph`: the fibres of the root have product neighbourhoods as
  soon as a fibre of the map has one.
-/

open Real Bundle Topology

open scoped ComplexConjugate

namespace Bundle.Trivialization

variable {Z B F : Type*} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F]
  {proj : Z → B}

/-- A homeomorphism from the preimage of an open set `U` onto `U × F` whose first component is
the projection is a local trivialisation with base set `U`. -/
theorem exists_of_homeomorph_preimage [Nonempty F] {U : Set B} (hU : IsOpen U) {b : B}
    (hb : b ∈ U) (hproj : Continuous proj) (h : ↥(proj ⁻¹' U) ≃ₜ ↥U × F)
    (hh : ∀ x, ((h x).1 : B) = proj x) : ∃ e : Trivialization F proj, e.baseSet = U := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty F›
  have hmk : ∀ (x : Z) (hx : proj x ∈ U), h ⟨x, hx⟩ = (⟨proj x, hx⟩, (h ⟨x, hx⟩).2) :=
    fun x hx => Prod.ext (Subtype.ext (hh ⟨x, hx⟩)) rfl
  have hsymm : ∀ (u : B) (hu : u ∈ U) (y : F), proj (h.symm (⟨u, hu⟩, y) : Z) = u := by
    intro u hu y
    have h1 := hh (h.symm (⟨u, hu⟩, y))
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1.symm
  refine ⟨
    { toFun := fun x => if hx : proj x ∈ U then (proj x, (h ⟨x, hx⟩).2) else (proj x, y₀)
      invFun := fun y => if hy : y.1 ∈ U then (h.symm (⟨y.1, hy⟩, y.2) : Z)
        else (h.symm (⟨b, hb⟩, y₀) : Z)
      source := proj ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun x hx => by
        have hx' : proj x ∈ U := hx
        simp only [dif_pos hx']
        exact ⟨hx', Set.mem_univ _⟩
      map_target' := fun y hy => by
        have hy' : y.1 ∈ U := hy.1
        simp only [dif_pos hy']
        show proj _ ∈ U
        rw [hsymm]
        exact hy'
      left_inv' := fun x hx => by
        have hx' : proj x ∈ U := hx
        simp only [dif_pos hx']
        have h1 : h.symm (⟨proj x, hx'⟩, (h ⟨x, hx'⟩).2) = ⟨x, hx'⟩ := by
          rw [← hmk x hx', Homeomorph.symm_apply_apply]
        rw [h1]
      right_inv' := fun y hy => by
        have hy' : y.1 ∈ U := hy.1
        simp only [dif_pos hy']
        have h2 : proj (h.symm (⟨y.1, hy'⟩, y.2) : Z) ∈ U := by
          rw [hsymm]
          exact hy'
        rw [dif_pos h2]
        refine Prod.ext (hsymm _ _ _) ?_
        show (h ⟨(h.symm (⟨y.1, hy'⟩, y.2) : Z), h2⟩).2 = y.2
        rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      open_source := hU.preimage hproj
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : (proj ⁻¹' U).domRestrict
            (fun x => if hx : proj x ∈ U then (proj x, (h ⟨x, hx⟩).2) else (proj x, y₀)) =
            fun x : ↥(proj ⁻¹' U) => (proj x, (h x).2) := by
          funext x
          have hx' : proj x ∈ U := x.2
          simp only [Set.domRestrict_apply, dif_pos hx']
        rw [h1]
        exact (hproj.comp continuous_subtype_val).prodMk (continuous_snd.comp h.continuous)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : (U ×ˢ (Set.univ : Set F)).domRestrict
            (fun y : B × F => if hy : y.1 ∈ U then (h.symm (⟨y.1, hy⟩, y.2) : Z)
              else (h.symm (⟨b, hb⟩, y₀) : Z)) =
            fun y : ↥(U ×ˢ (Set.univ : Set F)) =>
              (h.symm (⟨(y : B × F).1, (Set.mem_prod.1 y.2).1⟩, (y : B × F).2) : Z) := by
          funext y
          have hy' : (y : B × F).1 ∈ U := (Set.mem_prod.1 y.2).1
          simp only [Set.domRestrict_apply, dif_pos hy']
        rw [h1]
        exact continuous_subtype_val.comp (h.symm.continuous.comp
          ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
            (continuous_snd.comp continuous_subtype_val)))
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x hx => by
        show (if hx : proj x ∈ U then (proj x, (h ⟨x, hx⟩).2) else (proj x, y₀)).1 = proj x
        split_ifs <;> rfl }, rfl⟩

/-- **Composition of local trivialisations.** If `g : Z → E` is trivial over `W` with fibre
`F₂`, the map `pr : E → B` is trivial over `V` with fibre `F₁`, and `pr⁻¹(V) ⊆ W`, then `pr ∘ g`
is trivial over `V` with fibre `F₁ × F₂`. -/
theorem exists_comp {E F₁ F₂ : Type*} [TopologicalSpace E] [TopologicalSpace F₁]
    [TopologicalSpace F₂] {pr : E → B} {g : Z → E} (hpr : Continuous pr) (hg : Continuous g)
    (e₁ : Trivialization F₁ pr) (e₂ : Trivialization F₂ g)
    (hsub : pr ⁻¹' e₁.baseSet ⊆ e₂.baseSet) :
    ∃ e : Trivialization (F₁ × F₂) (pr ∘ g), e.baseSet = e₁.baseSet := by
  have hsrc₁ : ∀ x : Z, pr (g x) ∈ e₁.baseSet → g x ∈ e₁.source := fun x hx =>
    e₁.mem_source.2 hx
  have hsrc₂ : ∀ x : Z, pr (g x) ∈ e₁.baseSet → x ∈ e₂.source := fun x hx =>
    e₂.mem_source.2 (hsub hx)
  have htgt₁ : ∀ y : B × F₁ × F₂, y.1 ∈ e₁.baseSet → (y.1, y.2.1) ∈ e₁.target := fun y hy =>
    e₁.mem_target.2 hy
  have hmid : ∀ y : B × F₁ × F₂, y.1 ∈ e₁.baseSet →
      pr (e₁.toOpenPartialHomeomorph.symm (y.1, y.2.1)) = y.1 := fun y hy =>
    e₁.proj_symm_apply (htgt₁ y hy)
  have htgt₂ : ∀ y : B × F₁ × F₂, y.1 ∈ e₁.baseSet →
      (e₁.toOpenPartialHomeomorph.symm (y.1, y.2.1), y.2.2) ∈ e₂.target := fun y hy =>
    e₂.mem_target.2 (hsub (by
      show pr _ ∈ e₁.baseSet
      rw [hmid y hy]
      exact hy))
  have hg₂ : ∀ y : B × F₁ × F₂, y.1 ∈ e₁.baseSet →
      g (e₂.toOpenPartialHomeomorph.symm
        (e₁.toOpenPartialHomeomorph.symm (y.1, y.2.1), y.2.2)) =
        e₁.toOpenPartialHomeomorph.symm (y.1, y.2.1) := fun y hy =>
    e₂.proj_symm_apply (htgt₂ y hy)
  refine ⟨
    { toFun := fun x => (pr (g x), ((e₁ (g x)).2, (e₂ x).2))
      invFun := fun y => e₂.toOpenPartialHomeomorph.symm
        (e₁.toOpenPartialHomeomorph.symm (y.1, y.2.1), y.2.2)
      source := (pr ∘ g) ⁻¹' e₁.baseSet
      target := e₁.baseSet ×ˢ Set.univ
      map_source' := fun x hx => ⟨hx, Set.mem_univ _⟩
      map_target' := fun y hy => by
        show pr (g _) ∈ e₁.baseSet
        rw [hg₂ y hy.1, hmid y hy.1]
        exact hy.1
      left_inv' := fun x hx => by
        have h1 : (pr (g x), (e₁ (g x)).2) = e₁ (g x) :=
          Prod.ext (e₁.coe_fst (hsrc₁ x hx)).symm rfl
        have h2 : (g x, (e₂ x).2) = e₂ x := Prod.ext (e₂.coe_fst (hsrc₂ x hx)).symm rfl
        show e₂.toOpenPartialHomeomorph.symm
          (e₁.toOpenPartialHomeomorph.symm (pr (g x), (e₁ (g x)).2), (e₂ x).2) = x
        have h3 : e₁.toOpenPartialHomeomorph.symm (e₁ (g x)) = g x :=
          e₁.toOpenPartialHomeomorph.left_inv (hsrc₁ x hx)
        rw [h1, h3, h2]
        exact e₂.toOpenPartialHomeomorph.left_inv (hsrc₂ x hx)
      right_inv' := fun y hy => by
        have h1 := hg₂ y hy.1
        have h2 := hmid y hy.1
        have h3 : e₁ (e₁.toOpenPartialHomeomorph.symm (y.1, y.2.1)) = (y.1, y.2.1) :=
          e₁.apply_symm_apply (htgt₁ y hy.1)
        have h4 : e₂ (e₂.toOpenPartialHomeomorph.symm
            (e₁.toOpenPartialHomeomorph.symm (y.1, y.2.1), y.2.2)) =
            (e₁.toOpenPartialHomeomorph.symm (y.1, y.2.1), y.2.2) :=
          e₂.apply_symm_apply (htgt₂ y hy.1)
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show pr (g _) = y.1
          rw [h1, h2]
        · show (e₁ (g _)).2 = y.2.1
          rw [h1, h3]
        · show (e₂ _).2 = y.2.2
          rw [h4]
      open_source := e₁.open_baseSet.preimage (hpr.comp hg)
      open_target := e₁.open_baseSet.prod isOpen_univ
      continuousOn_toFun := by
        refine (hpr.comp hg).continuousOn.prodMk (ContinuousOn.prodMk ?_ ?_)
        · have h1 : ContinuousOn (fun x => e₁ (g x)) ((pr ∘ g) ⁻¹' e₁.baseSet) :=
            e₁.toOpenPartialHomeomorph.continuousOn.comp hg.continuousOn
              fun x hx => hsrc₁ x hx
          exact continuous_snd.comp_continuousOn h1
        · have h2 : ContinuousOn (fun x => e₂ x) ((pr ∘ g) ⁻¹' e₁.baseSet) :=
            e₂.toOpenPartialHomeomorph.continuousOn.mono fun x hx => hsrc₂ x hx
          exact continuous_snd.comp_continuousOn h2
      continuousOn_invFun := by
        refine e₂.toOpenPartialHomeomorph.continuousOn_symm.comp ?_ fun y hy => htgt₂ y hy.1
        refine ContinuousOn.prodMk ?_ (continuous_snd.comp continuous_snd).continuousOn
        exact e₁.toOpenPartialHomeomorph.continuousOn_symm.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun y hy => htgt₁ y hy.1
      baseSet := e₁.baseSet
      open_baseSet := e₁.open_baseSet
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x _ => rfl }, rfl⟩

end Bundle.Trivialization

/-- **Local product structures descend through coverings.** Let `p : E → B` be a covering map
of a locally connected space and `g : Z → E` a continuous map such that `p ∘ g` is a product
over the open set `U` of `B`: a homeomorphism from the preimage of `U` onto `U × F` has `p ∘ g`
as its first component.  Then `g` is a product near every point `ζ` of `E` over `U`: for an
open set `V` containing `ζ` a homeomorphism from `g⁻¹(V)` onto `V × g⁻¹(ζ)` has `g` as its
first component. -/
theorem IsCoveringMap.exists_homeomorph_preimage_of_comp {Z E B F : Type*} [TopologicalSpace Z]
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F] [LocallyConnectedSpace B]
    {p : E → B} (hp : IsCoveringMap p) {g : Z → E} (hg : Continuous g) {U : Set B}
    (hU : IsOpen U) (h : ↥((p ∘ g) ⁻¹' U) ≃ₜ ↥U × F) (hh : ∀ x, ((h x).1 : B) = p (g x))
    (ζ : E) (hζ : p ζ ∈ U) :
    ∃ (V : Set E) (h' : ↥(g ⁻¹' V) ≃ₜ ↥V × ↥(g ⁻¹' {ζ})),
      IsOpen V ∧ ζ ∈ V ∧ ∀ x, ((h' x).1 : E) = g x := by
  obtain ⟨e, heζ, hpe⟩ := hp.isLocalHomeomorph ζ
  have hpe' : ∀ v, p v = e v := fun v => congrFun hpe v
  have hbW : p ζ ∈ e.target ∩ U := ⟨by rw [hpe']; exact e.map_source heζ, hζ⟩
  -- a connected open neighbourhood `T` of `p ζ` over which `p` has the section `e.symm`
  obtain ⟨T, hTopen, hbT, hTW, hconn⟩ : ∃ T : Set B, IsOpen T ∧ p ζ ∈ T ∧ T ⊆ e.target ∩ U ∧
      PreconnectedSpace ↥T :=
    ⟨connectedComponentIn (e.target ∩ U) (p ζ), (e.open_target.inter hU).connectedComponentIn,
      mem_connectedComponentIn hbW, connectedComponentIn_subset _ _,
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn⟩
  -- the sheet `V = e.source ∩ p⁻¹(T)` over `T`
  have hVopen : IsOpen (e.source ∩ p ⁻¹' T) :=
    e.open_source.inter (hTopen.preimage hp.continuous)
  have hr : ∀ t ∈ T, p (e.symm t) = t := fun t ht => by
    rw [hpe']
    exact e.right_inv (hTW ht).1
  have hrV : ∀ t ∈ T,
      e.symm t ∈ e.source ∩ p ⁻¹' T := fun t ht =>
    ⟨e.map_target (hTW ht).1, by
      rw [Set.mem_preimage, hr t ht]
      exact ht⟩
  have hVr : ∀ v ∈ e.source ∩ p ⁻¹' T,
      e.symm (p v) = v := fun v hv => by
    rw [hpe']
    exact e.left_inv hv.1
  have hrζ : e.symm (p ζ) = ζ := by
    rw [hpe']
    exact e.left_inv heζ
  have hsymm : ∀ (t : B) (ht : t ∈ U) (y : F), p (g (h.symm (⟨t, ht⟩, y) : Z)) = t := by
    intro t ht y
    have h1 := hh (h.symm (⟨t, ht⟩, y))
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1.symm
  -- a point of the product lies over the sheet `V` as soon as its fibre coordinate does
  have key : ∀ (y : F) (t : B) (ht : t ∈ T),
      g (h.symm (⟨t, (hTW ht).2⟩, y) : Z) ∈
        e.source ∩ p ⁻¹' T ↔
      g (h.symm (⟨p ζ, hζ⟩, y) : Z) = ζ := by
    intro y t ht
    have hG₁ : Continuous fun t : ↥(T) =>
        g (h.symm (⟨(t : B), (hTW t.2).2⟩, y) : Z) :=
      hg.comp (continuous_subtype_val.comp (h.symm.continuous.comp
        ((Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const)))
    have hG₂ : Continuous fun t : ↥(T) =>
        e.symm (t : B) :=
      e.continuousOn_symm.comp_continuous continuous_subtype_val fun t => (hTW t.2).1
    have hcomp : (p ∘ fun t : ↥(T) =>
        g (h.symm (⟨(t : B), (hTW t.2).2⟩, y) : Z)) =
        p ∘ fun t : ↥(T) => e.symm (t : B) := by
      funext t
      show p (g _) = p (e.symm (t : B))
      rw [hsymm, hr _ t.2]
    constructor
    · intro hV
      have h1 : g (h.symm (⟨t, (hTW ht).2⟩, y) : Z) = e.symm t := by
        rw [← hVr _ hV, hsymm]
      have h2 := hp.eq_of_comp_eq hG₁ hG₂ hcomp ⟨t, ht⟩ h1
      exact (congrFun h2 ⟨p ζ, hbT⟩).trans hrζ
    · intro hb
      have h2 := hp.eq_of_comp_eq hG₁ hG₂ hcomp ⟨p ζ, hbT⟩ (hb.trans hrζ.symm)
      have h3 : g (h.symm (⟨t, (hTW ht).2⟩, y) : Z) = e.symm t := congrFun h2 ⟨t, ht⟩
      rw [h3]
      exact hrV t ht
  have hxU : ∀ x : Z, g x ∈ e.source ∩ p ⁻¹' T →
      p (g x) ∈ U := fun x hx => (hTW hx.2).2
  have hsU : ∀ s : Z, g s = ζ → p (g s) ∈ U := fun s hs => by
    rw [hs]
    exact hζ
  have hmk : ∀ (x : Z) (hx : p (g x) ∈ U), h ⟨x, hx⟩ = (⟨p (g x), hx⟩, (h ⟨x, hx⟩).2) :=
    fun x hx => Prod.ext (Subtype.ext (hh ⟨x, hx⟩)) rfl
  have hback : ∀ (x : Z) (hx : p (g x) ∈ U),
      h.symm (⟨p (g x), hx⟩, (h ⟨x, hx⟩).2) = ⟨x, hx⟩ := fun x hx => by
    rw [← hmk x hx, Homeomorph.symm_apply_apply]
  have hfwd : ∀ (x : Z) (hx : g x ∈ e.source ∩ p ⁻¹' T),
      g (h.symm (⟨p ζ, hζ⟩, (h ⟨x, hxU x hx⟩).2) : Z) = ζ := by
    intro x hx
    refine (key _ (p (g x)) hx.2).1 ?_
    rw [hback x (hxU x hx)]
    exact hx
  have hfix : ∀ (s : Z) (hs : g s = ζ),
      h.symm (⟨p ζ, hζ⟩, (h ⟨s, hsU s hs⟩).2) = ⟨s, hsU s hs⟩ := by
    intro s hs
    rw [Homeomorph.symm_apply_eq, hmk s (hsU s hs)]
    exact Prod.ext (Subtype.ext (show p ζ = p (g s) by rw [hs])) rfl
  have hbwd : ∀ (v : E) (hv : v ∈ e.source ∩ p ⁻¹' T)
      (s : Z) (hs : g s = ζ),
      g (h.symm (⟨p v, (hTW hv.2).2⟩, (h ⟨s, hsU s hs⟩).2) : Z) ∈
        e.source ∩ p ⁻¹' T := by
    intro v hv s hs
    refine (key _ (p v) hv.2).2 ?_
    rw [hfix s hs]
    exact hs
  refine ⟨e.source ∩ p ⁻¹' T,
    { toFun := fun x => (⟨g x, x.2⟩,
        ⟨(h.symm (⟨p ζ, hζ⟩, (h ⟨x, hxU x x.2⟩).2) : Z), hfwd x x.2⟩)
      invFun := fun y => ⟨(h.symm (⟨p y.1, (hTW y.1.2.2).2⟩,
        (h ⟨y.2, hsU y.2 y.2.2⟩).2) : Z), hbwd y.1 y.1.2 y.2 y.2.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        show (h.symm (⟨p (g x), _⟩, (h ⟨(h.symm (⟨p ζ, hζ⟩, (h ⟨x, hxU x x.2⟩).2) : Z), _⟩).2) : Z)
          = x
        rw [Subtype.coe_eta, Homeomorph.apply_symm_apply, hback x (hxU x x.2)]
      right_inv := fun y => by
        have h1 : g (h.symm (⟨p y.1, (hTW y.1.2.2).2⟩, (h ⟨y.2, hsU y.2 y.2.2⟩).2) : Z) =
            y.1 :=
          (hVr _ (hbwd y.1 y.1.2 y.2 y.2.2)).symm.trans
            ((congrArg e.symm (hsymm _ _ _)).trans (hVr y.1 y.1.2))
        refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
        show (h.symm (⟨p ζ, hζ⟩, (h ⟨(h.symm (⟨p y.1, (hTW y.1.2.2).2⟩,
          (h ⟨y.2, hsU y.2 y.2.2⟩).2) : Z), _⟩).2) : Z) = y.2
        rw [Subtype.coe_eta, Homeomorph.apply_symm_apply, hfix y.2 y.2.2]
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk (hg.comp continuous_subtype_val) _)
          (Continuous.subtype_mk ?_ _)
        exact continuous_subtype_val.comp (h.symm.continuous.comp (continuous_const.prodMk
          (continuous_snd.comp (h.continuous.comp
            (Continuous.subtype_mk continuous_subtype_val _)))))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (h.symm.continuous.comp
          ((Continuous.subtype_mk (hp.continuous.comp
            (continuous_subtype_val.comp continuous_fst)) _).prodMk
          (continuous_snd.comp (h.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))))) },
    hVopen, ⟨heζ, hbT⟩, fun x => rfl⟩

namespace Circle

/-- On the unit circle `1 - conj a * z` and `z - a` have the same norm. -/
theorem norm_one_sub_conj_mul (a : ℂ) (z : Circle) :
    ‖(1 : ℂ) - conj a * z‖ = ‖(z : ℂ) - a‖ := by
  have h1 : (1 : ℂ) - conj a * z = z * conj ((z : ℂ) - a) := by
    rw [map_sub, mul_sub, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one, mul_comm]
  rw [h1, norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj]

/-- The Möbius transformation `z ↦ (z - a) / (1 - conj a * z)` of the unit disc, for a point
`a` of the open unit disc, as a homeomorphism of the unit circle. -/
noncomputable def moebius (a : ℂ) (ha : ‖a‖ < 1) : Circle ≃ₜ Circle where
  toFun z := ⟨PuncturedDisc.moebius (-a) z, mem_sphere_zero_iff_norm.2
    ((PuncturedDisc.norm_moebius_eq_one_iff (by rwa [norm_neg]) (Circle.norm_coe z).le).2
      (Circle.norm_coe z))⟩
  invFun z := ⟨PuncturedDisc.moebius a z, mem_sphere_zero_iff_norm.2
    ((PuncturedDisc.norm_moebius_eq_one_iff ha (Circle.norm_coe z).le).2 (Circle.norm_coe z))⟩
  left_inv z := by
    apply Circle.ext
    have h := PuncturedDisc.moebius_neg_moebius (w := -a) (z := (z : ℂ)) (by rwa [norm_neg])
      (Circle.norm_coe z).le
    rw [neg_neg] at h
    exact h
  right_inv z := Circle.ext
    (PuncturedDisc.moebius_neg_moebius (w := a) (z := (z : ℂ)) ha (Circle.norm_coe z).le)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (PuncturedDisc.continuousOn_moebius (w := -a) (by rwa [norm_neg])).comp_continuous
      continuous_subtype_val fun z => mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (PuncturedDisc.continuousOn_moebius ha).comp_continuous
      continuous_subtype_val fun z => mem_closedBall_zero_iff.2 (Circle.norm_coe z).le

/-- The formula for the Möbius transformation of the circle. -/
theorem coe_moebius (a : ℂ) (ha : ‖a‖ < 1) (z : Circle) :
    (moebius a ha z : ℂ) = ((z : ℂ) - a) / (1 - conj a * z) := by
  show ((z : ℂ) + -a) / (1 + conj (-a) * z) = _
  rw [map_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- For `‖a‖ < 1` and `z` on the unit circle the number `1 - conj a * z` is not zero. -/
theorem one_sub_conj_mul_ne_zero {a : ℂ} (ha : ‖a‖ < 1) (z : Circle) :
    (1 : ℂ) - conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * (z : ℂ)‖ = 1 := by
    rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one] at h1
  linarith

/-- The Möbius transformation never sends a point to its antipode. -/
theorem moebius_ne_neg (a : ℂ) (ha : ‖a‖ < 1) (z : Circle) : moebius a ha z ≠ -z := by
  intro h
  have h1 := one_sub_conj_mul_ne_zero ha z
  have h2 : ((z : ℂ) - a) / (1 - conj a * z) = -(z : ℂ) := by
    rw [← coe_moebius a ha, h, Circle.coe_neg]
  rw [div_eq_iff h1] at h2
  -- multiply by the conjugate of `z`
  have hz : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have h3 : (2 : ℂ) = a * conj (z : ℂ) + conj (a * conj (z : ℂ)) := by
    have h4 : ((z : ℂ) - a) * conj (z : ℂ) = -(z : ℂ) * (1 - conj a * z) * conj (z : ℂ) := by
      rw [h2]
    rw [map_mul, Complex.conj_conj]
    linear_combination h4 + (conj a * (z : ℂ) - 2) * hz
  have h5 : (2 : ℝ) = 2 * (a * conj (z : ℂ)).re := by
    have := congrArg Complex.re h3
    simpa [two_mul] using this
  have h6 : (a * conj (z : ℂ)).re ≤ ‖a * conj (z : ℂ)‖ := Complex.re_le_norm _
  rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one] at h6
  linarith

/-- The Möbius transformation with parameter `r u`, for a point `u` of the circle and
`0 ≤ r < 1`, contracts towards `-u`. -/
theorem norm_moebius_add_mul (u : Circle) {r : ℝ} (hr : ‖(r : ℂ) * u‖ < 1) (z : Circle) :
    ‖(moebius ((r : ℂ) * u) hr z : ℂ) + u‖ * ‖(z : ℂ) - r * u‖ = |1 - r| * ‖(z : ℂ) + u‖ := by
  have h1 := one_sub_conj_mul_ne_zero hr z
  have hu : (u : ℂ) * conj (u : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have h2 : (moebius ((r : ℂ) * u) hr z : ℂ) + u =
      ((1 - r : ℝ) : ℂ) * ((z : ℂ) + u) / (1 - conj ((r : ℂ) * u) * z) := by
    rw [coe_moebius, div_add' _ _ _ h1]
    congr 1
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    linear_combination (-(r : ℂ) * z) * hu
  rw [h2, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one_sub_conj_mul,
    div_mul_cancel₀]
  rw [← norm_one_sub_conj_mul]
  exact norm_ne_zero_iff.2 h1

/-- **An expanding homeomorphism of the circle.** For a point `u` of the circle and positive
numbers `ε` and `δ` there is a homeomorphism `σ` of the circle, never sending a point to its
antipode, under which only points closer than `ε` to `u` have images farther than `δ` from
`-u`: the arc of radius `ε` around `u` is stretched over the circle minus the arc of radius `δ`
around `-u`. -/
theorem exists_homeomorph_expanding (u : Circle) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ σ : Circle ≃ₜ Circle, (∀ z, σ z ≠ -z) ∧
      ∀ z : Circle, δ < ‖(σ z : ℂ) + u‖ → ‖(z : ℂ) - u‖ < ε := by
  -- the parameter `r = 1 - η` with `η` small
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ ε / 2 ∧ 4 * η ≤ δ * ε :=
    ⟨min (1 / 2) (min (ε / 2) (δ * ε / 4)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), by
        have := (min_le_right (1 / 2) (min (ε / 2) (δ * ε / 4))).trans (min_le_right _ _)
        linarith⟩
  have hr : ‖(((1 - η : ℝ)) : ℂ) * u‖ < 1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  refine ⟨moebius _ hr, moebius_ne_neg _ hr, fun z hz => ?_⟩
  by_contra hfar
  rw [not_lt] at hfar
  have h1 := norm_moebius_add_mul u hr z
  rw [show (1 : ℝ) - (1 - η) = η by ring, abs_of_pos hη0] at h1
  -- the point `z` is far from `r u`
  have h2 : ε / 2 ≤ ‖(z : ℂ) - ((1 - η : ℝ) : ℂ) * u‖ := by
    have h3 : (z : ℂ) - u = ((z : ℂ) - ((1 - η : ℝ) : ℂ) * u) - ((η : ℝ) : ℂ) * u := by
      push_cast
      ring
    have h4 : ‖((η : ℝ) : ℂ) * u‖ = η := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hη0]
    have h5 := norm_sub_le ((z : ℂ) - ((1 - η : ℝ) : ℂ) * u) (((η : ℝ) : ℂ) * u)
    rw [← h3, h4] at h5
    linarith
  have h6 : ‖(z : ℂ) + u‖ ≤ 2 := by
    have := norm_add_le (z : ℂ) (u : ℂ)
    rw [Circle.norm_coe, Circle.norm_coe] at this
    linarith
  have h8 : δ * (ε / 2) ≤ δ * ‖(z : ℂ) - ((1 - η : ℝ) : ℂ) * u‖ :=
    mul_le_mul_of_nonneg_left h2 hδ.le
  have h9 : δ * ‖(z : ℂ) - ((1 - η : ℝ) : ℂ) * u‖ <
      ‖(moebius _ hr z : ℂ) + u‖ * ‖(z : ℂ) - ((1 - η : ℝ) : ℂ) * u‖ :=
    mul_lt_mul_of_pos_right hz (lt_of_lt_of_le (by positivity) h2)
  rw [h1] at h9
  have h10 : η * ‖(z : ℂ) + u‖ ≤ η * 2 := mul_le_mul_of_nonneg_left h6 hη0.le
  linarith

/-- A difference of powers: `‖x ^ n - y ^ n‖ ≤ n ‖x - y‖` for complex numbers of norm at most
one. -/
theorem norm_pow_sub_pow_le {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by ring
    have h2 : ‖x ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg x) hx
    calc ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ ‖x ^ n * (x - y)‖ + ‖(x ^ n - y ^ n) * y‖ := by
          rw [h1]
          exact norm_add_le _ _
      _ ≤ 1 * ‖x - y‖ + n * ‖x - y‖ * 1 := by
          rw [norm_mul, norm_mul]
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖x - y‖ := by
          push_cast
          ring

/-- If the `n`-th power of a point `ζ` of the circle is closer than `1` to `-(-u) ^ n`, then
`ζ` is farther than `1 / n` from `-u`. -/
theorem lt_norm_add_of_norm_pow_add_lt (u ζ : Circle) {n : ℕ}
    (h : ‖((ζ ^ n : Circle) : ℂ) + ((-u) ^ n : Circle)‖ < 1) : 1 < n * ‖(ζ : ℂ) + u‖ := by
  have h1 := norm_pow_sub_pow_le (x := (ζ : ℂ)) (y := ((-u : Circle) : ℂ))
    (Circle.norm_coe ζ).le (Circle.norm_coe _).le n
  have h2 : (ζ : ℂ) - ((-u : Circle) : ℂ) = (ζ : ℂ) + u := by
    rw [Circle.coe_neg, sub_neg_eq_add]
  rw [h2] at h1
  have h3 : (2 : ℝ) ≤ ‖(ζ : ℂ) ^ n - ((-u : Circle) : ℂ) ^ n‖ +
      ‖((ζ ^ n : Circle) : ℂ) + ((-u) ^ n : Circle)‖ := by
    have h4 : ‖(2 : ℂ) * (((-u) ^ n : Circle) : ℂ)‖ = 2 := by
      rw [Complex.norm_mul, Circle.norm_coe, mul_one]
      simp
    have h5 : (2 : ℂ) * (((-u) ^ n : Circle) : ℂ) =
        (((ζ ^ n : Circle) : ℂ) + ((-u) ^ n : Circle)) -
          ((ζ : ℂ) ^ n - ((-u : Circle) : ℂ) ^ n) := by
      rw [Circle.coe_pow, Circle.coe_pow]
      ring
    rw [← h4, h5, add_comm ‖(ζ : ℂ) ^ n - ((-u : Circle) : ℂ) ^ n‖]
    exact norm_sub_le _ _
  linarith

/-- The class of a map to the circle does not change under a homeomorphism of the circle that
never sends a point to its antipode. -/
theorem fundamentalGroupEquiv_map_comp_of_ne_neg {N : Type*} [TopologicalSpace N]
    (σ : C(Circle, Circle)) (hσ : ∀ z, σ z ≠ -z) (f : C(N, Circle)) (x₀ : N)
    (γ : FundamentalGroup N x₀) :
    fundamentalGroupEquiv ((σ.comp f) x₀) (FundamentalGroup.map (σ.comp f) x₀ γ) =
      fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) := by
  have hd : ∀ x, (σ.comp f * f⁻¹) x ≠ -1 := by
    intro x hx
    have h1 : σ (f x) * (f x)⁻¹ = -1 := hx
    rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at h1
    exact hσ (f x) h1
  have hprod : σ.comp f = f * (σ.comp f * f⁻¹) := by
    refine ContinuousMap.ext fun x => ?_
    show σ (f x) = f x * (σ (f x) * (f x)⁻¹)
    rw [mul_comm, inv_mul_cancel_right]
  have key : ∀ g₁ g₂ : C(N, Circle), g₁ = g₂ →
      fundamentalGroupEquiv (g₁ x₀) (FundamentalGroup.map g₁ x₀ γ) =
        fundamentalGroupEquiv (g₂ x₀) (FundamentalGroup.map g₂ x₀ γ) := by
    rintro g₁ _ rfl
    rfl
  rw [key _ _ hprod, fundamentalGroupEquiv_map_mul,
    map_eq_one_of_forall_ne (σ.comp f * f⁻¹) (-1) hd, map_one, mul_one]

/-- **Parallel fibres.** Let the fibre `S = f⁻¹(p)` of a map `f` to the circle be nonempty and
have a product neighbourhood.  Then for `n ≥ 1` there is a map `f'` to the circle whose class
is `n` times that of `f` and which is locally trivial near a point `q` with fibre the product
of `S` and the set of the `n`-th roots of `q`: its fibre over `q` is `n` parallel copies of
`S`. -/
theorem exists_trivialization_zpow_comp {N : Type*} [TopologicalSpace N] (f : C(N, Circle))
    {U : Set Circle} (hU : IsOpen U) {p : Circle} (hp : p ∈ U)
    (h : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥(f ⁻¹' {p})) (hh : ∀ x, ((h x).1 : Circle) = f x)
    (hne : (f ⁻¹' {p}).Nonempty) {n : ℕ} (hn : 0 < n) (x₀ : N) :
    ∃ (f' : C(N, Circle)) (q : Circle)
      (e : Trivialization (↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q}) × ↥(f ⁻¹' {p})) f'),
      q ∈ e.baseSet ∧ ∀ γ : FundamentalGroup N x₀,
        fundamentalGroupEquiv (f' x₀) (FundamentalGroup.map f' x₀ γ) =
          fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) ^ n := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : Nonempty ↥(f ⁻¹' {p}) := hne.to_subtype
  obtain ⟨e_f, he_f⟩ := Trivialization.exists_of_homeomorph_preimage hU hp f.continuous h hh
  -- an arc around `p` inside `U`
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ z : Circle, ‖(z : ℂ) - p‖ < ε → z ∈ U := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hp
    refine ⟨ε, hε, fun z hz => hball ?_⟩
    rw [Metric.mem_ball]
    show dist (z : ℂ) (p : ℂ) < ε
    rw [Complex.dist_eq]
    exact hz
  -- stretch it over the circle minus a small arc around `-p`
  obtain ⟨σ, hσ, hσU⟩ := exists_homeomorph_expanding p hε (one_div_pos.2 hnpos)
  -- the points whose roots of order `n` all lie outside that small arc
  have hV : IsOpen {v : Circle | ‖(v : ℂ) + (((-p) ^ n : Circle) : ℂ)‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hqV : -((-p) ^ n) ∈ {v : Circle | ‖(v : ℂ) + (((-p) ^ n : Circle) : ℂ)‖ < 1} := by
    show ‖((-((-p) ^ n) : Circle) : ℂ) + (((-p) ^ n : Circle) : ℂ)‖ < 1
    rw [Circle.coe_neg, neg_add_cancel, norm_zero]
    exact one_pos
  obtain ⟨e₁, he₁⟩ := exists_trivialization_zpow hn' (-((-p) ^ n))
  have hsub : ((fun z : Circle => z ^ (n : ℤ)) ∘ σ) ⁻¹'
      ((e₁.restrOpen _ hV).compHomeomorph σ).baseSet ⊆ e_f.baseSet := by
    intro z hz
    rw [he_f]
    have hz2 : ‖((σ z ^ (n : ℤ) : Circle) : ℂ) + (((-p) ^ n : Circle) : ℂ)‖ < 1 := hz.2
    rw [zpow_natCast] at hz2
    have h1 := lt_norm_add_of_norm_pow_add_lt p (σ z) hz2
    refine hεU z (hσU z ?_)
    rw [div_lt_iff₀ hnpos]
    linarith
  obtain ⟨e, he⟩ := Trivialization.exists_comp ((continuous_zpow (n : ℤ)).comp σ.continuous)
    f.continuous ((e₁.restrOpen _ hV).compHomeomorph σ) e_f hsub
  refine ⟨(zpowMap n).comp ((⟨σ, σ.continuous⟩ : C(Circle, Circle)).comp f), -((-p) ^ n), e,
    ?_, fun γ => ?_⟩
  · rw [he]
    exact ⟨he₁, hqV⟩
  · rw [FundamentalGroup.map_comp_apply]
    have h1 := fundamentalGroupEquiv_map_zpow n
      (((⟨σ, σ.continuous⟩ : C(Circle, Circle)).comp f) x₀)
      (FundamentalGroup.map ((⟨σ, σ.continuous⟩ : C(Circle, Circle)).comp f) x₀ γ)
    exact h1.trans (by rw [fundamentalGroupEquiv_map_comp_of_ne_neg _ hσ, zpow_natCast])

/-- **Roots of maps with a product neighbourhood.** On a path-connected and locally
path-connected space let `f` be a map to the circle whose class is `n` times a homomorphism
`ψ`, `n ≥ 1`, and let `f` be a product over the open set `U`.  Then `f` is the `n`-th power of
a map `f₁` in the class `ψ`, and every fibre of `f₁` over a point whose `n`-th power lies in
`U` has a product neighbourhood. -/
theorem exists_zpow_eq_and_homeomorph {N : Type*} [TopologicalSpace N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (f : C(N, Circle)) (x₀ : N) {n : ℕ} (hn : 0 < n)
    (ψ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (hf : ∀ γ : FundamentalGroup N x₀,
      fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) = ψ γ ^ n)
    {U : Set Circle} (hU : IsOpen U) {F : Type*} [TopologicalSpace F]
    (h : ↥(f ⁻¹' U) ≃ₜ ↥U × F) (hh : ∀ x, ((h x).1 : Circle) = f x) :
    ∃ f₁ : C(N, Circle), (∀ x, f₁ x ^ n = f x) ∧
      (∀ γ : FundamentalGroup N x₀,
        fundamentalGroupEquiv (f₁ x₀) (FundamentalGroup.map f₁ x₀ γ) = ψ γ) ∧
      ∀ ζ : Circle, ζ ^ n ∈ U → ∃ (V : Set Circle) (h' : ↥(f₁ ⁻¹' V) ≃ₜ ↥V × ↥(f₁ ⁻¹' {ζ})),
        IsOpen V ∧ ζ ∈ V ∧ ∀ x, ((h' x).1 : Circle) = f₁ x := by
  have hlc : LocallyConnectedSpace Circle :=
    have := Circle.locallyPathConnectedSpace
    inferInstance
  obtain ⟨f₁, hf₁⟩ := exists_zpow_eq_of_fundamentalGroupEquiv_map f x₀ hn
    (fun γ => ⟨ψ γ, by rw [hf γ, zpow_natCast]⟩)
  have hcomp : f = (zpowMap n).comp f₁ := by
    ext x
    exact congrArg (fun w : Circle => (w : ℂ)) (hf₁ x).symm
  subst hcomp
  refine ⟨f₁, fun x => by rw [← zpow_natCast]; rfl, fun γ => ?_, fun ζ hζ => ?_⟩
  · have h1 := hf γ
    rw [FundamentalGroup.map_comp_apply] at h1
    have h2 := fundamentalGroupEquiv_map_zpow n (f₁ x₀) (FundamentalGroup.map f₁ x₀ γ)
    have h3 : fundamentalGroupEquiv (f₁ x₀) (FundamentalGroup.map f₁ x₀ γ) ^ (n : ℤ) =
        ψ γ ^ n := h2.symm.trans h1
    rw [zpow_natCast] at h3
    have h4 := congrArg Multiplicative.toAdd h3
    rw [toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at h4
    exact Multiplicative.toAdd.injective
      (mul_left_cancel₀ (by exact_mod_cast hn.ne' : ((n : ℕ) : ℤ) ≠ 0) h4)
  · exact (isCoveringMap_zpow_natCast hn).exists_homeomorph_preimage_of_comp f₁.continuous hU h hh
      ζ (by rw [zpow_natCast]; exact hζ)

end Circle
