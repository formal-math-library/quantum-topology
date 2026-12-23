/-
The orientation of the space of a covering of an oriented manifold.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverManifold
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.PreservesOnOpen

/-!
# The orientation of the space of a covering

Let `p : E → X` be a local homeomorphism to an oriented manifold with boundary, for instance a
covering.  Then `p` carries the interior of `E` to the interior of `X`, and the orientation of the
interior of `X` on chains, pulled back, is an orientation of `E`.  The space `E` need not be
compact.

## Main results

* `MixedLemmas.HalfSolvable.exists_orientation_of_isOrientation`: an orientation of the interior on
  chains is an orientation, with the classes of the chains as local orientations.
* `MixedLemmas.HalfSolvable.exists_orientation_pullback`: the orientation of `E`.
* `MixedLemmas.HalfSolvable.exists_preservesOn_nhds`: the covering map preserves orientation.
-/

open Set Topology Filter AlgebraicTopology TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {d : ℕ}

/-- **An orientation of the interior on chains is an orientation**: its local orientations are
the classes of the chains that represent it. -/
theorem exists_orientation_of_isOrientation [T2Space X]
    (hX : ∀ x : ↥(manifoldInterior (d + 1) X), ∃ Φ : OpenPartialHomeomorph
      ↥(manifoldInterior (d + 1) X) (EuclideanSpace ℝ (Fin (d + 1))), x ∈ Φ.source)
    {O : singularChain ↥(manifoldInterior (d + 1) X) (d + 1) →
      ↥(manifoldInterior (d + 1) X) → Prop} (hO : IsOrientation O) :
    ∃ o : Orientation (d + 1) X,
      ∀ z x, O z x → relChainClass {x}ᶜ (d + 1) z = (o.toFun x).val := by
  choose N hN z hz hzN using hO.exists_nhds
  have hb : ∀ x, ∀ y ∈ N x, singularChainBoundary _ (d + 1) (z x) ∈
      singularChainsIn _ ({y}ᶜ : Set ↥(manifoldInterior (d + 1) X)) d := fun x y hy =>
    singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ (hz x)
  have hxx : ∀ x, x ∈ N x := fun x => mem_of_mem_nhds (hN x)
  let μ : ∀ x : ↥(manifoldInterior (d + 1) X),
      homologyAlong ℤ ({x} : Set ↥(manifoldInterior (d + 1) X)) (d + 1) :=
    fun x => relChainClass ({x}ᶜ : Set ↥(manifoldInterior (d + 1) X)) (d + 1) (z x)
  have hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤ := fun x => by
    rw [eq_top_iff]
    rintro κ -
    obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq
      ({x}ᶜ : Set ↥(manifoldInterior (d + 1) X)) d κ
    obtain ⟨k, hk⟩ :=
      hO.exists_homologousRel_zsmul (Nat.succ_ne_zero d) (hzN x x (hxx x)) c hc
    rw [relChainClass_eq_of_homologousRel (n := d + 1) hc hk,
      relChainClass_zsmul (n := d + 1) (hb x x (hxx x))]
    exact zsmul_mem (Submodule.mem_span_singleton_self _) k
  have hμ : IsLocallyConsistent ℤ (d + 1) μ := fun x => by
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hN x)
    have hzV : singularChainBoundary _ (d + 1) (z x) ∈
        singularChainsIn _ (Vᶜ : Set ↥(manifoldInterior (d + 1) X)) d :=
      singularChainsIn_mono (compl_subset_compl.2 hV) _ (hz x)
    refine ⟨V, hVo, hxV, relChainClass (Vᶜ : Set ↥(manifoldInterior (d + 1) X)) (d + 1) (z x),
      fun y hy => ?_⟩
    rw [restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hy) hzV]
    exact relChainClass_eq_of_homologousRel (n := d + 1) (hb x y (hV y hy))
      (hO.homologousRel (hzN x y (hV y hy)) (hzN y y (hxx y)))
  refine ⟨⟨fun x => ⟨μ x, hgen x⟩, fun x => ?_⟩, fun z' x hz' =>
    (relChainClass_eq_of_homologousRel (n := d + 1) (hb x x (hxx x))
      (hO.homologousRel (hzN x x (hxx x)) hz')).symm⟩
  obtain ⟨Φ₀, hΦ₀⟩ := hX x
  obtain ⟨Φ, hx, het⟩ := exists_chart_target_eq_univ Φ₀ hΦ₀
  obtain ⟨r, hr, μB, hB, hμB⟩ :=
    homologyAlong.exists_ball_of_isLocallyConsistent ℤ hμ hgen Φ hx
  exact ⟨Φ, hx, het, r, hr, μB, hB, hμB⟩

/-- **The orientation of the space of a covering.**  A local homeomorphism to an oriented manifold
carries interior to interior, and the pulled back orientation on chains is an orientation. -/
theorem exists_orientation_pullback [T2Space E] (hX : IsTopologicalManifold (d + 1) X)
    {p : C(E, X)} (hp : IsLocalHomeomorph p)
    {O : singularChain ↥(manifoldInterior (d + 1) X) (d + 1) →
      ↥(manifoldInterior (d + 1) X) → Prop} (hO : IsOrientation O) :
    ∃ (π : C(↥(manifoldInterior (d + 1) E), ↥(manifoldInterior (d + 1) X)))
      (o : Orientation (d + 1) E), (∀ e, (π e : X) = p e) ∧ IsLocalHomeomorph π ∧
      (∀ e, p e ∈ manifoldInterior (d + 1) X → e ∈ manifoldInterior (d + 1) E) ∧
      ∀ z e, pullbackOrientation π O z e →
        relChainClass {e}ᶜ (d + 1) z = (o.toFun e).val := by
  have := hX.2.1
  have hpre : manifoldInterior (d + 1) E = p ⁻¹' manifoldInterior (d + 1) X :=
    manifoldInterior_eq_preimage hp
  have hopen : IsOpen (manifoldInterior (d + 1) E) :=
    hpre ▸ hX.isOpen_manifoldInterior.preimage p.continuous
  let π : C(↥(manifoldInterior (d + 1) E), ↥(manifoldInterior (d + 1) X)) :=
    ⟨fun z => ⟨p z.1, hpre.subset z.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hπ : IsLocalHomeomorph π :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) (f := π)
      (hp.comp hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      hX.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph π.continuous
  obtain ⟨o, ho⟩ := exists_orientation_of_isOrientation (X := E) (fun e => by
    obtain ⟨h, he, hh⟩ := hπ e
    obtain ⟨Φ, hΦ⟩ := hX.exists_chart_manifoldInterior (π e)
    exact ⟨h.trans Φ, he, show h e ∈ Φ.source by rwa [← hh]⟩) (hO.pullback hπ)
  exact ⟨π, o, fun _ => rfl, hπ, fun e he => hpre.superset he, ho⟩

/-- **The covering map preserves orientation** near every point, for the pulled back orientation. -/
theorem exists_preservesOn_nhds [T2Space X] {p : C(E, X)} (hp : IsLocalHomeomorph p)
    {O : singularChain ↥(manifoldInterior (d + 1) X) (d + 1) →
      ↥(manifoldInterior (d + 1) X) → Prop} (hO : IsOrientation O) {o : Orientation (d + 1) X}
    (hOo : ∀ z x, O z x → relChainClass {x}ᶜ (d + 1) z = (o.toFun x).val)
    {π : C(↥(manifoldInterior (d + 1) E), ↥(manifoldInterior (d + 1) X))}
    {o' : Orientation (d + 1) E} (hπp : ∀ e, (π e : X) = p e) (hπ : IsLocalHomeomorph π)
    (ho' : ∀ z e, pullbackOrientation π O z e → relChainClass {e}ᶜ (d + 1) z = (o'.toFun e).val)
    (e : E) : ∃ U ∈ 𝓝 e, o'.PreservesOn o p U := by
  obtain ⟨Φ, he, hΦ⟩ := hp e
  let V := {x : ↥(manifoldInterior (d + 1) E) // (x : E) ∈ Φ.source}
  have hV : IsOpenEmbedding (Subtype.val : V → ↥(manifoldInterior (d + 1) E)) :=
    (Φ.open_source.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  let v : C(V, ↥(manifoldInterior (d + 1) E)) := ⟨Subtype.val, hV.continuous⟩
  have hm : ∀ x : ↥(manifoldInterior (d + 1) E), p x ∈ manifoldInterior (d + 1) X :=
    fun x => hπp x ▸ (π x).2
  let j : C(V, ↥(manifoldInterior (d + 1) X)) :=
    ⟨fun x => ⟨p (v x), hm (v x)⟩, by fun_prop⟩
  have hπj : ∀ x, π (v x) = j x := fun x => Subtype.ext (hπp x.1)
  have hj : Function.Injective j := fun x y h => Subtype.ext (Subtype.ext
    (Φ.injOn x.2 y.2 (by rw [← hΦ]; exact congrArg Subtype.val h)))
  refine ⟨Φ.source, Φ.open_source.mem_nhds he,
    (Orientation.preservesOn_iff_of_isOpen Φ.open_source).2
      ⟨fun x _ => hm x, j.continuous, hj, fun x => ?_⟩⟩
  obtain ⟨W, hW, z, hz, hzW⟩ := (hO.pullback (p := j)
    ((funext hπj : π ∘ v = j) ▸ hπ.comp hV.isLocalHomeomorph)).exists_nhds x
  have hx := hzW x (mem_of_mem_nhds hW)
  have hb : singularChainBoundary _ (d + 1) z ∈ singularChainsIn _ {x}ᶜ d :=
    singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 (mem_of_mem_nhds hW))) _ hz
  exact ⟨relChainClass {x}ᶜ (d + 1) z,
    (map_relChainClass (n := d + 1) (S := {x}ᶜ) (T := {v x}ᶜ) v
      (fun q hq h => hq (hV.injective h)) hb).trans (ho' _ _
        (mapsOrientation_pullbackOrientation_of_comp_eq hV.injective hV.isOpenMap hπj z x hx)),
    (map_relChainClass (n := d + 1) (S := {x}ᶜ) (T := {j x}ᶜ) j
      (fun q hq h => hq (hj h)) hb).trans (hOo _ _
        (mapsOrientation_pullbackOrientation_self hO hj z x hx))⟩

end MixedLemmas.HalfSolvable
