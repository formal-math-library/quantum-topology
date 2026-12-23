/-
Extending an orientation over a nowhere dense set.
-/
import Canon.Lemmas.Duality.OrientationGluing
import Canon.Lemmas.Duality.OrientationSign
import Canon.Lemmas.Duality.Oriented.OpenEmbedding

/-!
# Extending orientations over a nowhere dense set

Let `j : N → Y` be an open embedding with dense image into a Hausdorff manifold.  If every point
off the image has a chart which the image meets in a connected set, an orientation of `N` extends
to `Y`.  Two orientations of `Y` are related by an open embedding as soon as they are so related
on the dense image, so the extension is kept by the maps which keep the orientation of `N`.

## Main results

* `FarTopology.CG.exists_orientation_extension`: the extension.
* `FarTopology.CG.mapsOrientation_of_denseRange`: maps which keep it.
-/

open Set Filter Topology AlgebraicTopology

noncomputable section

namespace FarTopology.CG

variable {N Y : Type} [TopologicalSpace N] [TopologicalSpace Y] [T2Space Y] {n : ℕ}
  {O : singularChain N n → N → Prop} {j : C(N, Y)}

/-- **Extension.**  An orientation extends over the complement of a dense open image when every
point off the image has a chart which the image meets in a preconnected set. -/
theorem exists_orientation_extension (hn : n ≠ 0) (hj : IsOpenEmbedding j) (hd : DenseRange j)
    (hO : IsOrientation O)
    (hchart : ∀ y ∉ range j, ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)),
      y ∈ e.source ∧ IsPreconnected (e.source ∩ range j)) :
    ∃ O' : singularChain Y n → Y → Prop, IsOrientation O' ∧ MapsOrientation j O O' := by
  let Adm : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)) → Prop := fun e =>
    ∀ a, j a ∈ e.source → ∀ w, O w a → IsOrientationCycleAt (⇑e) (singularChainPush n j w) (j a)
  have hwit : ∀ a, ∃ w, O w a := fun a => by
    obtain ⟨_, hN, w, -, hw⟩ := hO.exists_nhds a
    exact ⟨w, hw a (mem_of_mem_nhds hN)⟩
  have hsign : ∀ e e', Adm e → Adm e' → ∀ x ∈ e.source, x ∈ e'.source →
      chartOrientationSign e e' x = 1 := fun e e' he he' x hx hx' => by
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
      ((eventually_chartOrientationSign_eq hn hx hx').and
        ((e.open_source.eventually_mem hx).and (e'.open_source.eventually_mem hx')))
    obtain ⟨a, ha⟩ := hd.exists_mem_open hWo ⟨x, hxW⟩
    obtain ⟨hs, ha1, ha2⟩ := hW _ ha
    obtain ⟨w, hw⟩ := hwit a
    rw [← hs]
    exact chartOrientationSign_eq hn ha1 ha2 (he a ha1 w hw)
      (by rw [one_smul]; exact he' a ha2 w hw)
  have hpt : ∀ a, ∃ e, j a ∈ e.source ∧ Adm e := fun a => by
    obtain ⟨e, ha, he⟩ := hO a
    have : Nonempty N := ⟨a⟩
    have hφ : ∀ b, (hj.toOpenPartialHomeomorph j).symm (j b) = b := fun b =>
      (hj.toOpenPartialHomeomorph j).left_inv (mem_univ b)
    have hmem : ∀ b, j b ∈ ((hj.toOpenPartialHomeomorph j).symm.trans e).source ↔
        b ∈ e.source := fun b => by
      rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hφ]
      exact and_iff_right ⟨b, mem_univ b, rfl⟩
    exact ⟨_, (hmem a).2 ha, fun b hb w hw =>
      ((he b ((hmem b).1 hb) w).1 hw).singularChainPush_of_eventually hj.injective hb
        (fun _ _ => rfl) (Eventually.of_forall fun y => congrArg e (hφ y))⟩
  choose c hcs hc using hpt
  have hex : ∀ x, ∃ e, x ∈ e.source ∧ Adm e := fun x => by
    by_cases hx : x ∈ range j
    · obtain ⟨a, rfl⟩ := hx
      exact ⟨c a, hcs a, hc a⟩
    · obtain ⟨e, hxe, hpre⟩ := hchart x hx
      have hA : IsPreconnected (j ⁻¹' e.source) := by
        rw [← hj.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
        exact hpre
      have hs : ContinuousOn (fun a => chartOrientationSign (c a) e (j a)) (j ⁻¹' e.source) :=
        fun a ha => by
          refine ((continuousAt_const (y := chartOrientationSign (c a) e (j a))).congr
            ?_).continuousWithinAt
          filter_upwards [j.continuous.continuousAt.eventually
              ((eventually_chartOrientationSign_eq hn (hcs a) ha).and
                (((c a).open_source.eventually_mem (hcs a)).and (e.open_source.eventually_mem ha)))]
            with b hb
          rw [← hb.1, ← chartOrientationSign_mul_chartOrientationSign hn (hcs b) hb.2.1 hb.2.2,
            hsign _ _ (hc b) (hc a) _ (hcs b) hb.2.1, mul_one]
      obtain ⟨a₁, ha₁⟩ := hd.exists_mem_open e.open_source ⟨x, hxe⟩
      have key : ∀ a, j a ∈ e.source → ∀ w, O w a → IsOrientationCycleAt (⇑e)
          (chartOrientationSign (c a₁) e (j a₁) • singularChainPush n j w) (j a) :=
        fun a ha w hw => by
          rw [← hA.constant hs ha ha₁]
          exact (isOrientationCycleAt_iff_chartOrientationSign_smul hn (hcs a) ha _).1
            (hc a a (hcs a) w hw)
      rcases Int.units_eq_one_or (chartOrientationSign (c a₁) e (j a₁)) with h1 | h1
      · refine ⟨e, hxe, fun a ha w hw => ?_⟩
        have h2 := key a ha w hw
        rwa [h1, one_smul] at h2
      · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg hn
        refine ⟨e.transHomeomorph R.toHomeomorph, hxe, fun a ha w hw => ?_⟩
        have h2 := key a ha w hw
        rw [h1, Units.neg_smul, one_smul] at h2
        exact (isOrientationCycleAt_transHomeomorph_iff_neg (e := e) hRR hdet ha _).2 h2
  refine ⟨fun z x => ∃ e, x ∈ e.source ∧ Adm e ∧ IsOrientationCycleAt (⇑e) z x,
    fun x => ?_, fun w a hw => ⟨c a, hcs a, hc a, hc a a (hcs a) w hw⟩⟩
  obtain ⟨e, hxe, he⟩ := hex x
  refine ⟨e, hxe, fun y hy z => ⟨?_, fun hz => ⟨e, hy, he, hz⟩⟩⟩
  rintro ⟨e', hy', he', hz⟩
  have h := (isOrientationCycleAt_iff_chartOrientationSign_smul hn hy' hy z).1 hz
  rwa [hsign e' e he' he y hy' hy, one_smul] at h

/-- **Maps.**  An open embedding which carries an orientation to another on a dense image carries
it so everywhere. -/
theorem mapsOrientation_of_denseRange {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    (hn : n ≠ 0) {O₁ : singularChain Y n → Y → Prop} {O₂ : singularChain Y' n → Y' → Prop}
    (hO₁ : IsOrientation O₁) (hO₂ : IsOrientation O₂) (hO : IsOrientation O) (hd : DenseRange j)
    (hj : MapsOrientation j O O₁) {f : C(Y, Y')} (hf : IsOpenEmbedding f)
    (hfj : MapsOrientation (f.comp j) O O₂) : MapsOrientation f O₁ O₂ := by
  intro z x hz
  have hP : IsOrientation (pullbackOrientation f O₂) := hO₂.pullback hf.isLocalHomeomorph
  obtain ⟨u, hu⟩ := hO₁.exists_units_eventually hP hn x
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hu
  obtain ⟨a, ha⟩ := hd.exists_mem_open hWo ⟨x, hxW⟩
  obtain ⟨_, hN, w, -, hw⟩ := hO.exists_nhds a
  have hwa := hw a (mem_of_mem_nhds hN)
  have h1 := mapsOrientation_pullbackOrientation_self hO₂ hf.injective _ _
    ((hW _ ha _).1 (hj w a hwa))
  have h2 : O₂ (singularChainPush n (f.comp j) w) (f (j a)) := hfj w a hwa
  rw [singularChainPush_comp] at h2
  rw [Units.smul_def, map_zsmul, ← Units.smul_def] at h1
  obtain rfl : u = 1 := hO₂.units_eq hn h1 (by rwa [one_smul])
  have h3 := mapsOrientation_pullbackOrientation_self hO₂ hf.injective _ _
    ((hW _ hxW _).1 hz)
  rwa [one_smul] at h3

end FarTopology.CG
