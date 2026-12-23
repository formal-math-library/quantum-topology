import Canon.Lemmas.StatementNotions.PLFields.GluedBoundary

/-!
# Gluings near a point

Near every point a gluing is an isomorphism of a small neighbourhood onto its image.

## Main definitions

* `PLBlob.IsTransverseAt W Y S y`: near `y` the cut `Y` is transverse to `S`.

## Main results

* `PLBlob.Manifold.exists_isPreconnected_diff_rim`: small neighbourhoods with connected interior.
* `PLBlob.Gluing.exists_isGermIso`: gluings are isomorphisms of germs onto the images.
-/

open Set Filter Function Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- Near its point `y`, the cut `Y` of `W` is **transverse** to `S`. -/
def IsTransverseAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W Y S : Set V) (y : V) :
    Prop :=
  ∃ f g, IsGermIso f g W y (Y ×ˢ univ) (y, (0 : ℝ)) ∧ (∀ᶠ z in 𝓝[Y] y, f z = (z, 0)) ∧
    ∀ᶠ z in 𝓝[W] y, z ∈ S ↔ (f z).1 ∈ S

/-- Every point of a manifold has small neighbourhoods whose interior points form a connected
set. -/
theorem Manifold.exists_isPreconnected_diff_rim (X : Manifold k) {x : X} {N : Set X}
    (hN : N ∈ 𝓝 x) : ∃ U ⊆ N, U ∈ 𝓝 x ∧ IsPreconnected (U \ X.rim) := by
  obtain ⟨y, f, g, hfg⟩ := exists_sameGerm_orthant (X.isLocallyCube x x.2) x.2
  obtain ⟨V, hV, hg⟩ := hfg.right_affine
  have hrim (z : X) : z ∈ X.rim ↔ z.1 ∈ rimSet k X.carrier := by
    cases k with
    | zero => exact Iff.rfl
    | succ k => exact Manifold.mem_range_incl
  have hev : ∀ᶠ w in 𝓝[orthant k] y, w ∈ V ∧ (g w ∈ X.carrier ∧ f (g w) = w) ∧
      (∃ z ∈ N, z.1 = g w) ∧ (g w ∈ rimSet k X.carrier ↔ ∃ i, w i = 0) := by
    have h1 := hfg.symm.tendsto.eventually (mem_nhds_subtype_iff_nhdsWithin.1 hN)
    filter_upwards [hV, hfg.right_inv, h1, hfg.symm.eventually] with w h1 h2 h3 h4
    refine ⟨h1, h2, h3, mem_rimSet_iff_of_sameGerm ⟨_, _, h4.symm⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨{z | f z ∈ Metric.ball y ε ∩ orthant k ∧ g (f z) = z}, ?_, ?_, ?_⟩
  · rintro z ⟨hz, hz'⟩
    obtain ⟨a, ha, haz⟩ := (hball hz).2.2.1
    rwa [← Subtype.ext (haz.trans hz')]
  · have h1 : ∀ᶠ z in 𝓝[X.carrier] (x : Fin X.ambientDim → ℝ),
        f z ∈ Metric.ball y ε ∩ orthant k ∧ g (f z) = z := by
      filter_upwards [hfg.left_inv, hfg.tendsto.eventually
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hε))] with z h1 h2
      exact ⟨⟨h2, h1.1⟩, h1.2⟩
    exact (nhds_subtype_eq_comap_nhdsWithin X.carrier x).symm ▸ preimage_mem_comap h1
  · have h1 : Subtype.val '' ({z : X | f z ∈ Metric.ball y ε ∩ orthant k ∧ g (f z) = z} \ X.rim) =
        g '' (Metric.ball y ε ∩ univ.pi fun _ => Ioi 0) := by
      ext z
      constructor
      · rintro ⟨z, ⟨⟨hz, hz'⟩, hr⟩, rfl⟩
        have h := (hball hz).2.2.2
        rw [hz', ← hrim] at h
        exact ⟨f z, ⟨hz.1, fun i _ => (hz.2 i).lt_of_ne fun h0 => hr (h.2 ⟨i, h0.symm⟩)⟩, hz'⟩
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        have hw0 : w ∈ Metric.ball y ε ∩ orthant k := ⟨hw, fun i => (hw' i trivial).le⟩
        obtain ⟨-, ⟨h2, h3⟩, -, h5⟩ := hball hw0
        refine ⟨⟨g w, h2⟩, ⟨⟨by rwa [h3], by rw [h3]⟩, fun hr => ?_⟩, rfl⟩
        obtain ⟨i, hi⟩ := h5.1 ((hrim _).1 hr)
        exact (hw' i trivial).ne' hi
    refine IsInducing.subtypeVal.isPreconnected_image.1 (h1 ▸ ?_)
    refine IsPreconnected.image ?_ g (hg.1.mono fun w hw =>
      (hball ⟨hw.1, fun i => (hw.2 i trivial).le⟩).1)
    exact ((convex_ball y ε).inter (convex_pi fun _ _ => convex_Ioi 0)).isPreconnected

/-- The images of two embeddings of a manifold have the same germs. -/
theorem exists_isGermIso_range {l m : ℕ} {Z : Manifold l} {X : Manifold k} {W : Manifold m}
    {i : Z → X} {j : Z → W} (hi : IsPL i) (hi' : Injective i) (hj : IsPL j) (hj' : Injective j)
    (z : Z) : ∃ P Q, (∀ a, P (i a).1 = (j a).1) ∧
      IsGermIso P Q (Subtype.val '' range i) (i z).1 (Subtype.val '' range j) (j z).1 := by
  obtain ⟨e, he⟩ := exists_plHomeo_range hi hi'
  obtain ⟨e', he'⟩ := exists_plHomeo_range hj hj'
  obtain ⟨P, hP⟩ := exists_extension (e.symm.trans e')
  obtain ⟨Q, hQ⟩ := exists_extension (e'.symm.trans e)
  have hPi (a : Z) : P (i a).1 = (j a).1 := by
    rw [← he, hP, ← he', PLHomeo.trans_apply, PLHomeo.symm_apply_apply]
  have hQj (a : Z) : Q (j a).1 = (i a).1 := by
    rw [← he', hQ, ← he, PLHomeo.trans_apply, PLHomeo.symm_apply_apply]
  refine ⟨P, Q, hPi, ⟨_, ⟨z, rfl⟩, rfl⟩, hPi z, ?_, ?_, ?_, ?_⟩
  · exact (isPL_iff_isPLOn hP).1 (PLHomeo.isPL _) _ ⟨_, ⟨z, rfl⟩, rfl⟩
  · exact (isPL_iff_isPLOn hQ).1 (PLHomeo.isPL _) _ ⟨_, ⟨z, rfl⟩, rfl⟩
  · filter_upwards [self_mem_nhdsWithin]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [hPi, hQj]
    exact ⟨⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
  · filter_upwards [self_mem_nhdsWithin]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [hQj, hPi]
    exact ⟨⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩

namespace Gluing

variable {X W : Manifold (k + 1)} (g : Gluing X W)

/-- Near every point a gluing is an isomorphism onto the image of a small neighbourhood. -/
theorem exists_isGermIso {x : X} {N : Set X} (hN : N ∈ 𝓝 x) : ∃ A ⊆ N, A ∈ 𝓝 x ∧ ∃ P Q,
    IsGermIso P Q X.carrier x (Subtype.val '' (g.proj '' A)) (g.proj x) ∧
      ∀ a ∈ A, P a = g.proj a := by
  obtain ⟨N', hN', hinj⟩ := g.exists_injOn_proj x
  obtain ⟨i, hi, hi', hix, hiN⟩ := X.exists_cube_nhds (inter_mem hN hN')
  obtain ⟨z, rfl⟩ := mem_of_mem_nhds hix
  obtain ⟨P, Q, hP, hPQ⟩ := exists_isGermIso_range hi hi' (g.isPL_proj.comp hi)
    (fun a b hab => hi' (hinj (hiN ⟨a, rfl⟩).2 (hiN ⟨b, rfl⟩).2 hab)) z
  refine ⟨range i, fun a ha => (hiN ha).1, hix, P, Q, range_comp g.proj i ▸ hPQ.congr_set ?_
    (.of_forall fun _ => Iff.rfl), ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.1 (mem_nhds_subtype_iff_nhdsWithin.1 hix)] with a ha
    exact ⟨ha, fun ⟨b, _, hb⟩ => hb ▸ b.2⟩
  · rintro _ ⟨a, rfl⟩
    exact hP a

end Gluing

end PLBlob

end
