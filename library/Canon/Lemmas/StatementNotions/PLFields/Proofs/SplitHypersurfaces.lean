import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LevelGluing
import Canon.Lemmas.StatementNotions.PLFields.GluingCuts
import Canon.Lemmas.StatementNotions.PLFields.Hypersurfaces.Basic
import Canon.Lemmas.StatementNotions.PLFields.Hypersurfaces.Germs

/-!
# Hypersurfaces that are cut transversely

## Main results

* `PLBlob.Gluing.exists_isGermIso_side`: the sides of a cut with a neighbourhood of product form.
* `PLBlob.IsHypersurface.preimage_proj`: a hypersurface splits along every cut that is transverse to
  it.
-/

open Set Filter Function Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ} {X W : Manifold (k + 1)}

namespace Gluing

variable (g : Gluing X W)

/-- A function that vanishes at most on the cut does not change its sign on one side of the cut. -/
theorem nonneg_or_nonpos_proj {h : W → ℝ} {x : X} (hc : ∀ᶠ w in 𝓝 (g.proj x), ContinuousAt h w)
    (h0 : ∀ᶠ w in 𝓝 (g.proj x), h w = 0 → w ∈ g.cut) :
    (∀ᶠ a in 𝓝 x, 0 ≤ h (g.proj a)) ∨ ∀ᶠ a in 𝓝 x, h (g.proj a) ≤ 0 := by
  have hp := g.isPL_proj.continuous
  obtain ⟨U, hUN, hU, hUc⟩ := X.exists_isPreconnected_diff_rim
    (inter_mem (hp.continuousAt.eventually hc) (hp.continuousAt.eventually h0))
  have hcont (a) (ha : a ∈ U) : ContinuousAt (h ∘ g.proj) a :=
    ContinuousAt.comp (hUN ha).1 hp.continuousAt
  have hne (a) (ha : a ∈ U \ X.rim) : h (g.proj a) ≠ 0 := fun h => ha.2 <| by
    obtain ⟨q, hq⟩ := (hUN ha.1).2 h
    obtain rfl | ⟨r, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (g.proj_eq_iff _ _).1 hq
    exacts [mem_range_self _, mem_range_self _, mem_range_self _]
  have key : (∀ a ∈ U \ X.rim, 0 < h (g.proj a)) ∨ ∀ a ∈ U \ X.rim, h (g.proj a) < 0 := by
    by_contra! hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨c, hc, hc'⟩ := hUc.intermediate_value ha hb
      (fun a ha => (hcont a ha.1).continuousWithinAt) ⟨ha', hb'⟩
    exact hne c hc hc'
  refine key.imp (fun key => ?_) fun key => ?_ <;>
    filter_upwards [eventually_eventually_nhds.2 hU] with a ha <;> by_contra! hlt
  · obtain ⟨b, hb, hbU, hb'⟩ := X.dense_compl_rim.inter_nhds_nonempty
      (inter_mem ha ((hcont a (mem_of_mem_nhds ha)).eventually (gt_mem_nhds hlt)))
    exact (key b ⟨hbU, hb⟩).not_gt hb'
  · obtain ⟨b, hb, hbU, hb'⟩ := X.dense_compl_rim.inter_nhds_nonempty
      (inter_mem ha ((hcont a (mem_of_mem_nhds ha)).eventually (lt_mem_nhds hlt)))
    exact (key b ⟨hbU, hb⟩).not_gt hb'

/-- **The sides of a cut.**  If near a point of the cut the glued manifold is the product of the cut
and a line, then each side is there the product of the cut and a half line. -/
theorem exists_isGermIso_side (p : g.seam) {f f'} (hf : IsGermIso f f' W.carrier
    (g.proj (X.incl (g.fst p))).1 ((Subtype.val '' g.cut) ×ˢ univ)
      ((g.proj (X.incl (g.fst p))).1, (0 : ℝ)))
    (hf0 : ∀ᶠ z in 𝓝[Subtype.val '' g.cut] (g.proj (X.incl (g.fst p))).1, f z = (z, 0)) :
    ∃ P Q, (∀ᶠ a in 𝓝 (X.incl (g.fst p)), P a = (g.proj a).1) ∧ ∃ s : Set ℝ,
      (s = Ici 0 ∨ s = Iic 0) ∧ IsGermIso (f ∘ P) (Q ∘ f') X.carrier (X.incl (g.fst p)).1
        ((Subtype.val '' g.cut) ×ˢ s) ((g.proj (X.incl (g.fst p))).1, (0 : ℝ)) := by
  set x := X.incl (g.fst p) with hx
  set x' := X.incl (g.snd p) with hx'
  have hxx' : g.proj x' = g.proj x := (g.proj_fst p).symm
  set v := g.proj x with hv
  have hvC : v.1 ∈ Subtype.val '' g.cut := hf.mem_right.1
  let h (w : W) : ℝ := (f w).2
  -- the second coordinate vanishes on the cut only
  have hfst : Tendsto (fun w => (f w).1) (𝓝[W.carrier] v.1) (𝓝[Subtype.val '' g.cut] v.1) := by
    have h1 := hf.tendsto
    rw [nhdsWithin_prod_eq] at h1
    exact tendsto_fst.comp h1
  have hCW : Subtype.val '' g.cut ⊆ W.carrier := Subtype.coe_image_subset _ _
  have h0 : ∀ᶠ w in 𝓝 v, h w = 0 → w ∈ g.cut := by
    refine (eventually_nhds_subtype_iff _ v fun z => (f z).2 = 0 → z ∈ Subtype.val '' g.cut).2 ?_
      |>.mono fun w hw h => Subtype.val_injective.mem_set_image.1 (hw h)
    filter_upwards [hf.left_inv, hfst.eventually hf0,
      hfst.eventually (nhdsWithin_mono _ hCW hf.left_inv)] with w h1 h2 h3 h4
    have h5 : f w = f (f w).1 := by rw [h2, ← h4]
    rw [← h1.2, h5, h3.2]
    exact h1.1.1
  have hc : ∀ᶠ w in 𝓝 v, ContinuousAt h w := by
    obtain ⟨U, hU, hfU⟩ := hf.left_affine
    refine ((eventually_nhds_subtype_iff _ v fun z => U ∈ 𝓝[W.carrier] z).2
      (eventually_eventually_nhdsWithin.2 hU)).mono fun w hw => ?_
    have h1 : ContinuousWithinAt f W.carrier w :=
      (hfU.1 w (mem_of_mem_nhdsWithin w.2 hw)).mono_of_mem_nhdsWithin hw
    exact continuousAt_snd.comp ((continuousWithinAt_iff_continuousAt_domRestrict f w.2).1 h1)
  have hsign {s : Set ℝ} (hs : ∃ᶠ t in 𝓝 (0 : ℝ), t ∈ s) : ∃ᶠ w in 𝓝 v, h w ∈ s := by
    have h1 : Tendsto (fun t : ℝ => (v.1, t)) (𝓝 0) (𝓝[(Subtype.val '' g.cut) ×ˢ univ] (v.1, 0)) :=
      tendsto_nhdsWithin_iff.2
        ⟨(Continuous.prodMk_right v.1).tendsto 0, .of_forall fun _ => ⟨hvC, trivial⟩⟩
    refine fun hw => hs ?_
    filter_upwards [h1.eventually hf.right_inv, h1.eventually (hf.symm.tendsto.eventually
      ((eventually_nhds_subtype_iff _ v fun z => ¬ (f z).2 ∈ s).1 hw))] with t h2 h3
    rwa [h2.2] at h3
  -- the points near the two preimages
  have hfib {A A' : Set X} (hA : A ∈ 𝓝 x) (hA' : A' ∈ 𝓝 x') :
      ∀ᶠ w in 𝓝 v, ∀ a, g.proj a = w → a ∈ A ∨ a ∈ A' := by
    refine (g.isPL_proj.continuous.isClosedMap.eventually_nhds_fiber v
      (p := fun a => a ∈ A ∨ a ∈ A') fun a ha => ?_).mono fun w hw a ha => hw a ha
    obtain rfl | ⟨q, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := (g.proj_eq_iff a x).1 ha
    · exact Filter.mem_of_superset hA fun _ => .inl
    · exact (g.incl_fst_ne _ _ h).elim
    · rw [g.fst_injective (X.incl_injective h)] at hx'
      exact Filter.mem_of_superset (hx' ▸ hA') fun _ => .inr
  have hopp {s s' : Set ℝ} (hs : ∃ᶠ t in 𝓝 (0 : ℝ), t ∈ s) (hss' : Disjoint s s')
      (h1 : ∀ᶠ a in 𝓝 x, h (g.proj a) ∈ s') (h2 : ∀ᶠ a in 𝓝 x', h (g.proj a) ∈ s') : False := by
    refine hsign hs ((hfib h1 h2).mono fun w hw hws => ?_)
    obtain ⟨a, rfl⟩ := g.proj_surjective w
    exact disjoint_left.1 hss' hws ((hw a rfl).elim id id)
  have hs₁ := g.nonneg_or_nonpos_proj hc h0
  have hs₂ := g.nonneg_or_nonpos_proj (h := h) (x := x') (hxx' ▸ hc) (hxx' ▸ h0)
  obtain ⟨s, s', hs, hss', h1, h2⟩ : ∃ s s' : Set ℝ, (s = Ici 0 ∨ s = Iic 0) ∧ s ∩ s' = {0} ∧
      (∀ᶠ a in 𝓝 x, h (g.proj a) ∈ s) ∧ ∀ᶠ a in 𝓝 x', h (g.proj a) ∈ s' := by
    rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
    · exact (hopp (frequently_lt_nhds 0) (Iio_disjoint_Ici le_rfl) h1 h2).elim
    · exact ⟨Ici 0, Iic 0, .inl rfl, by rw [Ici_inter_Iic, Icc_self], h1, h2⟩
    · exact ⟨Iic 0, Ici 0, .inr rfl, by rw [inter_comm, Ici_inter_Iic, Icc_self], h1, h2⟩
    · exact (hopp (frequently_gt_nhds 0) (Iic_disjoint_Ioi le_rfl).symm h1 h2).elim
  have hF : (range (X.incl ∘ g.fst))ᶜ ∈ 𝓝 x' :=
    (isCompact_range (X.isPL_incl.comp g.isPL_fst).continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨q, hq⟩ => g.incl_fst_ne q p hq
  obtain ⟨A, hAs, hA, P, Q, hPQ, hP⟩ := g.exists_isGermIso h1
  refine ⟨P, Q, Filter.mem_of_superset hA hP, s, hs, hPQ.trans ?_⟩
  have h0s : (0 : ℝ) ∈ s ∩ s' := hss' ▸ rfl
  have hfs := hf.inter (P' := {z | (f z).2 ∈ s}) (Q' := univ ×ˢ s)
    (show (f v.1).2 ∈ s from hf.apply_eq ▸ h0s.1) (.of_forall fun z => by simp)
  rw [prod_inter_prod, inter_univ, univ_inter] at hfs
  refine hfs.congr_set ?_ (.of_forall fun _ => Iff.rfl)
  have key : ∀ᶠ w in 𝓝 v, w ∈ g.proj '' A ↔ h w ∈ s := by
    filter_upwards [hfib hA (inter_mem h2 hF), h0] with w hw hw0
    refine ⟨fun ⟨a, ha, haw⟩ => haw ▸ hAs ha, fun hws => ?_⟩
    obtain ⟨a, rfl⟩ := g.proj_surjective w
    rcases hw a rfl with ha | ⟨ha, -⟩
    · exact ⟨a, ha, rfl⟩
    · obtain ⟨q, hq⟩ := hw0 (hss'.subset ⟨hws, ha⟩)
      exact ⟨_, (hw _ hq).resolve_right fun h => h.2 ⟨q, rfl⟩, hq⟩
  filter_upwards [eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ v fun z =>
    z ∈ Subtype.val '' (g.proj '' A) ↔ (f z).2 ∈ s).1 (key.mono fun w hw =>
      Subtype.val_injective.mem_set_image.trans hw))] with z hz
  exact ⟨fun h => ⟨Subtype.coe_image_subset _ _ h, (hz (Subtype.coe_image_subset _ _ h)).1 h⟩,
    fun h => (hz h.1).2 h.2⟩

theorem cut_symm : g.symm.cut = g.cut :=
  congrArg range (funext fun p => (g.proj_fst p).symm)

end Gluing

/-- The product of a set and a line is a manifold only if the set is one. -/
theorem exists_sameGerm_prod_Iic_of_prod_univ {n : ℕ} {A : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hA : Geometry.SimplicialComplex.IsCompactPolyhedron A) (hx : x ∈ A)
    (h : IsLocallyCube k (A ×ˢ (univ : Set ℝ)) (x, 0)) :
    IsLocallyCube k (A ×ˢ Iic (0 : ℝ)) (x, 0) ∧ (x, (0 : ℝ)) ∈ rimSet k (A ×ˢ Iic (0 : ℝ)) := by
  have hx0 : (x, (0 : ℝ)) ∈ A ×ˢ (univ : Set ℝ) := ⟨hx, trivial⟩
  cases k with
  | zero =>
    exfalso
    obtain ⟨y, f, g, hfg⟩ := exists_sameGerm_orthant h hx0
    have h1 : Tendsto (fun t : ℝ => (x, t)) (𝓝 0) (𝓝[A ×ˢ univ] (x, 0)) :=
      tendsto_nhdsWithin_iff.2
        ⟨(Continuous.prodMk_right x).tendsto 0, .of_forall fun _ => ⟨hx, trivial⟩⟩
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually hfg.left_inv).and_frequently
      (frequently_gt_nhds (0 : ℝ))).exists
    have h2 : f (x, t) = f (x, 0) := Subsingleton.elim _ _
    rw [h2, (hfg.left_inv.self_of_nhdsWithin hfg.mem).2] at ht
    exact ht0.ne (congrArg Prod.snd ht.2)
  | succ k =>
    have h1 : IsLocallyCube k A x := (isLocallyCube_iff hx).2 (isPLManifoldAt_of_prod_univ hA
      (.of_forall fun _ => Iff.rfl) ((isLocallyCube_iff hx0).1 h))
    obtain ⟨y, hy0, hy⟩ := exists_sameGerm_prod_Iic h1 hx
    refine ⟨isLocallyCube_of_sameGerm hy (isLocallyCube_orthant hy.symm.mem), ?_⟩
    exact (mem_rimSet_iff_of_sameGerm hy).2 ⟨0, hy0⟩

section Split

variable (g : Gluing X W) {L : Set W}

theorem Gluing.isCompactPolyhedron_cut :
    Geometry.SimplicialComplex.IsCompactPolyhedron (Subtype.val '' g.cut) := by
  have h := g.isPL_proj.comp (X.isPL_incl.comp g.isPL_fst)
  refine isCompactPolyhedron_of_isLocallyCube ((isCompact_range h.continuous).image
    continuous_subtype_val) fun _ => isLocallyCube_image h fun p q hpq => ?_
  obtain h | ⟨r, ⟨-, h⟩ | ⟨h, -⟩⟩ := (g.proj_eq_iff _ _).1 hpq
  exacts [g.fst_injective (X.incl_injective h), (g.incl_fst_ne _ _ h).elim,
    (g.incl_fst_ne _ _ h).elim]

theorem IsHypersurface.isLocallyCube (hL : IsHypersurface W L) {w : W} (hw : w ∈ L) :
    IsLocallyCube k (Subtype.val '' L) w.1 := by
  obtain ⟨j, hj, h, -⟩ := hL.2 w hw
  exact Nat.succ_injective hj ▸ h

theorem IsHypersurface.isCompactPolyhedron (hL : IsHypersurface W L) :
    Geometry.SimplicialComplex.IsCompactPolyhedron (Subtype.val '' L) :=
  isCompactPolyhedron_of_isLocallyCube (hL.1.isCompact.image continuous_subtype_val) fun _ h =>
    h.choose_spec.2 ▸ hL.isLocallyCube h.choose_spec.1

theorem isLocallyCube_preimage_proj_fst (hL : IsHypersurface W L) (p : g.seam)
    (hp : g.proj (X.incl (g.fst p)) ∈ L) (h : IsTransverseAt W.carrier (Subtype.val '' g.cut)
      (Subtype.val '' L) (g.proj (X.incl (g.fst p))).1) :
    IsLocallyCube k (Subtype.val '' (g.proj ⁻¹' L)) (X.incl (g.fst p)).1 ∧
      (X.incl (g.fst p)).1 ∈ rimSet k (Subtype.val '' (g.proj ⁻¹' L)) := by
  obtain ⟨f, f', hf, hf0, hfL⟩ := h
  obtain ⟨P, Q, hP, s, hs, hPQ⟩ := g.exists_isGermIso_side p hf hf0
  set x := X.incl (g.fst p)
  set v := g.proj x
  have hvL : v.1 ∈ Subtype.val '' L := ⟨v, hp, rfl⟩
  have h1 := hf.inter hvL (Q' := (Subtype.val '' L) ×ˢ univ)
    (hfL.mono fun z hz => by simpa using hz)
  rw [prod_inter_prod, inter_univ, inter_eq_right.2 (Subtype.coe_image_subset _ _)] at h1
  have hPL : ∀ᶠ z in 𝓝[X.carrier] x.1, z ∈ Subtype.val '' (g.proj ⁻¹' L) ↔
      (f ∘ P) z ∈ (Subtype.val '' L) ×ˢ univ := by
    refine (eventually_nhds_subtype_iff _ x fun z => z ∈ Subtype.val '' (g.proj ⁻¹' L) ↔
      (f ∘ P) z ∈ (Subtype.val '' L) ×ˢ univ).1 ?_
    filter_upwards [hP, g.isPL_proj.continuous.continuousAt.eventually
      ((eventually_nhds_subtype_iff _ v _).2 hfL)] with a ha ha'
    rw [comp_apply, ha, mem_prod, ← ha', Subtype.val_injective.mem_set_image,
      Subtype.val_injective.mem_set_image]
    exact (and_iff_left trivial).symm
  have h2 := hPQ.inter (P' := Subtype.val '' (g.proj ⁻¹' L)) ⟨x, hp, rfl⟩ hPL
  rw [prod_inter_prod, inter_univ, inter_eq_right.2 (Subtype.coe_image_subset _ _)] at h2
  have h3 : SameGerm (Subtype.val '' (g.proj ⁻¹' L)) x.1
    ((Subtype.val '' g.cut ∩ Subtype.val '' L) ×ˢ Iic 0) (v.1, (0 : ℝ)) := by
    obtain rfl | rfl := hs
    · exact ⟨_, _, h2.trans (isGermIso_neg h1.mem_right.1)⟩
    · exact ⟨_, _, h2⟩
  obtain ⟨h4, h5⟩ := exists_sameGerm_prod_Iic_of_prod_univ
    (isCompactPolyhedron_inter g.isCompactPolyhedron_cut hL.isCompactPolyhedron) h1.mem_right.1
      (isLocallyCube_of_sameGerm (SameGerm.symm ⟨_, _, h1⟩) (hL.isLocallyCube hp))
  exact ⟨isLocallyCube_of_sameGerm h3 h4, (mem_rimSet_iff_rimSet_of_sameGerm h3).2 h5⟩

/-- **A hypersurface splits along every cut that is transverse to it.** -/
theorem IsHypersurface.preimage_proj (hL : IsHypersurface W L) (h : ∀ y ∈ g.cut, y ∈ L →
    IsTransverseAt W.carrier (Subtype.val '' g.cut) (Subtype.val '' L) y.1) :
    IsHypersurface X (g.proj ⁻¹' L) := by
  refine ⟨hL.1.preimage g.isPL_proj.continuous, fun x hx => ⟨k, rfl, ?_⟩⟩
  by_cases hxs : ∃ p, x = X.incl (g.fst p) ∨ x = X.incl (g.snd p)
  · obtain ⟨p, rfl | rfl⟩ := hxs
    · exact (isLocallyCube_preimage_proj_fst g hL p hx (h _ ⟨p, rfl⟩ hx)).imp_right fun h =>
        iff_of_true h (mem_range_self _)
    · exact (isLocallyCube_preimage_proj_fst g.symm hL p hx (g.cut_symm.symm ▸ h _
        (g.cut_symm ▸ ⟨p, rfl⟩) hx)).imp_right fun h => iff_of_true h (mem_range_self _)
  · have hx' (a) (ha : g.proj x = g.proj a) : x = a := by
      obtain h | ⟨p, ⟨h, -⟩ | ⟨h, -⟩⟩ := (g.proj_eq_iff _ _).1 ha
      exacts [h, (hxs ⟨p, .inl h⟩).elim, (hxs ⟨p, .inr h⟩).elim]
    have hg := g.sameGerm_image_proj (K := g.proj ⁻¹' L) hx hx'
    rw [image_preimage_eq L g.proj_surjective] at hg
    obtain ⟨hc, hr⟩ := isHypersurfaceAt_iff.1 (hL.2 _ hx)
    exact ⟨isLocallyCube_of_sameGerm hg hc, (mem_rimSet_iff_rimSet_of_sameGerm hg).trans
      (hr.trans (g.mem_range_incl_iff hx'))⟩

end Split

end PLBlob

end
