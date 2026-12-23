/-
A compact three-manifold has a two-coloured pattern on its boundary.
-/
import Canon.Lemmas.Manifold3.ColourCover.Basic
import Canon.Lemmas.Manifold3.ColourCover.Existence.Caps
import Canon.Lemmas.Manifold3.ColourCover.Existence.OctantChart
import Canon.Lemmas.Manifold3.ColourCover.Proofs.BoundaryComplex

/-!
# Patterns exist

Triangulate the boundary components that are not tori: the shaded discs are the tiles of the
triangles, the plain ones the caps of the vertices, and the squares lie along the edges.

## Main results

* `Manifold3.exists_colourPattern`.
-/

noncomputable section

open Set Topology TopManifold
open AbstractSimplicialComplex (closedFace)
open scoped unitInterval

namespace Manifold3

/-- **A compact three-manifold has a pattern** with a shaded disc on every boundary component that
is not a torus and no disc on the tori. -/
theorem exists_colourPattern (N : Type) [TopologicalSpace N] [CompactSpace N]
    (hN : IsTopologicalManifold 3 N) :
    ∃ P : ColourPattern N,
      (∀ x ∈ boundary 3 N,
        IsEmpty (connectedComponentIn (boundary 3 N) x ≃ₜ Circle × Circle) →
          ∃ f, P.colour f = true ∧ (connectedComponentIn (boundary 3 N) x ∩ P.face f).Nonempty) ∧
      ∀ x ∈ boundary 3 N,
        Nonempty (connectedComponentIn (boundary 3 N) x ≃ₜ Circle × Circle) →
          ∀ f, Disjoint (connectedComponentIn (boundary 3 N) x) (P.face f) := by
  classical
  obtain ⟨n, K, h, O, hh, hO, hOB, hB, hK, hb⟩ := BoundaryComplex.exists_complex hN
  have hsub : range h ⊆ boundary 3 N := hOB ▸ inter_subset_right
  let Face := {t : Finset (Fin n) // t ∈ K.faces ∧ t.card = 3} ⊕ Fin n
  let col : Face → Bool := Sum.elim (fun _ => true) fun _ => false
  let face : Face → Set N :=
    Sum.elim (fun t => h '' SurfaceTiles.tile K t.1) fun v => h '' SurfaceTiles.cap K v
  have hface : ∀ f, face f ⊆ range h := by
    rintro (t | v) <;> exact image_subset_range _ _
  -- the two coloured sets
  let S : Bool → Set N := fun b => {y | ∃ f, col f = b ∧ y ∈ face f}
  have hS : ∀ b, S b ⊆ boundary 3 N := fun b y ⟨f, _, hy⟩ => hsub (hface f hy)
  have hSh : ∀ z, (h z ∈ S true ↔ SurfaceTiles.IsTiled K z) ∧
      (h z ∈ S false ↔ SurfaceTiles.IsCapped K z) := fun z => by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨t | v, hc, w, hw, hwz⟩
      · exact ⟨t.1, t.2.1, t.2.2, hh.injective hwz ▸ hw⟩
      · exact absurd hc (by simp [col])
    · rintro ⟨t, ht, h3, hz⟩
      exact ⟨.inl ⟨t, ht, h3⟩, rfl, mem_image_of_mem h hz⟩
    · rintro ⟨t | v, hc, w, hw, hwz⟩
      · exact absurd hc (by simp [col])
      · exact ⟨v, hh.injective hwz ▸ hw⟩
    · rintro ⟨v, hz⟩
      exact ⟨.inr v, rfl, mem_image_of_mem h hz⟩
  -- a planar map on the complex as one on the boundary
  have hlift : ∀ (z : K.stdRealization) (U : Set K.stdRealization)
      (f : K.stdRealization → ℝ × ℝ), IsOpen U → z ∈ U → ContinuousOn f U → InjOn f U →
      (∀ w ∈ U, (SurfaceTiles.IsTiled K w ↔ 0 ≤ (f w).1 ∧ (f w).2 ≤ 0) ∧
        (SurfaceTiles.IsCapped K w ↔ 0 ≤ (f w).2)) →
      ∃ φ : OpenPartialHomeomorph N (EuclideanQuadrant 3), h z ∈ φ.source ∧
        ∀ y ∈ φ.source, (y ∈ S true ↔ (φ y).1 0 = 0) ∧ (y ∈ S false ↔ (φ y).1 1 = 0) := by
    intro z U f hU hzU hf hi hspec
    obtain ⟨V, hV, rfl⟩ := hh.isInducing.isOpen_iff.1 hU
    have : Nonempty K.stdRealization := ⟨z⟩
    let inv := Function.invFun h
    have hmem : ∀ y ∈ (V ∩ O) ∩ boundary 3 N, ∃ w ∈ h ⁻¹' V, h w = y ∧ inv y = w := fun y hy => by
      obtain ⟨w, rfl⟩ := hOB.subset ⟨hy.1.2, hy.2⟩
      exact ⟨w, hy.1.1, rfl, Function.leftInverse_invFun hh.injective w⟩
    have hinv : ContinuousOn inv ((V ∩ O) ∩ boundary 3 N) := by
      refine hh.isInducing.continuousOn_iff.2 (continuousOn_id.congr fun y hy => ?_)
      obtain ⟨w, -, rfl, e⟩ := hmem y hy
      show h (inv (h w)) = h w
      rw [e]
    refine OctantChart.exists_chart_of_planar (hS _) (hS _) (hsub (mem_range_self z))
      (hV.inter hO) ⟨hzU, (hOB.symm.subset (mem_range_self z)).1⟩ (f := f ∘ inv)
      (hf.comp hinv fun y hy => ?_) ?_ fun y hy => ?_
    · obtain ⟨w, hw, -, e⟩ := hmem y hy
      exact e ▸ hw
    · intro y hy y' hy' eq
      obtain ⟨w, hw, rfl, e⟩ := hmem y hy
      obtain ⟨w', hw', rfl, e'⟩ := hmem y' hy'
      simp only [Function.comp_apply, e, e'] at eq
      rw [hi hw hw' eq]
    · obtain ⟨w, hw, rfl, e⟩ := hmem y hy
      simp only [Function.comp_apply, e]
      exact ⟨(hSh w).1.trans (hspec w hw).1, (hSh w).2.trans (hspec w hw).2⟩
  have hmeets : ∀ t (h3 : t.card = 3) (v : Fin n) (ht : t ∈ K.faces),
      (face (.inl ⟨t, ht, h3⟩) ∩ face (.inr v)).Nonempty ↔ v ∈ t := fun t h3 v ht => by
    refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, z', hz', e⟩ => ?_, fun hv => ?_⟩
    · rw [hh.injective e] at hz'
      exact (SurfaceTiles.mem_tile_inter_cap hK h3 hz hz').1
    · obtain ⟨α, -, hαr⟩ := SurfaceTiles.exists_arc hK ht h3 hv
      exact ⟨h (α 0), ⟨α 0, (hαr.subset (mem_range_self 0)).1, rfl⟩,
        ⟨α 0, (hαr.subset (mem_range_self 0)).2, rfl⟩⟩
  refine ⟨
    { Face := Face
      finite_face := inferInstance
      colour := col
      face := face
      exists_disc := ?_
      face_subset := fun f => (hface f).trans hsub
      disjoint_face := ?_
      inter_arc := ?_
      ncard_shaded := ?_
      ncard_plain := ?_
      ncard_shaded_pair := ?_
      exists_octantChart := ?_
      exists_square := ?_
      exists_square_of_quad := ?_ }, fun x hx hne => ?_, fun x hx hne f => ?_⟩
  · rintro (⟨t, ht, h3⟩ | v)
    · obtain ⟨e, he, her⟩ := SurfaceTiles.exists_disc_tile hK ht h3
      exact ⟨h ∘ e, hh.comp he, by rw [range_comp, her]; rfl⟩
    · obtain ⟨e, he, her⟩ := SurfaceTiles.exists_disc_cap hK hb v
      exact ⟨h ∘ e, hh.comp he, by rw [range_comp, her]; rfl⟩
  · rintro (⟨t, ht, h3⟩ | v) (⟨u, hu, hu3⟩ | w) hne hc
    · exact (disjoint_image_iff hh.injective).2
        (SurfaceTiles.disjoint_tile hK h3 hu3 fun e => hne (by subst e; rfl))
    · simp [col] at hc
    · simp [col] at hc
    · exact (disjoint_image_iff hh.injective).2
        (SurfaceTiles.disjoint_cap fun e => hne (e ▸ rfl))
  · rintro (⟨t, ht, h3⟩ | v) (⟨u, hu, hu3⟩ | w) hc hmeet
    · simp [col] at hc
    · obtain ⟨_, ⟨z, hz, rfl⟩, z', hz', e⟩ := hmeet
      rw [hh.injective e] at hz'
      obtain ⟨α, hα, hαr⟩ :=
        SurfaceTiles.exists_arc hK ht h3 (SurfaceTiles.mem_tile_inter_cap hK h3 hz hz').1
      exact ⟨h ∘ α, hh.comp hα, by rw [range_comp, hαr, image_inter hh.injective]; rfl⟩
    · obtain ⟨_, ⟨z, hz, rfl⟩, z', hz', e⟩ := hmeet
      rw [hh.injective e] at hz'
      obtain ⟨α, hα, hαr⟩ :=
        SurfaceTiles.exists_arc hK hu hu3 (SurfaceTiles.mem_tile_inter_cap hK hu3 hz' hz).1
      exact ⟨h ∘ α, hh.comp hα, by
        rw [range_comp, hαr, image_inter hh.injective, inter_comm]; rfl⟩
    · simp [col] at hc
  · rintro (⟨t, ht, h3⟩ | v) hc
    · have heq : {g : Face | col g = false ∧
          (face (.inl ⟨t, ht, h3⟩) ∩ face g).Nonempty} = Sum.inr '' (t : Set (Fin n)) := by
        ext g
        rcases g with u | w
        · simp [col]
        · rw [mem_ofPred_eq, Sum.inr_injective.mem_set_image, Finset.mem_coe]
          exact ⟨fun hw => (hmeets t h3 w ht).1 hw.2, fun hw => ⟨rfl, (hmeets t h3 w ht).2 hw⟩⟩
      rw [heq, ncard_image_of_injective _ Sum.inr_injective, ncard_coe_finset, h3]
    · simp [col] at hc
  · rintro (⟨t, ht, h3⟩ | v) (u | w) hne hc hc'
    · simp [col] at hc
    · simp [col] at hc
    · simp [col] at hc'
    · refine le_trans (ncard_le_ncard_of_injOn
        (fun f => Sum.elim (fun t => t.1) (fun _ => ∅) f) ?_ ?_ (Set.toFinite _))
        (SurfaceTiles.ncard_common_le hK hb (v := v) (w := w) fun e => hne (e ▸ rfl))
      · rintro (⟨t, ht, h3⟩ | u)
          ⟨hc, ⟨_, ⟨z, hz, rfl⟩, z₁, hz₁, e₁⟩, _, ⟨z', hz', rfl⟩, z₂, hz₂, e₂⟩
        · rw [hh.injective e₁] at hz₁
          rw [hh.injective e₂] at hz₂
          exact ⟨ht, h3, (SurfaceTiles.mem_tile_inter_cap hK h3 hz hz₁).1,
            (SurfaceTiles.mem_tile_inter_cap hK h3 hz' hz₂).1⟩
        · simp [col] at hc
      · rintro (t | u) hf (t' | u') hf' e
        · exact congrArg Sum.inl (Subtype.ext e)
        · simp [col] at hf'
        · simp [col] at hf
        · simp [col] at hf
  · rintro (⟨t, ht, h3⟩ | v) (⟨u, hu, hu3⟩ | w) hne hc hc'
    · refine le_trans (ncard_le_ncard (t := Sum.inr '' ((t ∩ u : Finset (Fin n)) : Set (Fin n))) ?_
        (Set.toFinite _)) ?_
      · rintro (r | x) ⟨hg, hx, hx'⟩
        · simp [col] at hg
        · exact mem_image_of_mem _
            (Finset.mem_inter.2 ⟨(hmeets t h3 x ht).1 hx, (hmeets u hu3 x hu).1 hx'⟩)
      · rw [ncard_image_of_injective _ Sum.inr_injective, ncard_coe_finset]
        by_contra hlt
        exact hne (by
          obtain rfl : t = u := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by omega)).symm.trans (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by omega))
          rfl)
    · simp [col] at hc'
    · simp [col] at hc
    · simp [col] at hc
  · intro x
    by_cases hx : x ∈ boundary 3 N
    · by_cases hxB : x ∈ range h
      · obtain ⟨z, rfl⟩ := hxB
        by_cases hz : ∃ v, 7 / 10 < (z : Fin n → ℝ) v
        · -- inside a cap
          obtain ⟨v, hv⟩ := hz
          obtain ⟨U, f, hU, hxU, hf, hi, hsign⟩ :=
            OctantChart.exists_planar hx (s := -1) (s' := 1) (by norm_num) one_ne_zero
          let U' : Set K.stdRealization := h ⁻¹' U ∩ {w | 7 / 10 < (w : Fin n → ℝ) v}
          refine hlift z U' (f ∘ h) ((hU.preimage hh.continuous).inter
              (isOpen_lt continuous_const (SurfaceTiles.continuous_coord v))) ⟨hxU, hv⟩
            (hf.comp hh.continuous.continuousOn fun w hw => ⟨hw.1, hsub (mem_range_self w)⟩)
            (fun a ha b hb' e => hh.injective
              (hi ⟨ha.1, hsub (mem_range_self a)⟩ ⟨hb'.1, hsub (mem_range_self b)⟩ e))
            fun w ⟨_, (hw : 7 / 10 < (w : Fin n → ℝ) v)⟩ => ?_
          have h1 : (f (h w)).1 * (-1) > 0 := (hsign (h w)).1
          have h2 : (f (h w)).2 * 1 > 0 := (hsign (h w)).2
          refine ⟨iff_of_false ?_ fun h' => ?_, iff_of_true ⟨v, hw.le⟩ ?_⟩
          · rintro ⟨t, -, h3, hwt⟩
            obtain ⟨-, he⟩ := SurfaceTiles.mem_tile_inter_cap hK h3 (v := v) hwt hw.le
            linarith
          · linarith [show 0 ≤ (f (h w)).1 from h'.1]
          · show 0 ≤ (f (h w)).2
            linarith
        · push Not at hz
          obtain ⟨a, b, c, -⟩ := SurfaceTiles.exists_triangle hK z
          obtain ⟨v, -, hv⟩ :=
            (Finset.univ : Finset (Fin n)).exists_max_image (fun i => (z : Fin n → ℝ) i)
              ⟨a, Finset.mem_univ a⟩
          obtain ⟨U, f, hU, hzU, hf, hi, hspec⟩ :=
            SurfaceTiles.exists_planarMap hK hb (fun i => hv i (Finset.mem_univ i)) (hz v)
          exact hlift z U f hU hzU hf hi fun w hw => ⟨(hspec w hw).1, (hspec w hw).2.1⟩
      · -- on a torus
        obtain ⟨U, f, hU, hxU, hf, hi, hsign⟩ :=
          OctantChart.exists_planar hx (s := -1) (s' := -1) (by norm_num) (by norm_num)
        have := hN.t2Space
        have hclosed : IsClosed (range h) := (isCompact_range hh.continuous).isClosed
        refine OctantChart.exists_chart_of_planar (hS true) (hS false) hx
          (hU.inter hclosed.isOpen_compl) ⟨hxU, hxB⟩
          (hf.mono (inter_subset_inter_left _ inter_subset_left))
          (hi.mono (inter_subset_inter_left _ inter_subset_left)) fun y hy => ?_
        have hne : ∀ b, y ∉ S b := fun b ⟨g, _, hg⟩ => hy.1.2 (hface g hg)
        exact ⟨iff_of_false (hne _) fun h' => by linarith [(hsign y).1, h'.1],
          iff_of_false (hne _) fun h' => by linarith [(hsign y).2, h']⟩
    · exact OctantChart.exists_chart_of_notMem hN (hS true) (hS false) hx
  · intro x hx hno
    by_cases hxB : x ∈ range h
    · obtain ⟨z, rfl⟩ := hxB
      refine .inr ?_
      have hnS : ∀ b, h z ∉ S b := fun b ⟨f, _, hf⟩ => hno f hf
      obtain ⟨q, hq, hzq, hspec⟩ := SurfaceTiles.exists_square hK hb
        (fun ht => hnS true ((hSh z).1.2 ht)) (fun hc => hnS false ((hSh z).2.2 hc))
      refine ⟨h ∘ q, hh.comp hq, (range_comp_subset_range q h).trans hsub, ?_, fun s => ?_⟩
      · rw [range_comp]
        exact mem_image_of_mem h hzq
      · exact ⟨(hSh (q s)).1.trans (hspec s).1, (hSh (q s)).2.trans (hspec s).2⟩
    · refine .inl fun f => Disjoint.mono_right (hface f) (disjoint_left.2 fun y hy hyB => hxB ?_)
      rw [hB] at hyB ⊢
      exact ⟨hx, by rw [connectedComponentIn_eq hy]; exact hyB.2⟩
  · rintro (⟨t, ht, h3⟩ | v) (⟨u, hu, hu3⟩ | v') (r | w) (r' | w') hf hg c₁ c₂ c₃ c₄ m₁ m₂ m₃ m₄
    all_goals first | (simp [col] at c₁; done) | (simp [col] at c₂; done) |
      (simp [col] at c₃; done) | (simp [col] at c₄; done) | skip
    have hw : w ≠ w' := fun e => hg (e ▸ rfl)
    have hwt := (hmeets t h3 w ht).1 m₁
    have hwt' := (hmeets t h3 w' ht).1 m₂
    have hwu := (hmeets u hu3 w hu).1 m₃
    have hwu' := (hmeets u hu3 w' hu).1 m₄
    have hthird : ∀ s : Finset (Fin n), s.card = 3 → w ∈ s → w' ∈ s →
        ∃ i, i ≠ w' ∧ i ≠ w ∧ ({w', w, i} : Finset (Fin n)) = s := fun s hs hw₁ hw₂ => by
      obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({w', w} : Finset (Fin n)).card < s.card by
          rw [Finset.card_pair hw.symm, hs]; norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
      refine ⟨i, hi'.1, hi'.2, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · simp [Finset.insert_subset_iff, hw₁, hw₂, hi]
      · rw [hs, Finset.card_eq_three.2 ⟨w', w, i, hw.symm, Ne.symm hi'.1, Ne.symm hi'.2, rfl⟩]
    obtain ⟨e, he₁, he₂, rfl⟩ := hthird t h3 hwt hwt'
    obtain ⟨d, hd₁, hd₂, rfl⟩ := hthird u hu3 hwu hwu'
    have hde : d ≠ e := by
      rintro rfl
      exact hf rfl
    obtain ⟨q, hq, hspec, ⟨q0, q1, q2, q3⟩, -⟩ :=
      SurfaceTiles.exists_edgeSquare (K := K) hw.symm hde ⟨hd₁, hd₂, hu⟩ ⟨he₁, he₂, ht⟩
    exact ⟨h ∘ q, hh.comp hq, (range_comp_subset_range q h).trans hsub,
      fun s => ⟨(hSh (q s)).1.trans (hspec s).1, (hSh (q s)).2.trans (hspec s).2⟩,
      fun x => mem_image_of_mem h (q0 x), fun x => mem_image_of_mem h (q1 x),
      fun x => mem_image_of_mem h (q2 x), fun x => mem_image_of_mem h (q3 x)⟩
  · have hxB : x ∈ range h := hB.symm ▸ ⟨hx, hne⟩
    obtain ⟨z, rfl⟩ := hxB
    obtain ⟨a, b, c, hab, hac, hbc, habc, hout⟩ := SurfaceTiles.exists_triangle hK z
    have h3 : ({a, b, c} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
    obtain ⟨α, -, hαr⟩ := SurfaceTiles.exists_arc hK habc h3 (Finset.mem_insert_self a {b, c})
    have hα : α 0 ∈ SurfaceTiles.tile K {a, b, c} := (hαr.subset (mem_range_self 0)).1
    refine ⟨.inl ⟨_, habc, h3⟩, rfl, h (α 0), ?_, mem_image_of_mem h hα⟩
    let Z : Set K.stdRealization := Subtype.val ⁻¹' closedFace ({a, b, c} : Finset (Fin n))
    have hZ : IsPreconnected Z := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (AbstractSimplicialComplex.closedFace_subset_realization K habc)]
      exact (AbstractSimplicialComplex.convex_closedFace _).isPreconnected
    refine (hZ.image h hh.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem h (show z ∈ Z from ?_)) ((image_subset_range h Z).trans hsub)
      (mem_image_of_mem h (show α 0 ∈ Z from ?_))
    · exact ⟨K.realization_subset_stdSimplex z.2, hout⟩
    · exact ⟨K.realization_subset_stdSimplex (α 0).2, fun i hi =>
        SurfaceTiles.eq_zero_of_pos hK h3 (fun j hj => lt_of_lt_of_le (by norm_num) (hα j hj).1) hi⟩
  · refine disjoint_left.2 fun y hy hyf => ?_
    have hyB := hface f hyf
    rw [hB] at hyB
    obtain ⟨-, hy2⟩ := hyB
    rw [← connectedComponentIn_eq hy] at hy2
    exact hy2.elim hne.some

end Manifold3
