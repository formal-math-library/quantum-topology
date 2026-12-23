/-
The systems of fields with the functors of the source.
-/
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.OfSystem
import Canon.Lemmas.StatementNotions.PLFields.GluedBoundary

/-!
# Strict systems of fields with string loci

In the source a field on a boundary restricts to a part if it is glued from a field on this part and
a field on the rest, and every field has a string locus.  The functors of a system of fields with
these two properties satisfy the laws of the source.

## Main definitions

* `PLBlob.SystemOfFields.IsStrict S`: a field on a boundary restricts to a part only together with
  the rest.
* `PLBlob.SystemOfFields.HasStringLoci S`: every field has a string locus.

## Main results

* `PLBlob.SystemOfFields.IsStrict.exists_toFieldMaps_eq`: the functors of a strict system of fields
  with string loci satisfy the laws of the source.
-/

open Function Set Topology PLTopology

noncomputable section

namespace PLBlob

variable {n k : ℕ}

/-- A part of a boundary meets the closure of the rest in its own boundary. -/
theorem apply_mem_range_rest_iff {X : Manifold (k + 1)} {Y R : Manifold k} {f : Y → X.boundary}
    {r : R → X.boundary} (hf : IsPL f) (hf' : Injective f) (h : range r = closure (range f)ᶜ)
    {y : Y} : f y ∈ range r ↔ y ∈ Y.rim := by
  rw [h, ← not_iff_not, ← Manifold.range_mem_nhds_iff hf hf', ← mem_interior_iff_mem_nhds,
    interior_eq_compl_closure_compl]
  rfl

/-- A part of a boundary and the closure of the rest cover the boundary and meet in their
boundaries. -/
theorem exists_isCover_part {X : Manifold (k + 2)} {Y R : Manifold (k + 1)} {f : Y → X.boundary}
    {r : R → X.boundary} (hf : IsPL f) (hf' : Injective f) (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range f)ᶜ) :
    ∃ (e : Y.boundary → Y.boundary) (e' : Y.boundary → R.boundary), IsCover f r e e' := by
  have hY {y : Y} : f y ∈ range r ↔ y ∈ Y.rim := apply_mem_range_rest_iff hf hf' h
  have hR : ∀ {q : R} {y : Y}, f y = r q → q ∈ R.rim := fun {q y} hqy => by
    by_contra hq
    have h1 := (Manifold.range_mem_nhds_iff hr hr').2 hq
    rw [← hqy] at h1
    obtain ⟨y', hy', h2⟩ := Y.dense_compl_rim.inter_nhds_nonempty (hf.continuous.continuousAt h1)
    exact hy' (hY.1 h2)
  obtain ⟨c, hc, hcr⟩ := exists_lift hr hr' (hf.comp Y.isPL_incl) fun b => hY.2 (mem_range_self b)
  have hcov (b : X.boundary) : b ∈ range f ∨ b ∈ range r :=
    (em (b ∈ range f)).imp_right fun hb => h.superset (subset_closure hb)
  have hiff (y : Y) (q : R) : f y = r q ↔ ∃ b, y = Y.incl b ∧ q = c b := by
    refine ⟨fun hyq => ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := hY.1 ⟨q, hyq.symm⟩
      exact ⟨b, rfl, hr' (hyq.symm.trans (hcr b).symm)⟩
    · rintro ⟨b, rfl, rfl⟩
      exact (hcr b).symm
  obtain ⟨e, e', -, -, he⟩ := exists_isCover hf hr hf' hr' hcov Y.isPL_incl hc Y.incl_injective
    (fun x y hxy => Y.incl_injective (hf' ((hcr x).symm.trans ((congrArg r hxy).trans (hcr y)))))
    mem_range_self (fun b => hR (hcr b).symm) hiff
  exact ⟨e, e', he⟩

namespace SystemOfFields

variable (S : SystemOfFields n)

/-- The system `S` is **strict**: a field on a boundary that restricts to a part `Y` restricts to
the closure `R` of the rest, too, so it is glued from its restrictions.

See more: morrison-walker-blob-complex p.52 -/
def IsStrict : Prop :=
  ∀ {k : ℕ} {X : Manifold (k + 1)} {Y : Manifold k} {f : Y → X.boundary}, IsPL f → Injective f →
    ∀ {b : S.Field X.boundary} {y : S.Field Y}, S.Restricts f b y →
      ∃ (R : Manifold k) (r : R → X.boundary), IsPL r ∧ Injective r ∧
        range r = closure (range f)ᶜ ∧ ∃ c, S.Restricts r b c

/-- The system `S` **has string loci**: for every field there is an embedded cell complex `K` such
that the field splits along all cuts that are transverse to `K`.

See more: morrison-walker-blob-complex p.58 -/
def HasStringLoci : Prop :=
  ∀ {k : ℕ} {W : Manifold (k + 1)} (w : S.Field W),
    ∃ K : Geometry.SimplicialComplex ℝ (Fin W.ambientDim → ℝ), K.faces.Finite ∧
      K.space ⊆ W.carrier ∧ ∀ {X : Manifold (k + 1)} (g : Gluing X W),
        IsTransverse W.carrier ((↑) '' g.cut) {C | ∃ s ∈ K.faces, convexHull ℝ ↑s = C} →
          ∃ x, S.Restricts g.proj w x

variable {S}

/-- A field on a boundary that restricts to a part and to the rest is glued from its
restrictions. -/
theorem restricts_fieldMaps_of_rest {X : Manifold (k + 1)} {Y R : Manifold k} {f : Y → X.boundary}
    {r : R → X.boundary} (hf : IsPL f) (hf' : Injective f) (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range f)ᶜ) {b : S.Field X.boundary} {y : S.Field Y} {c : S.Field R}
    (hy : S.Restricts f b y) (hc : S.Restricts r b c) :
    S.fieldMaps.Restricts f b y := by
  cases k with
  | zero =>
    have := discreteTopology_zero X.boundary
    rw [closure_eq_iff_isClosed.2 (isClosed_discrete _)] at h
    exact (S.restricts_fieldMaps_iff (.summand ⟨hf, hr, hf', hr', h ▸ isCompl_compl⟩)).2 hy
  | succ k =>
    obtain ⟨e, e', hcov⟩ := exists_isCover_part hf hf' hr hr' h
    obtain ⟨V, i, j, hs⟩ := exists_isSum Y R
    have hi : (gluingOfCover hs hcov).proj ∘ i = f := funext (gluingOfCover_proj_left hs hcov)
    have hj : (gluingOfCover hs hcov).proj ∘ j = r := funext (gluingOfCover_proj_right hs hcov)
    obtain ⟨v, hv, hv'⟩ := S.exists_sum hs y c
    rw [← hi]
    exact ((S.restricts_fieldMaps_iff (.glue _)).2 (S.restricts_sum hs hv hv' (by rwa [hi])
      (by rwa [hj]))).comp ((S.restricts_fieldMaps_iff (.summand hs)).2 hv)

/-- In a strict system the restrictions to the parts of a boundary are those of the functors. -/
theorem IsStrict.restricts_fieldMaps (hS : S.IsStrict) {X : Manifold (k + 1)} {Y : Manifold k}
    {f : Y → X.boundary} (hf : IsPL f) (hf' : Injective f) {x : S.Field X} {y : S.Field Y}
    (hy : S.Restricts (X.incl ∘ f) x y) :
    S.fieldMaps.Restricts (X.incl ∘ f) x y := by
  replace hy := S.restricts_of_comp hf (S.restricts_bd x) hy
  obtain ⟨R, r, hr, hr', h, c, hc⟩ := hS hf hf' hy
  exact ((S.restricts_fieldMaps_iff (.incl X)).2 (S.restricts_bd x)).comp
    (restricts_fieldMaps_of_rest hf hf' hr hr' h hy hc)

/-- If the functors of a system of fields with string loci determine the restrictions to the parts
of boundaries, they satisfy the laws of the source. -/
theorem exists_toFieldMaps_eq
    (hS : ∀ {k : ℕ} {X : Manifold (k + 1)} {Y : Manifold k} {f : Y → X.boundary}, IsPL f →
      Injective f → ∀ {x : S.Field X} {y : S.Field Y}, S.Restricts (X.incl ∘ f) x y →
        S.fieldMaps.Restricts (X.incl ∘ f) x y)
    (hK : S.HasStringLoci) : ∃ F : FieldFunctors n, F.toFieldMaps = S.fieldMaps :=
  ⟨{  toFieldMaps := S.fieldMaps
      isEmpty_field := S.isEmpty_field
      nonempty_field := S.nonempty_field
      restricts_unique := fun h h' =>
        S.restricts_unique (S.restricts_of_fieldMaps h) (S.restricts_of_fieldMaps h')
      dom_glue_iff := fun g x => by
        constructor
        · intro hx
          obtain ⟨y, hy, hy'⟩ := (S.exists_restricts_proj_iff g x).1 hx
          exact ⟨y, hS g.isPL_fst g.fst_injective hy, hS g.isPL_snd g.snd_injective hy'⟩
        · rintro ⟨y, hy, hy'⟩
          exact (S.exists_restricts_proj_iff g x).2
            ⟨y, S.restricts_of_fieldMaps hy, S.restricts_of_fieldMaps hy'⟩
      mem_glue := fun g _ _ h => (S.mem_glue_fieldMaps_iff g).2 (S.restricts_of_fieldMaps h)
      bd_eq_of_mem_glue := fun g w w' x x' hw hw' h =>
        (S.restricts_incl_iff.1 (S.restricts_boundary_glue g ((S.mem_glue_fieldMaps_iff g).1 hw)
          ((S.mem_glue_fieldMaps_iff g).1 hw') (S.restricts_bd x) (S.restricts_incl_iff.2 h.symm)
            (S.restricts_bd w))).symm
      exists_extendedIsotopic := fun g w R r hr hr' h hw => by
        obtain ⟨w', x, hx, hw⟩ := S.exists_eqvGen_glue g w R r hr hr' h
          (hw.imp fun c hc => S.restricts_of_fieldMaps hc)
        exact ⟨x, w', (S.mem_glue_fieldMaps_iff g).2 hx, S.extendedIsotopic_fieldMaps_iff.2 hw⟩
      mem_product := fun hπ _ _ h => (S.mem_product_fieldMaps_iff hπ).2 (S.restricts_of_fieldMaps h)
      exists_mem_product := fun hπ hk hh hinj hY y =>
        (S.exists_productField hk hπ hh hinj hY y).imp fun x => (S.mem_product_fieldMaps_iff hπ).2
      exists_stringLocus := fun w => (hK w).imp fun K h => ⟨h.1, h.2.1, fun g hg =>
        (h.2.2 g hg).imp fun x => (S.mem_glue_fieldMaps_iff g).2⟩ }, rfl⟩

/-- **The functors of a strict system of fields with string loci** satisfy the laws of the
source. -/
theorem IsStrict.exists_toFieldMaps_eq (hS : S.IsStrict) (hK : S.HasStringLoci) :
    ∃ F : FieldFunctors n, F.toFieldMaps = S.fieldMaps :=
  SystemOfFields.exists_toFieldMaps_eq hS.restricts_fieldMaps hK

end SystemOfFields

end PLBlob

end
