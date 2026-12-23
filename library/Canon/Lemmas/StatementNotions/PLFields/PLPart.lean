import Canon.Lemmas.StatementNotions.PLManifold.Descent
import Canon.Lemmas.StatementNotions.PLProducts.Intervals
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# Restriction along piecewise-linear maps

The restrictions of a system of fields along maps that are not piecewise linear carry no
information: without them it is a system of fields still.

## Main definitions

* `PLBlob.SystemOfFields.plPart S`: the system `S` with the restrictions along piecewise-linear maps
  alone.
-/

open Set

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- A map on a glued manifold is piecewise linear if it is so before the gluing. -/
theorem Gluing.isPL_of_comp_proj {X W : Manifold (k + 1)} (g : Gluing X W) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set V} {f : W → Q} (hf : IsPL (f ∘ g.proj)) :
    IsPL f :=
  isPL_of_comp (n := 0) X.isCompact X.isLocallyCube (g.isPL_proj.comp isPL_prod_snd)
    (fun w => let ⟨x, hx⟩ := g.proj_surjective w
      ⟨⟨((stdSimplex.vertex 0).1, x), (stdSimplex.vertex 0).2, x.2⟩, hx⟩) (hf.comp isPL_prod_snd)

theorem CollaringHomeo.isPL_base {M : Manifold (k + 1)} (C : CollaringHomeo M) : IsPL C.base := by
  refine PLTopology.isPL_of_comp_injective (C.isSum.isPL_left.comp M.isPL_incl)
    (C.isSum.injective_left.comp M.incl_injective) ?_
  rw [show (C.inl ∘ M.incl) ∘ C.base = C.sum.incl ∘ C.glue.fst from funext C.inl_base]
  exact C.sum.isPL_incl.comp C.glue.isPL_fst

/-- A system of fields, with the restrictions along piecewise-linear maps alone. -/
def SystemOfFields.plPart {n : ℕ} (S : SystemOfFields n) : SystemOfFields n where
  Field := S.Field
  Restricts f x z := IsPL f ∧ S.Restricts f x z
  isEmpty_field := S.isEmpty_field
  nonempty_field := S.nonempty_field
  restricts_id x := ⟨isPL_id, S.restricts_id x⟩
  restricts_unique h h' := S.restricts_unique h.2 h'.2
  restricts_comp h h' := ⟨h.1.comp h'.1, S.restricts_comp h.2 h'.2⟩
  restricts_of_comp hg h h' := ⟨hg, S.restricts_of_comp hg h.2 h'.2⟩
  restricts_of_range_eq hf hr h h' hz := ⟨hz.1, S.restricts_of_range_eq hf hr h.2 h'.2 hz.2⟩
  exists_restricts_homeo e x := (S.exists_restricts_homeo e x).imp fun _ h => ⟨e.isPL, h⟩
  exists_restricts_boundary {_ X} x :=
    (S.exists_restricts_boundary x).imp fun _ h => ⟨X.isPL_incl, h⟩
  exists_restricts_summand h z :=
    (S.exists_restricts_summand h z).imp fun _ h' => ⟨h.isPL_left, h'⟩
  exists_sum h x y :=
    (S.exists_sum h x y).imp fun _ h' => ⟨⟨h.isPL_left, h'.1⟩, h.isPL_right, h'.2⟩
  restricts_sum h hx hy hfx hfy :=
    ⟨PLTopology.IsSum.isPL_of_comp h hfx.1 hfy.1, S.restricts_sum h hx.2 hy.2 hfx.2 hfy.2⟩
  existsUnique_glue g x y h h' :=
    let ⟨w, hw, hu⟩ := S.existsUnique_glue g x y h.2 h'.2
    ⟨w, ⟨g.isPL_proj, hw⟩, fun w' h => hu w' h.2⟩
  exists_restricts_seam {_ X _} g w x h :=
    (S.exists_restricts_seam g w x h.2).imp fun _ h => ⟨X.isPL_incl.comp g.isPL_fst, h⟩
  restricts_glue g _ _ _ _ hw hv := ⟨g.isPL_of_comp_proj hv.1, S.restricts_glue g hw.2 hv.2⟩
  restricts_boundary_glue g _ _ _ _ _ _ h h' hb hb' hc :=
    ⟨hc.1, S.restricts_boundary_glue g h.2 h'.2 hb.2 hb'.2 hc.2⟩
  exists_productField hk h hh hi hp y :=
    (S.exists_productField hk h hh hi hp y).imp fun _ h' => ⟨h.isPL, h'⟩
  exists_splitting_near g w ε hε :=
    let ⟨e, x, h, h'⟩ := S.exists_splitting_near g w ε hε
    ⟨e, x, h, e.isPL.comp g.isPL_proj, h'⟩
  exists_isMeagre_restricts_sublevel h hh x :=
    (S.exists_isMeagre_restricts_sublevel h hh x).imp fun _ hT => ⟨hT.1, fun t ht L i hi hinj hr =>
      (hT.2 t ht L i hi hinj hr).imp fun _ h => ⟨hi, h⟩⟩
  exists_eqvGen_glue {_ _ W} g w R r hr hinj hrr hc := by
    obtain ⟨w', x, h, h'⟩ := S.exists_eqvGen_glue g w R r hr hinj hrr (hc.imp fun _ h => h.2)
    refine ⟨w', x, ⟨g.isPL_proj, h⟩, h'.mono fun u u' => Or.imp ?_ ?_⟩
    · exact fun ⟨e, he, h⟩ => ⟨e, he, e.isPL, h⟩
    · exact fun ⟨C, y, c, hy, hc, hl, hr⟩ => ⟨C, y, c, ⟨W.isPL_incl.comp C.isPL_base, hy⟩,
        ⟨C.isProduct_proj.isPL, hc⟩, ⟨C.glue.isPL_proj.comp C.isSum.isPL_left, hl⟩,
        C.glue.isPL_proj.comp C.isSum.isPL_right, hr⟩

end PLBlob

end
