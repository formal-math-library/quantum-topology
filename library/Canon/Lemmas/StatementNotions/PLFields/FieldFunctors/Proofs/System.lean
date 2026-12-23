/-
The system of fields with given functors.
-/
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.FieldLevels
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Compatible
import Canon.Lemmas.StatementNotions.PLFields.GluingCuts
import Canon.Lemmas.StatementNotions.PLFields.Proofs.TransversePerturbations

/-!
# The system of fields with given functors

Functors of fields and maps between them that satisfy the laws come from a system of fields: a field
pulls back along a map if it does so by these maps.

## Main definitions

* `PLBlob.FieldFunctors.system F`: the system of fields with the functors `F`.
-/

open Function Set PLTopology
open scoped Manifold

noncomputable section

namespace PLBlob

namespace FieldFunctors

variable {n k : ℕ} (F : FieldFunctors n)

/-- The cells of a finite complex are finitely many compact polyhedra. -/
theorem isCompactPolyhedron_cells {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Geometry.SimplicialComplex ℝ V} (hK : K.faces.Finite) :
    {C | ∃ s ∈ K.faces, convexHull ℝ (s : Set V) = C}.Finite ∧
      ∀ C ∈ {C | ∃ s ∈ K.faces, convexHull ℝ (s : Set V) = C},
        Geometry.SimplicialComplex.IsCompactPolyhedron C :=
  ⟨hK.image _, by
    rintro _ ⟨s, -, rfl⟩
    exact Canon.GluingSpines.isCompactPolyhedron_convexHull s.finite_toSet⟩

/-- Fields split along small perturbations of every cut. -/
theorem exists_restricts_near {X W : Manifold (k + 1)} (g : Gluing X W) (w : F.Field W) {ε : ℝ}
    (hε : 0 < ε) : ∃ (e : W.Homeo W) (x : F.Field X), (∀ p, dist (e p) p < ε) ∧
      F.Restricts (e ∘ g.proj) w x := by
  obtain ⟨K, hK, -, hw⟩ := F.exists_stringLocus w
  obtain ⟨h, h'⟩ := isCompactPolyhedron_cells hK
  obtain ⟨e, he, ht⟩ := exists_homeo_isTransverse g h h' hε
  obtain ⟨x, hx⟩ := hw (g.trans e) (by rwa [g.cut_trans])
  exact ⟨e, x, he, .glue (g.trans e) hx⟩

/-- Fields restrict to the parts below the levels of a piecewise-linear function, outside a finite
set of levels. -/
theorem exists_finite_restricts_sublevel {X : Manifold k} {h : X → ℝ}
    (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h) (x : F.Field X) : ∃ T : Set ℝ, T.Finite ∧ ∀ t ∉ T,
      ∀ (L : Manifold k) (i : L → X), IsPL i → Injective i → range i = {p | h p ≤ t} →
        ∃ y, F.Restricts i x y := by
  cases k with
  | zero =>
    refine ⟨∅, finite_empty, fun t _ L i hi hi' _ => ?_⟩
    have := discreteTopology_zero X
    obtain ⟨R, j, hij⟩ := Manifold.exists_isSum hi hi' (isClopen_discrete _)
    exact ⟨_, .left hij x⟩
  | succ k =>
    obtain ⟨K, hK, -, hx⟩ := F.exists_stringLocus x
    obtain ⟨hK, hK'⟩ := isCompactPolyhedron_cells hK
    obtain ⟨T, hT, hTx⟩ := exists_finite_isTransverse_level X hh hK hK'
    obtain ⟨T', hT', hTX⟩ := exists_finite_isCover_level X hh
    refine ⟨T ∪ T', hT.union hT', fun t ht L i hi hi' hit => ?_⟩
    obtain ⟨M, M', N, a, b, c, c', hab, ha, hb⟩ := hTX t fun h => ht (.inr h)
    obtain ⟨Z, u, v, huv⟩ := exists_isSum M M'
    obtain ⟨g, rfl, rfl⟩ : ∃ g : Gluing Z X, g.proj ∘ u = a ∧ g.proj ∘ v = b :=
      ⟨gluingOfCover huv hab, funext (gluingOfCover_proj_left huv hab),
        funext (gluingOfCover_proj_right huv hab)⟩
    obtain ⟨z, hz⟩ := hx g (by
      rw [g.cut_eq_level huv hab.injective_left hab.injective_right ha hb]
      exact hTx t fun h => ht (.inl h))
    obtain ⟨e, rfl⟩ := IsPiece.exists_homeo (a := g.proj ∘ u) (a' := i)
      ⟨hab.isPL_left, hab.injective_left, ha⟩ ⟨hi, hi', hit⟩
    exact ⟨_, .comp (.comp (.glue g hz) (.left huv z)) (F.restricts_map_symm e.symm _)⟩

/-- The system of fields with the functors `F`: a field pulls back along a map as far as the maps
between fields tell. -/
def system : SystemOfFields n where
  Field := F.Field
  Restricts := F.Restricts
  isEmpty_field := F.isEmpty_field
  nonempty_field := F.nonempty_field
  restricts_id := F.restricts_id
  restricts_unique := F.restricts_unique
  restricts_comp := .comp
  restricts_of_comp := .of_comp
  restricts_of_range_eq := .of_range
  exists_restricts_homeo e x := ⟨_, F.restricts_map_symm e.symm x⟩
  exists_restricts_boundary x := ⟨_, .boundary x⟩
  exists_restricts_summand h z := ⟨_, .left h z⟩
  exists_sum h x y := ⟨_, F.restricts_sum_symm h (x, y)⟩
  restricts_sum := .of_sum
  existsUnique_glue g x y h h' := by
    have hx := (F.dom_glue_iff g).2 ⟨y, h, h'⟩
    exact ⟨_, .glue g (Part.get_mem hx), fun w hw =>
      Part.mem_unique (F.mem_glue g hw) (Part.get_mem hx)⟩
  exists_restricts_seam g w x hw := by
    obtain ⟨y, hy, -⟩ := (F.dom_glue_iff g).1 (Part.dom_iff_mem.2 ⟨w, F.mem_glue g hw⟩)
    exact ⟨y, hy⟩
  restricts_glue g := .of_glue g
  restricts_boundary_glue g w w' x x' b c hw hw' hb hb' hc := by
    rw [restricts_incl_iff] at hb hb' hc ⊢
    exact (F.bd_eq_of_mem_glue g (F.mem_glue g hw') (F.mem_glue g hw) (hb'.trans hb.symm)).trans hc
  exists_productField hk hπ hh hinj hY y :=
    (F.exists_mem_product hπ hk hh hinj hY y).imp fun _ => .product hπ
  exists_splitting_near g w ε := F.exists_restricts_near g w
  exists_isMeagre_restricts_sublevel h hh x :=
    (F.exists_finite_restricts_sublevel hh x).imp fun T hT => ⟨hT.1.isMeagre, hT.2⟩
  exists_eqvGen_glue g w R r hr hr' h hw := by
    obtain ⟨x, w', hx, hw⟩ := F.exists_extendedIsotopic g w R r hr hr' h hw
    refine ⟨w', x, .glue g hx, hw.mono ?_⟩
    rintro u _ (⟨e, he, rfl⟩ | ⟨C, y, c, hy, hc, hx'⟩)
    · exact .inl ⟨e, he, .map e u⟩
    · have h := F.restricts_sum_symm C.isSum (u, c)
      exact .inr ⟨C, y, c, hy, .product _ hc, .comp (.glue _ hx') h.1, .comp (.glue _ hx') h.2⟩

end FieldFunctors

end PLBlob

end
