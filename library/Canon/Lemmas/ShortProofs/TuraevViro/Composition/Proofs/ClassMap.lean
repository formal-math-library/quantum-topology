/-
The state sum map of a vertical composite of classes is the composite of the state sum maps.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.FullEnds
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedCobordism
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Equiv
import Canon.TuraevViro.ExtendedTheory

/-!
# State sums of composite classes

When the state sum map depends on a class and the triangulations of the two surfaces only, it
sends a vertical composite to the composite.  One may then take triangulations in which a simplex
with all vertices on the two surfaces lies in one of them.  Two of them share no simplex on the
middle surface that this does not have: such a simplex would be a common chord of the two outer
surfaces, which the triangulation of the composite forbids.  So they glue to a triangulation of
the composite, whose map is the composite of the maps.

Route: the gluing of the source, over the triangulation of the collapsed vertical gluing.

## Main results

* `map_eq_comp_of_isVComp`: the map of a vertical composite of classes.
* `map_eq_comp_of_mk_eq_comp`: the same for composable 2-morphisms of the bordism bicategory.
-/

open Set Function BordismB TuraevViro TensorCat CategoryTheory MonoidalCategory
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' S'' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}

/-- The point of a vertex of a triangulated space lies in the realisation. -/
theorem vertex_mem_stdRealization {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (a : Fin T.numVertices) :
    ((stdSimplex.vertex a : stdSimplex ℝ (Fin T.numVertices)) : Fin T.numVertices → ℝ) ∈
      T.complex.stdRealization := by
  refine mem_iUnion₂.2 ⟨{a}, T.singleton_mem a, (stdSimplex.vertex a).2, fun i hi => ?_⟩
  have : i ≠ a := by simpa using hi
  simp [stdSimplex.vertex, this]

variable {W : TwoBordism S S'} {W' : TwoBordism S' S''} {X : TwoBordism S S''}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {T'' : SurfaceTriangulation reversed S'' p}
  {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

/-- Vertices of the outer surfaces at one vertex of the middle surface are one vertex of every
triangulation of the gluing. -/
theorem source_eq_target_of_middle (h : TwoBordism.IsVerticalGluing W W' X j j')
    (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
    (K'' : CobordismTriangulation X T T'') {x : Fin T.triangulation.numVertices}
    {c : Fin T'.triangulation.numVertices} {z : Fin T''.triangulation.numVertices}
    (hx : K.relative.source x = K.relative.target c)
    (hz : K'.relative.target z = K'.relative.source c) :
    K''.relative.source x = K''.relative.target z := by
  classical
  obtain ⟨Φ, Φ', -, -, -, -, hΦ, hΦ', -, hmeet, hsrc, htgt⟩ := exists_collapsed_maps h
  rw [← zero_eq_halfLineMk] at hmeet hsrc htgt
  have hpx := vertex_mem_stdRealization T.triangulation x
  have hpc := vertex_mem_stdRealization T'.triangulation c
  have hpz := vertex_mem_stdRealization T''.triangulation z
  have hKx := map_mem_stdRealization K.relative.source_strictMono.injective
    K.relative.image_source_mem hpx
  have hKc := map_mem_stdRealization K.relative.target_strictMono.injective
    K.relative.image_target_mem hpc
  have hK'c := map_mem_stdRealization K'.relative.source_strictMono.injective
    K'.relative.image_source_mem hpc
  have hK'z := map_mem_stdRealization K'.relative.target_strictMono.injective
    K'.relative.image_target_mem hpz
  have hK''x := map_mem_stdRealization K''.relative.source_strictMono.injective
    K''.relative.image_source_mem hpx
  have hK''z := map_mem_stdRealization K''.relative.target_strictMono.injective
    K''.relative.image_target_mem hpz
  have h₁ := ((K.source_point _ hpx hKx).symm.trans (congrArg K.triangulation.toHomeomorph
    (Subtype.ext (by simp only [stdSimplex.map_vertex, hx])))).trans (K.target_point _ hpc hKc)
  have h₂ := ((K'.target_point _ hpz hK'z).symm.trans (congrArg K'.triangulation.toHomeomorph
    (Subtype.ext (by simp only [stdSimplex.map_vertex, hz])))).trans (K'.source_point _ hpc hK'c)
  have he : K''.triangulation.toHomeomorph ⟨_, hK''x⟩ =
      K''.triangulation.toHomeomorph ⟨_, hK''z⟩ := by
    rw [K''.source_point _ hpx hK''x, K''.target_point _ hpz hK''z, ← hsrc, ← htgt, h₁, h₂]
    exact (hmeet _ _).2 ⟨_, rfl, rfl⟩
  have he' : stdSimplex.map K''.relative.source (stdSimplex.vertex (S := ℝ) x) =
      stdSimplex.map K''.relative.target (stdSimplex.vertex z) :=
    Subtype.ext (congrArg Subtype.val (K''.triangulation.toHomeomorph.injective he) :)
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex] at he'
  exact stdSimplex.vertex_injective he'

/-- Two triangulations with full surfaces share, on the middle surface, only its simplices. -/
theorem mem_faces_of_common (h : TwoBordism.IsVerticalGluing W W' X j j')
    (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
    (K'' : CobordismTriangulation X T T'') (hK : IsEndFull K) (hK' : IsEndFull K')
    (u : Finset (Fin T'.triangulation.numVertices))
    (hu : u.image K.relative.target ∈ K.triangulation.faces)
    (hu' : u.image K'.relative.source ∈ K'.triangulation.faces) :
    u ∈ T'.triangulation.faces := by
  classical
  rcases hK _ hu (fun v hv => Or.inr (let ⟨c, _, hc⟩ := Finset.mem_image.1 hv; ⟨c, hc⟩)) with
    ⟨a, ha, hae⟩ | ⟨a, ha, hae⟩
  swap
  · exact Finset.image_injective K.relative.target_strictMono.injective hae ▸ ha
  rcases hK' _ hu' (fun v hv => Or.inl (let ⟨c, _, hc⟩ := Finset.mem_image.1 hv; ⟨c, hc⟩)) with
    ⟨b, hb, hbe⟩ | ⟨b, hb, hbe⟩
  · exact Finset.image_injective K'.relative.source_strictMono.injective hbe ▸ hb
  -- the simplex is a chord of both outer surfaces, so it is a common simplex in `K''`
  have hab : a.image K''.relative.source = b.image K''.relative.target := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, hc, hcx⟩ := Finset.mem_image.1 (hae.le (Finset.mem_image_of_mem _ hx))
      obtain ⟨z, hz, hzc⟩ := Finset.mem_image.1 (hbe.ge (Finset.mem_image_of_mem _ hc))
      exact ⟨z, hz, (source_eq_target_of_middle h K K' K'' hcx.symm hzc).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, hcz⟩ := Finset.mem_image.1 (hbe.le (Finset.mem_image_of_mem _ hz))
      obtain ⟨x, hx, hxc⟩ := Finset.mem_image.1 (hae.ge (Finset.mem_image_of_mem _ hc))
      exact ⟨x, hx, source_eq_target_of_middle h K K' K'' hxc hcz.symm⟩
  obtain ⟨i, d, hd, had⟩ := K''.relative.common_faces a ha b hb hab
  obtain ⟨d', -, h₁, h₂⟩ := K.relative.exists_side_target hd
  refine T'.triangulation.down_closed _ d'.2.2 _ (fun c hc => ?_) ?_
  · obtain ⟨x, hx, hxc⟩ := Finset.mem_image.1 (hae.ge (Finset.mem_image_of_mem _ hc))
    rcases Finset.mem_insert.1 (had hx) with rfl | hx'
    · exact Finset.mem_insert.2
        (Or.inl (K.relative.target_strictMono.injective (hxc.symm.trans h₁.symm)))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2
        (K.relative.target_strictMono.injective
          (hxc.symm.trans ((congrArg _ (Finset.mem_singleton.1 hx')).trans h₂.symm))))
  · exact Finset.image_nonempty.1 (K.triangulation.nonempty_of_mem _ hu)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **The state sum map of a vertical composite of classes is the composite of the maps**, when
the map depends on the class and the two triangulated surfaces only. -/
theorem map_eq_comp_of_isVComp
    (hinv : ∀ {g g' : BordismB (ClosedOrientedManifold.empty 1) N} {V V' : TwoBordism g g'},
      TwoBordism.Class.mk V = TwoBordism.Class.mk V' →
      ∀ {U : SurfaceTriangulation reversed g p} {U' : SurfaceTriangulation reversed g' p}
        (L : CobordismTriangulation V U U') (L' : CobordismTriangulation V' U U')
        (Y : ι → Center C), L.relative.map k Y r D = L'.relative.map k Y r D)
    {W'' : TwoBordism S S''}
    (hc : TwoBordism.Class.IsVComp (TwoBordism.Class.mk W) (TwoBordism.Class.mk W')
      (TwoBordism.Class.mk W''))
    (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
    (K'' : CobordismTriangulation W'' T T'') (Y : ι → Center C) :
    K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D := by
  obtain ⟨W₁, W₂, X₀, i, i', h₁, h₂, h₀, hg⟩ := hc
  obtain ⟨L₁, -⟩ := exists_value_eq_of_equiv k Y r D
    (TwoBordism.Class.mk_eq_mk_iff.1 h₁.symm) K
  obtain ⟨L₂, -⟩ := exists_value_eq_of_equiv k Y r D
    (TwoBordism.Class.mk_eq_mk_iff.1 h₂.symm) K'
  obtain ⟨L₀, -⟩ := exists_value_eq_of_equiv k Y r D
    (TwoBordism.Class.mk_eq_mk_iff.1 h₀.symm) K''
  obtain ⟨K₁, hK₁⟩ := exists_isEndFull L₁
  obtain ⟨K₂, hK₂⟩ := exists_isEndFull L₂
  obtain ⟨K₃, f, g, hcomp⟩ :=
    exists_glued_cobordism hg K₁ K₂ (mem_faces_of_common hg K₁ K₂ L₀ hK₁ hK₂)
  rw [hinv h₀.symm K'' K₃, hinv h₁.symm K K₁, hinv h₂.symm K' K₂]
  exact (RelativeComplex.map_comp_map k hcomp Y r D).symm

end ShortProofs.TuraevViroExtended

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {n : ℕ} {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}

/-- **The state sum maps of composable 2-morphisms of the bordism bicategory compose.** -/
theorem map_eq_comp_of_mk_eq_comp
    (hinv : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {V V' : TwoBordism g g'}, TwoBordism.Class.mk V = TwoBordism.Class.mk V' →
      ∀ {U : SurfaceTriangulation false g (markedPoint n)}
        {U' : SurfaceTriangulation false g' (markedPoint n)}
        (L : CobordismTriangulation V U U') (L' : CobordismTriangulation V' U U')
        (Y : Fin n → Center C), L.relative.map k Y r D = L'.relative.map k Y r D)
    {η : f ⟶ f'} {θ : f' ⟶ f''} {X : TwoBordism f f'} {X' : TwoBordism f' f''}
    {X'' : TwoBordism f f''} (h : TwoBordism.Class.mk X = η) (h' : TwoBordism.Class.mk X' = θ)
    (h'' : TwoBordism.Class.mk X'' = η ≫ θ)
    {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)}
    {T'' : SurfaceTriangulation false f'' (markedPoint n)}
    (K : CobordismTriangulation X T T') (K' : CobordismTriangulation X' T' T'')
    (K'' : CobordismTriangulation X'' T T'') (Y : Fin n → Center C) :
    K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D := by
  refine map_eq_comp_of_isVComp r D (fun hV => hinv hV) ?_ K K' K'' Y
  subst h h'
  exact Eq.subst (motive := fun c => TwoBordism.Class.IsVComp (TwoBordism.Class.mk X)
    (TwoBordism.Class.mk X') c) h''.symm (TwoBordism.Class.isVComp_vcomp _ _)

end ShortProofs.TuraevViroExtended
