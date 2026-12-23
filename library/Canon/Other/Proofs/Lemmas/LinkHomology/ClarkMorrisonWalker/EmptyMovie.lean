import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SphereCount
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Homology
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie

/-!
# Movies of the empty cobordism

A movie of a cobordism without points shows empty diagrams only, so the entry of its map is a
surface without regions, and all such movies with given ends have one map, sign included.

## Main results

* `Canon.ClarkMorrisonWalker.EmptyMovie.movieMap_entry`: the entry of such a map;
* `Canon.ClarkMorrisonWalker.EmptyMovie.movieMap_unique`: two such movies have one map;
* `Canon.ClarkMorrisonWalker.EmptyMovie.comp_notMem`: what it makes of the empty surface is no
  combination of surfaces of nonzero degree, modulo the dotted relations.
-/

namespace Canon.ClarkMorrisonWalker.EmptyMovie

open CategoryTheory LinkHomology Sum DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}

/-- The diagram has no crossing and no circle. -/
def IsEmptyDiagram (D : LinkDiagram) : Prop :=
  IsEmpty (Fin D.numCrossings) ∧ IsEmpty (Fin D.numFreeCircles)

/-- A diagram drawn on a link without points is empty. -/
theorem isEmptyDiagram_of_drawing {L : Link} (V : D.Drawing L) (h : L.image = ∅) :
    IsEmptyDiagram D := by
  have hn : IsEmpty (Fin L.numComponents) :=
    ⟨fun i => Set.eq_empty_iff_forall_notMem.1 h _ (Set.mem_iUnion.2 ⟨i, Set.mem_range_self 0⟩)⟩
  exact ⟨⟨fun c => hn.elim (V.strand (c, true)).1⟩, ⟨fun k => hn.elim (V.freeCircle k).1⟩⟩

theorem IsEmptyDiagram.isEmpty_circle (h : IsEmptyDiagram D) (B : Finset (Fin D.numCrossings)) :
    IsEmpty (disorientedSmoothing D B).Circle := ⟨fun c => by
  rcases c with ⟨S, hS⟩ | i
  · obtain ⟨x, -, -⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hS).1
    exact h.1.elim x.1
  · exact h.2.elim i⟩

theorem IsEmptyDiagram.isEmpty_mark (h : IsEmptyDiagram D) (B : Finset (Fin D.numCrossings)) :
    IsEmpty (disorientedSmoothing D B).Mark :=
  ⟨fun m => h.1.elim m.1.1⟩

/-- A surface with prescribed links between diagrams without circles and marks has no region. -/
theorem regions_stateSurface (h : IsEmptyDiagram D) (h' : IsEmptyDiagram D')
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (hm : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) : (stateSurface hm join).regions = 0 := by
  have := h.isEmpty_circle B
  have := h'.isEmpty_circle B'
  have := h.isEmpty_mark B
  have := h'.isEmpty_mark B'
  refine Multiset.eq_zero_of_forall_notMem fun p hp => ?_
  obtain ⟨q, hq, -⟩ := Multiset.mem_map.1 hp
  obtain ⟨a, -, -⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 hq
  rcases a with m | m | ⟨⟨m | m, -⟩, -⟩ <;> exact isEmptyElim m

theorem regions_stack {S T U : DisorientedSmoothing} {f : DisorientedSurface S T}
    {g : DisorientedSurface T U} (hf : f.regions = 0) (hg : g.regions = 0) :
    (f.stack g).regions = 0 := by
  simp [stack, stackedRegions, stackPieces, hf, hg]
  rfl

/-- The entry is a surface without regions. -/
def IsEmptyEntry {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (x : StateHom R ω B B') : Prop :=
  ∃ (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B'))
    (hf : f.IsUndotted), f.regions = 0 ∧ x = UndottedDisorientedCob.ofSurface f hf

/-- A surface without regions has no seams. -/
theorem isEmpty_seam {S T : DisorientedSmoothing} {f : DisorientedSurface S T}
    (hf : f.regions = 0) : IsEmpty f.Seam := ⟨fun z => by
  obtain ⟨p, hp, -⟩ := Multiset.countP_pos.1
    (by rw [f.countP_eq_one (Sum.inr (Sum.inr (z, true)))]; exact Nat.one_pos)
  rw [hf] at hp
  exact Multiset.notMem_zero p hp⟩

/-- Between diagrams without circles there is one entry that is a surface without regions. -/
theorem IsEmptyEntry.unique (h : IsEmptyDiagram D) (h' : IsEmptyDiagram D')
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {x y : StateHom R ω B B'} (hx : IsEmptyEntry x) (hy : IsEmptyEntry y) : x = y := by
  obtain ⟨f, hf, hf0, rfl⟩ := hx
  obtain ⟨g, hg, hg0, rfl⟩ := hy
  have := h.isEmpty_mark B
  have := h'.isEmpty_mark B'
  have := isEmpty_seam hf0
  have := isEmpty_seam hg0
  have e : DottedDisorientedCobordism.mk f = DottedDisorientedCobordism.mk g :=
    Quotient.sound ⟨Equiv.equivOfIsEmpty _ _, fun m => isEmptyElim m, by simp [hf0, hg0]⟩
  exact Subtype.ext (congrArg (fun z => DisorientedLocalCob.ofCombination (Finsupp.single z 1)) e)

theorem height [IsEmpty (Fin D.numCrossings)] (A : Finset (Fin D.numCrossings)) :
    stateHeight D A = 0 := by
  simp [stateHeight, Finset.eq_empty_of_isEmpty A, LinkDiagram.numNegative]

/-- The entry of a map between two states of one height. -/
theorem mapEntry_eq {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'} {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} {r : ℤ} (hB : stateHeight D B = r)
    (hB' : stateHeight D' B' = r) : mapEntry φ B B' = φ.f r ⟨B, hB⟩ ⟨B', hB'⟩ := by
  subst hB
  exact dif_pos hB'

/-- The map of a movie of a cobordism without points, starting at an empty diagram, ends at one and
entries without regions. -/
theorem movieMap_entry {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} (hT : T.carrier = ∅)
    {L L' : Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'} (J : Movie T a V b V')
    (hD : IsEmptyDiagram D) :
    IsEmptyDiagram D' ∧ ∀ {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
      {φ : disorientedComplex D h ⟶ disorientedComplex D' h'},
      J.IsDisorientedMovieMap R ω h h' φ → ∀ B B', IsEmptyEntry (mapEntry φ B B') := by
  induction J with
  | nil V =>
    refine ⟨hD, fun {h h' φ} hφ B B' => ?_⟩
    have := hD.1
    simp only [Movie.IsDisorientedMovieMap] at hφ
    subst hφ
    obtain rfl : B' = B := Subsingleton.elim _ _
    have := hD.isEmpty_circle B'
    have := hD.isEmpty_mark B'
    refine ⟨DisorientedSurface.refl _, DisorientedSurface.isUndotted_refl _,
      (by simp [DisorientedSurface.refl, productRegions]; rfl), ?_⟩
    rw [mapEntry]
    refine (dif_pos rfl).trans ?_
    refine (Mat_.id_apply_self (bracketObj R ω D _) _).trans ?_
    exact Subtype.ext ((CategoryTheory.Quotient.functor _).map_id (Free.of R _)).symm
  | cons init step lt hs hsw ih =>
    rename_i D₁ E D'' L₁' LE L'' a' b' c V₁ W V''
    obtain ⟨hE, ih⟩ := ih
    have hD'' : IsEmptyDiagram D'' := isEmptyDiagram_of_drawing V'' (by
      rw [← hs.1, hT]
      rfl)
    refine ⟨hD'', fun {h h' φ} hφ B B'' => ?_⟩
    have := hD.1
    have := hE.1
    have := hD''.1
    simp only [Movie.IsDisorientedMovieMap] at hφ
    obtain ⟨hsq, ψ, χ, hψ, hχ, rfl⟩ := hφ
    have hχe : ∀ C C', IsEmptyEntry (mapEntry χ C C') := by
      intro C C'
      cases step with
      | relabel M =>
        have hs : MovieStep.relabelSign M.crossing C = 1 := by
          rw [MovieStep.relabelSign, Finset.eq_empty_of_isEmpty (Finset.univ.filter _)]
          simp [inversionsOn]
        rw [hχ C C', MovieStep.disorientedRelabelEntry, if_pos (Subsingleton.elim _ _), hs,
          Int.cast_one, one_smul]
        exact ⟨_, DisorientedSurface.isUndotted_ofLinks _ _, regions_stateSurface hE hD'' _ _, rfl⟩
      | move m =>
        cases m with
        | one M => exact hD''.1.elim M.crossing
        | two M => exact hD''.1.elim M.crossingA
        | three M => exact hE.1.elim M.crossingA
        | mirrorThree M => exact hE.1.elim M.crossingA
      | unmove m =>
        cases m with
        | one M => exact hE.1.elim M.crossing
        | two M => exact hE.1.elim M.crossingA
        | three M => exact hD''.1.elim M.crossingA
        | mirrorThree M => exact hD''.1.elim M.crossingA
      | birth => exact hD''.2.elim (Fin.last _)
      | death => exact hE.2.elim (Fin.last _)
      | saddle =>
        rename_i band
        exact band.ends.1.elim (fun x => hE.1.elim x.1) hE.2.elim
    let C : Finset (Fin E.numCrossings) := ∅
    obtain ⟨f, hf, hf0, e⟩ := ih hψ B C
    obtain ⟨g, hg, hg0, e'⟩ := hχe C B''
    refine ⟨f.stack g, ?_, regions_stack hf0 hg0, ?_⟩
    · intro p hp
      rw [regions_stack hf0 hg0] at hp
      exact absurd hp (Multiset.notMem_zero p)
    · have key : mapEntry (ψ ≫ χ) B B'' = mapEntry ψ B C ≫ mapEntry χ C B'' := by
        rw [mapEntry_eq (r := 0) (height B) (height B''),
          mapEntry_eq (r := 0) (height B) (height C),
          mapEntry_eq (r := 0) (height C) (height B''), HomologicalComplex.comp_f]
        exact (Mat_.comp_apply _ _ _ _).trans
          (Fintype.sum_eq_single (⟨C, height C⟩ : StateLayer E 0)
            fun A hA => absurd (Subtype.ext (Subsingleton.elim _ _)) hA)
      rw [key, e, e']
      exact Subtype.ext (DisorientedLocalCob.ofSurface_comp f g)

/-- Two movies of cobordisms without points between the same empty diagrams have one map. -/
theorem movieMap_unique {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} (hT : T.carrier = ∅)
    {L L' : Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'} (J : Movie T a V b V')
    {L₂ L₃ : Link} {T' : LinkCobordism L₂ L₃} (hT' : T'.carrier = ∅) {K K' : Link} {a' b' : ℝ}
    {W : D.Drawing K} {W' : D'.Drawing K'} (J' : Movie T' a' W b' W') (hD : IsEmptyDiagram D)
    {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    {φ φ' : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : J.IsDisorientedMovieMap R ω h h' φ) (hφ' : J'.IsDisorientedMovieMap R ω h h' φ') :
    φ = φ' :=
  HomologicalComplex.Hom.ext (funext fun r =>
    funext fun (B : StateLayer D r) => funext fun (B' : StateLayer D' r) => by
      rw [f_apply_eq_mapEntry, f_apply_eq_mapEntry]
      exact IsEmptyEntry.unique hD (movieMap_entry (R := R) (ω := ω) hT J hD).1
        ((movieMap_entry hT J hD).2 hφ B.1 B'.1) ((movieMap_entry hT' J' hD).2 hφ' B.1 B'.1))

/-- What a surface without regions between diagrams without circles and marks makes of one is no
combination of surfaces of nonzero degree, over a ring that maps to the field with two elements. -/
theorem comp_notMem (ψ : R →+* ZMod 2) {S T : DisorientedSmoothing} [IsEmpty T.Circle]
    [IsEmpty T.Mark] {f : DisorientedSurface DisorientedSmoothing.empty S}
    {g : DisorientedSurface S T} [IsEmpty f.Seam] [IsEmpty g.Seam] (hf : f.regions = 0)
    (hg : g.regions = 0) :
    (DisorientedLocalCob.ofSurface f :
        (DisorientedLocalCob.of DisorientedSmoothing.empty :
          DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶ DisorientedLocalCob.of S) ≫
      DisorientedLocalCob.ofSurface g ∉
      Submodule.span R {z | ∃ f' : DisorientedSurface DisorientedSmoothing.empty T,
        f'.degree ≠ 0 ∧ z = DisorientedLocalCob.ofSurface f'} := by
  let α : Relabelling DisorientedSmoothing.empty T :=
    ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun m => m.elim, fun x => x.1.elim⟩
  let k := (DisorientedSurface.refl DisorientedSmoothing.empty).relabel α (Relabelling.refl _)
  have hk : k.regions = 0 := by simp [k, relabel, SphereCount.regions_refl_empty]; rfl
  have : IsEmpty k.Seam := inferInstanceAs (IsEmpty Empty)
  intro h
  refine SphereCount.ofSurface_notMem_span (ω := ω) ψ
    (SphereCount.count_eq_one_of_regions_eq_zero SphereCount.oneDot ((f.stack g).stack k)
      (regions_stack (regions_stack hf hg) hk)) ?_
  rw [← DisorientedLocalCob.ofSurface_comp, ← DisorientedLocalCob.ofSurface_comp]
  refine (Submodule.span_le (p := (Submodule.span R _).comap
    (Linear.rightComp R _ (DisorientedLocalCob.ofSurface k)))).2 ?_ h
  rintro _ ⟨f', hf', rfl⟩
  refine Submodule.subset_span ⟨f'.stack k, ?_, DisorientedLocalCob.ofSurface_comp f' k⟩
  have hkd : k.degree = 0 := by simp [DisorientedSurface.degree, eulerChar, hk]
  rw [degree_stack, hkd, add_zero]
  exact hf'

end Canon.ClarkMorrisonWalker.EmptyMovie
