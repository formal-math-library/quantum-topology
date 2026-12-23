import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.LabelLaws
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamCutting
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Puncture
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RigidSurfaces

/-!
# A surface cut along all its seams

Between markless diagrams a surface is the weighted sum, over the choices of a side of each seam,
of the surfaces cut along all seams with a dot on each chosen cap. The sum without weights is a
surface without seams that is connected as the given one and has its Euler characteristic.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.cutAll`,
  `ClarkMorrisonWalker.DisorientedSurface.cutWeight`.

## Main results

* `ClarkMorrisonWalker.exists_forgetSeams`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData Sum LocalPictures DottedDescent

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

variable (f : DisorientedSurface S T)

/-- The sides of seams on a region. -/
def seamSides (p : ComponentData (SurfaceAtom S T f.Seam)) : Finset (f.Seam × Bool) :=
  Finset.univ.filter fun x => inr (inr x) ∈ p.boundary

/-- The seams of which the chosen side is on a region. -/
def chosenSides (σ : f.Seam → Bool) (p : ComponentData (SurfaceAtom S T f.Seam)) : Finset f.Seam :=
  Finset.univ.filter fun z => inr (inr (z, σ z)) ∈ p.boundary

/-- A region cut along its seams, the sides capped and the chosen ones dotted. -/
def cutPiece (σ : f.Seam → Bool) (p : ComponentData (SurfaceAtom S T f.Seam)) :
    ComponentData (SurfaceAtom S T Empty) :=
  ⟨(p.comap (renameSeams Empty.elim)).boundary, p.degree + 4 * (f.seamSides p).card,
    p.dots + (f.chosenSides σ p).card⟩

/-- The atoms of a region are the circles and the sides of seams on it. -/
theorem card_boundary_eq (p : ComponentData (SurfaceAtom S T f.Seam)) :
    (p.comap (renameSeams (Empty.elim : Empty → f.Seam))).boundary.card + (f.seamSides p).card =
      p.boundary.card := by
  classical
  have hinj : Function.Injective (renameSeams (S := S) (T := T) (Empty.elim : Empty → f.Seam)) :=
    Function.injective_id.sumMap (Function.injective_id.sumMap fun x => x.1.elim)
  have hinj' : Function.Injective (inr ∘ inr : f.Seam × Bool → SurfaceAtom S T f.Seam) :=
    inr_injective.comp inr_injective
  rw [← Finset.card_image_of_injective _ hinj, ← Finset.card_image_of_injective _ hinj',
    ← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card (Finset.ext fun a => ?_)
    simp only [Finset.mem_union, Finset.mem_image, mem_comap_boundary, seamSides,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) <;> exact hb
    · intro ha
      rcases a with a | a | x
      exacts [.inl ⟨inl a, ha, rfl⟩, .inl ⟨inr (inl a), ha, rfl⟩, .inr ⟨x, ha, rfl⟩]
  · rw [Finset.disjoint_left]
    rintro a ha hb
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hb
    rcases b with b | b | b <;> first | exact b.1.elim | simp [renameSeams] at hx

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- The surface cut along all seams, with a dot on the chosen cap of each. -/
def cutAll (σ : f.Seam → Bool) : DisorientedSurface S T where
  Seam := Empty
  seamOf m := isEmptyElim m
  card_ends_le z := z.elim
  card_entries_eq z := z.elim
  regions := f.regions.map (f.cutPiece σ)
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      ← f.countP_eq_one (renameSeams Empty.elim a)]
    exact Multiset.countP_congr rfl fun p _ => propext (mem_comap_boundary _)
  isRegion q hq := by
    classical
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨g, hg⟩ := f.exists_degree_eq_of_markless hp
    refine isRegion_of_markless _ (g := g) ?_
    show p.degree + _ = _
    rw [hg, ← card_boundary_eq f p]
    push_cast
    simp only [cutPiece]
    ring

variable {R : Type} [CommRing R]

/-- The weight of a choice: `ω` for each fringed side chosen and `ω⁻¹` for each other. -/
def cutWeight (ω : Rˣ) {Z : Type} [Fintype Z] (σ : Z → Bool) : R :=
  ∏ z, cond (σ z) (ω : R) ((ω⁻¹ : Rˣ) : R)

variable (z : f.Seam)

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- An atom is on an opened region where its closing is on the region. -/
theorem mem_map_openAtom {p : ComponentData (SurfaceAtom S T f.Seam)} {a} :
    a ∈ (p.map (openAtom f z)).boundary ↔ closeAtom f z a ∈ p.boundary := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    rwa [closeAtom_openAtom]
  · exact fun h => Finset.mem_image.2 ⟨_, h, openAtom_closeAtom f z a⟩

/-- The circles kept and the sides of one seam among the atoms. -/
def capIncl : SurfaceAtom S T Empty ⊕ Bool → SurfaceAtom S T f.Seam :=
  Sum.elim (renameSeams Empty.elim) fun b => inr (inr (z, b))

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- The sides of seams are those of the seam cut and those of the others. -/
theorem card_sides_split (p : ComponentData (SurfaceAtom S T f.Seam)) :
    (f.seamSides p).card = (Finset.univ.filter fun b : Bool => inr (inr (z, b)) ∈ p.boundary).card +
      (Finset.univ.filter fun x : {w // w ≠ z} × Bool =>
        inr (inr (x.1.1, x.2)) ∈ p.boundary).card := by
  rw [seamSides, Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_eq_add_sum_subtype_ne _ z]

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- The chosen sides are that of the seam cut and those of the others. -/
theorem card_chosen_split (d : Bool) (σ : {w // w ≠ z} → Bool)
    (p : ComponentData (SurfaceAtom S T f.Seam)) :
    (f.chosenSides ((Equiv.piSplitAt z fun _ => Bool).symm (d, σ)) p).card =
      (if inr (inr (z, d)) ∈ p.boundary then 1 else 0) +
        (Finset.univ.filter fun w : {w // w ≠ z} => inr (inr (w.1, σ w)) ∈ p.boundary).card := by
  rw [chosenSides, Finset.card_filter, Finset.card_filter, Fintype.sum_eq_add_sum_subtype_ne _ z]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun w _ => ?_)
  simp [w.2]

/-- A region cut along all seams but one, whose two sides become new circles. -/
def openPiece (σ : {w // w ≠ z} → Bool) (p : ComponentData (SurfaceAtom S T f.Seam)) :
    ComponentData (SurfaceAtom S T Empty ⊕ Bool) :=
  ⟨(p.comap (f.capIncl z)).boundary, p.degree + 4 * (Finset.univ.filter
    fun x : {w // w ≠ z} × Bool => inr (inr (x.1.1, x.2)) ∈ p.boundary).card,
    p.dots + (Finset.univ.filter fun w : {w // w ≠ z} =>
      inr (inr (w.1, σ w)) ∈ p.boundary).card⟩

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- Dotted caps on the two new circles make the regions cut along all seams. -/
theorem amalgamate_openPiece (d : Bool) (σ : {w // w ≠ z} → Bool) :
    (amalgamate (f.regions.map (f.openPiece z σ) + (Finset.univ : Finset Bool).val.map fun b =>
        (⟨{inr b}, 4, if b = d then 1 else 0⟩ :
          ComponentData (SurfaceAtom S T Empty ⊕ Bool)))).map (comap inl) =
      f.regions.map (f.cutPiece ((Equiv.piSplitAt z fun _ => Bool).symm (d, σ))) := by
  rw [add_comm, amalgamate_singletons_add, Multiset.map_map, Multiset.map_map]
  · refine Multiset.map_congr rfl fun p _ => ?_
    have hmem : ∀ b : Bool, (inr b : SurfaceAtom S T Empty ⊕ Bool) ∈
        (p.comap (f.capIncl z)).boundary ↔ inr (inr (z, b)) ∈ p.boundary := fun b => by
      simp [capIncl]
    refine ComponentData.ext (Finset.ext fun a => ?_) ?_ ?_
    · simp only [Function.comp_apply, mem_comap_boundary, cutPiece, openPiece]
      rfl
    all_goals
      simp only [Function.comp_apply, comap_degree, comap_dots, cutPiece, openPiece,
        card_sides_split f z, card_chosen_split f z, Multiset.filter_map, Multiset.map_map,
        Finset.singleton_subset_iff, hmem, Function.comp_def]
      rw [← Finset.filter_val, ← Finset.sum_eq_multiset_sum]
      simp [Finset.sum_ite_eq', -Finset.mem_filter, Finset.mem_filter]
      ring
  · intro a
    rw [← f.countP_eq_one (f.capIncl z a)]
    induction f.regions using Multiset.induction with
    | empty => rfl
    | cons p s ih =>
      rw [Multiset.map_cons, Multiset.countP_cons, Multiset.countP_cons, ih]
      simp [openPiece]
  · intro q hq
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨_, rfl⟩

/-- The regions of the opened surface cut along all seams, seen from a picture glued on the two
new circles. -/
theorem regions_cutAll_openSeam [IsEmpty (DisorientedSmoothing.disjointUnion T
    (DisorientedSmoothing.ofCircles Bool)).Mark] {P : DisorientedSurface
      (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty}
    (σ : (openSeam f z).Seam → Bool) (k : Empty ⊕ P.Seam → Empty) :
    ((openSeam f z).cutAll σ).regions.map (ComponentData.map
      (lowerPiece (S := S) (T := T) (W := (openSeam f z).cutAll σ) (P := P) k)) =
        f.regions.map (f.openPiece z σ) := by
  classical
  refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
    (Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ ?_ ?_))
  · refine Finset.ext fun a => Finset.mem_image.trans ⟨?_, fun ha => ?_⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' := (mem_map_openAtom f z).1 ((mem_comap_boundary _).1 hb)
      refine (mem_comap_boundary _).2 ?_
      rcases b with b | (b | b) | b
      exacts [hb', hb', hb', b.1.elim]
    · have ha' := (mem_comap_boundary _).1 ha
      rcases a with (a | a | a) | a
      exacts [⟨inl a, (mem_comap_boundary _).2 ((mem_map_openAtom f z).2 ha'), rfl⟩,
        ⟨inr (inl (inl a)), (mem_comap_boundary _).2 ((mem_map_openAtom f z).2 ha'), rfl⟩,
        a.1.elim,
        ⟨inr (inl (inr a)), (mem_comap_boundary _).2 ((mem_map_openAtom f z).2 ha'), rfl⟩]
  · exact congrArg (fun s : Finset _ => p.degree + 4 * (s.card : ℤ))
      (Finset.filter_congr fun x _ => mem_map_openAtom f z)
  · exact congrArg (fun s : Finset _ => p.dots + s.card)
      (Finset.filter_congr fun x _ => mem_map_openAtom f z)

/-- The opened surface cut along all seams, under a dotted pair of discs, is the surface cut along
all seams. -/
theorem isHomeomorphic_cutAll_openSeam_stack [IsEmpty (DisorientedSmoothing.disjointUnion T
    (DisorientedSmoothing.ofCircles Bool)).Mark] (d : Bool) (σ : (openSeam f z).Seam → Bool) :
    (((openSeam f z).cutAll σ).stack (insertPicture T (dottedPair d))).IsHomeomorphic
      (f.cutAll ((Equiv.piSplitAt z fun _ => Bool).symm (d, σ))) := by
  classical
  let k : Empty ⊕ (dottedPair d).Seam → Empty := Sum.elim id fun e : Empty => e
  refine isHomeomorphic_stack_insertPicture (f.cutAll _) k ?_ (fun w => w.elim) ?_
    (fun m => isEmptyElim m) (fun m => isEmptyElim m) ?_
  · rintro a b ⟨m, -⟩
    exact isEmptyElim (show Empty from m)
  · rintro (a | a) <;> exact Empty.elim a
  have hup : (dottedPair d).regions.map (ComponentData.map (upperPiece (S := S) (T := T)
      (W := (openSeam f z).cutAll σ) (P := dottedPair d) k)) =
      (Finset.univ : Finset Bool).val.map fun b =>
        (⟨{inr b}, 4, if b = d then 1 else 0⟩ : ComponentData (SurfaceAtom S T Empty ⊕ Bool)) :=
    ((congrArg (Multiset.map _) (regions_dottedPair d)).trans (Multiset.map_map _ _ _)).trans
      (Multiset.map_congr rfl fun b _ => ComponentData.ext (Finset.image_singleton _ _) rfl rfl)
  exact (congrArg (fun X => (amalgamate X).map (comap inl)) (congrArg₂ (· + ·)
    (f.regions_cutAll_openSeam z σ k) hup)).trans (f.amalgamate_openPiece z d σ)

/-- A spanned surface opened along a seam is spanned. -/
theorem Spans.openSeam (h : f.Spans) : (openSeam f z).Spans := by
  classical
  refine ⟨fun R hR => ?_, fun c hc _ w => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hR
    exact (h.nonempty P hP).image _
  · let c' : f.Seam → Bool := fun v => if hv : v = z then false else c ⟨v, hv⟩
    have key : ∀ x, atomLabel (fun _ => false) (fun _ => false) c' x =
        atomLabel (fun _ => false) (fun _ => false) c (openAtom f z x) := by
      rintro (x | x | ⟨v, b⟩)
      · rfl
      · rfl
      · by_cases hv : v = z <;> simp [c', openAtom, atomLabel, hv] <;> rfl
    have := h.eq_false c' (fun P hP x hx y hy => (key x).trans ((hc _
      (Multiset.mem_map_of_mem _ hP) _ (Finset.mem_image_of_mem _ hx) _
      (Finset.mem_image_of_mem _ hy)).trans (key y).symm)) (fun m => isEmptyElim m) w.1
    simp only [c', dif_neg w.2] at this
    exact this

/-- Without seams, cutting changes nothing. -/
theorem isHomeomorphic_cutAll [IsEmpty f.Seam] (σ : f.Seam → Bool) :
    f.IsHomeomorphic (f.cutAll σ) := by
  refine ⟨Equiv.equivOfIsEmpty f.Seam Empty, fun m => isEmptyElim m,
    Multiset.map_congr rfl fun p _ => ComponentData.ext (Finset.ext fun a => ?_) ?_ ?_⟩
  · refine Finset.mem_image.trans ⟨?_, fun ha => ?_⟩
    · rintro ⟨b, hb, rfl⟩
      refine (mem_comap_boundary _).2 ?_
      rcases b with b | b | b
      exacts [hb, hb, isEmptyElim b.1]
    · have ha' := (mem_comap_boundary _).1 ha
      rcases a with a | a | a
      exacts [⟨inl a, ha', rfl⟩, ⟨inr (inl a), ha', rfl⟩, a.1.elim]
  · simp [cutPiece, Finset.eq_empty_of_isEmpty (f.seamSides p)]
  · simp [cutPiece, Finset.eq_empty_of_isEmpty (f.chosenSides σ p)]

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- The seamed annulus and the tube join their circles, span, and have no dots and Euler
characteristic zero. -/
theorem pictures_seamAnnulus_tube :
    (∀ a b, seamAnnulus.IsLabelledBy a b ↔ a (inl true) = a (inl false)) ∧
    (∀ a b, (twoCircles true).IsLabelledBy a b ↔ a (inl true) = a (inl false)) ∧
    seamAnnulus.Spans ∧ (twoCircles true).Spans ∧
    seamAnnulus.eulerChar = 0 ∧ (twoCircles true).eulerChar = 0 ∧ (twoCircles true).IsUndotted := by
  refine ⟨fun a b => ⟨?_, fun h => ?_⟩, fun a b => ⟨?_, fun h => ?_⟩, ⟨fun R hR => ?_, ?_⟩,
    ⟨fun R hR => ?_, fun _ _ _ w => Empty.elim w⟩, ?_, ?_, ?_⟩
  · rintro ⟨c, hc, -, -⟩
    have key : ∀ i, a (inl i) = c () := fun i => by
      obtain ⟨R, hR, hi⟩ := exists_mem_region seamAnnulus (inl i)
      obtain ⟨b', -, -, hb⟩ := mem_regions_seamAnnulus hR
      rcases (hb _).1 hi with e | e
      · obtain rfl := inl_injective e
        exact hc R hR (inl i) hi (inr (inr ((), i))) ((hb _).2 (.inr rfl))
      · cases e
    rw [key, key]
  · refine ⟨fun _ => a (inl true), fun R hR x hx y hy => ?_,
      fun m => Empty.elim m, fun m => Empty.elim m⟩
    obtain ⟨i, -, -, hb⟩ := mem_regions_seamAnnulus hR
    rcases (hb x).1 hx with rfl | rfl <;> rcases (hb y).1 hy with rfl | rfl <;>
      cases i <;> first | rfl | exact h | exact h.symm
  · rintro ⟨c, hc, -, -⟩
    exact hc ⟨{inl true, inl false}, 0, 0⟩ (by rw [regions_twoCircles_true]; simp) (inl true)
      (by simp) (inl false) (by simp)
  · refine ⟨Empty.elim, fun R hR x hx y hy => ?_, fun m => Empty.elim m, fun m => Empty.elim m⟩
    rw [regions_twoCircles_true, Multiset.mem_singleton] at hR
    subst hR
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy <;>
      first
      | (obtain rfl := Finset.mem_singleton.1 hx; obtain rfl := Finset.mem_singleton.1 hy; rfl)
      | (obtain rfl := Finset.mem_singleton.1 hx; exact h.symm)
      | (obtain rfl := Finset.mem_singleton.1 hy; exact h)
      | rfl
  · obtain ⟨i, -, -, hb⟩ := mem_regions_seamAnnulus hR
    exact ⟨inl i, (hb _).2 (.inl rfl)⟩
  · intro c hc _ w
    obtain ⟨R, hR, hi⟩ := exists_mem_region seamAnnulus (inl true)
    obtain ⟨i, -, -, hb⟩ := mem_regions_seamAnnulus hR
    rcases (hb _).1 hi with e | e
    · obtain rfl := inl_injective e
      exact (hc R hR (inl true) hi (inr (inr ((), true))) ((hb _).2 (.inr rfl))).symm
    · cases e
  · rw [regions_twoCircles_true, Multiset.mem_singleton] at hR
    subst hR
    exact Finset.insert_nonempty _ _
  · rw [eulerChar, Multiset.sum_eq_zero fun x hx => ?_]
    · rfl
    · obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨i, hd, -, -⟩ := mem_regions_seamAnnulus hR
      exact hd
  · rw [eulerChar, regions_twoCircles_true]
    rfl
  · intro R hR
    rw [regions_twoCircles_true, Multiset.mem_singleton] at hR
    subst hR
    rfl

end DisorientedSurface

open DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {rels : Set (DisorientedPicture R)}

/-- **The expansion along all seams**: a surface between markless diagrams is the weighted sum of
its cuts, and the sum without weights is a surface without seams connected as the surface. -/
theorem exists_forgetSeams (hrels : dottedNeckRelations R ω ⊆ rels) (n : ℕ) :
    ∀ {S T : DisorientedSmoothing} [IsEmpty S.Mark] [IsEmpty T.Mark] (f : DisorientedSurface S T),
      Fintype.card f.Seam = n →
    (DisorientedLocalCob.ofSurface f :
        (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      ∑ σ : f.Seam → Bool, cutWeight ω σ • DisorientedLocalCob.ofSurface (f.cutAll σ) ∧
    ∃ G : DisorientedSurface S T, IsEmpty G.Seam ∧
      (DisorientedLocalCob.ofSurface G :
        (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
        ∑ σ : f.Seam → Bool, DisorientedLocalCob.ofSurface (f.cutAll σ) ∧
      (∀ a b, G.IsLabelledBy a b ↔ f.IsLabelledBy a b) ∧ (f.Spans → G.Spans) ∧
      (f.IsUndotted → G.IsUndotted) ∧ G.eulerChar = f.eulerChar := by
  induction n with
  | zero =>
    intro S T _ _ f hf
    have : IsEmpty f.Seam := Fintype.card_eq_zero_iff.1 hf
    refine ⟨?_, f, this, ?_, fun _ _ => Iff.rfl, id, id, rfl⟩
    · rw [Fintype.sum_unique, ← ofSurface_congr (isHomeomorphic_cutAll f _)]
      simp [cutWeight]
    · rw [Fintype.sum_unique, ← ofSurface_congr (isHomeomorphic_cutAll f _)]
  | succ n ih =>
    intro S T _ _ f hf
    obtain ⟨z⟩ : Nonempty f.Seam := Fintype.card_pos_iff.1 (by omega)
    have : IsEmpty (DisorientedSmoothing.disjointUnion T
        (DisorientedSmoothing.ofCircles Bool)).Mark :=
      inferInstanceAs (IsEmpty (T.Mark ⊕ Empty))
    obtain ⟨hexp, G, hG, hsum, hlab, hsp, hud, hχ⟩ := ih (openSeam f z) (by
      show Fintype.card {w : f.Seam // w ≠ z} = n
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega)
    obtain ⟨hla, hlt, hsa, hst, hχa, hχt, hut⟩ := pictures_seamAnnulus_tube
    let e := (Equiv.piSplitAt z fun _ : f.Seam => Bool).symm
    have hf' := isHomeomorphic_openSeam_stack f z
    have hreindex : ∀ w : Bool → R, ∀ u : ((openSeam f z).Seam → Bool) → R,
        (∑ σ, u σ • (DisorientedLocalCob.ofSurface ((openSeam f z).cutAll σ) :
          (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of _)) ≫
          (w true • DisorientedLocalCob.ofSurface (insertPicture T (dottedPair true)) +
            w false • DisorientedLocalCob.ofSurface (insertPicture T (dottedPair false))) =
        ∑ σ : f.Seam → Bool, (w (σ z) * u fun v => σ v.1) •
          DisorientedLocalCob.ofSurface (f.cutAll σ) := by
      intro w u
      rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Preadditive.comp_add]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
      · rw [Linear.comp_smul, Preadditive.sum_comp, Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Linear.smul_comp, smul_smul, DisorientedLocalCob.ofSurface_comp,
          ofSurface_congr (isHomeomorphic_cutAll_openSeam_stack f z _ σ)]
        congr 1
        · simp only [e, Equiv.piSplitAt_symm_apply, dif_pos]
          congr 2
          funext v
          simp [v.2]
          rfl
    refine ⟨?_, G.stack (insertPicture T (twoCircles true)), ?_, ?_, fun a b => ?_, fun h => ?_,
      fun h => ?_, ?_⟩
    · rw [← ofSurface_congr hf', ← DisorientedLocalCob.ofSurface_comp,
        ofSurface_insertPicture_seamAnnulus R ω hrels T, hexp]
      refine (hreindex (fun d => cond d (ω : R) ((ω⁻¹ : Rˣ) : R)) _).trans
        (Finset.sum_congr rfl fun σ _ => congrArg (· • _) ?_)
      rw [cutWeight, cutWeight, Fintype.prod_eq_mul_prod_subtype_ne _ z]
      rfl
    · have : IsEmpty (insertPicture T (twoCircles true)).Seam :=
        inferInstanceAs (IsEmpty (T.Mark ⊕ Empty))
      exact isEmpty_stackedSeam G _
    · have hn := ofSurface_insertPicture_sub_sub_eq_zero (rels := rels) T
        (Q := twoCircles true) (Q' := dottedPair true) (Q'' := dottedPair false)
        (hrels (by simp [dottedNeckRelations]))
      rw [sub_sub, sub_eq_zero] at hn
      have h := hreindex (fun _ => (1 : R)) (fun _ => 1)
      simp only [one_smul, mul_one] at h
      rw [← DisorientedLocalCob.ofSurface_comp, hn, hsum, h]
    · rw [isLabelledBy_stack_iff]
      refine (exists_congr fun c => and_congr (hlab a c) ?_).trans
        (isLabelledBy_stack_iff.symm.trans ⟨hf'.isLabelledBy, hf'.symm.isLabelledBy⟩)
      rw [isLabelledBy_insertPicture_iff, isLabelledBy_insertPicture_iff, hla, hlt]
    · have hW := h.openSeam f z
      refine (spans_stack_iff (hsp hW) hst.insertPicture).2 fun b hb hb' =>
        (spans_stack_iff hW hsa.insertPicture).1 (hf'.symm.spans h) b ((hlab _ _).1 hb) ?_
      rw [isLabelledBy_insertPicture_iff, hla]
      rwa [isLabelledBy_insertPicture_iff, hlt] at hb'
    · refine (hud fun p hp => ?_).stack hut.insertPicture
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
      exact h q hq
    · rw [eulerChar_stack, hχ, eulerChar_insertPicture, hχt, ← hf'.eulerChar_eq, eulerChar_stack,
        eulerChar_insertPicture, hχa]

end Canon.ClarkMorrisonWalker

end
