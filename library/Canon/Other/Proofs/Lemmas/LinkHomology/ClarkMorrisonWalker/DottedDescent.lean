import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ClosedRegions
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# The relations of undotted surfaces follow from the dotted ones

A tube is the sum of the two ways of dotting one of its discs, so 4Tu follows, and a torus is
twice a sphere with a dot. The sphere and fringe relations are dotted relations as they stand.
So gluings of S, T, 4Tu and the fringe relations vanish modulo the dotted relations, and neither
this nor neck cutting needs two dots on a sheet to vanish.
-/

namespace Canon.ClarkMorrisonWalker.DottedDescent

open CategoryTheory BarNatan Sum DisorientedSurface LocalPictures

variable {R : Type} [CommRing R] {ω : Rˣ} {M M' : DisorientedSmoothing}

/-- Components can be compared by their three data. -/
local instance {A : Type} [DecidableEq A] : DecidableEq (ComponentData A) := fun p q =>
  decidable_of_iff (p.boundary = q.boundary ∧ p.degree = q.degree ∧ p.dots = q.dots)
    ComponentData.ext_iff.symm

/-- A picture glued beside a diagram, as a combination. -/
noncomputable def glued (T : DisorientedSmoothing)
    (P : DisorientedSurface M DisorientedSmoothing.empty) :
    Free.of R (DisorientedSmoothing.disjointUnion T M) ⟶ Free.of R T :=
  Finsupp.single (DottedDisorientedCobordism.mk (insertPicture T P)) 1

/-- Homeomorphic pictures glue alike. -/
theorem glued_congr (T : DisorientedSmoothing)
    {P Q : DisorientedSurface M DisorientedSmoothing.empty} (h : P.IsHomeomorphic Q) :
    glued (R := R) T P = glued T Q :=
  congrArg (Finsupp.single · 1) (DottedDisorientedCobordism.mk_eq_mk_iff.2 (by
    rw [insertPicture_eq_relabel, insertPicture_eq_relabel]
    exact ((isHomeomorphic_refl _).sideBySide h).relabel _ _))

/-- A picture under a surface glues as the surface beside a product under the glued picture. -/
theorem glued_stack (T : DisorientedSmoothing) (W : DisorientedSurface M M')
    (P : DisorientedSurface M' DisorientedSmoothing.empty) :
    (Finsupp.single (DottedDisorientedCobordism.mk ((DisorientedSurface.refl T).sideBySide W)) 1 :
        Free.of R (DisorientedSmoothing.disjointUnion T M) ⟶
          Free.of R (DisorientedSmoothing.disjointUnion T M')) ≫ glued T P =
      glued T (W.stack P) := by
  refine (Free.single_comp_single R DisorientedSmoothing
    (DottedDisorientedCobordism.mk ((DisorientedSurface.refl T).sideBySide W))
    (DottedDisorientedCobordism.mk (insertPicture T P)) (1 : R) 1).trans ?_
  rw [one_mul]
  refine congrArg (Finsupp.single · 1) (DottedDisorientedCobordism.mk_eq_mk_iff.2 ?_)
  rw [insertPicture_eq_relabel, insertPicture_eq_relabel]
  exact ((isHomeomorphic_stack_relabel _ _ _).trans
    (((isHomeomorphic_sideBySide_stack _ _ _ _).trans
      ((isHomeomorphic_refl_stack _).sideBySide (isHomeomorphic_refl _))).relabel _ _))

/-- A glued combination is the combination of the glued pictures. -/
theorem glueRelation_single (T : DisorientedSmoothing)
    (P : DisorientedSurface M DisorientedSmoothing.empty) (c : R) :
    glueRelation T ⟨M, Finsupp.single P c⟩ = c • glued T P :=
  Finsupp.mapDomain_single.trans (Finsupp.smul_single_one _ c).symm

theorem glueRelation_add (T : DisorientedSmoothing)
    (r s : DisorientedSurface M DisorientedSmoothing.empty →₀ R) :
    glueRelation T ⟨M, r + s⟩ = glueRelation T ⟨M, r⟩ + glueRelation T ⟨M, s⟩ :=
  Finsupp.mapDomain_add

theorem glueRelation_sub (T : DisorientedSmoothing)
    (r s : DisorientedSurface M DisorientedSmoothing.empty →₀ R) :
    glueRelation T ⟨M, r - s⟩ = glueRelation T ⟨M, r⟩ - glueRelation T ⟨M, s⟩ :=
  Finsupp.mapDomain_sub

/-- A relation glued beside a diagram vanishes. -/
theorem glueRelation_mem {rels : Set (DisorientedPicture R)} {r : DisorientedPicture R}
    (hr : r ∈ rels) (T : DisorientedSmoothing) :
    glueRelation T r ∈ relationSubmodule rels _ _ :=
  Submodule.subset_span ⟨r, hr, T, 𝟙 _, 𝟙 _, by simp⟩

/-- Two circles as the disc or tube between them. -/
abbrev pairOf : DisorientedSmoothing := DisorientedSmoothing.ofCircles Bool

/-- The dot on the disc of the circle `b` of two. -/
noncomputable abbrev dottedPair (b : Bool) : DisorientedSurface pairOf DisorientedSmoothing.empty :=
  withDots (twoCircles false) fun s => if inl b ∈ s then 1 else 0

/-- The tube relation under any surface on two circles: a tube is the two dotted pairs of discs. -/
theorem tube_stack_mem (T : DisorientedSmoothing) (W : DisorientedSurface M pairOf) :
    glued T (W.stack (twoCircles true)) - glued T (W.stack (dottedPair true)) -
        glued T (W.stack (dottedPair false)) ∈
      relationSubmodule (dottedNeckRelations R ω)
        (Free.of R (DisorientedSmoothing.disjointUnion T M)) (Free.of R T) := by
  have h := comp_mem_relationSubmodule
    (Finsupp.single (DottedDisorientedCobordism.mk ((DisorientedSurface.refl T).sideBySide W)) 1 :
      Free.of R (DisorientedSmoothing.disjointUnion T M) ⟶ _)
    (glueRelation_mem (T := T) (rels := dottedNeckRelations R ω)
      (r := ⟨pairOf, Finsupp.single (twoCircles true) 1 - Finsupp.single (dottedPair true) 1 -
        Finsupp.single (dottedPair false) 1⟩) (by simp [dottedNeckRelations]))
  rw [glueRelation_sub, glueRelation_sub, glueRelation_single, glueRelation_single,
    glueRelation_single, one_smul, one_smul, one_smul] at h
  refine (congrArg (· ∈ relationSubmodule (dottedNeckRelations R ω) _ _) ?_).mp h
  exact (Preadditive.comp_sub _ _ _).trans (congrArg₂ (· - ·)
    ((Preadditive.comp_sub _ _ _).trans
      (congrArg₂ (· - ·) (glued_stack T W _) (glued_stack T W _))) (glued_stack T W _))

/-- Four circles brought to two: the circles `i` and `j` go up and the others are capped off. -/
noncomputable def bringPair (i j : Fin 4) :
    DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 4)) pairOf :=
  DisorientedSurface.ofPieces (Z := Empty) (fun m => m.elim Empty.elim Empty.elim)
    (fun z => z.elim) (fun z => z.elim)
    (Sum.elim id (Sum.elim (fun b => cond b i j) fun x => x.1.elim))
    fun x => x.1.elim Empty.elim Empty.elim

/-- The tube from nothing to two circles. -/
noncomputable def cupPair : DisorientedSurface DisorientedSmoothing.empty pairOf :=
  DisorientedSurface.ofPieces (Z := Empty) (fun m => m.elim Empty.elim Empty.elim)
    (fun z => z.elim) (fun z => z.elim) (fun _ => ())
    fun x => x.1.elim Empty.elim Empty.elim

/-- Four discs with a dot on the one on the circle `k`. -/
noncomputable abbrev dottedDisc (k : Fin 4) :
    DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 4)) DisorientedSmoothing.empty :=
  withDots (tube 0 0) fun s => if inl k ∈ s then 1 else 0

instance (i j : Fin 4) : IsEmpty (bringPair i j).Seam := inferInstanceAs (IsEmpty Empty)
instance : IsEmpty cupPair.Seam := inferInstanceAs (IsEmpty Empty)
instance (i j : Fin 4) : IsEmpty (tube i j).Seam := inferInstanceAs (IsEmpty Empty)
instance (b : Bool) : IsEmpty (twoCircles b).Seam := inferInstanceAs (IsEmpty Empty)
instance (g : ℕ) : IsEmpty (closedRegion g).Seam := inferInstanceAs (IsEmpty Empty)

instance {Y : DisorientedSurface M DisorientedSmoothing.empty} [h : IsEmpty Y.Seam] (d) :
    IsEmpty (withDots Y d).Seam :=
  h

theorem flat_twoCircles (joined : Bool) :
    (twoCircles joined).flat = (Finset.univ.image (Sum.elim (fun c => joined || c)
      (fun x : Fin 0 => x.elim0) : Bool ⊕ Fin 0 → Bool)).val.map fun v =>
        ⟨{a | Sum.elim (fun c => joined || c) (fun x : Fin 0 => x.elim0) a = v},
          4 * (2 - ((Finset.univ.filter fun a : Bool ⊕ Fin 0 =>
            Sum.elim (fun c => joined || c) (fun x : Fin 0 => x.elim0) a = v).card : ℤ)), 0⟩ :=
  flat_ofPieces _ _ _ _ _ _ (by rintro (a | a | ⟨a, -⟩) <;> first | exact a.elim | rfl)

theorem flat_tube (i j : Fin 4) :
    (tube i j).flat = (Finset.univ.image (Sum.elim (fun c => if c = j then i else c)
      (fun x : Fin 0 => x.elim0) : Fin 4 ⊕ Fin 0 → Fin 4)).val.map fun v =>
        ⟨{a | Sum.elim (fun c => if c = j then i else c) (fun x : Fin 0 => x.elim0) a = v},
          4 * (2 - ((Finset.univ.filter fun a : Fin 4 ⊕ Fin 0 =>
            Sum.elim (fun c => if c = j then i else c) (fun x : Fin 0 => x.elim0) a = v).card : ℤ)),
          0⟩ :=
  flat_ofPieces _ _ _ _ _ _ (by rintro (a | a | ⟨a, -⟩) <;> first | exact a.elim | rfl)

theorem flat_bringPair (i j : Fin 4) :
    (bringPair i j).flat = (Finset.univ.image (Sum.elim id fun b => cond b i j :
      Fin 4 ⊕ Bool → Fin 4)).val.map fun v =>
        ⟨{a | Sum.elim id (fun b => cond b i j) a = v},
          4 * (2 - ((Finset.univ.filter fun a : Fin 4 ⊕ Bool =>
            Sum.elim id (fun b => cond b i j) a = v).card : ℤ)), 0⟩ :=
  flat_ofPieces _ _ _ _ _ _ (by rintro (a | a | ⟨a, -⟩) <;> first | exact a.elim | rfl)

theorem flat_cupPair :
    cupPair.flat = {⟨(Finset.univ : Finset (Fin 0 ⊕ Bool)), 0, 0⟩} :=
  (flat_ofPieces (S := DisorientedSmoothing.empty) (T := pairOf) (Z := Empty) _ _ _
    (fun _ => ()) _ (fun _ => ()) fun _ => rfl).trans (by decide)

/-- Regions on circles after dots are put on. -/
theorem flat_withDots (Y : DisorientedSurface M DisorientedSmoothing.empty)
    [IsEmpty Y.Seam] (c : M.Circle) :
    (withDots Y fun s => if inl c ∈ s then 1 else 0).flat =
      Y.flat.map fun p => ⟨p.boundary, p.degree, if inl c ∈ p.boundary then 1 else 0⟩ := by
  refine (map_map_congr fun p => ?_).trans (map_map_congr fun p => rfl).symm
  refine ComponentData.ext rfl rfl (if_congr ?_ rfl rfl)
  exact ⟨fun h => Finset.mem_image_of_mem flatAtom h, fun h => by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
    obtain rfl := flatAtom_injective (a₁ := a) (a₂ := inl c) he
    exact ha⟩

theorem flat_closedRegion (g : ℕ) : (closedRegion g).flat = {⟨∅, 8 - 8 * g, 0⟩} := rfl

/-- The three surfaces of the tube relation under four circles brought to two are a tube and four
discs with one of two dotted. -/
theorem bringPair_stack :
    ((bringPair 0 1).stack (twoCircles true)).flat = (tube 0 1).flat ∧
    ((bringPair 2 3).stack (twoCircles true)).flat = (tube 2 3).flat ∧
    ((bringPair 0 2).stack (twoCircles true)).flat = (tube 0 2).flat ∧
    ((bringPair 1 3).stack (twoCircles true)).flat = (tube 1 3).flat ∧
    ∀ i j : Fin 4, i ≠ j →
      ((bringPair i j).stack (dottedPair true)).flat = (dottedDisc i).flat ∧
      ((bringPair i j).stack (dottedPair false)).flat = (dottedDisc j).flat := by
  simp only [flat_stack, flat_withDots, flat_bringPair, flat_twoCircles, flat_tube]
  decide +kernel

/-- A tube closed by a tube is a torus; closed by a dotted pair of discs, a dotted sphere. -/
theorem cupPair_stack :
    (cupPair.stack (twoCircles true)).flat = (closedRegion 1).flat ∧
    ∀ b, (cupPair.stack (dottedPair b)).flat = {⟨∅, 8, 1⟩} := by
  simp only [flat_stack, flat_withDots, flat_cupPair, flat_twoCircles, flat_closedRegion]
  decide +kernel

/-- Gluing S, T, 4Tu and the fringe relations gives what vanishes by the dotted relations. -/
theorem glueRelation_mem_dotted {r : DisorientedPicture R} (hr : r ∈ disorientedRelations R ω)
    (T : DisorientedSmoothing) :
    glueRelation T r ∈ relationSubmodule (dottedNeckRelations R ω)
      (Free.of R (DisorientedSmoothing.disjointUnion T r.1)) (Free.of R T) := by
  simp only [disorientedRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact glueRelation_mem (by simp [dottedNeckRelations]) T
  · have h1 := tube_stack_mem (ω := ω) (R := R) T cupPair
    have hd := glueRelation_mem (R := R) (rels := dottedNeckRelations R ω)
      (r := ⟨DisorientedSmoothing.empty, Finsupp.single (withDots (closedRegion 0) fun _ => 1) 1 -
        Finsupp.single (DisorientedSurface.refl _) 1⟩) (by simp [dottedNeckRelations]) T
    have hs : ∀ b, (cupPair.stack (dottedPair b)).IsHomeomorphic
        (withDots (closedRegion 0) fun _ => 1) :=
      fun b => isHomeomorphic_of_flat ((cupPair_stack.2 b).trans (by rfl))
    rw [glued_congr T (isHomeomorphic_of_flat cupPair_stack.1), glued_congr T (hs true),
      glued_congr T (hs false)] at h1
    rw [glueRelation_sub, glueRelation_single, glueRelation_single, one_smul, one_smul] at hd
    rw [glueRelation_sub, glueRelation_single, glueRelation_single, one_smul]
    convert add_mem h1 (add_mem hd hd) using 1
    rw [two_smul]
    abel
  · obtain ⟨h01, h23, h02, h13, hdot⟩ := bringPair_stack
    have key : ∀ i j : Fin 4, ((bringPair i j).stack (twoCircles true)).flat = (tube i j).flat →
        i ≠ j → glued (R := R) T (tube i j) - glued T (dottedDisc i) - glued T (dottedDisc j) ∈
          relationSubmodule (dottedNeckRelations R ω) _ _ := fun i j h hij => by
      have := tube_stack_mem (ω := ω) (R := R) T (bringPair i j)
      rwa [glued_congr T (isHomeomorphic_of_flat h),
        glued_congr T (isHomeomorphic_of_flat (hdot i j hij).1),
        glued_congr T (isHomeomorphic_of_flat (hdot i j hij).2)] at this
    rw [glueRelation_sub, glueRelation_sub, glueRelation_add, glueRelation_single,
      glueRelation_single, glueRelation_single, glueRelation_single, one_smul, one_smul, one_smul,
      one_smul]
    convert sub_mem (sub_mem (add_mem (key 0 1 h01 (by decide)) (key 2 3 h23 (by decide)))
      (key 0 2 h02 (by decide))) (key 1 3 h13 (by decide)) using 1
    abel
  · exact glueRelation_mem (by simp [dottedNeckRelations]) T
  · exact glueRelation_mem (by simp [dottedNeckRelations]) T
  · exact glueRelation_mem (by simp [dottedNeckRelations]) T

/-- What vanishes by S, T, 4Tu and the fringe relations vanishes by the dotted relations. -/
theorem relationSubmodule_le (X Y : Free R DisorientedSmoothing) :
    relationSubmodule (disorientedRelations R ω) X Y ≤
      relationSubmodule (dottedNeckRelations R ω) X Y :=
  Submodule.span_le.2 fun _ ⟨_, hr, T, f, g, hz⟩ => hz ▸
    comp_mem_relationSubmodule f (mem_relationSubmodule_comp (glueRelation_mem_dotted hr T) g)

end Canon.ClarkMorrisonWalker.DottedDescent
