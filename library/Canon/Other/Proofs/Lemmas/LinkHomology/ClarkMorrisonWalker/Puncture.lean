import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamAnnulus
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.DottedRegions
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PictureGluing

/-!
# Relations on the regions of any surface

New circles without marks are cut into the regions of a surface at given atoms, and a local picture
without marks is glued to them. So the neck cutting and sphere relations hold inside
every surface, whatever marks it has at its ends.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.puncture`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_puncture_stack`;
* `ClarkMorrisonWalker.ofSurface_neckCut`,
  `ClarkMorrisonWalker.ofSurface_dottedSphere`, `ClarkMorrisonWalker.ofSurface_sphere`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData Sum Relation LocalPictures

variable {S T M : DisorientedSmoothing}

namespace DisorientedSurface

variable (Y : DisorientedSurface S T) {K : Type} [Fintype K] [DecidableEq K]

/-- An atom of a surface among those after circles are added at the top. -/
def oldAtom {Z : Type} : SurfaceAtom S T Z →
    SurfaceAtom S (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) Z :=
  Sum.map id (Sum.map inl id)

/-- The circles cut into a region. -/
def punctures (at' : K → SurfaceAtom S T Y.Seam) (p : ComponentData (SurfaceAtom S T Y.Seam)) :
    Finset K :=
  {c | at' c ∈ p.boundary}

/-- The seam at a mark, after circles are added at the top. -/
def addedSeam (m : S.Mark ⊕ (T.Mark ⊕ Empty)) : Y.Seam :=
  Y.seamOf (Sum.map id (Sum.elim id Empty.elim) m)

omit [Fintype K] [DecidableEq K] in
/-- Added circles keep the number of ends of a seam. -/
theorem card_addedSeam_le (z : Y.Seam) :
    (Finset.univ.filter fun m => Y.addedSeam m = z).card ≤ 2 := by
  refine le_of_eq_of_le ?_ (Y.card_ends_le z)
  exact Finset.card_equiv ((Equiv.refl _).sumCongr (Equiv.sumEmpty T.Mark Empty))
    fun m => Finset.mem_filter.trans (Iff.trans (by
      rcases m with m | (m | m) <;> [simp [addedSeam]; simp [addedSeam]; exact m.elim])
      Finset.mem_filter.symm)

/-- Added circles keep the entries and exits of a seam. -/
theorem card_addedSeam_eq (z : Y.Seam) :
    (Finset.univ.filter fun m : S.Mark ⊕ (T.Mark ⊕ Empty) => Y.addedSeam m = z ∧ isEntry S
        (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) m = true).card =
      (Finset.univ.filter fun m : S.Mark ⊕ (T.Mark ⊕ Empty) => Y.addedSeam m = z ∧ isEntry S
        (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) m =
          false).card := by
  have h : ∀ b, (Finset.univ.filter fun m : S.Mark ⊕ (T.Mark ⊕ Empty) => Y.addedSeam m = z ∧
      isEntry S (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) m =
        b).card =
      (Finset.univ.filter fun m => Y.seamOf m = z ∧ isEntry S T m = b).card := fun b =>
    Finset.card_equiv ((Equiv.refl _).sumCongr (Equiv.sumEmpty T.Mark Empty))
      fun m => Finset.mem_filter.trans (Iff.trans (by
        rcases m with m | (m | m) <;>
          [simp [addedSeam, isEntry]; simp [addedSeam, isEntry]; exact m.elim])
          Finset.mem_filter.symm)
  rw [h, h]
  exact Y.card_entries_eq z

/-- A surface with circles cut into its regions at the given atoms, as new circles at the top. -/
def puncture (at' : K → SurfaceAtom S T Y.Seam) : DisorientedSurface S
    (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) where
  Seam := Y.Seam
  seamOf := Y.addedSeam
  card_ends_le := Y.card_addedSeam_le
  card_entries_eq := Y.card_addedSeam_eq
  regions := Y.regions.map fun p =>
    ⟨p.boundary.image oldAtom ∪ (punctures Y at' p).image (inr ∘ inl ∘ inr),
      p.degree - 4 * (punctures Y at' p).card, p.dots⟩
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    rcases a with a | (a | c) | a
    on_goal 3 =>
      refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_) (Y.countP_eq_one (at' c))
      simp [punctures, oldAtom]
    all_goals
      first
      | refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_) (Y.countP_eq_one (inl a))
      | refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_)
          (Y.countP_eq_one (inr (inl a)))
      | refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_)
          (Y.countP_eq_one (inr (inr a)))
      simp [oldAtom]
  isRegion p hp := by
    classical
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    let o : S.Mark ⊕ (T.Mark ⊕ Empty) → Y.Seam := Y.addedSeam
    obtain ⟨hcl, g, hg⟩ := (Y.isRegion q hq).map (o' := o)
      (S' := S) (T' := DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K))
      (φ := oldAtom) (k := Prod.map (Sum.map id inl) id)
      (Function.injective_id.sumMap (inl_injective.sumMap Function.injective_id))
      ((Function.injective_id.sumMap inl_injective).prodMap Function.injective_id)
      (fun x => by rcases x with ⟨m | m, b⟩ <;> rfl)
      (fun x => by rcases x with ⟨m | m, b⟩ <;> simp [boundaryInterval])
      fun y _ _ => by
        rcases y with ⟨m | (m | m), b⟩
        exacts [⟨(inl m, b), rfl⟩, ⟨(inr m, b), rfl⟩, m.elim]
    set new : Finset (SurfaceAtom S
        (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) Y.Seam) :=
      (punctures Y at' q).image (inr ∘ inl ∘ inr)
    have hsides : regionSides o ⟨q.boundary.image oldAtom ∪ new,
        q.degree - 4 * (punctures Y at' q).card, q.dots⟩ = regionSides o (q.map oldAtom) := by
      ext x
      simp [regionSides, sideAtom, new]
    refine ⟨fun x hx => hsides.symm ▸ hcl x (hsides ▸ hx), g, ?_⟩
    let cu : K → SurfaceAtom S
        (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) Y.Seam :=
      inr ∘ inl ∘ inr
    have hcurve : ∀ c a, EqvGen (IntervalStep o) (cu c) a → a = cu c := by
      intro c a h
      have key : ∀ u v, EqvGen (IntervalStep o) u v → (u = cu c ↔ v = cu c) := by
        intro u v huv
        induction huv with
        | rel u v h => obtain ⟨y, rfl, rfl⟩ := h; simp [sideAtom, cu]
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      exact (key _ _ h).1 rfl
    have hdisj : Disjoint ((q.map (oldAtom (K := K))).boundary.image (boundaryCurve o))
        (new.image (boundaryCurve o)) := by
      refine Finset.disjoint_left.2 fun C h₁ h₂ => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h₂
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
      obtain rfl := hcurve c a (boundaryCurve_eq_iff.1 e)
      obtain ⟨d, -, hd⟩ := Finset.mem_image.1 ha
      rcases d with d | d | d <;> simp [oldAtom, cu] at hd
    have hinj : ∀ c c' : K, boundaryCurve o (cu c) = boundaryCurve o (cu c') → c = c' :=
      fun c c' e => by simpa [cu] using (hcurve c _ (boundaryCurve_eq_iff.1 e)).symm
    have hcard : ((q.boundary.image oldAtom ∪ new).image (boundaryCurve o)).card =
        ((q.map (oldAtom (K := K))).boundary.image (boundaryCurve o)).card +
          (punctures Y at' q).card := by
      rw [Finset.image_union]
      refine (Finset.card_union_of_disjoint hdisj).trans (congrArg _ ?_)
      refine Eq.trans ?_ (Finset.card_image_of_injective (punctures Y at' q)
        (f := fun c => boundaryCurve o (cu c)) fun c c' => hinj c c')
      exact congrArg Finset.card Finset.image_image
    refine Eq.trans ?_ (congrArg (fun n : ℕ => 4 * (2 - 2 * (g : ℤ) - n)) hcard).symm
    rw [hsides]
    simp only [ComponentData.map_degree] at hg
    push_cast
    linarith

variable {Y} {at' : K → SurfaceAtom S T Y.Seam}
  (P : DisorientedSurface (DisorientedSmoothing.ofCircles K) DisorientedSmoothing.empty)
  {H : DisorientedSurface S T} (e : Y.Seam ⊕ P.Seam ≃ H.Seam)

/-- A region with circles cut into it, its seams renamed and the circles kept apart. -/
def puncturedPiece (at' : K → SurfaceAtom S T Y.Seam)
    (p : ComponentData (SurfaceAtom S T Y.Seam)) : ComponentData (SurfaceAtom S T H.Seam ⊕ K) :=
  ⟨p.boundary.image (inl ∘ renameSeams (e ∘ inl)) ∪ (punctures Y at' p).image inr,
    p.degree - 4 * (punctures Y at' p).card, p.dots⟩

/-- A punctured surface under a glued picture is any surface with the seams of both and the
regions so glued. -/
theorem isHomeomorphic_puncture_stack (he : ∀ m, e (inl (Y.seamOf m)) = H.seamOf m)
    (hreg : ((P.regions.map (ComponentData.map (upperPiece (S := S) (T := T) (P := P)
        (W := puncture Y at') e))).foldr insertComponent
          (Y.regions.map (puncturedPiece P e at'))).map (comap inl) = H.regions) :
    ((puncture Y at').stack (insertPicture T P)).IsHomeomorphic H := by
  classical
  refine isHomeomorphic_stack_insertPicture H e (fun a b ⟨m, _⟩ => m.elim)
    (fun z => ⟨e.symm z, e.apply_symm_apply z⟩) (fun a b h => e.injective h ▸ .refl a)
    (fun m => he (inl m)) (fun m => he (inr m)) ?_
  refine Eq.trans (congrArg (Multiset.map _) ?_) hreg
  have hlow : ∀ a, lowerPiece (W := puncture Y at') (P := P) (T := T) e (oldAtom a) =
      inl (renameSeams (e ∘ inl) a) := by
    rintro (a | a | a) <;> rfl
  have hinj : Function.Injective (lowerPiece (W := puncture Y at') (P := P) (T := T) e) := by
    rintro (a | (a | a) | ⟨a, i⟩) (b | (b | b) | ⟨b, j⟩) h <;>
      simp [lowerPiece] at h
    all_goals first
      | (subst h; rfl)
      | (obtain ⟨h, rfl⟩ := h; obtain rfl := inl_injective (e.injective h); rfl)
  have hsep : IsSeparated (puncture Y at').regions := fun a =>
    ((puncture Y at').countP_eq_one a).le
  rw [amalgamate_add, amalgamate_map hinj, hsep.amalgamate_eq]
  refine congrArg (Multiset.foldr insertComponent · _) ?_
  refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun p _ => ?_)
  refine ComponentData.ext ?_ rfl rfl
  show (p.boundary.image oldAtom ∪ (punctures Y at' p).image _).image _ = _
  exact (Finset.image_union _ _).trans (congrArg₂ (· ∪ ·)
    (Finset.image_image.trans (Finset.image_congr fun a _ => hlow a))
    (Finset.image_image.trans rfl))

/-- A region meets a piece on new circles iff it has one of them. -/
theorem meets_puncturedPiece_iff {J : Finset K} {B : Finset (SurfaceAtom S T H.Seam)} {d : ℤ}
    {n : ℕ} (p : ComponentData (SurfaceAtom S T Y.Seam))
    (hB : ∀ a ∈ B, a ∉ p.boundary.image (renameSeams (e ∘ inl))) :
    Meets ⟨B.image inl ∪ J.image inr, d, n⟩ (puncturedPiece P e at' p) ↔
      ∃ c ∈ J, at' c ∈ p.boundary := by
  rw [meets_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rcases x with x | c
    · rcases Finset.mem_union.1 hx' with hx' | hx'
      · obtain ⟨a, ha, e'⟩ := Finset.mem_image.1 hx'
        have hax : renameSeams (e ∘ inl) a = x := inl_injective e'
        exact absurd (hax ▸ Finset.mem_image_of_mem _ ha) (hB x (by simpa using hx))
      · simp at hx'
    · exact ⟨c, by simpa using hx, by simpa [puncturedPiece, punctures] using hx'⟩
  · rintro ⟨c, hc, hc'⟩
    exact ⟨inr c, by simpa using hc, by simpa [puncturedPiece, punctures] using hc'⟩

end DisorientedSurface

namespace DisorientedSurface

/-- Components can be compared by their three data. -/
local instance decidableEqPunctureData {A : Type} [DecidableEq A] :
    DecidableEq (ComponentData A) := fun p q =>
  decidable_of_iff (p.boundary = q.boundary ∧ p.degree = q.degree ∧ p.dots = q.dots)
    ComponentData.ext_iff.symm

variable {Y H : DisorientedSurface S T}

/-- The regions of a markless picture made of pieces. -/
theorem regions_ofPieces_markless [IsEmpty M.Mark] {Z Q : Type} [Fintype Z] [DecidableEq Z]
    [DecidableEq Q] (o : M.Mark ⊕ DisorientedSmoothing.empty.Mark → Z) (h₁ h₂)
    (piece : SurfaceAtom M DisorientedSmoothing.empty Z → Q) (h₃) :
    (ofPieces o h₁ h₂ piece h₃).regions = (Finset.univ.image piece).val.map fun q : Q =>
      ⟨({a | piece a = q} : Finset (SurfaceAtom M DisorientedSmoothing.empty Z)),
        4 * (2 - (({a | piece a = q} : Finset (SurfaceAtom M DisorientedSmoothing.empty Z)).card :
          ℤ)), 0⟩ := by
  refine Multiset.map_congr rfl fun q _ => ComponentData.ext rfl ?_ rfl
  show 4 * (2 - _) - _ = _
  rw [funext (boundaryCurve_of_markless o),
    Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.eq_empty_of_isEmpty (Finset.univ.filter _ :
      Finset (BoundarySide M DisorientedSmoothing.empty))]
  simp

/-- Two circles with a tube. -/
theorem regions_twoCircles_true :
    (twoCircles true).regions = {⟨{inl true, inl false}, 0, 0⟩} := by
  refine (regions_ofPieces_markless (M := DisorientedSmoothing.ofCircles Bool) _ _ _ _ _).trans ?_
  exact @of_decide_eq_true _ (Multiset.decidableEq _ _) (by decide +kernel)

/-- Two circles with discs. -/
theorem regions_twoCircles_false :
    (twoCircles false).regions = {⟨{inl true}, 4, 0⟩, ⟨{inl false}, 4, 0⟩} := by
  refine (regions_ofPieces_markless (M := DisorientedSmoothing.ofCircles Bool) _ _ _ _ _).trans ?_
  exact @of_decide_eq_true _ (Multiset.decidableEq _ _) (by decide +kernel)

/-- A piece that meets nothing is put in front. -/
theorem insertComponent_cons_eq {A : Type*} [DecidableEq A] {p : ComponentData A}
    {F : Multiset (ComponentData A)} (h : F.filter (Meets p) = 0) :
    insertComponent p F = p ::ₘ F := by
  rw [insertComponent, h, Multiset.sum_zero, add_zero,
    Multiset.filter_eq_self.2 (Multiset.filter_eq_nil.1 h)]

/-- Pieces on single new circles are absorbed by the regions cut there. -/
theorem foldr_insert_discs {K : Type} [Fintype K] [DecidableEq K]
    (at' : K → SurfaceAtom S T Y.Seam)
    (P : DisorientedSurface (DisorientedSmoothing.ofCircles K) DisorientedSmoothing.empty)
    (e : Y.Seam ⊕ P.Seam ≃ H.Seam) (d : K → ℕ) :
    ((Finset.univ.val.map fun c : K =>
        (⟨{inr c}, 4, d c⟩ : ComponentData (SurfaceAtom S T H.Seam ⊕ K))).foldr insertComponent
          (Y.regions.map (puncturedPiece P e at'))).map (comap inl) =
      Y.regions.map fun p => ⟨p.boundary.image (renameSeams (e ∘ inl)), p.degree,
        p.dots + ∑ c ∈ punctures Y at' p, d c⟩ := by
  classical
  have hm : ∀ (c : K) p, Meets (⟨{inr c}, 4, d c⟩ : ComponentData (SurfaceAtom S T H.Seam ⊕ K))
      (puncturedPiece P e at' p) ↔ at' c ∈ p.boundary := fun c p => by
    simpa using meets_puncturedPiece_iff (J := {c}) (B := ∅) (d := 4) (n := d c) P e p
      (fun a ha => absurd ha (Finset.notMem_empty a))
  rw [foldr_insertComponent_eq_map (fun x => ?_) fun q hq => ?_, Multiset.map_map, Multiset.map_map]
  · refine Multiset.map_congr rfl fun p _ => ?_
    have hf : (Finset.univ.val.map fun c : K =>
        (⟨{inr c}, 4, d c⟩ : ComponentData (SurfaceAtom S T H.Seam ⊕ K))).filter
          (fun x => Meets x (puncturedPiece P e at' p)) =
        (punctures Y at' p).val.map fun c => ⟨{inr c}, 4, d c⟩ := by
      rw [Multiset.filter_map]
      exact congrArg (Multiset.map _) (Multiset.filter_congr fun c _ => hm c p)
    simp only [Function.comp_apply, hf]
    refine ComponentData.ext ?_ ?_ ?_
    · ext a
      simp only [mem_comap_boundary, add_boundary, Finset.mem_union, mem_boundary_sum]
      simp [puncturedPiece]
    · rw [comap_degree, add_degree, Cobordism.degree_sum, Multiset.map_map]
      show p.degree - 4 * _ + ((punctures Y at' p).val.map fun _ => (4 : ℤ)).sum = _
      simp
      ring
    · rw [comap_dots, add_dots, Cobordism.dots_sum, Multiset.map_map]
      rfl
  · rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_le_one]
    intro c hc c' hc'
    obtain rfl := Finset.mem_singleton.1 (Finset.mem_filter.1 hc).2
    simpa using Finset.mem_singleton.1 (Finset.mem_filter.1 hc').2
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← Y.countP_eq_one (at' c)]
    exact Multiset.countP_congr rfl fun p _ => propext (hm c p)

/-- A dotted disc at a new circle puts a dot on the region cut there. -/
theorem isHomeomorphic_puncture_dotted (a : Bool → SurfaceAtom S T Y.Seam) (b : Bool) :
    ((puncture Y a).stack (insertPicture T (DottedDescent.dottedPair b))).IsHomeomorphic
      (Y.addDot (a b)) := by
  classical
  let e : Y.Seam ⊕ (DottedDescent.dottedPair b).Seam ≃ (Y.addDot (a b)).Seam :=
    Equiv.sumEmpty Y.Seam Empty
  refine isHomeomorphic_puncture_stack (DottedDescent.dottedPair b) e (fun _ => rfl) ?_
  have hP : (DottedDescent.dottedPair b).regions.map (ComponentData.map (upperPiece (S := S)
      (T := T) (P := DottedDescent.dottedPair b) (W := puncture Y a) e)) =
      Finset.univ.val.map fun c => ⟨{inr c}, 4, if c = b then 1 else 0⟩ := by
    show ((twoCircles false).regions.map _).map _ = _
    rw [regions_twoCircles_false]
    cases b <;> rfl
  rw [hP]
  refine (foldr_insert_discs a _ _ _).trans (Multiset.map_congr rfl fun p _ => ?_)
  refine ComponentData.ext ?_ ?_ ?_
  · rw [dotAt_boundary]
    refine (Finset.image_congr fun x _ => ?_).trans Finset.image_id
    rcases x with x | x | x <;> rfl
  · show _ = (ComponentData.dotAt (a b) p).degree
    rw [dotAt_degree]
  · show _ = (ComponentData.dotAt (a b) p).dots
    rw [dotAt, Finset.sum_ite_eq']
    by_cases h : a b ∈ p.boundary <;> simp [punctures, h]

/-- A tube between two atoms. -/
theorem isHomeomorphic_puncture_tube (e : Y.Seam ≃ H.Seam)
    (he : ∀ m, e (Y.seamOf m) = H.seamOf m) (a : Bool → SurfaceAtom S T Y.Seam)
    (hreg : H.regions = insertComponent ⟨Finset.univ.image (renameSeams e ∘ a), -8, 0⟩
      (Y.regions.map (ComponentData.map (renameSeams e)))) :
    ((puncture Y a).stack (insertPicture T (twoCircles true))).IsHomeomorphic H := by
  classical
  let e' : Y.Seam ⊕ (twoCircles true).Seam ≃ H.Seam := (Equiv.sumEmpty Y.Seam Empty).trans e
  refine isHomeomorphic_puncture_stack (twoCircles true) e' he ?_
  have hP : (twoCircles true).regions.map (ComponentData.map (upperPiece (S := S) (T := T)
      (P := twoCircles true) (W := puncture Y a) e')) =
      {⟨Finset.univ.image inr, 0, 0⟩} := by
    rw [regions_twoCircles_true]
    simp [ComponentData.map, upperPiece]
  rw [hP, hreg, Multiset.foldr_singleton]
  have hm : ∀ p : ComponentData (SurfaceAtom S T Y.Seam),
      Meets (⟨Finset.univ.image inr, 0, 0⟩ : ComponentData (SurfaceAtom S T H.Seam ⊕ Bool))
        (puncturedPiece (twoCircles true) e' a p) ↔
      Meets ⟨Finset.univ.image (renameSeams e ∘ a), -8, 0⟩ (p.map (renameSeams e)) := fun p => by
    have h := meets_puncturedPiece_iff (J := Finset.univ) (B := ∅) (d := 0) (n := 0)
      (twoCircles true) e' (at' := a) p fun x hx => absurd hx (Finset.notMem_empty x)
    rw [Finset.image_empty, Finset.empty_union] at h
    refine h.trans ?_
    rw [meets_iff]
    have hρ : Function.Injective (renameSeams (S := S) (T := T) e) := Function.injective_id.sumMap
      (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id))
    constructor
    · rintro ⟨c, -, hc⟩
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), Finset.mem_image_of_mem _ hc⟩
    · rintro ⟨x, hx, hx'⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy, e''⟩ := Finset.mem_image.1 hx'
      exact ⟨c, Finset.mem_univ c, hρ e'' ▸ hy⟩
  have hρe : ∀ x, renameSeams (S := S) (T := T) (e' ∘ inl) x = renameSeams e x := by
    rintro (x | x | x) <;> rfl
  simp only [insertComponent, Multiset.map_cons]
  refine congrArg₂ Multiset.cons ?_ ?_
  · rw [Multiset.filter_map, Multiset.filter_map]
    simp only [Function.comp_def]
    rw [Multiset.filter_congr fun p _ => hm p]
    set F := Y.regions.filter fun p =>
      Meets ⟨Finset.univ.image (renameSeams e ∘ a), -8, 0⟩ (p.map (renameSeams e)) with hF
    have hcount : ∑ c, (F.countP fun p => a c ∈ p.boundary) = 2 := by
      have : ∀ c, (F.countP fun p => a c ∈ p.boundary) = 1 := fun c => by
        rw [hF, Multiset.countP_filter, ← Y.countP_eq_one (a c)]
        refine Multiset.countP_congr rfl fun p _ => propext ⟨And.left, fun h => ⟨h, meets_iff.2
          ⟨renameSeams e (a c), Finset.mem_image_of_mem _ (Finset.mem_univ c),
            Finset.mem_image_of_mem _ h⟩⟩⟩
      simp [this]
    have hnum : (F.map fun p => (punctures Y a p).card).sum = 2 := by
      rw [← hcount]
      simp only [punctures, Finset.card_filter, Multiset.countP_eq_card_filter]
      clear hcount
      induction F using Multiset.induction with
      | empty => simp
      | cons p F ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons,
          Multiset.card_add, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun c _ => by split_ifs <;> rfl
    refine ComponentData.ext ?_ ?_ ?_
    · ext x
      simp only [mem_comap_boundary, add_boundary, Finset.mem_union, mem_boundary_sum,
        Finset.mem_image, Multiset.mem_map, exists_exists_and_eq_and]
      constructor
      · rintro (⟨c, -, hc⟩ | ⟨p, hp, hx⟩)
        · simp at hc
        · refine .inr ⟨p, hp, ?_⟩
          simpa [puncturedPiece, hρe] using hx
      · rintro (⟨c, -, rfl⟩ | ⟨p, hp, hx⟩)
        · obtain ⟨p, hp, hc⟩ := Multiset.countP_pos.1
            (Nat.one_pos.trans_eq (Y.countP_eq_one (a c)).symm)
          refine .inr ⟨p, Multiset.mem_filter.2 ⟨hp, meets_iff.2 ⟨renameSeams e (a c),
            Finset.mem_image_of_mem _ (Finset.mem_univ c), Finset.mem_image_of_mem _ hc⟩⟩, ?_⟩
          exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨a c, hc, congrArg inl (hρe (a c))⟩)
        · refine .inr ⟨p, hp, ?_⟩
          simpa [puncturedPiece, hρe] using hx
    · simp only [comap_degree, add_degree, Cobordism.degree_sum, Multiset.map_map]
      have hsplit : (F.map fun p => p.degree - 4 * ((punctures Y a p).card : ℤ)).sum =
          (F.map ComponentData.degree).sum -
            4 * ((F.map fun p => (punctures Y a p).card).sum : ℕ) := by
        clear hcount hnum
        induction F using Multiset.induction with
        | empty => simp
        | cons p F ih => simp [ih]; ring
      show 0 + (F.map fun p => p.degree - 4 * ((punctures Y a p).card : ℤ)).sum =
        -8 + (F.map ComponentData.degree).sum
      rw [hsplit, hnum]
      ring
    · simp only [comap_dots, add_dots, Cobordism.dots_sum, Multiset.map_map]
      rfl
  · rw [Multiset.filter_map, Multiset.filter_map]
    simp only [Function.comp_def]
    rw [Multiset.filter_congr fun p _ => not_congr (hm p), Multiset.map_map]
    refine Multiset.map_congr rfl fun p hp => ?_
    have hnone : punctures Y a p = ∅ := Finset.filter_eq_empty_iff.2 fun c _ hc =>
      (Multiset.mem_filter.1 hp).2 (meets_iff.2 ⟨renameSeams e (a c),
        Finset.mem_image_of_mem _ (Finset.mem_univ c), Finset.mem_image_of_mem _ hc⟩)
    refine ComponentData.ext ?_ ?_ rfl
    · ext x
      simp [puncturedPiece, hρe, hnone]
    · simp [puncturedPiece, hnone]

/-- A closed region beside a surface. -/
theorem isHomeomorphic_puncture_closed
    (P : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) [IsEmpty P.Seam]
    {g : ℤ} {n : ℕ} (hP : P.regions = {⟨∅, g, n⟩}) (e : Y.Seam ≃ H.Seam)
    (he : ∀ m, e (Y.seamOf m) = H.seamOf m)
    (hreg : H.regions = ⟨∅, g, n⟩ ::ₘ Y.regions.map (ComponentData.map (renameSeams e))) :
    ((puncture Y (K := Fin 0) Fin.elim0).stack (insertPicture T P)).IsHomeomorphic H := by
  classical
  let e' : Y.Seam ⊕ P.Seam ≃ H.Seam := (Equiv.sumEmpty Y.Seam P.Seam).trans e
  refine isHomeomorphic_puncture_stack P e' he ?_
  rw [hP, hreg, Multiset.map_singleton, Multiset.foldr_singleton,
    insertComponent_cons_eq (Multiset.filter_eq_nil.2 fun q _ h => by
      simp [meets_iff, ComponentData.map] at h)]
  rw [Multiset.map_cons, Multiset.map_map]
  refine congrArg₂ Multiset.cons ?_ (Multiset.map_congr rfl fun p _ => ?_)
  · exact ComponentData.ext (by ext x; simp) rfl rfl
  · refine ComponentData.ext ?_ ?_ rfl
    · ext x
      rcases x with x | x | x <;> simp [puncturedPiece, e', renameSeams]
    · simp [puncturedPiece, punctures]

end DisorientedSurface

open DisorientedSurface CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ} {rels : Set (DisorientedPicture R)}
  {Y H : DisorientedSurface S T}

/-- The class of a surface got by gluing a picture under another. -/
theorem ofSurface_eq_comp {W : DisorientedSurface S (DisorientedSmoothing.disjointUnion T M)}
    {P : DisorientedSurface M DisorientedSmoothing.empty}
    (h : (W.stack (insertPicture T P)).IsHomeomorphic H) :
    (DisorientedLocalCob.ofSurface H :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface W ≫ DisorientedLocalCob.ofSurface (insertPicture T P) :=
  (ofSurface_congr h).symm.trans (DisorientedLocalCob.ofSurface_comp _ _).symm

/-- A tube between two atoms is the two ways of putting a dot at one of them. -/
theorem ofSurface_neckCut (hrels : dottedNeckRelations R ω ⊆ rels) (e : Y.Seam ≃ H.Seam)
    (he : ∀ m, e (Y.seamOf m) = H.seamOf m) (a : Bool → SurfaceAtom S T Y.Seam)
    (hreg : H.regions = insertComponent ⟨Finset.univ.image (renameSeams e ∘ a), -8, 0⟩
      (Y.regions.map (ComponentData.map (renameSeams e)))) :
    (DisorientedLocalCob.ofSurface H :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface (Y.addDot (a true)) +
        DisorientedLocalCob.ofSurface (Y.addDot (a false)) := by
  have h := ofSurface_insertPicture_sub_sub_eq_zero (rels := rels) T
    (Q := twoCircles true) (Q' := DottedDescent.dottedPair true)
    (Q'' := DottedDescent.dottedPair false) (hrels (by simp [dottedNeckRelations]))
  rw [sub_sub, sub_eq_zero] at h
  rw [ofSurface_eq_comp (isHomeomorphic_puncture_tube e he a hreg), h, Preadditive.comp_add,
    ← ofSurface_eq_comp (isHomeomorphic_puncture_dotted a true),
    ← ofSurface_eq_comp (isHomeomorphic_puncture_dotted a false)]

/-- A sphere vanishes. -/
theorem ofSurface_sphere (hrels : dottedNeckRelations R ω ⊆ rels) (e : Y.Seam ≃ H.Seam)
    (he : ∀ m, e (Y.seamOf m) = H.seamOf m)
    (hreg : H.regions = ⟨∅, 8, 0⟩ ::ₘ Y.regions.map (ComponentData.map (renameSeams e))) :
    (DisorientedLocalCob.ofSurface H :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 := by
  have : IsEmpty (closedRegion 0).Seam := inferInstanceAs (IsEmpty Empty)
  rw [ofSurface_eq_comp (isHomeomorphic_puncture_closed (closedRegion 0) (g := 8) (n := 0) rfl
    e he hreg), ofSurface_insertPicture_eq_zero T (hrels (by simp [dottedNeckRelations])),
    Limits.comp_zero]

/-- A sphere with one dot may be removed. -/
theorem ofSurface_dottedSphere (hrels : dottedNeckRelations R ω ⊆ rels) (e : Y.Seam ≃ H.Seam)
    (he : ∀ m, e (Y.seamOf m) = H.seamOf m)
    (hreg : H.regions = ⟨∅, 8, 1⟩ ::ₘ Y.regions.map (ComponentData.map (renameSeams e))) :
    (DisorientedLocalCob.ofSurface H :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface Y := by
  classical
  let P := withDots (closedRegion 0) fun _ => 1
  have : IsEmpty P.Seam := inferInstanceAs (IsEmpty Empty)
  have hY : ((puncture Y (K := Fin 0) Fin.elim0).stack
      (insertPicture T (DisorientedSurface.refl DisorientedSmoothing.empty))).IsHomeomorphic Y := by
    have hr : (DisorientedSurface.refl DisorientedSmoothing.empty).regions = 0 := by
      show productRegions DisorientedSmoothing.empty = 0
      simp [productRegions]
    let e₀ : Y.Seam ⊕ (DisorientedSurface.refl DisorientedSmoothing.empty).Seam ≃ Y.Seam :=
      Equiv.sumEmpty Y.Seam Empty
    refine isHomeomorphic_puncture_stack _ e₀ (fun _ => rfl) ?_
    rw [hr, Multiset.map_zero, Multiset.foldr_zero, Multiset.map_map]
    refine (Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id' _)
    refine ComponentData.ext ?_ ?_ rfl
    · ext x
      rcases x with x | x | ⟨z, b⟩ <;> [skip; skip; cases b] <;>
        simp [puncturedPiece, e₀, renameSeams]
      all_goals exact ⟨fun ⟨_, h, hw⟩ => (show _ = z from hw) ▸ h, fun h => ⟨z, h, rfl⟩⟩
    · simp [puncturedPiece, punctures]
  rw [ofSurface_eq_comp (isHomeomorphic_puncture_closed P (g := 8) (n := 1) rfl e he hreg),
    sub_eq_zero.1 (ofSurface_insertPicture_sub_eq_zero (rels := rels) T
      (Q' := DisorientedSurface.refl DisorientedSmoothing.empty)
      (hrels (by simp [dottedNeckRelations, P]))), ← ofSurface_eq_comp hY]

end Canon.ClarkMorrisonWalker

end
