import Canon.Lemmas.StringNet.SideTransfer
import Canon.Lemmas.StringNet.Relabel

/-!
# Local data on faces that a move leaves alone

When the darts of one cell decomposition map into those of another so that the walks around some
faces are carried to the walks around corresponding faces, the local data on these faces
correspond. If moreover the two sides of an edge at such a face go to the two sides of an edge, the
data glued with given data on the other faces come from a labelling in one decomposition exactly
when they do in the other.

## Main definitions

* `StringNet.sideEquiv`: the correspondence of local data.

## Main results

* `StringNet.sideEquiv_sideOf_eq_iff`: when the data of two labellings correspond.
* `StringNet.exists_faceDataOf_glueSides_iff`: the two gluings are valid together.
-/

universe v u t

open CategoryTheory MonoidalCategory TensorCat

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)

/-- The data of two labellings at one face are equal when the labels around it and the indices
agree. -/
theorem faceDataOf_eq_iff (p p₁ : StateIndex C M o base) (f : F) :
    faceDataOf hbase p f = faceDataOf hbase p₁ f ↔
      (∀ z, M.face z = f → p.1 (M.edge z) = p₁.1 (M.edge z)) ∧ (p.2 f).1 = (p₁.2 f).1 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    exact ⟨fun z hz => congrFun h1 ⟨z, hz⟩, ((Fin.heq_ext_iff (congrArg
      (fun x => Module.finrank ℂ (𝟙_ C ⟶ faceWord M o base f x)) h1)).1 h2)⟩
  · have hfst : (fun z : {z // M.face z = f} => p.1 (M.edge z.1)) =
        fun z => p₁.1 (M.edge z.1) := funext fun z => h1 z.1 z.2
    exact Sigma.ext hfst ((Fin.heq_ext_iff (congrArg
      (fun x => Module.finrank ℂ (𝟙_ C ⟶ faceWord M o base f x)) hfst)).2 h2)

/-- The data of two labellings on a set of faces are equal when the labels around each and the
indices agree. -/
theorem sideOf_eq_iff (R : Set F) (p p₁ : StateIndex C M o base) :
    sideOf hbase R p = sideOf hbase R p₁ ↔
      ∀ f ∈ R, (∀ z, M.face z = f → p.1 (M.edge z) = p₁.1 (M.edge z)) ∧
        (p.2 f).1 = (p₁.2 f).1 :=
  ⟨fun h f hf => (faceDataOf_eq_iff hbase p p₁ f).1 (congrFun h ⟨f, hf⟩),
    fun h => funext fun f => (faceDataOf_eq_iff hbase p p₁ f.1).2 (h f.1 f.2)⟩

variable {ι : D' → D} (hι : Function.Injective ι) {S : Set F} {S' : Set F'} (π : ↥S' ≃ ↥S)
  (hwalk : ∀ f : ↥S', (walk M' (base' f.1)).map ι = walk M (base (π f).1))

include hbase hbase' hι hwalk in
omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A dart is at a face exactly when its image is at the corresponding face. -/
theorem face_apply_eq_iff (f : ↥S') (x : D') : M.face (ι x) = (π f).1 ↔ M'.face x = f.1 := by
  rw [← mem_walk_base_iff M hbase (π f).1, ← mem_walk_base_iff M' hbase' f.1, ← hwalk f,
    List.mem_map_of_injective hι]

include hbase hbase' hι hwalk in
omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The sides of corresponding faces correspond. -/
theorem bijective_dart (f : ↥S') :
    Function.Bijective fun x : {x // M'.face x = f.1} =>
      (⟨ι x.1, (face_apply_eq_iff hbase hbase' hι π hwalk f x.1).2 x.2⟩ :
        {z // M.face z = (π f).1}) := by
  refine ⟨fun a b h => Subtype.ext (hι (congrArg Subtype.val h)), fun z => ?_⟩
  obtain ⟨x, hx, hxz⟩ : ∃ x ∈ walk M' (base' f.1), ι x = z.1 := by
    rw [← List.mem_map, hwalk f]
    exact (mem_walk_base_iff M hbase _ _).2 z.2
  exact ⟨⟨x, (mem_walk_base_iff M' hbase' _ _).1 hx⟩, Subtype.ext hxz⟩

variable (ho : ∀ x, o'.1 x = o.1 (ι x))

omit [Linear ℂ C] in
include hbase hbase' hι hwalk ho in
/-- Corresponding faces have the same words. -/
theorem faceWord_dart (f : ↥S') (y : {x // M'.face x = f.1} → SimpleClass C)
    (w : {z // M.face z = (π f).1} → SimpleClass C)
    (h : ∀ x : {x // M'.face x = f.1},
      y x = w ⟨ι x.1, (face_apply_eq_iff hbase hbase' hι π hwalk f x.1).2 x.2⟩) :
    faceWord M' o' base' f.1 y = faceWord M o base (π f).1 w := by
  classical
  unfold faceWord
  refine listObj_eq_of_map (fun x => ?_) (hwalk f)
  by_cases hx : M'.face x = f.1
  · rw [dif_pos hx, dif_pos ((face_apply_eq_iff hbase hbase' hι π hwalk f x).2 hx), ho, h ⟨x, hx⟩]
  · rw [dif_neg hx, dif_neg ((face_apply_eq_iff hbase hbase' hι π hwalk f x).not.2 hx)]

/-- The local data at corresponding faces. -/
noncomputable def faceEquiv (f : ↥S') :
    FaceData C M' o' base' f.1 ≃ FaceData C M o base (π f).1 :=
  let e := Equiv.ofBijective _ (bijective_dart hbase hbase' hι π hwalk f)
  Equiv.sigmaCongr (Equiv.arrowCongr e (Equiv.refl _)) fun y =>
    finCongr (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
      (faceWord_dart hbase hbase' hι π hwalk ho f y _ fun x => by
        simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
        exact congrArg y (e.symm_apply_apply x).symm))

/-- The local data on corresponding sets of faces. -/
noncomputable def sideEquiv : SideData C M' o' base' S' ≃ SideData C M o base S :=
  (Equiv.piCongrRight (faceEquiv hbase hbase' hι π hwalk ho)).trans
    (Equiv.piCongrLeft (fun f : ↥S => FaceData C M o base f.1) π)

/-- The value of the correspondence at a face. -/
theorem sideEquiv_apply (a : SideData C M' o' base' S') (f : ↥S') :
    sideEquiv hbase hbase' hι π hwalk ho a (π f) = faceEquiv hbase hbase' hι π hwalk ho f (a f) :=
  Equiv.piCongrLeft_apply_apply (fun g : ↥S => FaceData C M o base g.1) π _ f

/-- The data of two labellings correspond exactly when the labels of corresponding sides and the
indices at corresponding faces agree. -/
theorem sideEquiv_sideOf_eq_iff (p : StateIndex C M o base) (q : StateIndex C M' o' base') :
    sideEquiv hbase hbase' hι π hwalk ho (sideOf hbase' S' q) = sideOf hbase S p ↔
      ∀ f : ↥S', (∀ x, M'.face x = f.1 → q.1 (M'.edge x) = p.1 (M.edge (ι x))) ∧
        (q.2 f.1).1 = (p.2 (π f).1).1 := by
  rw [funext_iff, ← π.forall_congr_right]
  refine forall_congr' fun f => ?_
  rw [sideEquiv_apply]
  simp only [sideOf, faceEquiv]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    refine ⟨fun x hx => ?_, ?_⟩
    · have hd := congrFun h1 ⟨ι x, (face_apply_eq_iff hbase hbase' hι π hwalk f x).2 hx⟩
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply] at hd
      refine Eq.trans ?_ hd
      exact congrArg (fun y : {x // M'.face x = f.1} => q.1 (M'.edge y.1))
        ((Equiv.ofBijective _ (bijective_dart hbase hbase' hι π hwalk f)).symm_apply_apply
          ⟨x, hx⟩).symm
    · exact (Fin.heq_ext_iff (congrArg
        (fun x => Module.finrank ℂ (𝟙_ C ⟶ faceWord M o base (π f).1 x)) h1)).1 h2
  · rintro ⟨h1, h2⟩
    have hfst : Equiv.arrowCongr (Equiv.ofBijective _ (bijective_dart hbase hbase' hι π hwalk f))
        (Equiv.refl _) (faceDataOf hbase' q f.1).1 = (faceDataOf hbase p (π f).1).1 := by
      funext z
      obtain ⟨x, rfl⟩ := (bijective_dart hbase hbase' hι π hwalk f).2 z
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
      refine Eq.trans ?_ (h1 x.1 x.2)
      exact congrArg (fun y : {x // M'.face x = f.1} => q.1 (M'.edge y.1))
        ((Equiv.ofBijective _ (bijective_dart hbase hbase' hι π hwalk f)).symm_apply_apply x)
    exact Sigma.ext hfst ((Fin.heq_ext_iff (congrArg
      (fun x => Module.finrank ℂ (𝟙_ C ⟶ faceWord M o base (π f).1 x)) hfst)).2 h2)

open Classical in
/-- The label of a dart in glued data. -/
theorem dartLabel_glueSides (R : Set F) (a : SideData C M o base R) (z : SideData C M o base Rᶜ)
    (d : D) : dartLabel (glueSides R a z) d =
      if h : M.face d ∈ R then (a ⟨M.face d, h⟩).1 ⟨d, rfl⟩
      else (z ⟨M.face d, h⟩).1 ⟨d, rfl⟩ := by
  unfold dartLabel glueSides
  simp only [Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk]
  split_ifs with h <;> rfl

section Valid

variable {R : Set F} {R' : Set F'} (π : ↥R'ᶜ ≃ ↥Rᶜ)
  (hwalk : ∀ f : ↥R'ᶜ, (walk M' (base' f.1)).map ι = walk M (base (π f).1))

/-- Data on the other faces glue with the data of a labelling on `R` to data of a labelling
exactly when they do so in the other decomposition. -/
theorem exists_faceDataOf_glueSides_iff
    (hR' : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R)
    (hflip : ∀ x, M'.face x ∉ R' → M.flip (ι x) = ι (M'.flip x))
    (p : StateIndex C M o base) (q : StateIndex C M' o' base')
    (hpq : sideEquiv hbase hbase' hι π hwalk ho (sideOf hbase' R'ᶜ q) = sideOf hbase Rᶜ p)
    (z : SideData C M' o' base' R'ᶜ) :
    (∃ p₁, faceDataOf hbase p₁ = glueSides R (sideOf hbase R p)
        (sideEquiv hbase hbase' hι π hwalk ho z)) ↔
      ∃ q₁, faceDataOf hbase' q₁ = glueSides R' (sideOf hbase' R' q) z := by
  classical
  set σ := sideEquiv (C := C) hbase hbase' hι π hwalk ho
  have hlab := (sideEquiv_sideOf_eq_iff hbase hbase' hι π hwalk ho p q).1 hpq
  -- the label of an outside dart
  have hout : ∀ (x : D') (hx : M'.face x ∉ R'),
      dartLabel (glueSides R (sideOf hbase R p) (σ z)) (ι x) =
        dartLabel (glueSides R' (sideOf hbase' R' q) z) x := by
    intro x hx
    have hxR : M.face (ι x) ∉ R := fun h => hx ((hR' x).2 h)
    rw [dartLabel_glueSides, dartLabel_glueSides, dif_neg hxR, dif_neg hx]
    have hf : (⟨M.face (ι x), hxR⟩ : ↥Rᶜ) = π ⟨M'.face x, hx⟩ :=
      Subtype.ext ((face_apply_eq_iff hbase hbase' hι π hwalk ⟨M'.face x, hx⟩ x).2 rfl)
    have key : ∀ (g : ↥Rᶜ) (hg : g = π ⟨M'.face x, hx⟩) (hz : M.face (ι x) = g.1),
        (σ z g).1 ⟨ι x, hz⟩ = (z ⟨M'.face x, hx⟩).1 ⟨x, rfl⟩ := by
      intro g hg hz
      subst hg
      simp only [σ, sideEquiv_apply, faceEquiv]
      simp only [Equiv.sigmaCongr, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
        Equiv.sigmaCongrLeft_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
        Function.comp_apply]
      exact congrArg (z ⟨M'.face x, hx⟩).1
        ((Equiv.ofBijective _ (bijective_dart hbase hbase' hι π hwalk ⟨M'.face x, hx⟩))
          |>.symm_apply_apply ⟨x, rfl⟩)
    exact key _ hf rfl
  have hin : ∀ (y : D) (_ : M.face y ∈ R),
      dartLabel (glueSides R (sideOf hbase R p) (σ z)) y = p.1 (M.edge y) := fun y hy => by
    rw [dartLabel_glueSides, dif_pos hy]
    rfl
  have hin' : ∀ (x : D') (_ : M'.face x ∈ R'),
      dartLabel (glueSides R' (sideOf hbase' R' q) z) x = q.1 (M'.edge x) := fun x hx => by
    rw [dartLabel_glueSides, dif_pos hx]
    rfl
  -- a dart of a face outside `R` comes from one outside `R'`
  have hsurj : ∀ y, M.face y ∉ R → ∃ x, M'.face x ∉ R' ∧ ι x = y := by
    intro y hy
    obtain ⟨f, hf⟩ := π.surjective ⟨M.face y, hy⟩
    obtain ⟨x, hx⟩ := (bijective_dart hbase hbase' hι π hwalk f).2
      ⟨y, (congrArg Subtype.val hf).symm⟩
    exact ⟨x.1, by rw [x.2]; exact f.2, congrArg Subtype.val hx⟩
  have hiff : ∀ x, M'.face x ∉ R' →
      (dartLabel (glueSides R (sideOf hbase R p) (σ z)) (M.flip (ι x)) =
          dartLabel (glueSides R (sideOf hbase R p) (σ z)) (ι x) ↔
        dartLabel (glueSides R' (sideOf hbase' R' q) z) (M'.flip x) =
          dartLabel (glueSides R' (sideOf hbase' R' q) z) x) := by
    intro x hx
    rw [hout x hx, hflip x hx]
    by_cases hxf : M'.face (M'.flip x) ∈ R'
    · have hlx := (hlab ⟨M'.face x, hx⟩).1 x rfl
      rw [hin _ ((hR' _).1 hxf), hin' _ hxf, ← hflip x hx, M.edge_flip_eq, M'.edge_flip_eq, hlx]
    · rw [hout _ hxf]
  rw [exists_faceDataOf_eq_iff, exists_faceDataOf_eq_iff]
  constructor
  · intro h x
    by_cases hx : M'.face x ∈ R'
    · by_cases hxf : M'.face (M'.flip x) ∈ R'
      · rw [hin' _ hxf, hin' _ hx, M'.edge_flip_eq]
      · have := (hiff _ hxf).1 (h (ι (M'.flip x)))
        rw [M'.flip_flip] at this
        exact this.symm
    · exact (hiff x hx).1 (h (ι x))
  · intro h y
    by_cases hy : M.face y ∈ R
    · by_cases hyf : M.face (M.flip y) ∈ R
      · rw [hin _ hyf, hin _ hy, M.edge_flip_eq]
      · obtain ⟨x, hx, hxy⟩ := hsurj _ hyf
        have := (hiff x hx).2 (h x)
        rw [hxy, M.flip_flip] at this
        exact this.symm
    · obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact (hiff x hx).2 (h x)

end Valid

end StringNet
