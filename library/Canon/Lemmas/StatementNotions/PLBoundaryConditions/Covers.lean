/-
Covers of cylinders and of manifolds with collars.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Boundary
import Canon.Lemmas.StatementNotions.PLTopology.GluingOfCover

/-!
# Covers of cylinders and collars

For adjacent intervals `J` and `J'` the cylinders `Y × J` and `Y × J'` cover the cylinder on the
union of the intervals and meet in `Y`.  The same holds for a manifold with a collar and an adjacent
cylinder.

## Main results

* `PLBlob.Manifold.exists_isCover_cylinder`, `PLBlob.BoundaryPart.exists_isCover_collar_right`,
  `PLBlob.BoundaryPart.exists_isCover_collar_left`.
-/

open Set PLTopology

noncomputable section

theorem PLTopology.IsCover.symm {k : ℕ} {M M' X : PLBlob.Manifold (k + 1)} {N : PLBlob.Manifold k}
    {a : M → X} {b : M' → X} {c : N → M.boundary} {c' : N → M'.boundary} (h : IsCover a b c c') :
    IsCover b a c' c :=
  ⟨h.isPL_right, h.isPL_left, h.injective_right, h.injective_left, fun x => (h.mem_or_mem x).symm,
    h.isPL_seam_right, h.isPL_seam_left, h.seam_right_injective, h.seam_left_injective,
    fun x y => eq_comm.trans ((h.eq_iff y x).trans (exists_congr fun _ => and_comm))⟩

namespace PLBlob

variable {k : ℕ}

/-- A cover by two manifolds that meet in the images of a manifold under maps to the boundaries. -/
theorem exists_isCover {X M M' : Manifold (k + 1)} {N : Manifold k} {a : M → X} {b : M' → X}
    {c : N → M} {c' : N → M'} (ha : IsPL a) (hb : IsPL b) (ha' : Function.Injective a)
    (hb' : Function.Injective b) (h : ∀ x, x ∈ range a ∨ x ∈ range b) (hc : IsPL c) (hc' : IsPL c')
    (hci : Function.Injective c) (hci' : Function.Injective c') (hcb : ∀ y, c y ∈ range M.incl)
    (hcb' : ∀ y, c' y ∈ range M'.incl)
    (h' : ∀ x y, a x = b y ↔ ∃ p, x = c p ∧ y = c' p) :
    ∃ (e : N → M.boundary) (e' : N → M'.boundary), M.incl ∘ e = c ∧ M'.incl ∘ e' = c' ∧
      IsCover a b e e' := by
  choose e he using hcb
  choose e' he' using hcb'
  obtain rfl : M.incl ∘ e = c := funext he
  obtain rfl : M'.incl ∘ e' = c' := funext he'
  exact ⟨e, e', rfl, rfl, ha, hb, ha', hb', h, (isPL_iff_val fun _ => rfl).1 hc,
    (isPL_iff_val fun _ => rfl).1 hc', hci.of_comp, hci'.of_comp, h'⟩

namespace Manifold

variable (Y : Manifold k) (J : OneBall)

theorem isPL_cylinderStart : IsPL (Y.cylinderStart J) :=
  isPL_cons (isPL_const (⟨J.1.fst, trivial⟩ : (univ : Set ℝ))) isPL_id fun _ => rfl

theorem isPL_cylinderEnd : IsPL (Y.cylinderEnd J) :=
  isPL_cons (isPL_const (⟨J.1.snd, trivial⟩ : (univ : Set ℝ))) isPL_id fun _ => rfl

theorem isPL_cylinderHeight : IsPL (Y.cylinderHeight J) := isPL_apply_zero fun _ => rfl

theorem isPL_cylinderProj : IsPL (Y.cylinderProj J) := isPL_tail fun _ => rfl

theorem cylinderStart_injective (J : OneBall) : Function.Injective (Y.cylinderStart J) :=
  Function.LeftInverse.injective (g := Y.cylinderProj J) fun _ => rfl

theorem cylinderEnd_injective (J : OneBall) : Function.Injective (Y.cylinderEnd J) :=
  Function.LeftInverse.injective (g := Y.cylinderProj J) fun _ => rfl

theorem cylinderSide_injective (J : OneBall) : Function.Injective (Y.cylinderSide J) :=
  fun _ _ hxy => Subtype.ext (congrArg (fun z : Y.cylinder J => z.1) hxy)

end Manifold

namespace BoundaryPart

variable {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y) (J : OneBall) {m : ℝ}
  (hm : m = J.1.fst ∨ m = J.1.snd)

theorem isPL_collarCylinder : IsPL (p.collarCylinder J hm) :=
  isPL_cons (Y.isPL_cylinderHeight J) ((M.isPL_incl.comp p.isPL_incl).comp (Y.isPL_cylinderProj J))
    fun _ => rfl

theorem isPL_collarRest : IsPL (p.collarRest J hm) :=
  isPL_cons (isPL_const (⟨m, trivial⟩ : (univ : Set ℝ))) (M.isPL_incl.comp p.isPL_restIncl)
    fun _ => rfl

theorem collarCylinder_injective (J : OneBall) {m : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd) :
    Function.Injective (p.collarCylinder J hm) := by
  intro q r h
  have h' := congrArg (fun z : p.collar J m hm => z.1) h
  have h0 : Y.cylinderHeight J q = Y.cylinderHeight J r :=
    Subtype.ext (congrFun h' (0 : Fin (M.ambientDim + 1)))
  have h1 : Y.cylinderProj J q = Y.cylinderProj J r :=
    p.incl_injective (M.incl_injective (Subtype.ext (congrArg (fun z => Fin.tail z) h')))
  exact Manifold.cylinder_ext h0 h1

end BoundaryPart

section Incl

variable {J J' : OneBall} (h : J.carrier ⊆ J'.carrier)

theorem Manifold.isPL_cylinderIncl (Y : Manifold k) : IsPL (Y.cylinderIncl h) :=
  isPL_inclusion (P := (Y.cylinder J).carrier) (Q := (Y.cylinder J').carrier) fun _ hq =>
    ⟨h hq.1, hq.2⟩

theorem Manifold.cylinderIncl_injective (Y : Manifold k) : Function.Injective (Y.cylinderIncl h) :=
  fun _ _ hxy => Subtype.ext (congrArg (fun z : Y.cylinder J' => z.1) hxy)

variable {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y) {m : ℝ}
  {hm : m = J.1.fst ∨ m = J.1.snd} {hm' : m = J'.1.fst ∨ m = J'.1.snd}

theorem BoundaryPart.isPL_collarIncl :
    IsPL (p.collarIncl h : p.collar J m hm → p.collar J' m hm') :=
  isPL_inclusion (P := (p.collar J m hm).carrier) (Q := (p.collar J' m hm').carrier)
    (union_subset_union_right _ fun _ hq => ⟨h hq.1, hq.2⟩)

theorem BoundaryPart.collarIncl_injective :
    Function.Injective (p.collarIncl h : p.collar J m hm → p.collar J' m hm') :=
  fun _ _ hxy => Subtype.ext (congrArg (fun z : p.collar J' m hm' => z.1) hxy)

end Incl

section Cover

variable {a b c : ℝ} (hab : a < b) (hbc : b < c)

open OneBall

namespace Manifold

variable (Y : Manifold k)

/-- Two adjacent cylinders cover a cylinder. -/
theorem exists_isCover_cylinder :
    ∃ e e', Manifold.incl _ ∘ e = Y.cylinderEnd (.mk hab) ∧
      Manifold.incl _ ∘ e' = Y.cylinderStart (.mk hbc) ∧
      IsCover (Y.cylinderIncl (subset_left hab hbc)) (Y.cylinderIncl (subset_right hab hbc))
        e e' := by
  refine exists_isCover (Y.isPL_cylinderIncl _) (Y.isPL_cylinderIncl _) (Y.cylinderIncl_injective _)
    (Y.cylinderIncl_injective _) (fun q => ?_) (Y.isPL_cylinderEnd _) (Y.isPL_cylinderStart _)
    (Y.cylinderEnd_injective _) (Y.cylinderStart_injective _)
    (fun y => Y.mem_range_cylinder_incl.2 (.inr (.inl ⟨y, rfl⟩)))
    (fun y => Y.mem_range_cylinder_incl.2 (.inl ⟨y, rfl⟩)) fun x y => ⟨fun h => ?_, ?_⟩
  · rcases le_total (q.1 (0 : Fin (Y.ambientDim + 1))) b with h | h
    · exact .inl ⟨⟨q.1, ⟨q.2.1.1, h⟩, q.2.2⟩, rfl⟩
    · exact .inr ⟨⟨q.1, ⟨h, q.2.1.2⟩, q.2.2⟩, rfl⟩
  · have hxy : x.1 = y.1 := Subtype.ext_iff.1 h
    have hx : x.1 (0 : Fin (Y.ambientDim + 1)) = b :=
      le_antisymm x.2.1.2 ((congrFun hxy (0 : Fin (Y.ambientDim + 1))).symm ▸ y.2.1.1)
    exact ⟨Y.cylinderProj _ x, Subtype.ext (cons_tail_eq hx).symm,
      Subtype.ext (hxy.symm.trans (cons_tail_eq hx).symm)⟩
  · rintro ⟨p, rfl, rfl⟩
    rfl

end Manifold

namespace BoundaryPart

variable {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)

/-- A manifold with a collar, and an adjacent cylinder, cover the manifold with a longer collar. -/
theorem exists_isCover_collar_right :
    ∃ e e', Manifold.incl _ ∘ e = p.collarCylinder (.mk hab) (.inl rfl) ∘ Y.cylinderEnd (.mk hab) ∧
      Manifold.incl _ ∘ e' = Y.cylinderStart (.mk hbc) ∧
      IsCover (p.collarIncl (hm' := .inl rfl) (subset_left hab hbc))
        (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc)) e e' := by
  refine exists_isCover (p.isPL_collarIncl _) ((p.isPL_collarCylinder _ _).comp
    (Y.isPL_cylinderIncl _)) (p.collarIncl_injective _)
    ((p.collarCylinder_injective _ _).comp (Y.cylinderIncl_injective _)) (fun q => ?_)
    ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderEnd _)) (Y.isPL_cylinderStart _)
    ((p.collarCylinder_injective _ _).comp (Y.cylinderEnd_injective _))
    (Y.cylinderStart_injective _) (fun y => p.mem_range_collar_right_incl.2 (.inr (.inl ⟨y, rfl⟩)))
    (fun y => Y.mem_range_cylinder_incl.2 (.inl ⟨y, rfl⟩)) fun x y => ⟨fun h => ?_, ?_⟩
  · rcases q.2 with h | h
    · exact .inl ⟨⟨q.1, .inl h⟩, rfl⟩
    · rcases le_total (q.1 (0 : Fin (M.ambientDim + 1))) b with hb | hb
      · exact .inl ⟨⟨q.1, .inr ⟨⟨h.1.1, hb⟩, h.2⟩⟩, rfl⟩
      · obtain ⟨r, hr, hr0, -⟩ := p.exists_collarCylinder_eq h.2
        exact .inr ⟨⟨r.1, ⟨hb.trans_eq (congrArg Subtype.val hr0).symm, r.2.1.2⟩, r.2.2⟩, hr⟩
  · have hxy := congrArg (fun z : p.collar (.mk (hab.trans hbc)) a (.inl rfl) => z.1) h
    have hy : y.1 (0 : Fin (Y.ambientDim + 1)) = b := le_antisymm
      ((congrFun hxy (0 : Fin (M.ambientDim + 1))).symm.trans_le (height_mem x.2).2) y.2.1.1
    exact ⟨Y.cylinderProj _ y, Subtype.ext (hxy.trans (congrArg (fun t =>
      (Fin.cons t (M.incl (p.incl (Y.cylinderProj _ y))).1 : Fin (M.ambientDim + 1) → ℝ)) hy)),
      Manifold.cylinder_ext (Subtype.ext hy) rfl⟩
  · rintro ⟨p, rfl, rfl⟩
    rfl

/-- A cylinder, and an adjacent manifold with a collar, cover the manifold with a longer collar. -/
theorem exists_isCover_collar_left :
    ∃ e e', Manifold.incl _ ∘ e = Y.cylinderEnd (.mk hab) ∧
      Manifold.incl _ ∘ e' = p.collarCylinder (.mk hbc) (.inr rfl) ∘ Y.cylinderStart (.mk hbc) ∧
      IsCover (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc))
        (p.collarIncl (hm' := .inr rfl) (subset_right hab hbc)) e e' := by
  refine exists_isCover ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderIncl _))
    (p.isPL_collarIncl _) ((p.collarCylinder_injective _ _).comp (Y.cylinderIncl_injective _))
    (p.collarIncl_injective _) (fun q => ?_)
    (Y.isPL_cylinderEnd _) ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderStart _))
    (Y.cylinderEnd_injective _)
    ((p.collarCylinder_injective _ _).comp (Y.cylinderStart_injective _))
    (fun y => Y.mem_range_cylinder_incl.2 (.inr (.inl ⟨y, rfl⟩)))
    (fun y => p.mem_range_collar_left_incl.2 (.inr (.inl ⟨y, rfl⟩))) fun x y => ⟨fun h => ?_, ?_⟩
  · rcases q.2 with h | h
    · exact .inr ⟨⟨q.1, .inl h⟩, rfl⟩
    · rcases le_total (q.1 (0 : Fin (M.ambientDim + 1))) b with hb | hb
      · obtain ⟨r, hr, hr0, -⟩ := p.exists_collarCylinder_eq h.2
        exact .inl ⟨⟨r.1, ⟨r.2.1.1, (congrArg Subtype.val hr0).trans_le hb⟩, r.2.2⟩, hr⟩
      · exact .inr ⟨⟨q.1, .inr ⟨⟨hb, h.1.2⟩, h.2⟩⟩, rfl⟩
  · have hxy := congrArg (fun z : p.collar (.mk (hab.trans hbc)) c (.inr rfl) => z.1) h
    have hx : x.1 (0 : Fin (Y.ambientDim + 1)) = b := le_antisymm x.2.1.2
      ((height_mem y.2).1.trans_eq (congrFun hxy (0 : Fin (M.ambientDim + 1))).symm)
    exact ⟨Y.cylinderProj _ x, Manifold.cylinder_ext (Subtype.ext hx) rfl,
      Subtype.ext (hxy.symm.trans (congrArg (fun t =>
        (Fin.cons t (M.incl (p.incl (Y.cylinderProj _ x))).1 : Fin (M.ambientDim + 1) → ℝ)) hx))⟩
  · rintro ⟨p, rfl, rfl⟩
    rfl

end BoundaryPart

end Cover

end PLBlob

end
