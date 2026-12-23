import Canon.Lemmas.FurtherProofs.BlobGluing.CylinderCollars
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Existence
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Intervals

/-!
# Collars on cylinders over manifolds without boundary

Let `Y` be a manifold without boundary.  A cylinder on `Y` with an adjacent cylinder is a longer
cylinder, which is homeomorphic to the first one.  This is a collaring homeomorphism.  So a field on
the cylinder is extended isotopic to the image of the field that continues it by a product field.

## Main results

* `PLBlob.isCollarImage_top`, `PLBlob.isCollarImage_bottom`: product fields at the end and at the
  start of a cylinder.
-/

open CategoryTheory Set

noncomputable section

namespace PLTopology

open PLBlob

variable {k : ℕ} {X M M' : Manifold (k + 1)} {N : Manifold k} {a : M → X} {b : M' → X}
  {c : N → M.boundary} {c' : N → M'.boundary}

/-- A covered manifold may be replaced by a homeomorphic one. -/
theorem IsCover.homeo_comp {X' : Manifold (k + 1)} (h : IsCover a b c c') (e : X.Homeo X') :
    IsCover (e ∘ a) (e ∘ b) c c' where
  isPL_left := e.isPL.comp h.isPL_left
  isPL_right := e.isPL.comp h.isPL_right
  injective_left := (EquivLike.injective e).comp h.injective_left
  injective_right := (EquivLike.injective e).comp h.injective_right
  mem_or_mem x := by
    obtain ⟨x, rfl⟩ := EquivLike.surjective e x
    exact (h.mem_or_mem x).imp (fun ⟨y, h⟩ => ⟨y, congrArg e h⟩) fun ⟨y, h⟩ => ⟨y, congrArg e h⟩
  isPL_seam_left := h.isPL_seam_left
  isPL_seam_right := h.isPL_seam_right
  seam_left_injective := h.seam_left_injective
  seam_right_injective := h.seam_right_injective
  eq_iff x y := (EquivLike.injective e).eq_iff.trans (h.eq_iff x y)

end PLTopology

namespace PLBlob

open PLTopology OneBall

variable {n k : ℕ} {S : SystemOfFields n} {Y : Manifold k}

/-- Let a cylinder on a manifold `Y` without boundary be covered by a copy of itself and by another
cylinder on `Y`, over the points of `Y`.  Then a field goes under a collar map to the field that
consists of its copy and of a product field. -/
theorem isCollarImage_of_isCover (hY : Y.rim = ∅) {J J' : OneBall}
    {f : Y.cylinder J → Y.cylinder J} {g : Y.cylinder J' → Y.cylinder J}
    {p : Y → (Y.cylinder J).boundary} {q : Y → (Y.cylinder J').boundary} (h : IsCover f g p q)
    (hf : ∀ x, Y.cylinderProj J (f x) = Y.cylinderProj J x)
    (hg : ∀ x, Y.cylinderProj J (g x) = Y.cylinderProj J' x)
    (hp : ∀ y, Y.cylinderProj J (Manifold.incl _ (p y)) = y)
    (hq : ∀ y, Y.cylinderProj J' (Manifold.incl _ (q y)) = y)
    (hb : ∀ b ∉ range p, f (Manifold.incl _ b) = Manifold.incl _ b)
    {e e' : S.Field (Y.cylinder J)} {y : S.Field Y} {z : S.Field (Y.cylinder J')}
    (hy : S.Restricts (Manifold.incl _ ∘ p) e y) (hz : S.Restricts (Y.cylinderProj J') y z)
    (he : S.Restricts f e' e) (he' : S.Restricts g e' z) : IsCollarImage S e e' := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum (Y.cylinder J) (Y.cylinder J')
  have hi := gluingOfCover_proj_left hij h
  have hj := gluingOfCover_proj_right hij h
  have hJ (J : OneBall) := Y.isProduct_cylinderProj J
  let C : CollaringHomeo (Y.cylinder J) := {
    collar := Y.cylinder J'
    sum := Z
    inl := i
    inr := j
    isSum := hij
    glue := gluingOfCover hij h
    base := p
    inl_base := fun _ => rfl
    proj := Y.cylinderProj J'
    isProduct_proj := (hJ J').isProduct (.inl rfl)
    exists_height := (hJ J').exists_height
    subsingleton_proj := fun _ h => (hY.subset h).elim
    exists_inr_eq := fun y => ⟨_, rfl, hq y⟩
    inner := Y.cylinder J
    innerIncl := id
    isPL_innerIncl := isPL_id
    innerIncl_injective := Function.injective_id
    innerProj := Y.cylinderProj J
    isProduct_innerProj := (hJ J).isProduct (.inl rfl)
    exists_innerHeight := (hJ J).exists_height
    subsingleton_innerProj := fun _ h => (hY.subset h).elim
    exists_innerIncl_eq := fun y => ⟨_, rfl, hp y⟩
    glue_boundary := fun b hb' => (hi _).trans (hb b hb')
    glue_outside := fun m hm => (hm ⟨m, rfl⟩).elim
    glue_inner := fun x => ⟨_, rfl, (congrArg _ (hi x)).trans (hf x)⟩
    glue_collar := fun x => ⟨_, rfl, (congrArg _ (hj x)).trans (hg x)⟩ }
  have hi' : C.glue.proj ∘ C.inl = f := funext hi
  have hj' : C.glue.proj ∘ C.inr = g := funext hj
  exact ⟨C, y, z, hy, hz, hi' ▸ he, hj' ▸ he'⟩

section

variable {a b c : ℝ} (hab : a < b) (hbc : b < c) {w : S.Field (Y.cylinder (.mk (hab.trans hbc)))}

/-- A collar map at the end of a cylinder: the field `e` goes to the image of the field `w` that
continues it by a product field. -/
theorem isCollarImage_top (hY : Y.rim = ∅) (k : OneBall.mk (hab.trans hbc) ⟶ .mk hab)
    {e : S.Field (Y.cylinder (.mk hab))} {y z} (hy : S.Restricts (Y.cylinderEnd (.mk hab)) e y)
    (he : S.Restricts (Y.cylinderIncl (subset_left hab hbc)) w e)
    (hz : S.Restricts (Y.cylinderProj (.mk hbc)) y z)
    (hw : S.Restricts (Y.cylinderIncl (subset_right hab hbc)) w z) :
    IsCollarImage S e (S.map (Y.cylinderHomeo k) w) := by
  obtain ⟨p, q, hp, hq, h⟩ := Y.exists_isCover_cylinder hab hbc
  refine isCollarImage_of_isCover hY (h.homeo_comp (Y.cylinderHomeo k)) (fun _ => rfl)
    (fun _ => rfl) (fun y => congrArg _ (congrFun hp y)) (fun y => congrArg _ (congrFun hq y))
    (fun b hb => ?_) (hp ▸ hy) hz (S.restricts_comp (S.restricts_map _ w) he)
    (S.restricts_comp (S.restricts_map _ w) hw)
  rcases Y.mem_range_cylinder_incl.1 (mem_range_self b) with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨x, -⟩
  · rw [← hy]
    exact congrFun (Y.cylinderHomeo_comp_start k) y
  · exact (hb ⟨y, Manifold.incl_injective _ ((congrFun hp y).trans hy)⟩).elim
  · exact (hY.subset x.2.2.choose_spec.1).elim

/-- A collar map at the start of a cylinder: the field `e` goes to the image of the field `w` that
continues it by a product field. -/
theorem isCollarImage_bottom (hY : Y.rim = ∅) (k : OneBall.mk (hab.trans hbc) ⟶ .mk hbc)
    {e : S.Field (Y.cylinder (.mk hbc))} {x z} (hx : S.Restricts (Y.cylinderStart (.mk hbc)) e x)
    (he : S.Restricts (Y.cylinderIncl (subset_right hab hbc)) w e)
    (hz : S.Restricts (Y.cylinderProj (.mk hab)) x z)
    (hw : S.Restricts (Y.cylinderIncl (subset_left hab hbc)) w z) :
    IsCollarImage S e (S.map (Y.cylinderHomeo k) w) := by
  obtain ⟨p, q, hp, hq, h⟩ := Y.exists_isCover_cylinder hab hbc
  refine isCollarImage_of_isCover hY (h.symm.homeo_comp (Y.cylinderHomeo k)) (fun _ => rfl)
    (fun _ => rfl) (fun y => congrArg _ (congrFun hq y)) (fun y => congrArg _ (congrFun hp y))
    (fun b hb => ?_) (hq ▸ hx) hz (S.restricts_comp (S.restricts_map _ w) he)
    (S.restricts_comp (S.restricts_map _ w) hw)
  rcases Y.mem_range_cylinder_incl.1 (mem_range_self b) with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨x, -⟩
  · exact (hb ⟨y, Manifold.incl_injective _ ((congrFun hq y).trans hy)⟩).elim
  · rw [← hy]
    exact congrFun (Y.cylinderHomeo_comp_end k) y
  · exact (hY.subset x.2.2.choose_spec.1).elim

end

end PLBlob

end
