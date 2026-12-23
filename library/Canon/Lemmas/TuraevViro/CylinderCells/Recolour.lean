/-
The invariant of a labelled combinatorial 3-manifold for other choices.
-/
import Canon.Lemmas.StringNet.Recolour
import Canon.Lemmas.TuraevViro.CylinderCells.Transfer

/-!
# The invariant of a labelled manifold for other choices

The vector of a labelled combinatorial 3-manifold is written with an orientation of the edges and
first sides of the 2-cells. With other choices, and with the dual labels on the edges that are
reversed, it has the same pairings.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.agreeOn`: two orientations agree on an edge.
* `TuraevViro.CombinatorialThreeManifold.recolour`, `outerRecolour`: the colours of a 2-cell for
  other choices, and those of the 2-cell seen from outside its 3-cell.

## Main results

* `TuraevViro.CombinatorialThreeManifold.dualDistrib_labelledInvariant_recolour`: the pairings.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable (M : CombinatorialThreeManifold) (o o' : M.EdgeOrientation) (b b' : M.FirstSides)

/-- Whether two orientations of the edges agree on an edge. -/
noncomputable def agreeOn : M.toCellGluing.MEdge → Bool :=
  Quot.lift (fun x => agree (M.sphere x.1) (o.onCell x.1) (o'.onCell x.1) x.2) (by
    rintro _ _ ⟨d, hd, rfl, rfl⟩
    rw [← beq_eq_agree, ← beq_eq_agree]
    change (o.1 d == o'.1 d) = (o.1 (M.glue d) == o'.1 (M.glue d))
    rw [o.2.2 d hd, o'.2.2 d hd]
    cases o.1 d <;> cases o'.1 d <;> rfl)

/-- Two orientations agree on the edge of a dart when they give it the same sign. -/
theorem beq_eq_agreeOn (d : Σ p, M.Dart p) :
    (o.1 d == o'.1 d) = M.agreeOn o o' (M.toCellGluing.edgeOf d) :=
  beq_eq_agree (M.sphere d.1) (o.onCell d.1) (o'.onCell d.1) d.2

/-- The other side of a 2-cell does not depend on the first sides. -/
theorem partner_eq (i : Σ p, M.Face p) : M.partner b' i = M.partner b i := by
  have h := M.partner_faceOf b' (M.firstSide b i)
  rw [M.faceOf_firstSide] at h
  exact h

/-- The letters of the other side of an interior 2-cell are those of the 2-cell seen from outside.
-/
theorem letters_partner {i : Σ p, M.Face p} (h : M.partner b i ≠ i) :
    (walk (M.sphere (M.partner b i).1) ((b.1 _).1 (M.partner b i).2)).map
        (fun d => ((o.onCell (M.partner b i).1).1 d, M.toCellGluing.edgeOf ⟨_, d⟩)) =
      (walk (M.sphere i.1).mirror ((mirrorBase (M.sphere i.1) (b.1 i.1)).1 i.2)).map
        fun d => ((mirrorOrientation (M.sphere i.1) (o.onCell i.1)).1 d,
          M.toCellGluing.edgeOf ⟨i.1, d⟩) := by
  have h₁ := congrArg (List.map fun d => (o.1 d, M.toCellGluing.edgeOf d))
    ((M.sides_eq_map_walk b (M.partner b i)).symm.trans (M.sides_partner b h))
  rw [List.map_map, List.map_map] at h₁
  have hw : walk (M.sphere i.1).mirror ((mirrorBase (M.sphere i.1) (b.1 i.1)).1 i.2) =
      (walk (M.sphere i.1) ((b.1 i.1).1 i.2)).reverse.map (M.sphere i.1).flip :=
    walk_mirror_rot _ (M' := (M.sphere i.1).mirror) rfl rfl _
  refine h₁.trans (Eq.trans ?_ (congrArg (List.map _) hw).symm)
  rw [List.map_map, List.map_congr_left (g := fun d => (!o.1 d, M.toCellGluing.edgeOf d))
    fun d hd => ?_, M.sides_eq_map_walk, ← List.map_reverse, List.map_map]
  · exact List.map_congr_left fun d _ =>
      (Prod.ext (o.2.1 ⟨i.1, d⟩) (M.edgeOf_flip ⟨i.1, d⟩)).symm
  · have hd' := M.isInterior_of_mem_sides b h (List.mem_reverse.1 hd)
    exact Prod.ext (o.2.2 d hd') (M.edgeOf_glue hd')

/-- The new first side of the other side of an interior 2-cell is as many steps away from the old
one as on the 2-cell seen from outside. -/
theorem walkIndex_partner {i : Σ p, M.Face p} (h : M.partner b i ≠ i) :
    walkIndex (M.sphere (M.partner b i).1) ((b.1 _).1 (M.partner b i).2)
        ((b'.1 _).1 (M.partner b i).2) =
      walkIndex (M.sphere i.1).mirror ((mirrorBase _ (b.1 i.1)).1 i.2)
        ((mirrorBase _ (b'.1 i.1)).1 i.2) := by
  have hf := ((mirrorBase _ (b.1 i.1)).2 i.2).trans ((mirrorBase _ (b'.1 i.1)).2 i.2).symm
  have hlt := walkIndex_lt hf
  have hit := iterate_walkIndex hf
  generalize walkIndex (M.sphere i.1).mirror ((mirrorBase _ (b.1 i.1)).1 i.2)
    ((mirrorBase _ (b'.1 i.1)).1 i.2) = r at hlt hit
  -- steps on the 2-cell seen from outside are steps back
  let s := (M.sphere i.1).rot⁻¹ * (M.sphere i.1).flip
  have h₁ : Function.Semiconj (M.sphere i.1).rot s.symm
      ((M.sphere i.1).mirror.rot⁻¹ * (M.sphere i.1).mirror.flip) := fun x => by
    refine congrArg (M.sphere i.1).rot (s.symm_apply_eq.2 ?_)
    change x = (M.sphere i.1).rot⁻¹ ((M.sphere i.1).flip ((M.sphere i.1).flip _))
    rw [(M.sphere i.1).flip_flip]
    exact ((M.sphere i.1).rot.symm_apply_apply x).symm
  have h₂ : s.symm^[r] ((b.1 i.1).1 i.2) = (b'.1 i.1).1 i.2 :=
    (M.sphere i.1).rot.injective ((h₁.iterate_right r _).trans hit)
  have h₃ : Function.Semiconj (Sigma.mk i.1) s.symm M.toCellGluing.step.symm := fun _ => rfl
  have h₄ : M.toCellGluing.step.symm^[r] (M.firstSide b i) = M.firstSide b' i :=
    (h₃.iterate_right r _).symm.trans (congrArg (Sigma.mk i.1) h₂)
  have h₅ : M.toCellGluing.step^[r] (M.firstSide b (M.partner b i)) =
      M.firstSide b' (M.partner b i) := by
    have h' : M.partner b' i ≠ i := by rwa [M.partner_eq b b']
    have h₆ := M.firstSide_partner b' h'
    rw [M.partner_eq b b'] at h₆
    rw [h₆, M.firstSide_partner b h, (M.step_iterate_glue r
      (M.isInterior_step_symm.2 (M.isInterior_firstSide b h))).1, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply', h₄]
  rw [firstSide, M.step_iterate_mk] at h₅
  refine walkIndex_eq (((b.1 _).2 _).trans ((b'.1 _).2 _).symm) ?_ (eq_of_heq (Sigma.mk.inj h₅).2)
  have h₇ := congrArg List.length (M.sides_partner b h)
  rw [M.sides_eq_map_walk, M.sides_eq_map_walk] at h₇
  have h₈ := congrArg List.length (walk_mirror_rot (M.sphere i.1) (M' := (M.sphere i.1).mirror)
    rfl rfl ((b.1 i.1).1 i.2))
  simp only [walk, List.length_map, List.length_reverse, List.length_iterate] at h₇ h₈
  rw [h₇, ← h₈]
  exact hlt

section Colours

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {X Y : M.toCellGluing.MEdge → C}

variable {M o o'} in
/-- The colours of a 2-cell on the boundary of a 3-cell for other choices and isomorphic labels. -/
noncomputable def recolour (φ : ∀ e, cond (M.agreeOn o o' e) (X e) ((X e)ᘁ : C) ≅ Y e)
    (i : Σ p, M.Face p) : M.faceColours o b X i ≃ₗ[k] M.faceColours o' b' Y i :=
  StringNet.recolour k (M.sphere i.1) (o := o.onCell i.1) (o' := o'.onCell i.1)
    (fun e => φ (Quot.mk _ ⟨i.1, e⟩)) (b.1 i.1) (b'.1 i.1) i.2

variable {M o o'} in
/-- The colours of a 2-cell seen from outside its 3-cell, for other choices and isomorphic
labels. -/
noncomputable def outerRecolour (φ : ∀ e, cond (M.agreeOn o o' e) (X e) ((X e)ᘁ : C) ≅ Y e)
    (i : Σ p, M.Face p) : M.outerColours o b X i ≃ₗ[k] M.outerColours o' b' Y i :=
  StringNet.recolour k (M.sphere i.1).mirror (o := mirrorOrientation _ (o.onCell i.1))
    (o' := mirrorOrientation _ (o'.onCell i.1)) (fun e => φ (Quot.mk _ ⟨i.1, e⟩))
    (mirrorBase _ (b.1 i.1)) (mirrorBase _ (b'.1 i.1)) i.2

variable {M o o'} (φ : ∀ e, cond (M.agreeOn o o' e) (X e) ((X e)ᘁ : C) ≅ Y e)

/-- Colours of the other side of an interior 2-cell change like those of the 2-cell seen from
outside. -/
theorem heq_recolour_partner {i : Σ p, M.Face p} (h : M.partner b i ≠ i)
    {u : M.faceColours o b X (M.partner b i)} {x : M.outerColours o b X i} (hx : HEq u x) :
    HEq (recolour b b' k φ (M.partner b i) u) (outerRecolour b b' k φ i x) :=
  heq_recolour k φ (fun _ => rfl) (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl)
    (M.letters_partner o b h) (M.walkIndex_partner b b' h) hx

variable [IsSpherical C] [IsFusion k C]

/-- The duality of the colours does not depend on the choices. -/
theorem coFaceColours_recolour (i : Σ p, M.Face p) (x : M.outerColours o b X i)
    (u : M.faceColours o b X i) :
    M.coFaceColours k o' b' Y i.1 i.2 (outerRecolour b b' k φ i x) (recolour b b' k φ i u) =
      M.coFaceColours k o b X i.1 i.2 x u :=
  faceDuality_recolour k (M.sphere i.1) (o := o.onCell i.1) (o' := o'.onCell i.1)
    (fun e => φ (Quot.mk _ ⟨i.1, e⟩)) (b.1 i.1) (b'.1 i.1) i.2 x u

/-- The evaluation of an interior 2-cell does not depend on the choices. -/
theorem sidePairing_recolour {i : Σ p, M.Face p} (h : M.partner b i ≠ i)
    (h' : M.partner b' i ≠ i) (u : ∀ i, M.faceColours o b X i) :
    M.sidePairing o' b' Y k i h' (recolour b b' k φ i (u i))
        (recolour b b' k φ (M.partner b' i) (u (M.partner b' i))) =
      M.sidePairing o b X k i h (u i) (u (M.partner b i)) := by
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  refine Eq.trans ?_ (coFaceColours_recolour b b' k φ i
    (u (M.partner b i) ≫ eqToHom (M.partnerWord_eq o b X h)) (u i))
  refine congrArg (fun x => M.coFaceColours k o' b' Y i.1 i.2 x _) (eq_of_heq ((key _ _).trans ?_))
  exact (congr_arg_heq (fun j => recolour b b' k φ j (u j)) (M.partner_eq b b' i)).trans
    (heq_recolour_partner b b' k φ h (key _ _).symm)

end Colours

section Invariant

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {X Y : M.toCellGluing.MEdge → C} {M o o'}
  (φ : ∀ e, cond (M.agreeOn o o' e) (X e) ((X e)ᘁ : C) ≅ Y e)

/-- **The pairings of the vector of a labelled manifold do not depend on the choices.** -/
theorem dualDistrib_labelledInvariant_recolour
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] t : M.BoundaryFace,
          M.coFaceColours k o' b' Y t.1.1 t.1.2 (outerRecolour b b' k φ t.1 (ψ t)))
        (M.labelledInvariant k o' b' Y) =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  have := Fintype.ofFinite M.Cell
  refine dualDistrib_labelledInvariant_transfer (σ := Equiv.refl _) (M.partner_eq b b') k
    (fun i => (recolour b b' k φ i).toLinearMap) (fun u u' hu i h h' => ?_)
    (fun i => (outerRecolour b b' k φ i).symm) (fun i x u => ?_) (fun χ => ?_) fun t => ?_
  · obtain rfl : u' = fun i => recolour b b' k φ i (u i) := funext hu
    exact sidePairing_recolour b b' k φ h h' u
  · refine (coFaceColours_recolour b b' k φ i ((outerRecolour b b' k φ i).symm x) u).symm.trans ?_
    exact congrArg (fun x => M.coFaceColours k o' b' Y i.1 i.2 x _)
      ((outerRecolour b b' k φ i).apply_symm_apply x)
  · refine Finset.prod_congr rfl fun p _ => ?_
    refine Eq.trans ?_ (graphEvaluation_recolour k (M := (M.sphere p).mirror)
      (o := mirrorOrientation _ (o.onCell p)) (o' := mirrorOrientation _ (o'.onCell p))
      (fun e => φ (Quot.mk _ ⟨p, e⟩)) (mirrorBase _ (b.1 p)) (mirrorBase _ (b'.1 p))
      (M.hasGenus_sphere p).mirror _)
    refine congrArg _ (funext fun f => ?_)
    exact ((outerRecolour b b' k φ ⟨p, f⟩).apply_symm_apply _).symm
  · exact ((outerRecolour b b' k φ t.1).symm_apply_apply _).symm

end Invariant

end TuraevViro.CombinatorialThreeManifold
