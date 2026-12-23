/-
Maps to a space as fields: the categories and modules of blob complexes.
-/
import Canon.Models.StatementNotions.PLBlobCategory.Balls
import Canon.StatementNotions.PLLocalRelations.Sanity

/-!
# Maps to a space: the categories and modules of blob complexes

For maps to a space modulo homotopy, the blob complexes of the cylinders on a ball form an A∞
category, and those of manifolds with collars that are balls form modules over it: changing the
height in a cylinder does not change the homotopy class of a map.

## Main results

* `PLBlob.homotopicRel_of_height`, `PLBlob.homotopicRel_of_embedding`: changing the height.
* `PLBlob.nonempty_blobCategory_maps`, `PLBlob.nonempty_rightModule_maps`,
  `PLBlob.nonempty_leftModule_maps`.
-/

open Set

noncomputable section

namespace PLBlob

/-- The inverse of a homeomorphism from the unit interval to a part, continued by constants. -/
def OneBall.retraction {a b : ℝ} {hab : a < b} (f : OneBall.unit ⟶ .mk hab) :
    C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
  ⟨fun t => f.1.symm (projIcc a b hab.le t), f.1.symm.isPL.continuous.comp
    (continuous_projIcc.comp continuous_subtype_val)⟩

namespace OneBall

variable {a b : ℝ} {hab : a < b} (f : OneBall.unit ⟶ .mk hab) {t : Icc (0 : ℝ) 1}

theorem retraction_of_le (h : t ≤ a) : retraction f t = 0 :=
  (congrArg f.1.symm ((projIcc_of_le_left hab.le h).trans (map_first f).symm)).trans
    (f.1.symm_apply_apply _)

theorem retraction_of_ge (h : b ≤ t) : retraction f t = 1 :=
  (congrArg f.1.symm ((projIcc_of_right_le hab.le h).trans (map_last f).symm)).trans
    (f.1.symm_apply_apply _)

theorem apply_retraction (h : t.1 ∈ Icc a b) : f.1 (retraction f t) = ⟨t, h⟩ :=
  (congrArg (fun s => f.1 (f.1.symm s)) (projIcc_of_mem hab.le h)).trans (f.1.apply_symm_apply _)

end OneBall

/-- Let `X` be a set of points with a height between `0` and `1`, which may be changed, except that
`0` and `1` are fixed.  Let `φ` be a map of the unit interval that fixes the ends.  Changing the
height by `φ` does not change the homotopy class of a map, relative to the points of height `0` or
`1` and those where the map does not depend on the height. -/
theorem homotopicRel_of_height {N : ℕ} {X : Set (Fin (N + 1) → ℝ)} {T : Type*} [TopologicalSpace T]
    (hX : ∀ q ∈ X, q 0 ∈ Icc (0 : ℝ) 1) (hX' : ∀ q ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, (q 0 = 0 → t = 0) →
      (q 0 = 1 → t = 1) → (Fin.cons t (Fin.tail q) : Fin (N + 1) → ℝ) ∈ X)
    (φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1) {e e' : C(X, T)}
    (he : ∀ q q' : X, q'.1 = Fin.cons (φ ⟨q.1 0, hX q q.2⟩).1 (Fin.tail q.1) → e' q = e q')
    {A : Set X} (hA : ∀ q ∈ A, q.1 0 = 0 ∨ q.1 0 = 1 ∨
      ∀ q' : X, Fin.tail q'.1 = Fin.tail q.1 → e q' = e q) : e.HomotopicRel e' A := by
  let g (s : unitInterval) (q : X) : ℝ := (1 - s.1) * q.1 0 + s.1 * (φ ⟨q.1 0, hX q q.2⟩).1
  have hg (s q) : (Fin.cons (g s q) (Fin.tail q.1) : Fin (N + 1) → ℝ) ∈ X := by
    refine hX' q q.2 _ ?_ (fun h => ?_) fun h => ?_
    · exact convex_Icc 0 1 (hX q q.2) (φ _).2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    · simp [g, h, h0]
    · simp [g, h, h1]
  let G (p : unitInterval × X) : X := ⟨_, hg p.1 p.2⟩
  have hG : Continuous G := by
    have h (i) : Continuous fun p : unitInterval × X => p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    refine Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun i => h i.succ)) _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (h 0)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (φ.continuous.comp ((h 0).subtype_mk _))))
  have hGq {s q} (h : g s q = q.1 0) : G (s, q) = q :=
    Subtype.ext ((congrArg (Fin.cons · (Fin.tail q.1)) h).trans (Fin.cons_self_tail q.1))
  refine ⟨⟨⟨e.comp ⟨G, hG⟩, fun q => congrArg e (hGq (by simp [g])), fun q => ?_⟩,
    fun s q hq => ?_⟩⟩
  · have h : g 1 q = φ ⟨q.1 0, hX q q.2⟩ := by simp [g]
    exact (he q (G (1, q)) (congrArg (Fin.cons · (Fin.tail q.1)) h)).symm
  · rcases hA q hq with h | h | h
    · exact congrArg e (hGq (by simp [g, h, h0]))
    · exact congrArg e (hGq (by simp [g, h, h1]))
    · exact h (G (s, q)) (Fin.tail_cons _ _)

open OneBall in
/-- Let `e'` be the image of `e` under an embedding of the interval of heights, continued by
constants.  Then the maps are homotopic. -/
theorem homotopicRel_of_embedding {N : ℕ} {X : Set (Fin (N + 1) → ℝ)} {T : Type*}
    [TopologicalSpace T] (hX : ∀ q ∈ X, q 0 ∈ Icc (0 : ℝ) 1)
    (hX' : ∀ q ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, (q 0 = 0 → t = 0) → (q 0 = 1 → t = 1) →
      (Fin.cons t (Fin.tail q) : Fin (N + 1) → ℝ) ∈ X) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab) {e e' : C(X, T)}
    (h : ∀ q q' : X, Fin.tail q'.1 = Fin.tail q.1 → (∀ t, t.1 = q'.1 0 → (f.1 t).1 = q.1 0) →
      e' q = e q')
    (h0 : ∀ q q' : X, Fin.tail q'.1 = Fin.tail q.1 → q.1 0 < a → q'.1 0 = 0 → e' q = e q')
    (h1 : ∀ q q' : X, Fin.tail q'.1 = Fin.tail q.1 → b < q.1 0 → q'.1 0 = 1 → e' q = e q')
    {A : Set X} (hA : ∀ q ∈ A, q.1 0 = 0 ∨ q.1 0 = 1 ∨
      ∀ q' : X, Fin.tail q'.1 = Fin.tail q.1 → e q' = e q) : e.HomotopicRel e' A := by
  refine homotopicRel_of_height hX hX' (retraction f) (retraction_of_le f ha)
    (retraction_of_ge f hb) (fun q q' hq => ?_) hA
  have hp : Fin.tail q'.1 = Fin.tail q.1 := (congrArg Fin.tail hq).trans (Fin.tail_cons _ _)
  have hq : q'.1 0 = retraction f ⟨q.1 0, hX q q.2⟩ := congrFun hq 0
  obtain hqa | hqa := lt_or_ge (q.1 0) a
  · exact h0 q q' hp hqa (hq.trans (congrArg Subtype.val (retraction_of_le f hqa.le)))
  obtain hqb | hqb := lt_or_ge b (q.1 0)
  · exact h1 q q' hp hqb (hq.trans (congrArg Subtype.val (retraction_of_ge f hqb.le)))
  refine h q q' hp fun t ht => ?_
  obtain rfl : t = retraction f ⟨q.1 0, hX q q.2⟩ := Subtype.ext (ht.trans hq)
  exact congrArg Subtype.val (apply_retraction f ⟨hqa, hqb⟩)

theorem eq_of_height_eq {N : ℕ} {X : Set (Fin (N + 1) → ℝ)} {q r : X} (h : q.1 0 = r.1 0)
    (h' : Fin.tail q.1 = Fin.tail r.1) : q = r :=
  Subtype.ext (funext (Fin.cases h (congrFun h')))

section Maps

open PLFieldsSanity OneBall

variable {n : ℕ} {T : Type} [TopologicalSpace T] {Y : Manifold n}
  {d : (maps (n + 1) T).Field Y.bdry} {x y : (maps (n + 1) T).Field Y}

/-- A map on a cylinder is homotopic to its image under an embedding of the interval, continued by
constants. -/
theorem homotopicRel_cylinder {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : OneBall.unit ⟶ .mk hab) {e e' : (maps (n + 1) T).Field (Y.cylinder .unit)}
    (he : (maps (n + 1) T).bd e ∈ (maps (n + 1) T).boundaryConditions .unit (Y.cylinderStart _)
      (Y.cylinderEnd _) (Y.cylinderSide _) x y d)
    (h : (maps (n + 1) T).Restricts (Y.cylinderIncl (J := .mk hab) (J' := .unit)
      (Icc_subset_Icc ha hb) ∘ Y.cylinderHomeo f) e' e)
    (hb' : ∀ h : b < 1, ∃ z, (maps (n + 1) T).Restricts (Y.cylinderProj (.mk h)) y z ∧
      (maps (n + 1) T).Restricts (Y.cylinderIncl (J := .mk h) (J' := .unit)
        (Icc_subset_Icc_left (ha.trans hab.le))) e' z)
    (ha' : ∀ h : 0 < a, ∃ z, (maps (n + 1) T).Restricts (Y.cylinderProj (.mk h)) x z ∧
      (maps (n + 1) T).Restricts (Y.cylinderIncl (J := .mk h) (J' := .unit)
        (Icc_subset_Icc_right (hab.le.trans hb))) e' z) :
    e.1.HomotopicRel e'.1 (range (Y.cylinder .unit).incl) := by
  obtain ⟨hx, hy, z, hz, hez⟩ := he
  refine homotopicRel_of_embedding (N := Y.ambientDim) (X := (Y.cylinder .unit).carrier)
    (fun q hq => hq.1) (fun q hq t ht _ _ => ⟨ht, hq.2⟩) ha hab hb f (fun q q' hp hq => ?_)
    (fun q q' hp hq h0 => ?_) (fun q q' hp hq h1 => ?_) fun q hq => ?_
  · refine Eq.trans (congrArg e'.1 ?_) (congrFun h q').symm
    exact Manifold.cylinder_ext (Subtype.ext (hq (Y.cylinderHeight _ q') rfl).symm)
      (Subtype.ext hp.symm)
  · obtain ⟨z, hz, hz'⟩ := ha' (q.2.1.1.trans_lt hq)
    refine (congrFun hz' ⟨q.1, ⟨q.2.1.1, hq.le⟩, q.2.2⟩).symm.trans ((congrFun hz _).trans ?_)
    exact (congrFun hx.restricts _).trans (congrArg e.1 (Manifold.cylinder_ext (Subtype.ext h0.symm)
      (Subtype.ext hp.symm)))
  · obtain ⟨z, hz, hz'⟩ := hb' (hq.trans_le q.2.1.2)
    refine (congrFun hz' ⟨q.1, ⟨hq.le, q.2.1.2⟩, q.2.2⟩).symm.trans ((congrFun hz _).trans ?_)
    exact (congrFun hy.restricts _).trans (congrArg e.1 (Manifold.cylinder_ext (Subtype.ext h1.symm)
      (Subtype.ext hp.symm)))
  · obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨r, rfl⟩ := Y.mem_range_cylinder_incl.1 hq
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · refine .inr (.inr fun q' hq' => ?_)
      have hr (r) : e.1 (Y.cylinderSide _ r) = d.1 (Y.bdry.cylinderProj _ r) :=
        (congrFun hez.restricts r).symm.trans (congrFun hz r)
      exact (hr ⟨q'.1, q'.2.1, hq' ▸ r.2.2⟩).trans
        ((congrArg d.1 (Subtype.ext hq')).trans (hr r).symm)

variable {M : Manifold (n + 1)} (p : BoundaryPart M Y) {r : (maps (n + 1) T).Field p.rest}

theorem apply_eq_of_side {J : OneBall} {m : ℝ} {hm : m = J.1.fst ∨ m = J.1.snd}
    {e : (maps (n + 1) T).Field (p.collar J m hm)} {z}
    (hz : (maps (n + 1) T).Restricts (Y.bdry.cylinderProj J) d z)
    (he : (maps (n + 1) T).Restricts (p.collarCylinder J hm ∘ Y.cylinderSide J) e z)
    {r : Y.bdry.cylinder J} {q : p.collar J m hm}
    (hq : Fin.tail q.1 = Fin.tail (p.collarCylinder J hm (Y.cylinderSide J r)).1) :
    e.1 q = e.1 (p.collarCylinder J hm (Y.cylinderSide J r)) := by
  have hr (r) : e.1 (p.collarCylinder _ _ (Y.cylinderSide _ r)) = d.1 (Y.bdry.cylinderProj _ r) :=
    (congrFun he r).symm.trans (congrFun hz r)
  obtain ⟨s, rfl, -, hs⟩ := p.exists_collarCylinder_eq (q := q) (hq ▸ ⟨_, rfl⟩)
  have h : Y.cylinderProj J s = Y.cylinderProj J (Y.cylinderSide J r) :=
    p.incl_injective (M.incl_injective (Subtype.ext (hs.trans hq)))
  have h' := congrArg (fun y : Y => y.1) h
  exact (hr ⟨s.1, s.2.1, (congrArg (· ∈ Y.bdry.carrier) h').mpr r.2.2⟩).trans
    ((congrArg d.1 (Subtype.ext h')).trans (hr r).symm)

/-- The same for manifolds with a collar at the right. -/
theorem homotopicRel_right {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (f : OneBall.unit ⟶ .mk hb)
    {e e' : (maps (n + 1) T).Field (p.collar .unit 0 (.inl rfl))}
    (he : (maps (n + 1) T).bd e ∈ (maps (n + 1) T).boundaryConditions .unit (p.collarRest _ _)
      (p.collarCylinder _ _ ∘ Y.cylinderEnd _) (p.collarCylinder _ _ ∘ Y.cylinderSide _) r x d)
    (h : (maps (n + 1) T).Restricts (p.collarIncl (J := .mk hb) (J' := .unit) (hm := .inl rfl)
      (Icc_subset_Icc_right hb') ∘ p.rightHomeo f) e' e)
    (hz : ∀ h : b < 1, ∃ z, (maps (n + 1) T).Restricts (Y.cylinderProj (.mk h)) x z ∧
      (maps (n + 1) T).Restricts (p.collarCylinder _ _ ∘ Y.cylinderIncl (J := .mk h) (J' := .unit)
        (Icc_subset_Icc_left hb.le)) e' z) :
    e.1.HomotopicRel e'.1 (range (p.collar .unit 0 (.inl rfl)).incl) := by
  obtain ⟨-, hx, w, hw, hew⟩ := he
  refine homotopicRel_of_embedding (N := M.ambientDim) (X := (p.collar .unit 0 (.inl rfl)).carrier)
    (fun q hq => BoundaryPart.height_mem hq) (fun q hq t ht h0 _ => ?_) le_rfl hb hb' f
    (fun q q' hp hq => ?_) (fun q q' _ hq _ => ?_) (fun q q' hp hq h1 => ?_) fun q hq => ?_
  · exact hq.imp (fun h => ⟨h0 h.1, h.2⟩) fun h => ⟨ht, h.2⟩
  · refine Eq.trans (congrArg e'.1 ?_) (congrFun h q').symm
    exact eq_of_height_eq (N := M.ambientDim) (hq (p.collarHeight q') rfl).symm hp.symm
  · exact (hq.not_ge (BoundaryPart.height_mem q.2).1).elim
  · obtain ⟨r, rfl, -, -⟩ := p.exists_collarCylinder_eq
      (q.2.resolve_left fun h => (hb.trans hq).ne' h.1).2
    obtain ⟨z, hz, hz'⟩ := hz (hq.trans_le r.2.1.2)
    refine (congrFun hz' ⟨r.1, ⟨hq.le, r.2.1.2⟩, r.2.2⟩).symm.trans ((congrFun hz _).trans ?_)
    exact (congrFun hx.restricts (Y.cylinderProj _ r)).trans (congrArg e.1
      (eq_of_height_eq (N := M.ambientDim) h1.symm hp.symm))
  · obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨r, rfl⟩ := p.mem_range_collar_right_incl.1 hq
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr fun q' hq' => apply_eq_of_side p hw hew.restricts hq')

/-- The same for manifolds with a collar at the left. -/
theorem homotopicRel_left {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (f : OneBall.unit ⟶ .mk ha')
    {e e' : (maps (n + 1) T).Field (p.collar .unit 1 (.inr rfl))}
    (he : (maps (n + 1) T).bd e ∈ (maps (n + 1) T).boundaryConditions .unit (p.collarRest _ _)
      (p.collarCylinder _ _ ∘ Y.cylinderStart _) (p.collarCylinder _ _ ∘ Y.cylinderSide _) r x d)
    (h : (maps (n + 1) T).Restricts (p.collarIncl (J := .mk ha') (J' := .unit) (hm := .inr rfl)
      (Icc_subset_Icc_left ha) ∘ p.leftHomeo f) e' e)
    (hz : ∀ h : 0 < a, ∃ z, (maps (n + 1) T).Restricts (Y.cylinderProj (.mk h)) x z ∧
      (maps (n + 1) T).Restricts (p.collarCylinder _ _ ∘ Y.cylinderIncl (J := .mk h) (J' := .unit)
        (Icc_subset_Icc_right ha'.le)) e' z) :
    e.1.HomotopicRel e'.1 (range (p.collar .unit 1 (.inr rfl)).incl) := by
  obtain ⟨-, hx, w, hw, hew⟩ := he
  refine homotopicRel_of_embedding (N := M.ambientDim) (X := (p.collar .unit 1 (.inr rfl)).carrier)
    (fun q hq => BoundaryPart.height_mem hq) (fun q hq t ht _ h1 => ?_) ha ha' le_rfl f
    (fun q q' hp hq => ?_) (fun q q' hp hq h0 => ?_) (fun q q' _ hq _ => ?_) fun q hq => ?_
  · exact hq.imp (fun h => ⟨h1 h.1, h.2⟩) fun h => ⟨ht, h.2⟩
  · refine Eq.trans (congrArg e'.1 ?_) (congrFun h q').symm
    exact eq_of_height_eq (N := M.ambientDim) (hq (p.collarHeight q') rfl).symm hp.symm
  · obtain ⟨r, rfl, -, -⟩ := p.exists_collarCylinder_eq
      (q.2.resolve_left fun h => (hq.trans ha').ne h.1).2
    obtain ⟨z, hz, hz'⟩ := hz (r.2.1.1.trans_lt hq)
    refine (congrFun hz' ⟨r.1, ⟨r.2.1.1, hq.le⟩, r.2.2⟩).symm.trans ((congrFun hz _).trans ?_)
    exact (congrFun hx.restricts (Y.cylinderProj _ r)).trans (congrArg e.1
      (eq_of_height_eq (N := M.ambientDim) h0.symm hp.symm))
  · exact (hq.not_ge (BoundaryPart.height_mem q.2).2).elim
  · obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨r, rfl⟩ := p.mem_range_collar_left_incl.1 hq
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr fun q' hq' => apply_eq_of_side p hw hew.restricts hq')

end Maps

section Examples

open PLFieldsSanity PLLocalRelationsSanity

universe w

variable {K : Type w} [Field K] {n : ℕ} {T : Type} [TopologicalSpace T] {Y : Manifold n}
  {d : (maps (n + 1) T).Field Y.bdry}

theorem sub_mem_homotopyRelations {X : Manifold (n + 1)} (hX : X.IsBall)
    {e e' : (maps (n + 1) T).Field X} (h : (maps (n + 1) T).bd e' = (maps (n + 1) T).bd e)
    (h' : e.1.HomotopicRel e'.1 (range X.incl)) : Finsupp.single e' 1 - Finsupp.single e 1 ∈
      (homotopyRelations K T).rel X hX ((maps (n + 1) T).bd e) :=
  h ▸ (sub_mem_iff hX).2 h'.symm

variable (K d) in
/-- The category of the cylinders on a ball. -/
theorem nonempty_blobCategory_maps (hY : Y.IsBall) :
    Nonempty ((homotopyRelations K T).BlobCategory d) :=
  LocalRelations.nonempty_blobCategory_of_isBall _ hY d fun _ _ _ _ ha hab hb f _ _ he h h' hy hx =>
    sub_mem_homotopyRelations _ h (homotopicRel_cylinder ha hab hb f he h' hy hx)

variable {M : Manifold (n + 1)} (p : BoundaryPart M Y) (r : (maps (n + 1) T).Field p.rest)
  (A : (homotopyRelations K T).BlobCategory d)

/-- The right module of a manifold with a collar that is a ball. -/
theorem nonempty_rightModule_maps (h : (p.collar .unit 0 (.inl rfl)).IsBall) :
    Nonempty (A.RightModule p r) :=
  LocalRelations.nonempty_rightModule_of_isBall p r A h fun _ _ hb hb' f _ _ he h h' hx =>
    sub_mem_homotopyRelations _ h (homotopicRel_right p hb hb' f he h' hx)

/-- The left module of a manifold with a collar that is a ball. -/
theorem nonempty_leftModule_maps (h : (p.collar .unit 1 (.inr rfl)).IsBall) :
    Nonempty (A.LeftModule p r) :=
  LocalRelations.nonempty_leftModule_of_isBall p r A h fun _ _ ha ha' f _ _ he h h' hx =>
    sub_mem_homotopyRelations _ h (homotopicRel_left p ha ha' f he h' hx)

end Examples

end PLBlob

end
