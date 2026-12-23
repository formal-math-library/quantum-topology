import Canon.Lemmas.FurtherProofs.BlobGluing.CylinderCollars
import Canon.Lemmas.StatementNotions.OneBall.Affine
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Existence
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Intervals
import Canon.Lemmas.StatementNotions.PLCollar.Examples

/-!
# Collar maps along the whole boundary

A manifold `M` with a collar on its whole boundary is homeomorphic to `M`.  Any such homeomorphism
that keeps the boundary gives an inner collar, and so a homeomorphism that moves only the points of
the inner collar and the collar.  This is a collaring homeomorphism.

## Main results

* `PLBlob.exists_homeo_isCollarImage`: the collar map along the whole boundary.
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

open PLTopology OneBall BoundaryPart

variable {n k : ℕ} {M : Manifold (k + 1)}

/-- A boundary has no boundary. -/
theorem Manifold.rim_boundary (M : Manifold (k + 1)) : M.boundary.rim = ∅ := by
  cases k with
  | zero => rfl
  | succ k =>
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨x, rfl⟩
    have e : M.boundary ≃ₜ TopManifold.boundary (k + 2) M :=
      (Topology.IsEmbedding.inclusion M.boundary_subset).toHomeomorph.trans
        (Homeomorph.setCongr (Set.ext fun _ => Manifold.mem_range_incl_iff))
    have h := Manifold.mem_range_incl_iff.1 (mem_range_self x)
    rw [← TopManifold.preimage_boundary e, mem_preimage,
      TopManifold.boundary_eq_empty_of_forall_exists_chart TopManifold.exists_chart_boundary] at h
    exact h

/-- **The collar map along the whole boundary**: a homeomorphism `P` takes a manifold with a collar
on its whole boundary to the manifold, and the field `e` goes under a collar map to the image of the
field `w` that continues it by a product field. -/
theorem exists_homeo_isCollarImage (a : ((whole M).collar .unit 0 (.inl rfl)).Homeo M)
    (ha : ∀ b, a ((whole M).collarCylinder .unit (.inl rfl) (M.boundary.cylinderEnd .unit b)) =
      M.incl b) (S : SystemOfFields n) :
    ∃ P : ((whole M).collar .unit 0 (.inl rfl)).Homeo M,
      (∀ b, P ((whole M).collarCylinder .unit (.inl rfl) (M.boundary.cylinderEnd .unit b)) =
        M.incl b) ∧
      ∀ (e : S.Field M) w z, S.Restricts ((whole M).base .unit (.inl rfl)) w e →
        S.Restricts (M.boundary.cylinderProj .unit) (S.bd e) z →
          S.Restricts ((whole M).collarCylinder .unit (.inl rfl)) w z →
            IsCollarImage S e (S.map P w) := by
  let p := whole M
  obtain ⟨s⟩ := nonempty_hom .unit (.mk one_lt_two)
  obtain ⟨f⟩ := nonempty_hom (.mk (zero_lt_one.trans one_lt_two)) .unit
  obtain ⟨i, hi, h⟩ := p.exists_isCover_base .unit
  obtain ⟨j, j', hj, hj', h'⟩ := p.exists_isCover_collar_right zero_lt_one one_lt_two
  let F (m : M) : M := a (p.rightHomeo f (p.collarIncl (subset_left zero_lt_one one_lt_two)
    (a.symm m)))
  let r (q : M.boundary.cylinder .unit) : M.boundary.cylinder .unit :=
    M.boundary.cylinderHomeo f (M.boundary.cylinderIncl (subset_right zero_lt_one one_lt_two)
      (M.boundary.cylinderHomeo s q))
  let G (q : M.boundary.cylinder .unit) : M := a (p.collarCylinder .unit (.inl rfl) (r q))
  have hFG : IsCover F G p.incl i := by
    convert ((((h'.comp_homeo a.symm).symm.comp_homeo
      (M.boundary.cylinderHomeo s)).symm).homeo_comp (p.rightHomeo f)).homeo_comp a using 1
    · rfl
    · rfl
    · exact funext fun b => M.incl_injective ((congrArg a (congrFun hj b)).trans (ha b)).symm
    · refine funext fun b => Manifold.incl_injective _ (((congrArg (M.boundary.cylinderHomeo s).symm
        (congrFun hj' b)).trans (EquivLike.injective (M.boundary.cylinderHomeo s) ?_)).trans
          (congrFun hi b).symm).symm
      exact (PLHomeo.apply_symm_apply _ _).trans
        (congrFun (M.boundary.cylinderHomeo_comp_start s) b).symm
  obtain ⟨P, hP, hP'⟩ := h.exists_homeo_comp_eq hFG
  refine ⟨P, fun b => ?_, fun e w z he hz hw => ?_⟩
  · have hb : r (M.boundary.cylinderEnd .unit b) = M.boundary.cylinderEnd .unit b :=
      (congrArg (fun q => M.boundary.cylinderHomeo f (M.boundary.cylinderIncl _ q))
        (congrFun (M.boundary.cylinderHomeo_comp_end s) b)).trans
          (congrFun (M.boundary.cylinderHomeo_comp_end f) b)
    exact (congrFun hP' _).trans ((congrArg (fun q => a (p.collarCylinder _ _ q)) hb).trans (ha b))
  · obtain ⟨Z, u, v, huv⟩ := exists_isSum M (M.boundary.cylinder .unit)
    have hu := gluingOfCover_proj_left huv hFG
    have hv := gluingOfCover_proj_right huv hFG
    have hJ := M.boundary.isProduct_cylinderProj .unit
    have hM := M.rim_boundary
    let C : CollaringHomeo M := {
      collar := M.boundary.cylinder .unit
      sum := Z
      inl := u
      inr := v
      isSum := huv
      glue := gluingOfCover huv hFG
      base := id
      inl_base := fun _ => rfl
      proj := M.boundary.cylinderProj .unit
      isProduct_proj := hJ.isProduct (.inl rfl)
      exists_height := hJ.exists_height
      subsingleton_proj := fun _ h => (hM.subset h).elim
      exists_inr_eq := fun y => ⟨_, rfl, congrArg _ (congrFun hi y)⟩
      inner := M.boundary.cylinder .unit
      innerIncl := a ∘ p.collarCylinder .unit (.inl rfl)
      isPL_innerIncl := a.isPL.comp (p.isPL_collarCylinder _ _)
      innerIncl_injective := (EquivLike.injective a).comp (p.collarCylinder_injective _ _)
      innerProj := M.boundary.cylinderProj .unit
      isProduct_innerProj := hJ.isProduct (.inl rfl)
      exists_innerHeight := hJ.exists_height
      subsingleton_innerProj := fun _ h => (hM.subset h).elim
      exists_innerIncl_eq := fun y => ⟨_, ha y, rfl⟩
      glue_boundary := fun b hb => (hb ⟨b, rfl⟩).elim
      glue_outside := fun m hm => (hu m).trans ?_
      glue_inner := fun q => ⟨M.boundary.cylinderHomeo f (M.boundary.cylinderIncl
        (subset_left zero_lt_one one_lt_two) q), (hu _).trans ?_, rfl⟩
      glue_collar := fun q => ⟨r q, hv q, rfl⟩ }
    · exact ⟨C, S.bd e, z, S.restricts_bd e, hz,
        (show C.glue.proj ∘ C.inl = P ∘ p.base .unit (.inl rfl) from (funext hu).trans hP.symm) ▸
          S.restricts_comp (S.restricts_map P w) he,
        (show C.glue.proj ∘ C.inr = P ∘ p.collarCylinder .unit (.inl rfl) from
          (funext hv).trans hP'.symm) ▸ S.restricts_comp (S.restricts_map P w) hw⟩
    · obtain ⟨m', hm'⟩ | ⟨q, hq⟩ := h.mem_or_mem (a.symm m)
      · have h0 : p.rightHomeo f (p.collarIncl (subset_left zero_lt_one one_lt_two)
            (p.base .unit (.inl rfl) m')) = p.base .unit (.inl rfl) m' :=
          Subtype.ext (heightHomeo_cons f.1 (OneBall.map_first f) m'.1)
        refine Eq.trans ?_ (a.apply_symm_apply m)
        rw [← hm', ← h0, hm']
      · exact (hm ⟨q, (congrArg a hq).trans (a.apply_symm_apply m)⟩).elim
    · exact congrArg (fun q => a (p.rightHomeo f (p.collarIncl _ q))) (a.symm_apply_apply _)

end PLBlob

end
