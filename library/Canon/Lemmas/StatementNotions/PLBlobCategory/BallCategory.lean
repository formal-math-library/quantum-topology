/-
The A∞ category of blob complexes of a ball.
-/
import Canon.Lemmas.StatementNotions.PLBlobCategory.BallCollar
import Canon.Lemmas.StatementNotions.PLBlobCategory.CollarTwist
import Canon.Lemmas.StatementNotions.PLBlobCategory.Reduction
import Canon.Lemmas.StatementNotions.PLBlobCategory.TwistedFields
import Canon.Lemmas.StatementNotions.PLBlobCategory.WholeCollar

/-!
# The A∞ category of blob complexes of a ball

Let `Y` be a ball.  An embedding of the interval takes a field on the cylinder on `Y` to an extended
isotopic one, when its image is continued by product fields: after a collar map along the whole
boundary the two fields differ by a homeomorphism of a ball that fixes the boundary.  So the blob
complexes of the cylinders on `Y` form an A∞ category, for all systems of fields and all local
relations over a field.

## Main results

* `PLBlob.extendedIsotopic_of_map_eq`: fields that agree up to a homeomorphism of the collared ball.
* `PLBlob.Manifold.IsBall.nonempty_blobCategory`: **the A∞ category**.
-/

open Set

universe w

noncomputable section

namespace PLBlob

open BoundaryPart SystemOfFields

section Twist

variable {n k : ℕ} {S : SystemOfFields n} {M : Manifold (k + 1)} {e e' : S.Field M}

/-- The field on a manifold with a collar on its whole boundary that continues the field `e` by a
product field. -/
theorem exists_restricts_whole (e : S.Field M) {c : S.Field (M.boundary.cylinder .unit)}
    (hc : S.Restricts (M.boundary.cylinderProj .unit) (S.bd e) c) :
    ∃ w, S.Restricts ((whole M).base .unit (.inl rfl)) w e ∧
      S.Restricts ((whole M).collarCylinder .unit (.inl rfl)) w c := by
  obtain ⟨i, hi, h⟩ := (whole M).exists_isCover_base .unit
  exact S.exists_restricts_of_isCover h (S.restricts_bd e) (hi ▸ S.restricts_of_comp
    (M.boundary.isPL_cylinderStart .unit) hc (S.restricts_id (S.bd e)))

/-- Two fields on a ball with the same boundary value are extended isotopic if a homeomorphism of
the ball with a collar on its boundary, the identity on the outer boundary, takes one to the other
when both are continued by the product field. -/
theorem extendedIsotopic_of_map_eq (hk : k < n) (hM : M.IsBall) (he : S.bd e' = S.bd e)
    (κ : ((whole M).collar .unit 0 (.inl rfl)).Homeo ((whole M).collar .unit 0 (.inl rfl)))
    (hκ : ∀ b, κ ((whole M).collarCylinder .unit (.inl rfl) (M.boundary.cylinderEnd .unit b)) =
      (whole M).collarCylinder .unit (.inl rfl) (M.boundary.cylinderEnd .unit b))
    (h : ∀ c w w', S.Restricts (M.boundary.cylinderProj .unit) (S.bd e) c →
      S.Restricts ((whole M).base .unit (.inl rfl)) w e →
      S.Restricts ((whole M).collarCylinder .unit (.inl rfl)) w c →
      S.Restricts ((whole M).base .unit (.inl rfl)) w' e' →
      S.Restricts ((whole M).collarCylinder .unit (.inl rfl)) w' c → S.map κ w' = w) :
    ExtendedIsotopic S e' e := by
  obtain ⟨a, ha⟩ := exists_homeo_whole_collar hM
  obtain ⟨P, hP, hS⟩ := exists_homeo_isCollarImage a ha S
  obtain ⟨c, hc⟩ := S.exists_restricts_product hk (.inl (M.boundary.isProduct_cylinderProj .unit))
    (S.bd e)
  obtain ⟨w, hw, hwc⟩ := exists_restricts_whole e hc
  obtain ⟨w', hw', hwc'⟩ := exists_restricts_whole e' (he ▸ hc)
  have hmap : S.map (P.symm.trans (κ.trans P)) (S.map P w') = S.map P w := by
    refine (S.map_trans _ _ _).symm.trans (Eq.trans ?_ ((S.map_trans κ P w').trans
      (congrArg (S.map P) (h c w w' hc hw hwc hw' hwc'))))
    exact congrArg (S.map · w')
      (PLHomeo.ext fun q => congrArg (fun r => P (κ r)) (P.symm_apply_apply q))
  refine .trans _ _ _ (.rel _ _ (.inr (hS e' w' c hw' (he ▸ hc) hwc'))) (.trans _ _ _
    (.rel _ _ (.inl ⟨P.symm.trans (κ.trans P), ?_, hmap ▸ S.restricts_map _ _⟩))
    (.symm _ _ (.rel _ _ (.inr (hS e w c hw hc hwc)))))
  refine FurtherNotions.AlexanderTrick.isIsotopicToId hM ?_
  rintro _ ⟨b, rfl⟩
  exact (congrArg (fun q => P (κ q)) ((congrArg P.symm (hP b).symm).trans
    (P.symm_apply_apply _))).trans ((congrArg P (hκ b)).trans (hP b))

end Twist

/-- **The A∞ category of blob complexes of a ball** `Y` of any dimension exists, for all systems of
fields and all local relations over a field. -/
theorem Manifold.IsBall.nonempty_blobCategory {K : Type w} [Field K] {n : ℕ}
    {S : SystemOfFields (n + 1)} (U : LocalRelations S K) {Y : Manifold n} (hY : Y.IsBall)
    (d : S.Field Y.bdry) : Nonempty (U.BlobCategory d) := by
  refine U.nonempty_blobCategory_of_sub_mem hY d fun x y a b ha hab hb f e e' he he' hr hy hx => ?_
  obtain ⟨κ, h₁, h₂, h₃, h₄, h₅, h₆, h⟩ := exists_homeo_twist Y ha hab hb f
  exact U.sub_mem_of_extendedIsotopic _ e' e ⟨⟨he', rfl⟩, extendedIsotopic_of_map_eq n.lt_succ_self
    (hY.cylinder .unit) he' κ h fun c w w' hc hw hwc hw' hwc' =>
      map_eq_of_twist ha hab hb f κ h₁ h₂ h₃ h₄ h₅ h₆ he hr hy hx hc hw hwc hw' hwc'⟩

end PLBlob

end
