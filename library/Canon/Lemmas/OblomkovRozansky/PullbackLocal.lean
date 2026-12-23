import Canon.Lemmas.OblomkovRozansky.QuotientPullback

/-!
# The pullback from the free flag Hilbert scheme on the charts

On an intersection of charts the pullback of a complex of sheaves has the sections `R ⊗[A] N`, where
`N` are the sections of the sheaf and `A` and `R` the functions on the quotient and on the triples
(`QuotientComplex.pullbackLocal`).
-/

noncomputable section

open CategoryTheory GluedModule MatrixFactorization

namespace OblomkovRozansky.QuotientComplex

open FreeTriple QuotientSheaf PeriodicComplex

variable {n : ℕ} (M : QuotientComplex n) {M' : QuotientComplex n} {J K : ChartSet n}
  {i : ChartIndex n}

theorem single_choose_le (J : ChartSet n) : Index.single J.2.choose ≤ J :=
  Finset.singleton_subset_iff.2 J.2.choose_spec

variable {M} in
/-- The restriction of the pullback to an intersection of charts. -/
def restrictPullback (hi : Index.single i ≤ J) : M.pullback.carrier →ₗ[functions n] M.Pullback J :=
  toLocal M.pullbackRestrict hi

instance (hi : Index.single i ≤ J) :
    IsLocalizedModule (Submonoid.powers (coverFunction J.1)) (restrictPullback (M := M) hi) :=
  M.isSystem_pullbackRestrict.isLocalizedModule_toLocal hi

/-- The sections of the pullback over an intersection of charts. -/
def pullbackLocal (J : ChartSet n) : M.pullback.Local J.1 ≃ₗ[functions n] M.Pullback J :=
  IsLocalizedModule.iso (Submonoid.powers (coverFunction J.1))
    (restrictPullback (single_choose_le J))

theorem pullbackLocal_toLocal (hi : Index.single i ≤ J) (x : M.pullback.carrier) :
    M.pullbackLocal J (M.pullback.toLocal J.1 x) = M.pullbackRestrict hi (x.1 i) :=
  (IsLocalizedModule.iso_mk_one (Submonoid.powers (coverFunction J.1))
    (restrictPullback (single_choose_le J)) x).trans (x.2 _ i J (single_choose_le J) hi)

variable {M}

/-- The isomorphism is linear over the functions on the intersection of charts. -/
theorem pullbackLocal_locus_smul (a : locusFunctions J.1) (z : M.pullback.Local J.1) :
    M.pullbackLocal J (a • z) = a • M.pullbackLocal J z :=
  map_smul ((M.pullbackLocal J).toLinearMap.extendScalarsOfIsLocalization
    (Submonoid.powers (coverFunction J.1)) (locusFunctions J.1)) a z

/-- The action of `B × T_sc` on the sections over an intersection of charts. -/
theorem pullbackLocal_localRep (h : EquivGroup Unit n 1) (z : M.pullback.Local J.1) :
    M.pullbackLocal J (M.pullback.localRep J.1 h z) = M.pullbackRep J h (M.pullbackLocal J z) := by
  induction z using LocalizedModule.induction_on with
  | h x s =>
    refine (M.pullbackLocal J).symm.injective (M.pullback.smul_translate_cancel J.1 h s ?_)
    rw [LinearEquiv.symm_apply_apply, ← localRep_smul, PeriodicComplex.smul_mk, localRep_toLocal,
      ← LinearEquiv.map_smul, ← pullbackRep_smul, ← LinearEquiv.map_smul, PeriodicComplex.smul_mk,
      LinearEquiv.eq_symm_apply, pullbackLocal_toLocal _ (single_choose_le J),
      pullbackLocal_toLocal _ (single_choose_le J), ← pullbackRestrict_pullbackRep]
    rfl

/-- The map of the sections over an intersection of charts that a map of sheaves gives. -/
theorem pullbackLocal_localHom (f : M.toQuotientSheaf ⟶ M'.toQuotientSheaf)
    {g : M.pullback.carrier →ₗ[functions n] M'.pullback.carrier}
    (hg : ∀ x i, (g x).1 i = pullbackMap f _ (x.1 i)) (z : M.pullback.Local J.1) :
    M'.pullbackLocal J (localHom J.1 g z) = pullbackMap f J (M.pullbackLocal J z) := by
  refine LinearMap.congr_fun (IsLocalizedModule.linearMap_ext
    (Submonoid.powers (coverFunction J.1)) (M.pullback.toLocal J.1)
    (restrictPullback (M := M') (single_choose_le J))
    (g := (M'.pullbackLocal J).toLinearMap ∘ₗ localHom J.1 g)
    (g' := pullbackMap f J ∘ₗ (M.pullbackLocal J).toLinearMap) (LinearMap.ext fun x => ?_)) z
  show M'.pullbackLocal J (localHom J.1 g (M.pullback.toLocal J.1 x)) =
    pullbackMap f J (M.pullbackLocal J (M.pullback.toLocal J.1 x))
  rw [IsLocalizedModule.map_apply, pullbackLocal_toLocal _ (single_choose_le J),
    pullbackLocal_toLocal _ (single_choose_le J), hg, pullbackMap_pullbackRestrict]

/-- The restriction to a smaller intersection of charts. -/
theorem pullbackLocal_restriction (h : J ≤ K) (z : M.pullback.Local J.1) :
    M.pullbackLocal K (M.pullback.restriction J.1 K.1 z) =
      M.pullbackRestrict h (M.pullbackLocal J z) := by
  let r := LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w)
    M.pullback.toLocal J.1 K.1
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (coverFunction J.1))
    (M.pullback.toLocal J.1) (j := (M.pullbackLocal K).toLinearMap ∘ₗ r)
    (k := M.pullbackRestrict h ∘ₗ (M.pullbackLocal J).toLinearMap) ?_ (LinearMap.ext fun x => ?_)) z
  · rintro ⟨_, k, rfl⟩
    exact (Module.End.isUnit_iff _).2 (M.isSystem_pullbackRestrict.bijective_smul h k)
  · show M.pullbackLocal K (r (M.pullback.toLocal J.1 x)) =
      M.pullbackRestrict h (M.pullbackLocal J (M.pullback.toLocal J.1 x))
    rw [LocalizedCech.restrict_apply _ _ h, pullbackLocal_toLocal _ (single_choose_le J),
      pullbackLocal_toLocal _ ((single_choose_le J).trans h), M.isSystem_pullbackRestrict.comp]

end OblomkovRozansky.QuotientComplex
