import Canon.Lemmas.OblomkovRozansky.FixedPullback
import Canon.Lemmas.OblomkovRozansky.PullbackLocal
import Canon.Lemmas.OblomkovRozansky.QuotientFunctor

/-!
# Sheaves on the free flag Hilbert scheme and their pullbacks

A complex of sheaves on the free flag Hilbert scheme is what its pullback to the stable triples
gives on the quotient (`pullbackQuotientIso`).
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple QuotientSheaf

variable {n : ℕ}

namespace QuotientComplex

variable (M : QuotientComplex n) {J K : ChartSet n}

variable {M} in
theorem quotientSections_ext {x y : M.pullback.quotientSections J.1}
    (h : M.pullbackLocal J x.1 = M.pullbackLocal J y.1) : x = y :=
  Subtype.ext ((M.pullbackLocal J).injective h)

/-- A section of a sheaf as a section of the pullback that `B` fixes. -/
def fixedSection (m : M.sections J) : M.pullback.quotientSections J.1 :=
  ⟨(M.pullbackLocal J).symm (M.toPullback J m), fun b => (M.pullbackLocal J).injective <| by
    rw [pullbackLocal_localRep, LinearEquiv.apply_symm_apply,
      (M.forall_pullbackRep_eq_iff _).2 ⟨m, rfl⟩ b]⟩

theorem pullbackLocal_fixedSection (m : M.sections J) :
    M.pullbackLocal J (M.fixedSection m).1 = M.toPullback J m :=
  LinearEquiv.apply_symm_apply _ _

theorem bijective_fixedSection : Function.Bijective (M.fixedSection (J := J)) := by
  refine ⟨fun m m' h => M.injective_toPullback ?_, fun x => ?_⟩
  · rw [← pullbackLocal_fixedSection, h, pullbackLocal_fixedSection]
  · obtain ⟨m, hm⟩ := (M.forall_pullbackRep_eq_iff (M.pullbackLocal J x.1)).1 fun b => by
      rw [← pullbackLocal_localRep, x.2 b]
    exact ⟨m, quotientSections_ext ((M.pullbackLocal_fixedSection m).trans hm)⟩

/-- A complex of sheaves maps to the one that its pullback gives. -/
def toQuotientPullback : M ⟶ M.pullback.quotientComplex where
  linear J :=
    { toFun := M.fixedSection
      map_add' := fun m m' => quotientSections_ext <| by
        refine (M.pullbackLocal_fixedSection _).trans ((map_add (M.toPullback J) m m').trans ?_)
        rw [← pullbackLocal_fixedSection, ← pullbackLocal_fixedSection]
        exact (map_add (M.pullbackLocal J) _ _).symm
      map_smul' := fun a m => quotientSections_ext <| by
        refine (M.pullbackLocal_fixedSection _).trans ((map_smul (M.toPullback J) a m).trans ?_)
        rw [← pullbackLocal_fixedSection]
        exact ((pullbackLocal_locus_smul _ _).trans
          (algebraMap_smul (locusFunctions J.1) a _)).symm }
  map_restrict {J K} h m := quotientSections_ext <|
    (M.pullbackLocal_fixedSection _).trans <| Eq.symm <| (pullbackLocal_restriction h _).trans <|
      (congrArg (M.pullbackRestrict h) (M.pullbackLocal_fixedSection m)).trans <|
        congrArg (Pullback.mk · _) (map_one (locusRestrict h))
  map_rep J t m := quotientSections_ext <|
    (M.pullbackLocal_fixedSection _).trans <| Eq.symm <|
      (pullbackLocal_localRep (scaling t) _).trans <| (congrArg (M.pullbackRep J (scaling t))
        (M.pullbackLocal_fixedSection m)).trans <| by
        refine (congrArg (Pullback.mk · _) (map_one (locusTranslate J.1 (scaling t)))).trans ?_
        rw [MonoidHom.comp_apply, restrictHom_extendHom]
        rfl
  map_sign J m := quotientSections_ext <|
    (M.pullbackLocal_fixedSection _).trans <| Eq.symm <|
      (pullbackLocal_localHom M.sign (fun _ _ => rfl) _).trans <|
        congrArg (pullbackMap M.sign J) (M.pullbackLocal_fixedSection m)
  map_differential J m := quotientSections_ext <|
    (M.pullbackLocal_fixedSection _).trans <| Eq.symm <|
      (pullbackLocal_localHom M.differential (fun _ _ => rfl) _).trans <|
        congrArg (pullbackMap M.differential J) (M.pullbackLocal_fixedSection m)

/-- A map of complexes of sheaves that is bijective on all sections is an isomorphism. -/
theorem isIso_of_bijective {M N : QuotientComplex n} (f : M ⟶ N)
    (h : ∀ J, Function.Bijective (f.linear J)) : IsIso f := by
  let e := fun J => LinearEquiv.ofBijective (f.linear J) (h J)
  have he : ∀ J x, f.linear J ((e J).symm x) = x := fun J => (e J).apply_symm_apply
  let g : N ⟶ M :=
    { linear := fun J => (e J).symm
      map_restrict := fun {J K} k x => (h K).1 <| by
        rw [f.map_restrict]
        exact (he K _).trans (congrArg (N.restrict k) (he J x)).symm
      map_rep := fun J t x => (h J).1 <| by
        rw [f.map_rep]
        exact (he J _).trans (congrArg (N.rep J t) (he J x)).symm
      map_sign := fun J x => (h J).1 <| by
        rw [f.map_sign]
        exact (he J _).trans (congrArg (N.sign.linear J) (he J x)).symm
      map_differential := fun J x => (h J).1 <| by
        rw [f.map_differential]
        exact (he J _).trans (congrArg (N.differential.linear J) (he J x)).symm }
  exact ⟨g, QuotientComplex.Hom.ext (funext fun J => LinearMap.ext (e J).symm_apply_apply),
    QuotientComplex.Hom.ext (funext fun J => LinearMap.ext (he J))⟩

instance : IsIso M.toQuotientPullback :=
  isIso_of_bijective _ fun _ => M.bijective_fixedSection

end QuotientComplex

variable (n) in
/-- **A complex of sheaves on the free flag Hilbert scheme is what its pullback to the stable
triples gives on the quotient.** -/
def quotientPullbackIso : 𝟭 (QuotientComplex n) ≅ pullbackFunctor n ⋙ quotientFunctor n :=
  NatIso.ofComponents (fun M => (asIso M.toQuotientPullback : M ≅ M.pullback.quotientComplex))
    fun {M N} f => QuotientComplex.Hom.ext <| funext fun J => LinearMap.ext fun m =>
      QuotientComplex.quotientSections_ext <| (N.pullbackLocal_fixedSection _).trans <| Eq.symm <|
        (QuotientComplex.pullbackLocal_localHom (M := M) (M' := N) f.toHom
          (fun _ _ => rfl) _).trans <|
            congrArg (pullbackMap (N := M.toQuotientSheaf) (N' := N.toQuotientSheaf) f.toHom J)
              (M.pullbackLocal_fixedSection m)

end OblomkovRozansky
