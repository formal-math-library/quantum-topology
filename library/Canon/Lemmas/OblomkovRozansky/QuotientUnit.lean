import Canon.Lemmas.OblomkovRozansky.PullbackLocal
import Canon.Lemmas.OblomkovRozansky.QuotientQuasiIso

/-!
# An equivariant module and the pullback of its sheaf on the quotient

An equivariant module maps to the pullback of the sheaf that it gives on the free flag Hilbert
scheme, and the map is an isomorphism on every intersection of charts.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple QuotientSheaf

variable {n : ℕ} {J K : ChartSet n}

namespace PeriodicComplex

variable (P : PeriodicComplex n) {Q : PeriodicComplex n}

/-- A section on the quotient as a section over an intersection of charts. -/
def sectionVal (J : ChartSet n) :
    P.quotientComplex.sections J →ₗ[quotientFunctions J.1] P.Local J.1 :=
  P.quotientIncl J.1

theorem sectionVal_restrict (h : J ≤ K) (m : P.quotientComplex.sections J) :
    P.sectionVal K (P.quotientComplex.restrict h m) = P.restriction J.1 K.1 (P.sectionVal J m) :=
  rfl

theorem localRep_sectionVal (h : EquivGroup Unit n 1) (m : P.quotientComplex.sections J) :
    P.localRep J.1 h (P.sectionVal J m) =
      P.sectionVal J (P.quotientComplex.rep J (toScaling h) m) := by
  have hm : P.localRep J.1 (borelElement (h.2.1 0)) (P.sectionVal J m) = P.sectionVal J m :=
    Subtype.prop (p := (· ∈ P.quotientSections J.1)) m _
  conv_lhs => rw [← scaling_toScaling_mul h, map_mul, Module.End.mul_apply, hm]
  rfl

/-- The pullback of the sheaf on the quotient has the sections of the module over an intersection
of charts. -/
def pullbackEquiv (J : ChartSet n) :
    P.quotientComplex.Pullback J ≃ₗ[locusFunctions J.1] P.Local J.1 :=
  (P.isBaseChange_quotientIncl J.2).equiv

theorem pullbackEquiv_mk (a : locusFunctions J.1) (m : P.quotientComplex.sections J) :
    P.pullbackEquiv J (.mk a m) = a • P.sectionVal J m :=
  (P.isBaseChange_quotientIncl J.2).equiv_tmul a m

theorem pullbackEquiv_restrict (h : J ≤ K) (z : P.quotientComplex.Pullback J) :
    P.pullbackEquiv K (P.quotientComplex.pullbackRestrict h z) =
      P.restriction J.1 K.1 (P.pullbackEquiv J z) := by
  induction z using Pullback.induction with
  | zero => simp only [map_zero]
  | mk a m =>
    rw [pullbackRestrict_mk, pullbackEquiv_mk, pullbackEquiv_mk, restriction_locus_smul h,
      sectionVal_restrict]
  | add z z' hz hz' => simp only [map_add, hz, hz']

theorem pullbackEquiv_rep (h : EquivGroup Unit n 1) (z : P.quotientComplex.Pullback J) :
    P.pullbackEquiv J (P.quotientComplex.pullbackRep J h z) =
      P.localRep J.1 h (P.pullbackEquiv J z) := by
  induction z using Pullback.induction with
  | zero => simp only [map_zero]
  | mk a m =>
    rw [QuotientComplex.pullbackRep_mk, pullbackEquiv_mk, pullbackEquiv_mk, localRep_locus_smul,
      localRep_sectionVal]
  | add z z' hz hz' => simp only [map_add, hz, hz']

variable {P} in
theorem pullbackEquiv_map
    {f : P.quotientComplex.toQuotientSheaf ⟶ Q.quotientComplex.toQuotientSheaf}
    {g : P.carrier →ₗ[functions n] Q.carrier}
    (hfg : ∀ m, Q.sectionVal J (f.linear J m) = localHom J.1 g (P.sectionVal J m))
    (z : P.quotientComplex.Pullback J) :
    Q.pullbackEquiv J (pullbackMap f J z) = localHom J.1 g (P.pullbackEquiv J z) := by
  induction z using Pullback.induction with
  | zero => simp only [map_zero]
  | mk a m => rw [pullbackMap_mk, pullbackEquiv_mk, pullbackEquiv_mk, localHom_locus_smul, hfg]
  | add z z' hz hz' => simp only [map_add, hz, hz']

variable (J) in
/-- The section of the pullback over an intersection of charts that an element of the module
gives. -/
def unitAt : P.carrier →ₗ[functions n] P.quotientComplex.Pullback J :=
  ((P.pullbackEquiv J).symm.restrictScalars (functions n)).toLinearMap ∘ₗ P.toLocal J.1

theorem pullbackEquiv_unitAt (m : P.carrier) : P.pullbackEquiv J (P.unitAt J m) = P.toLocal J.1 m :=
  LinearEquiv.apply_symm_apply (P.pullbackEquiv J) _

theorem pullbackRestrict_unitAt (h : J ≤ K) (m : P.carrier) :
    P.quotientComplex.pullbackRestrict h (P.unitAt J m) = P.unitAt K m :=
  (P.pullbackEquiv K).injective <| by
    rw [pullbackEquiv_restrict, pullbackEquiv_unitAt, pullbackEquiv_unitAt]
    exact LocalizedCech.restrict_apply (fun w : ChartIndex n => chartFunction w) P.toLocal h m

/-- The sections of the pullback that an element of the module gives. -/
def unitLinear : P.carrier →ₗ[functions n] P.quotientComplex.PullbackSections :=
  (LinearMap.pi fun i => P.unitAt (GluedModule.Index.single i)).codRestrict _ fun m _ _ _ hi hj =>
    (P.pullbackRestrict_unitAt hi m).trans (P.pullbackRestrict_unitAt hj m).symm

theorem unitAt_rep (h : EquivGroup Unit n 1) (m : P.carrier) :
    P.unitAt J (P.rep h m) = P.quotientComplex.pullbackRep J h (P.unitAt J m) :=
  (P.pullbackEquiv J).injective <| by
    rw [pullbackEquiv_unitAt, pullbackEquiv_rep, pullbackEquiv_unitAt, localRep_toLocal]

variable {P} in
theorem unitAt_map {f : P.quotientComplex.toQuotientSheaf ⟶ Q.quotientComplex.toQuotientSheaf}
    {g : P.carrier →ₗ[functions n] Q.carrier}
    (hfg : ∀ m, Q.sectionVal J (f.linear J m) = localHom J.1 g (P.sectionVal J m)) (m : P.carrier) :
    Q.unitAt J (g m) = pullbackMap f J (P.unitAt J m) :=
  (Q.pullbackEquiv J).injective <| by
    rw [pullbackEquiv_unitAt, pullbackEquiv_map hfg, pullbackEquiv_unitAt]
    exact (IsLocalizedModule.map_apply (Submonoid.powers (coverFunction J.1)) (P.toLocal J.1)
      (Q.toLocal J.1) g m).symm

/-- The map from an equivariant module to the pullback of the sheaf that it gives on the
quotient. -/
def unit : P ⟶ P.quotientComplex.pullback where
  linear := P.unitLinear
  map_rep h m := Subtype.ext (funext fun _ => P.unitAt_rep h m)
  map_sign m := Subtype.ext (funext fun _ => unitAt_map (fun _ => rfl) m)
  map_differential m := Subtype.ext (funext fun _ => unitAt_map (fun _ => rfl) m)

/-- On an intersection of charts the map is an isomorphism. -/
theorem pullbackLocal_unit (x : P.Local J.1) :
    P.quotientComplex.pullbackLocal J (localHom J.1 P.unit.linear x) =
      (P.pullbackEquiv J).symm x := by
  refine LinearMap.congr_fun (IsLocalizedModule.linearMap_ext
    (Submonoid.powers (coverFunction J.1)) (P.toLocal J.1)
    (QuotientComplex.restrictPullback (M := P.quotientComplex) (QuotientComplex.single_choose_le J))
    (g := (P.quotientComplex.pullbackLocal J).toLinearMap ∘ₗ localHom J.1 P.unit.linear)
    (g' := ((P.pullbackEquiv J).symm.restrictScalars (functions n)).toLinearMap)
    (LinearMap.ext fun m => ?_)) x
  show P.quotientComplex.pullbackLocal J (localHom J.1 P.unit.linear (P.toLocal J.1 m)) =
    P.unitAt J m
  rw [IsLocalizedModule.map_apply,
    QuotientComplex.pullbackLocal_toLocal _ (QuotientComplex.single_choose_le J)]
  exact P.pullbackRestrict_unitAt _ m

theorem bijective_localHom_unit : Function.Bijective (localHom J.1 P.unit.linear) := by
  refine (Function.Bijective.of_comp_iff' (P.quotientComplex.pullbackLocal J).bijective _).1 ?_
  convert (P.pullbackEquiv J).symm.bijective using 1
  exact funext P.pullbackLocal_unit

/-- The map is a quasi-isomorphism on the stable locus. -/
theorem stableQuasiIsos_unit : stableQuasiIsos n P.unit := by
  refine (stableQuasiIsos_iff_localHom _).2 fun J hJ => ?_
  have hb := P.bijective_localHom_unit (J := ⟨J, hJ⟩)
  have hd := localHom_linear_differential P.unit J
  refine (bijective_endomorphismHomologyMap_iff _ _).2 ⟨fun x z _ hz => ?_, fun y hy => ?_⟩
  · obtain ⟨w, rfl⟩ := hb.2 z
    exact ⟨w, hb.1 ((hd w).trans hz.symm)⟩
  · obtain ⟨x, rfl⟩ := hb.2 y
    refine ⟨x, 0, hb.1 ((hd x).trans (hy.trans (map_zero _).symm)), ?_⟩
    rw [map_zero, add_zero]

end PeriodicComplex

variable (n) in
/-- The maps from equivariant modules to the pullbacks of their sheaves on the quotient are
natural. -/
def pullbackUnit : 𝟭 (PeriodicComplex n) ⟶ quotientFunctor n ⋙ pullbackFunctor n where
  app P := P.unit
  naturality _ _ f := PeriodicComplex.Hom.ext (LinearMap.ext fun m => Subtype.ext (funext fun _ =>
    PeriodicComplex.unitAt_map (f := ((quotientFunctor n).map f).toHom) (fun _ => rfl) m))

end OblomkovRozansky
