import Canon.Lemmas.OblomkovRozansky.CechSections
import Canon.Lemmas.OblomkovRozansky.ChartTorsor
import Canon.Lemmas.OblomkovRozansky.QuotientCech

/-!
# From equivariant modules to sheaves on the free flag Hilbert scheme

The sections over the image of an intersection of charts that an equivariant module gives on the
quotient by `B` are the sections over the intersection that `B` fixes.  This is a functor from the
two-periodic complexes of `B × T_sc`-equivariant modules to the two-periodic complexes of
`T_sc`-equivariant quasi-coherent sheaves on the free flag Hilbert scheme.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {J K : Finset (ChartIndex n)}

/-- `B` fixes the functions on the quotient. -/
theorem locusTranslate_borelElement (b : borelSubgroup n) (a : quotientFunctions J) :
    locusTranslate J (borelElement b) (algebraMap (quotientFunctions J) (locusFunctions J) a) =
      algebraMap (quotientFunctions J) (locusFunctions J) a :=
  Subtype.ext <| funext fun p => by
    show a.1 ((borelElement b)⁻¹ • p) = a.1 p
    rw [← map_inv, a.2.2]

namespace PeriodicComplex

variable {P Q : PeriodicComplex n}

/-! ### Restriction and the functions on the charts -/

/-- Restriction is semilinear over the functions on the larger intersection. -/
theorem restriction_locus_smul (h : J ⊆ K) (a : locusFunctions J) (x : P.Local J) :
    P.restriction J K (a • x) = locusRestrict h a • P.restriction J K x := by
  obtain ⟨⟨f, s⟩, hf⟩ := IsLocalization.surj (Submonoid.powers (coverFunction J)) a
  refine smul_translate_cancel_of_subset h 1 s ?_
  let r := LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal J K
  rw [map_one, Module.End.one_apply]
  calc (s : functions n) • r (a • x) = r (f • x) := by
        rw [← LinearMap.map_smul, ← algebraMap_smul (locusFunctions J) (s : functions n) (a • x),
          smul_smul, mul_comm, hf, algebraMap_smul]
    _ = locusRestrict h (a * algebraMap _ _ (s : functions n)) • r x := by
        rw [hf, LinearMap.map_smul, ← algebraMap_smul (locusFunctions K) f]
        rfl
    _ = (s : functions n) • locusRestrict h a • r x := by
        rw [map_mul, mul_comm, mul_smul, ← algebraMap_smul (locusFunctions K) (s : functions n)]
        rfl

/-- A localised map is linear over the functions on the intersection of charts. -/
theorem localHom_locus_smul (f : P.carrier →ₗ[functions n] Q.carrier) (a : locusFunctions J)
    (x : P.Local J) : localHom J f (a • x) = a • localHom J f x :=
  map_smul ((localHom J f).extendScalarsOfIsLocalization (Submonoid.powers (coverFunction J))
    (locusFunctions J)) a x

/-- The function that cuts out a smaller intersection of charts on the quotient, times a
denominator. -/
theorem pow_smul_overlap_smul (k : ℕ) (x : P.Local J) :
    coverFunction J ^ (K.card * k) •
        algebraMap (quotientFunctions J) (locusFunctions J) (overlap J K) ^ k • x =
      coverFunction K ^ (J.card * k) • x := by
  rw [← algebraMap_smul (locusFunctions J) (coverFunction K ^ _), pow_mul, pow_mul, map_pow,
    ← coverFunction_smul_overlap, ← smul_assoc, smul_pow]

/-- A section over a smaller intersection of charts extends after multiplication with a power of
the function that cuts it out. -/
theorem exists_restriction_eq (h : J ⊆ K) (hJ : J.Nonempty) (y : P.Local K) :
    ∃ (k : ℕ) (x : P.Local J), P.restriction J K x =
      locusRestrict h (algebraMap _ (locusFunctions J) (overlap J K)) ^ k • y := by
  obtain ⟨⟨m, s⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers (coverFunction K)) (P.toLocal K) y
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  have hm' : coverFunction K ^ k • y = P.toLocal K m := by rw [hk]; exact hm
  obtain ⟨x, hx⟩ := P.exists_smul_translate_eq J 1 ⟨_, K.card * k, rfl⟩
    (coverFunction K ^ (J.card * k - k) • P.toLocal J m)
  rw [map_one, Module.End.one_apply] at hx
  let r := LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal J K
  refine ⟨k, x, smul_translate_cancel_of_subset h 1 ⟨_, K.card * k, rfl⟩ ?_⟩
  rw [map_one, Module.End.one_apply]
  calc coverFunction J ^ (K.card * k) • r x =
        coverFunction K ^ (J.card * k - k) • P.toLocal K m := by
        rw [← map_smul, hx, map_smul]
        exact congrArg _ (LocalizedCech.restrict_apply _ _ h m)
    _ = coverFunction K ^ (J.card * k) • y := by
        rw [← hm', smul_smul, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hJ.card_pos)]
    _ = _ := by
        rw [← algebraMap_smul (locusFunctions K) (coverFunction K ^ _),
          ← algebraMap_smul (locusFunctions K) (coverFunction J ^ _), smul_smul]
        have e := congrArg (fun a => locusRestrict h a ^ k)
          (coverFunction_smul_overlap (J := J) (K := K))
        simp only [Algebra.smul_def, map_mul, mul_pow, ← map_pow, ← pow_mul] at e
        rw [← map_pow]
        exact congrArg (· • y) e.symm

/-- A section that vanishes on a smaller intersection of charts is killed by a power of the
function that cuts it out. -/
theorem exists_overlap_smul_eq_zero (h : J ⊆ K) (hJ : J.Nonempty) {x : P.Local J}
    (hx : P.restriction J K x = 0) :
    ∃ k : ℕ, algebraMap _ (locusFunctions J) (overlap J K) ^ k • x = 0 := by
  obtain ⟨⟨m, s⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers (coverFunction J)) (P.toLocal J) x
  have h0 : P.toLocal K m = 0 := by
    rw [← LocalizedCech.restrict_apply (fun w : ChartIndex n => chartFunction w) P.toLocal h m,
      ← hm, Submonoid.smul_def, map_smul]
    exact (congrArg _ hx).trans (smul_zero _)
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (coverFunction K)) (P.toLocal K)).1 h0
  have h1 : coverFunction K ^ k • x = 0 := by
    refine P.smul_translate_cancel J 1 s ?_
    have hk' : coverFunction K ^ k • m = 0 := hk
    have hm' : (s : functions n) • x = P.toLocal J m := hm
    rw [map_one, Module.End.one_apply, smul_comm, hm', ← map_smul, hk', map_zero, smul_zero]
  refine ⟨k, P.smul_translate_cancel J 1 ⟨_, K.card * k, rfl⟩ ?_⟩
  simp only [map_one, Module.End.one_apply, smul_zero]
  rw [pow_smul_overlap_smul, ← Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hJ.card_pos), pow_add,
    mul_smul, h1, smul_zero]

/-- A section that `B` fixes on a smaller intersection of charts is the restriction of one that it
fixes, if it is a restriction at all. -/
theorem exists_fixed_restriction_eq (h : J ⊆ K) (hJ : J.Nonempty) {x : P.Local J}
    (hx : P.restriction J K x ∈ P.quotientSections K) :
    ∃ z ∈ P.quotientSections J, P.restriction J K z = P.restriction J K x := by
  obtain ⟨j, hj⟩ := hJ
  let _ : Module (locusFunctions J) (P.Local K) := Module.compHom _ (locusRestrict h).toRingHom
  have hs (a : locusFunctions J) (y : P.Local K) : a • y = locusRestrict h a • y := rfl
  have : IsScalarTower ℂ (locusFunctions J) (P.Local K) := ⟨fun c a y => by
    rw [hs, hs, map_smul, smul_assoc]⟩
  let φ : P.Local J →ₗ[locusFunctions J] P.Local K :=
    { P.restriction J K with map_smul' := restriction_locus_smul h }
  have hρ := isSemilinear_borel (P.isRationalRep_localRep J) fun g a m => localRep_locus_smul g a m
  have hρ' : FreeDescent.IsSemilinear (borelRing n) ((locusRep J).comp borelElement)
      ((P.localRep K).comp borelElement) :=
    isSemilinear_borel (P.isRationalRep_localRep K) fun g a m => localRep_locus_smul g _ m
  refine ⟨FreeDescent.retract (borelPoint hj) hρ x,
    fun b => FreeDescent.rep_retract (isEquivariantPoint_borelPoint hj) hρ b x, ?_⟩
  exact (FreeDescent.map_retract hρ hρ' φ (fun g m => restriction_localRep h _ m) x).trans
    (FreeDescent.retract_of_fixed hρ' hx)

/-! ### The sheaf on the quotient -/

variable (P J)

instance : SMul (quotientFunctions J) (P.quotientSections J) where
  smul a x := ⟨algebraMap (quotientFunctions J) (locusFunctions J) a • x.1, fun b => by
    rw [localRep_locus_smul, x.2 b, locusTranslate_borelElement]⟩

variable {P J} in
theorem coe_quotient_smul (a : quotientFunctions J) (x : P.quotientSections J) :
    (a • x).1 = algebraMap (quotientFunctions J) (locusFunctions J) a • x.1 :=
  rfl

instance : Module (quotientFunctions J) (P.quotientSections J) where
  one_smul x := Subtype.ext <| by rw [coe_quotient_smul, map_one, one_smul]
  mul_smul a c x := Subtype.ext <| by
    rw [coe_quotient_smul, coe_quotient_smul, coe_quotient_smul, map_mul]
    exact mul_smul (algebraMap _ (locusFunctions J) a) _ x.1
  smul_zero a := Subtype.ext <| by rw [coe_quotient_smul, ZeroMemClass.coe_zero, smul_zero]
  smul_add a x y := Subtype.ext <| by
    simp only [coe_quotient_smul, Submodule.coe_add, smul_add]
  add_smul a c x := Subtype.ext <| by
    simp only [coe_quotient_smul, map_add, Submodule.coe_add, add_smul]
  zero_smul x := Subtype.ext <| by rw [coe_quotient_smul, map_zero, zero_smul]; rfl

/-- The quasi-coherent sheaf on the free flag Hilbert scheme that an equivariant module gives. -/
def quotientSheaf : QuotientSheaf n where
  sections J := P.quotientSections J.1
  scalarTower J := ⟨fun c a x => Subtype.ext <| by
    rw [coe_quotient_smul, Submodule.coe_smul, coe_quotient_smul, ← smul_assoc]
    rfl⟩
  restrict {J K} h := (P.restriction J.1 K.1).restrict fun x hx b => by
    rw [← restriction_localRep h, hx b]
  restrict_self h m := Subtype.ext (restrict_self m.1)
  restrict_restrict h h' m := Subtype.ext (LocalizedCech.restrict_restrict _ _ h h' m.1)
  restrict_smul h a m := Subtype.ext (restriction_locus_smul h _ m.1)
  exists_restrict_eq {J K} h m := by
    obtain ⟨k, x, hx⟩ := exists_restriction_eq h J.2 m.1
    have hk : P.restriction J.1 K.1 x =
        (quotientRestrict h (overlap J.1 K.1) ^ k • m : P.quotientSections K.1).1 := by
      rw [hx, coe_quotient_smul, map_pow]
      rfl
    obtain ⟨z, hz, e⟩ := exists_fixed_restriction_eq h J.2 (hk ▸ Subtype.mem _)
    exact ⟨k, ⟨z, hz⟩, Subtype.ext (e.trans hk)⟩
  exists_smul_eq_zero {J K} h m hm := by
    obtain ⟨k, hk⟩ := exists_overlap_smul_eq_zero (x := m.1) h J.2 (congrArg Subtype.val hm)
    exact ⟨k, Subtype.ext (by rw [coe_quotient_smul, map_pow, hk]; rfl)⟩

variable {P J}

/-- The map of sheaves on the quotient that a map of modules gives which commutes with `B`. -/
def quotientMap (f : P.carrier →ₗ[functions n] Q.carrier)
    (hf : ∀ (b : borelSubgroup n) m, f (P.rep (borelElement b) m) = Q.rep (borelElement b) (f m)) :
    P.quotientSheaf ⟶ Q.quotientSheaf where
  linear J :=
    { toFun := fun x => ⟨localHom J.1 f x.1, fun b => by
        rw [← one_smul ℂ (Q.localRep J.1 (borelElement b) _),
          ← localHom_localRep f fun m => (hf b m).trans (one_smul ℂ _).symm, x.2 b]⟩
      map_add' := fun x y => Subtype.ext (map_add (localHom J.1 f) x.1 y.1)
      map_smul' := fun a x => Subtype.ext (localHom_locus_smul f _ x.1) }
  map_restrict h x := Subtype.ext (localHom_restriction h f x.1)

variable (P)

/-- The two-periodic complex of `T_sc`-equivariant quasi-coherent sheaves on the free flag Hilbert
scheme that a two-periodic complex of equivariant modules gives. -/
def quotientComplex : QuotientComplex n where
  toQuotientSheaf := P.quotientSheaf
  rep J := restrictAction ((P.localRep J.1).comp scaling) (P.quotientSections J.1)
    fun t x hx b => by
      show P.localRep J.1 (borelElement b) (P.localRep J.1 (scaling t) x) =
        P.localRep J.1 (scaling t) x
      rw [← Module.End.mul_apply, ← map_mul, ← scaling_mul_borelElement, map_mul,
        Module.End.mul_apply, hx b]
  rational J x := codRestrict_mem_regularMaps
    (comp_mem_regularMaps scaling (fun _ => mem_equivGroupRing_comp_extendHom 0)
      (P.isRationalRep_localRep J.1 x.1)) _
  rep_smul J t a x := Subtype.ext <| by
    refine (localRep_locus_smul _ _ x.1).trans ?_
    rw [locusTranslate_quotient, restrictHom_extendHom]
    rfl
  restrict_rep h t x := Subtype.ext (restriction_localRep h _ x.1)
  sign := quotientMap P.sign fun b => P.sign_rep _
  sign_sign J x := Subtype.ext <| (localHom_comp J.1 P.sign P.sign x.1).symm.trans <| by
    rw [show P.sign ∘ₗ P.sign = LinearMap.id from LinearMap.ext P.sign_sign]
    exact LinearMap.congr_fun (IsLocalizedModule.map_id _ _) x.1
  sign_rep J t x := Subtype.ext <| (localHom_localRep P.sign (c := 1)
    (fun m => (P.sign_rep _ m).trans (one_smul ℂ _).symm) x.1).trans (one_smul ℂ _)
  differential := quotientMap P.differential fun b m =>
    (P.differential_rep _ m).trans (one_smul ℂ _)
  differential_differential J x := Subtype.ext <|
    (localHom_comp J.1 P.differential P.differential x.1).symm.trans <| by
      rw [show P.differential ∘ₗ P.differential = 0 from LinearMap.ext P.differential_differential]
      exact LinearMap.congr_fun (map_zero (IsLocalizedModule.map _ _ _)) x.1
  sign_differential J x := Subtype.ext <|
    (localHom_comp J.1 P.differential P.sign x.1).symm.trans <| by
      rw [show P.sign ∘ₗ P.differential = -(P.differential ∘ₗ P.sign) from
        LinearMap.ext P.sign_differential]
      exact (LinearMap.congr_fun (map_neg (IsLocalizedModule.map _ _ _) _) x.1).trans
        (congrArg Neg.neg (localHom_comp J.1 P.sign P.differential x.1))
  differential_rep J t x := Subtype.ext <|
    localHom_localRep P.differential (P.differential_rep (scaling t)) x.1

end PeriodicComplex

/-- The functor from the two-periodic complexes of `B × T_sc`-equivariant modules to the
two-periodic complexes of `T_sc`-equivariant quasi-coherent sheaves on the free flag Hilbert scheme:
the sections that `B` fixes. -/
def quotientFunctor (n : ℕ) : PeriodicComplex n ⥤ QuotientComplex n where
  obj P := P.quotientComplex
  map {P Q} f :=
    { toHom := PeriodicComplex.quotientMap f.linear fun _ => f.map_rep _
      map_rep := fun J t x => Subtype.ext (PeriodicComplex.localHom_linear_localRep f J.1 _ x.1)
      map_sign := fun J x => Subtype.ext <| by
        refine (PeriodicComplex.localHom_comp J.1 P.sign f.linear x.1).symm.trans ?_
        rw [show f.linear ∘ₗ P.sign = Q.sign ∘ₗ f.linear from LinearMap.ext f.map_sign]
        exact PeriodicComplex.localHom_comp J.1 f.linear Q.sign x.1
      map_differential := fun J x =>
        Subtype.ext (PeriodicComplex.localHom_linear_differential f J.1 x.1) }
  map_id P := QuotientComplex.Hom.ext <| funext fun J => LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (IsLocalizedModule.map_id _ _) x.1)
  map_comp f g := QuotientComplex.Hom.ext <| funext fun J => LinearMap.ext fun x =>
    Subtype.ext (PeriodicComplex.localHom_comp J.1 f.linear g.linear x.1)

end OblomkovRozansky
