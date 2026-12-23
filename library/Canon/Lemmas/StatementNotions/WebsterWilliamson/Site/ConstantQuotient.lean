import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LociExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TwistMaps

/-!
# Quotients that are locally constant functions

Let `φ : X ⟶ Y` be a morphism of Weil sheaves such that near every point the sections of `Y` are
multiples of given sections `κ`, up to sections that come from `X`. If a multiple of `κ` comes from
`X` near a point exactly for the scalars in a power of an ideal `I`, then the quotient is the sheaf
of the locally constant functions with values in the quotients by the powers of `I`.

## Main definitions

* `WebsterWilliamson.QuotientStack.localImage`: the sections that come from `X` near a point.
* `WebsterWilliamson.QuotientStack.IsLocalGenerator`: the condition on the sections `κ`.
* `WebsterWilliamson.QuotientStack.IsLocalGenerator.coefficient`: the map to the locally constant
  functions.

## Main results

* `WebsterWilliamson.QuotientStack.IsLocalGenerator.epi_coefficient` and
  `WebsterWilliamson.QuotientStack.IsLocalGenerator.exact_coefficient`: the map is the quotient.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {X Y : WeilSheaf S F R} (φ : X ⟶ Y)

theorem map_map_section {p q r : Chart S F} (f : p ⟶ q) (g : q ⟶ r) (y : Y.obj.obj (.op r)) :
    Y.obj.map f.op (Y.obj.map g.op y) = Y.obj.map (f ≫ g).op y :=
  (ConcreteCategory.congr_hom (Y.obj.map_comp g.op f.op) y).symm

/-- The sections of `Y` that come from `X` near a point. -/
def localImage (p : Chart S F) (P : PrimeSpectrum p.ring) : Submodule R (Y.obj.obj (.op p)) where
  carrier := {y | ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
    P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
      ∃ x, φ.hom.app (.op q) x = Y.obj.map f.op y}
  zero_mem' := ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, 0, (map_zero _).trans (map_zero _).symm⟩
  add_mem' := by
    rintro y y' ⟨q, f, hf, ⟨Q, hQ⟩, x, hx⟩ ⟨q', f', hf', ⟨Q', hQ'⟩, x', hx'⟩
    obtain ⟨s, g, g', T, hg, h, hT, -⟩ := hf'.exists_pullback (f := f) Q Q' (hQ.trans hQ'.symm)
    refine ⟨s, g ≫ f, hg.comp hf, ⟨T, (congrArg _ hT).trans hQ⟩,
      X.obj.map g.op x + X.obj.map g'.op x', ?_⟩
    have e {q : Chart S F} (g : s ⟶ q) (x : X.obj.obj (.op q)) :=
      ConcreteCategory.congr_hom (φ.hom.naturality g.op) x
    rw [map_add, map_add]
    refine congr_arg₂ _ ((e g x).trans ?_) ((e g' x').trans ?_)
    · exact (congrArg (Y.obj.map g.op) hx).trans (map_map_section g f y)
    · exact (congrArg (Y.obj.map g'.op) hx').trans (h ▸ map_map_section g' f' y')
  smul_mem' := by
    rintro a y ⟨q, f, hf, hP, x, hx⟩
    exact ⟨q, f, hf, hP, a • x, by rw [map_smul, map_smul, hx]⟩

variable {φ} {p q : Chart S F} {P : PrimeSpectrum p.ring} {y : Y.obj.obj (.op p)}

theorem map_mem_localImage {f : q ⟶ p} {Q : PrimeSpectrum q.ring}
    (hy : y ∈ localImage φ p (Q.comap f.algHom.toRingHom)) :
    Y.obj.map f.op y ∈ localImage φ q Q := by
  obtain ⟨r, g, hg, ⟨T, hT⟩, x, hx⟩ := hy
  obtain ⟨s, a, b, T, ha, h, hT, -⟩ := hg.exists_pullback (f := f) Q T hT.symm
  refine ⟨s, a, ha, ⟨T, hT⟩, X.obj.map b.op x, ?_⟩
  refine (ConcreteCategory.congr_hom (φ.hom.naturality b.op) x).trans ?_
  refine (congrArg (Y.obj.map b.op) hx).trans ((map_map_section b g y).trans ?_)
  rw [← h, map_map_section]

variable (φ p P) in
theorem app_mem_localImage_self (x : X.obj.obj (.op p)) :
    φ.hom.app (.op p) x ∈ localImage φ p P :=
  ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, x, (ConcreteCategory.congr_hom (Y.obj.map_id (.op p)) _).symm⟩

/-- A section comes from `X` near a point, if it does so on an étale neighbourhood. -/
theorem mem_localImage_of_map_mem {f : q ⟶ p} (hf : Chart.IsEtale f) {Q : PrimeSpectrum q.ring}
    (hy : Y.obj.map f.op y ∈ localImage φ q Q) :
    y ∈ localImage φ p (Q.comap f.algHom.toRingHom) := by
  obtain ⟨r, g, hg, ⟨T, rfl⟩, x, hx⟩ := hy
  exact ⟨r, g ≫ f, hg.comp hf, ⟨T, rfl⟩, x, hx.trans (map_map_section g f y)⟩

/-- A morphism of morphisms of sheaves maps the sections that come from the source near a point to
each other. -/
theorem app_mem_localImage {X' Y' : WeilSheaf S F R} {φ' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : φ ≫ b = a ≫ φ') (hy : y ∈ localImage φ p P) :
    b.hom.app (.op p) y ∈ localImage φ' p P := by
  obtain ⟨q, f, hf, hP, x, hx⟩ := hy
  refine ⟨q, f, hf, hP, a.hom.app (.op q) x, ?_⟩
  refine (ConcreteCategory.congr_hom (congr(($h).hom.app (.op q))) x).symm.trans ?_
  exact (congrArg (b.hom.app (.op q)) hx).trans
    (ConcreteCategory.congr_hom (b.hom.naturality f.op) y)

/-- The points near which a section comes from `X` form an open set. -/
theorem exists_isOpen_of_mem_localImage (hy : y ∈ localImage φ p P) :
    ∃ U : Set (PrimeSpectrum p.ring), IsOpen U ∧ P ∈ U ∧ ∀ Q ∈ U, y ∈ localImage φ p Q := by
  obtain ⟨q, f, hf, hP, h⟩ := hy
  exact ⟨_, hf.isOpenMap_comap.isOpen_range, hP, fun Q hQ ↦ ⟨q, f, hf, hQ, h⟩⟩

/-- The projective system of the quotients by the powers of an ideal. -/
abbrev powerQuotients (I : Ideal R) : ℕᵒᵖ ⥤ ModuleCat.{0} R :=
  localCohomology.ringModIdeals (localCohomology.idealPowersDiagram I)

/-- Given sections generate `Y` near every point, up to sections that come from `X`. Near the points
of a closed substack their order is a power of the ideal `I`. -/
structure IsLocalGenerator (φ : X ⟶ Y) (I : Ideal R) (u : Rˣ) (Z : Set (SemiInvariant S))
    (κ : ∀ p : Chart S F, Y.obj.obj (.op p)) : Prop where
  exists_sub_smul_mem (p : Chart S F) (y : Y.obj.obj (.op p)) (P : PrimeSpectrum p.ring) :
    ∃ a : R, y - a • κ p ∈ localImage φ p P
  smul_mem_iff {p : Chart S F} {P : PrimeSpectrum p.ring} (hP : P ∈ p.locus Z) (a : R) :
    a • κ p ∈ localImage φ p P ↔ a ∈ I ^ p.level
  mem_of_notMem_locus {p : Chart S F} {P : PrimeSpectrum p.ring} (hP : P ∉ p.locus Z)
    (y : Y.obj.obj (.op p)) : y ∈ localImage φ p P
  map_sub_smul_mem {p q : Chart S F} (f : q ⟶ p) (Q : PrimeSpectrum q.ring) :
    Y.obj.map f.op (κ p) - (u ^ f.power : Rˣ).1 • κ q ∈ localImage φ q Q

namespace IsLocalGenerator

variable {I : Ideal R} {u : Rˣ} {Z : Set (SemiInvariant S)} {κ : ∀ p : Chart S F, Y.obj.obj (.op p)}
  (h : IsLocalGenerator φ I u Z κ)

include h

/-- The coefficient of a section near a point. -/
def value (p : Chart S F) (y : Y.obj.obj (.op p)) (P : p.locus Z) : R ⧸ I ^ p.level :=
  Ideal.Quotient.mk _ (h.exists_sub_smul_mem p y P).choose

theorem value_eq_mk_iff {y : Y.obj.obj (.op p)} {P : p.locus Z} {b : R} :
    h.value p y P = Ideal.Quotient.mk _ b ↔ y - b • κ p ∈ localImage φ p P.1 := by
  rw [value, Ideal.Quotient.eq, ← h.smul_mem_iff P.2, sub_smul,
    ← Submodule.add_mem_iff_right _ (h.exists_sub_smul_mem p y P).choose_spec, sub_add_sub_cancel]

theorem exists_value_eq_mk (y : Y.obj.obj (.op p)) (P : p.locus Z) :
    ∃ b, h.value p y P = Ideal.Quotient.mk _ b ∧ y - b • κ p ∈ localImage φ p P.1 :=
  ⟨_, rfl, (h.exists_sub_smul_mem p y P).choose_spec⟩

theorem value_eq_zero_iff {y : Y.obj.obj (.op p)} {P : p.locus Z} :
    h.value p y P = 0 ↔ y ∈ localImage φ p P.1 := by
  rw [← map_zero (Ideal.Quotient.mk _), h.value_eq_mk_iff, zero_smul, sub_zero]

theorem isLocallyConstant_value (y : Y.obj.obj (.op p)) : IsLocallyConstant (h.value p y) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun P ↦ ?_
  obtain ⟨b, hb, hy⟩ := h.exists_value_eq_mk y P
  obtain ⟨U, hU, hP, hy⟩ := exists_isOpen_of_mem_localImage hy
  exact ⟨_, hU.preimage continuous_subtype_val, hP, fun Q hQ ↦
    (h.value_eq_mk_iff.2 (hy Q hQ)).trans hb.symm⟩

/-- The coefficients of a section as a locally constant function. -/
def valueFunction (p : Chart S F) :
    Y.obj.obj (.op p) →ₗ[R] LocallyConstant (p.locus Z) (R ⧸ I ^ p.level) where
  toFun y := ⟨h.value p y, h.isLocallyConstant_value y⟩
  map_add' y y' := LocallyConstant.ext fun P ↦ by
    obtain ⟨b, hb, hy⟩ := h.exists_value_eq_mk y P
    obtain ⟨b', hb', hy'⟩ := h.exists_value_eq_mk y' P
    change h.value p (y + y') P = h.value p y P + h.value p y' P
    rw [hb, hb', ← map_add, h.value_eq_mk_iff, add_smul, add_sub_add_comm]
    exact add_mem hy hy'
  map_smul' c y := LocallyConstant.ext fun P ↦ by
    obtain ⟨b, hb, hy⟩ := h.exists_value_eq_mk y P
    change h.value p (c • y) P = c • h.value p y P
    rw [hb, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk,
      h.value_eq_mk_iff, smul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hy

theorem value_map (f : q ⟶ p) (y : Y.obj.obj (.op p)) (Q : q.locus Z) :
    h.value q (Y.obj.map f.op y) Q =
      valueMap (powerQuotients I) (scalarAut _ u) f (h.value p y (Chart.locusMap Z f Q)) := by
  obtain ⟨b, hb, hy⟩ := h.exists_value_eq_mk y (Chart.locusMap Z f Q)
  have e : valueMap (powerQuotients I) (scalarAut _ u) f (Ideal.Quotient.mk (I ^ p.level) b) =
      Ideal.Quotient.mk (I ^ q.level) (b * (u ^ f.power : Rˣ).1) :=
    (valueMap_scalarAut (M := powerQuotients I) u f _).trans
      (congrArg (Ideal.Quotient.mk (I ^ q.level)) (mul_comm _ _))
  rw [hb, e, h.value_eq_mk_iff, mul_smul]
  convert add_mem (map_mem_localImage (f := f) (Q := Q.1) hy)
    (Submodule.smul_mem _ b (h.map_sub_smul_mem f Q.1)) using 1
  rw [map_sub, map_smul, smul_sub, sub_add_sub_cancel]

/-- The coefficients as a morphism of sheaves. -/
def coefficient : Y ⟶ locallyConstantSheaf F (powerQuotients I) (scalarAut _ u) Z :=
  ⟨{ app p := ModuleCat.ofHom (h.valueFunction p.unop)
     naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun y ↦
      LocallyConstant.ext fun Q ↦ h.value_map f.unop y Q }⟩

theorem comp_coefficient : φ ≫ h.coefficient = 0 := by
  ext p x
  exact LocallyConstant.ext fun P ↦
    h.value_eq_zero_iff.2 (app_mem_localImage_self φ p.unop P.1 x)

theorem epi_coefficient : Epi h.coefficient := by
  refine (ShortComplex.exact_iff_epi (.mk h.coefficient (0 : _ ⟶ X) Limits.comp_zero) rfl).1
    (exact_of_exists_isEtale _ fun p
      (x : LocallyConstant (p.locus Z) ((powerQuotients I).obj (.op p.level))) _ P ↦ ?_)
  obtain ⟨m, hm⟩ : ∃ m, ∀ hP : P ∈ p.locus Z, x ⟨P, hP⟩ = m := by
    by_cases hP : P ∈ p.locus Z
    · exact ⟨x ⟨P, hP⟩, fun _ ↦ rfl⟩
    · exact ⟨0, fun h ↦ (hP h).elim⟩
  obtain ⟨q, f, hf, hP, e⟩ := exists_map_eq_const (powerQuotients I) (scalarAut _ u) x hm
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I ^ q.level) (valueMap _ _ f m)
  exact ⟨q, f, hf, hP, b • κ q, (LocallyConstant.ext fun Q ↦
    (h.value_eq_mk_iff.2 (by rw [sub_self]; exact zero_mem _)).trans hb).trans e.symm⟩

/-- The sections with coefficient zero come from `X`. -/
theorem exact_coefficient : (ShortComplex.mk _ _ h.comp_coefficient).Exact := by
  refine exact_of_exists_isEtale _ fun p y hy P ↦ ?_
  by_cases hP : P ∈ p.locus Z
  · exact h.value_eq_zero_iff.1 (DFunLike.congr_fun
      (F := LocallyConstant (p.locus Z) (R ⧸ I ^ p.level)) hy ⟨P, hP⟩)
  · exact h.mem_of_notMem_locus hP y

/-- The coefficients are compatible with maps that respect the generators near every point. -/
theorem coefficient_comp {X' Y' : WeilSheaf S F R} {φ' : X' ⟶ Y'} {Z' : Set (SemiInvariant S)}
    {κ' : ∀ p : Chart S F, Y'.obj.obj (.op p)} (h' : IsLocalGenerator φ' I u Z' κ') (hZ : Z ⊆ Z')
    {a : X ⟶ X'} {b : Y ⟶ Y'} (hab : φ ≫ b = a ≫ φ')
    (hκ : ∀ p P, b.hom.app (.op p) (κ p) - κ' p ∈ localImage φ' p P) :
    h.coefficient ≫ locallyConstantRestriction F (powerQuotients I) (scalarAut _ u) hZ =
      b ≫ h'.coefficient := by
  ext p y
  refine LocallyConstant.ext fun (P : p.unop.locus Z') ↦ ?_
  obtain ⟨r, hr, hy⟩ := h.exists_value_eq_mk y (⟨P.1, fun c hc ↦ P.2 c (hZ hc)⟩ : p.unop.locus Z)
  refine hr.trans (h'.value_eq_mk_iff.2 ?_).symm
  convert add_mem (app_mem_localImage hab hy) (Submodule.smul_mem _ r (hκ p.unop P.1)) using 1
  rw [smul_sub, map_sub, map_smul, sub_add_sub_cancel]
  rfl

end IsLocalGenerator

end WebsterWilliamson.QuotientStack
