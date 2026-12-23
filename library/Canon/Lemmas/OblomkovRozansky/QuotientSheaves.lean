import Canon.Lemmas.OblomkovRozansky.ChartWeight
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.ChartSections

/-!
# Complexes of sheaves on the free flag Hilbert scheme

The free flag Hilbert scheme is the quotient of the stable triples by the free action of `B`.  The
loci where a chart minor is nonzero give its affine charts: the regular functions on the image of
an intersection of such loci are the regular functions on the intersection that `B` fixes.  As the
intersections of the charts are affine as well, a quasi-coherent sheaf is a system of modules over
these rings, one for each nonempty set of charts, whose restriction maps are localisations.

## Main definitions

* `OblomkovRozansky.quotientFunctions J`: the regular functions on the image of an intersection of
  charts in the quotient.
* `OblomkovRozansky.QuotientSheaf n`: the quasi-coherent sheaves on the quotient.
* `OblomkovRozansky.QuotientComplex n`: the two-periodic complexes of `T_sc`-equivariant ones.
* `OblomkovRozansky.quotientQuasiIsos n`: the quasi-isomorphisms of such complexes.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-! ### The charts of the quotient -/

/-- The triples at which no chart minor of `J` vanishes. -/
abbrev LocusPoint (J : Finset (ChartIndex n)) : Type :=
  {p : FreeTriple n // evalAt p (coverFunction J) ≠ 0}

theorem coverFunction_sdiff_mul {J K : Finset (ChartIndex n)} (h : J ⊆ K) :
    coverFunction (K \ J) * coverFunction J = coverFunction K :=
  Finset.prod_sdiff h

/-- A point of an intersection of charts as a point of a larger one. -/
def LocusPoint.restrict {J K : Finset (ChartIndex n)} (h : J ⊆ K) (p : LocusPoint K) :
    LocusPoint J :=
  ⟨p.1, fun h0 => p.2 <| (congrArg (evalAt p.1) (coverFunction_sdiff_mul h)).symm.trans (by
    rw [map_mul, h0, mul_zero])⟩

instance (J : Finset (ChartIndex n)) : MulAction (EquivGroup Unit n 1) (LocusPoint J) where
  smul h p := ⟨h • p.1, by
    rw [evalAt_smul_coverFunction]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one (coverWeight_mul_inv J h)) p.2⟩
  one_smul p := Subtype.ext (one_smul _ p.1)
  mul_smul g h p := Subtype.ext (SemigroupAction.mul_smul g h p.1)

/-- The regular functions on an intersection of charts: the quotients of the regular functions on
all triples by the powers of the function that cuts it out. -/
def locusFunctions (J : Finset (ChartIndex n)) : Subalgebra ℂ (LocusPoint J → ℂ) where
  carrier := {a | ∃ (f : functions n) (k : ℕ),
    ∀ p, a p * evalAt p.1 (coverFunction J) ^ k = evalAt p.1 f}
  mul_mem' := by
    rintro a b ⟨f, k, hf⟩ ⟨g, l, hg⟩
    refine ⟨f * g, k + l, fun p => ?_⟩
    rw [map_mul, ← hf, ← hg, Pi.mul_apply, pow_add]
    ring
  add_mem' := by
    rintro a b ⟨f, k, hf⟩ ⟨g, l, hg⟩
    refine ⟨f * coverFunction J ^ l + g * coverFunction J ^ k, k + l, fun p => ?_⟩
    rw [map_add, map_mul, map_mul, ← hf, ← hg, map_pow, map_pow, Pi.add_apply, pow_add]
    ring
  algebraMap_mem' c := ⟨algebraMap ℂ _ c, 0, fun p => by
    rw [pow_zero, mul_one, AlgHom.commutes]
    rfl⟩

/-- The translate of a regular function on an intersection of charts. -/
theorem comp_smul_mem_locusFunctions {J : Finset (ChartIndex n)} {a : LocusPoint J → ℂ}
    (ha : a ∈ locusFunctions J) (h : EquivGroup Unit n 1) :
    (fun p => a (h • p)) ∈ locusFunctions J := by
  obtain ⟨f, k, hf⟩ := ha
  refine ⟨coverWeight J h⁻¹ ^ k • functionRep n h⁻¹ f, k, fun p => ?_⟩
  have e := hf (h • p)
  rw [show (h • p).1 = h • p.1 from rfl, evalAt_smul_coverFunction] at e
  rw [map_smul, evalAt_functionRep, inv_inv, ← e, smul_eq_mul, mul_pow]
  have hc := congrArg (· ^ k) (coverWeight_mul_inv J h)
  simp only [mul_pow, one_pow] at hc
  linear_combination -(a (h • p) * evalAt p.1 (coverFunction J) ^ k) * hc

/-- The restriction of a regular function to a smaller intersection of charts. -/
theorem comp_restrict_mem_locusFunctions {J K : Finset (ChartIndex n)} (h : J ⊆ K)
    {a : LocusPoint J → ℂ} (ha : a ∈ locusFunctions J) :
    (fun p : LocusPoint K => a (p.restrict h)) ∈ locusFunctions K := by
  obtain ⟨f, k, hf⟩ := ha
  refine ⟨f * coverFunction (K \ J) ^ k, k, fun p => ?_⟩
  have e := congrArg (evalAt p.1) (coverFunction_sdiff_mul h)
  have e' : _ = evalAt p.1 f := hf (p.restrict h)
  rw [map_mul] at e
  rw [map_mul, map_pow, ← e, ← e', mul_pow]
  show _ = _ * evalAt p.1 _ ^ k * _
  ring

/-- The regular functions on the image of an intersection of charts in the quotient by `B`: the
regular functions on the intersection that `B` fixes. -/
def quotientFunctions (J : Finset (ChartIndex n)) : Subalgebra ℂ (LocusPoint J → ℂ) where
  carrier := {a | a ∈ locusFunctions J ∧ ∀ (b : borelSubgroup n) p, a (borelElement b • p) = a p}
  mul_mem' {a c} ha hc := ⟨mul_mem ha.1 hc.1, fun b p => by
    rw [Pi.mul_apply, Pi.mul_apply, ha.2, hc.2]⟩
  add_mem' {a c} ha hc := ⟨add_mem ha.1 hc.1, fun b p => by
    rw [Pi.add_apply, Pi.add_apply, ha.2, hc.2]⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, fun _ _ => rfl⟩

/-- The restriction of the regular functions on the quotient to a smaller intersection of
charts. -/
def quotientRestrict {J K : Finset (ChartIndex n)} (h : J ⊆ K) :
    quotientFunctions J →ₐ[ℂ] quotientFunctions K where
  toFun a := ⟨fun p => a.1 (p.restrict h), comp_restrict_mem_locusFunctions h a.2.1,
    fun b p => a.2.2 b (p.restrict h)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- `T_sc`, the group `B^ℓ × T_sc` without a copy of `B`, in `B × T_sc`. -/
abbrev scaling : EquivGroup Unit n 0 →* EquivGroup Unit n 1 :=
  extendHom Unit n 0

theorem scaling_mul_borelElement (t : EquivGroup Unit n 0) (b : borelSubgroup n) :
    scaling t * borelElement b = borelElement b * scaling t := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [borelElement, extendHom]
  · simp [borelElement, extendHom]

/-- The action of `T_sc` on the regular functions on the quotient: `(t a) p = a (t⁻¹ p)`. -/
def quotientTranslate (J : Finset (ChartIndex n)) (t : EquivGroup Unit n 0) :
    quotientFunctions J →ₐ[ℂ] quotientFunctions J where
  toFun a := ⟨fun p => a.1 (scaling t⁻¹ • p), comp_smul_mem_locusFunctions a.2.1 _, fun b p => by
    show a.1 (scaling t⁻¹ • borelElement b • p) = a.1 (scaling t⁻¹ • p)
    rw [← SemigroupAction.mul_smul, scaling_mul_borelElement, SemigroupAction.mul_smul, a.2.2]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The function on the image of the charts in `J` whose nonvanishing cuts out those of `K`: as all
chart minors have the same character under `B`, a quotient of two products of equally many of them
is a function on the quotient. -/
def overlap (J K : Finset (ChartIndex n)) : quotientFunctions J :=
  ⟨fun p => evalAt p.1 (coverFunction K) ^ J.card / evalAt p.1 (coverFunction J) ^ K.card,
    ⟨coverFunction K ^ J.card, K.card, fun p => by
      rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ p.2)]⟩, fun b p => by
    show evalAt (borelElement b • p.1) _ ^ _ / evalAt (borelElement b • p.1) _ ^ _ =
      evalAt p.1 _ ^ _ / evalAt p.1 _ ^ _
    have hc := pow_ne_zero (J.card * K.card) (minorCharacter_ne_zero b)
    simp only [evalAt_smul_coverFunction, coverWeight, chartWeight_borelElement,
      Finset.prod_const, mul_pow, ← pow_mul]
    rw [mul_comm K.card, mul_div_mul_left _ _ hc]⟩

/-! ### Quasi-coherent sheaves -/

variable (n) in
/-- The nonempty sets of charts. -/
abbrev ChartSet : Type :=
  {J : Finset (ChartIndex n) // J.Nonempty}

/-- A quasi-coherent sheaf on the free flag Hilbert scheme, by its modules of sections on the
intersections of the affine charts. -/
structure QuotientSheaf (n : ℕ) where
  /-- The sections over an intersection of charts. -/
  sections : ChartSet n → Type
  [addCommGroup : ∀ J, AddCommGroup (sections J)]
  [complexModule : ∀ J, Module ℂ (sections J)]
  [module : ∀ J, Module (quotientFunctions J.1) (sections J)]
  [scalarTower : ∀ J, IsScalarTower ℂ (quotientFunctions J.1) (sections J)]
  /-- The restriction to a smaller intersection. -/
  restrict : ∀ {J K : ChartSet n}, J ≤ K → sections J →ₗ[ℂ] sections K
  restrict_self : ∀ {J : ChartSet n} (h : J ≤ J) m, restrict h m = m
  restrict_restrict : ∀ {J K L : ChartSet n} (h : J ≤ K) (h' : K ≤ L) m,
    restrict h' (restrict h m) = restrict (h.trans h') m
  restrict_smul : ∀ {J K : ChartSet n} (h : J ≤ K) (a : quotientFunctions J.1) m,
    restrict h (a • m) = quotientRestrict h a • restrict h m
  exists_restrict_eq : ∀ {J K : ChartSet n} (h : J ≤ K) (m : sections K),
    ∃ (k : ℕ) (l : sections J), restrict h l = quotientRestrict h (overlap J.1 K.1) ^ k • m
  exists_smul_eq_zero : ∀ {J K : ChartSet n} (h : J ≤ K) (m : sections J), restrict h m = 0 →
    ∃ k : ℕ, overlap J.1 K.1 ^ k • m = 0

namespace QuotientSheaf

instance instAddCommGroup (N : QuotientSheaf n) (J : ChartSet n) : AddCommGroup (N.sections J) :=
  N.addCommGroup J

instance instComplexModule (N : QuotientSheaf n) (J : ChartSet n) : Module ℂ (N.sections J) :=
  N.complexModule J

instance instModule (N : QuotientSheaf n) (J : ChartSet n) :
    Module (quotientFunctions J.1) (N.sections J) :=
  N.module J

instance instScalarTower (N : QuotientSheaf n) (J : ChartSet n) :
    IsScalarTower ℂ (quotientFunctions J.1) (N.sections J) :=
  N.scalarTower J

/-- A map of quasi-coherent sheaves. -/
@[ext]
structure Hom (M N : QuotientSheaf n) where
  /-- The map of sections over an intersection of charts. -/
  linear : ∀ J, M.sections J →ₗ[quotientFunctions J.1] N.sections J
  map_restrict : ∀ {J K : ChartSet n} (h : J ≤ K) m,
    linear K (M.restrict h m) = N.restrict h (linear J m)

instance : Category (QuotientSheaf n) where
  Hom := Hom
  id _ := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨fun J => g.linear J ∘ₗ f.linear J, fun h m => by
    simp [f.map_restrict, g.map_restrict]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end QuotientSheaf

/-! ### Equivariant sheaves and two-periodic complexes -/

/-- A `T_sc`-equivariant quasi-coherent sheaf on the free flag Hilbert scheme: as the charts are
stable, `T_sc`, the group `EquivGroup Unit n 0`, acts on the sections over each intersection of
charts.

See more: oblomkov-rozansky-knot-homology-sheaves p.7 -/
structure EquivariantQuotientSheaf (n : ℕ) extends QuotientSheaf n where
  /-- The action of `T_sc`. -/
  rep : ∀ J, Representation ℂ (EquivGroup Unit n 0) (sections J)
  rational : ∀ J, IsRationalRep unitFunctions (rep J)
  rep_smul : ∀ J t (a : quotientFunctions J.1) m,
    rep J t (a • m) = quotientTranslate J.1 t a • rep J t m
  restrict_rep : ∀ {J K : ChartSet n} (h : J ≤ K) t m,
    restrict h (rep J t m) = rep K t (restrict h m)

/-- A two-periodic complex of `T_sc`-equivariant quasi-coherent sheaves on the free flag Hilbert
scheme, with a differential of degree `t`.

See more: oblomkov-rozansky-knot-homology-sheaves p.7; the grading p.46
Convention: the periods and the degrees are those of `PeriodicComplex`. -/
structure QuotientComplex (n : ℕ) extends EquivariantQuotientSheaf n where
  /-- The sign of the parity. -/
  sign : toQuotientSheaf ⟶ toQuotientSheaf
  sign_sign : ∀ J m, sign.linear J (sign.linear J m) = m
  sign_rep : ∀ J t m, sign.linear J (rep J t m) = rep J t (sign.linear J m)
  /-- The differential. -/
  differential : toQuotientSheaf ⟶ toQuotientSheaf
  differential_differential : ∀ J m, differential.linear J (differential.linear J m) = 0
  sign_differential : ∀ J m,
    sign.linear J (differential.linear J m) = -differential.linear J (sign.linear J m)
  differential_rep : ∀ J t m,
    differential.linear J (rep J t m) = (t.2.2.2 : ℂ) • rep J t (differential.linear J m)

namespace QuotientComplex

/-- A map of complexes: a map of sheaves that is equivariant, even and commutes with the
differentials. -/
@[ext]
structure Hom (M N : QuotientComplex n) extends
    QuotientSheaf.Hom M.toQuotientSheaf N.toQuotientSheaf where
  map_rep : ∀ J t m, linear J (M.rep J t m) = N.rep J t (linear J m)
  map_sign : ∀ J m, linear J (M.sign.linear J m) = N.sign.linear J (linear J m)
  map_differential : ∀ J m,
    linear J (M.differential.linear J m) = N.differential.linear J (linear J m)

instance : Category (QuotientComplex n) where
  Hom := Hom
  id M := ⟨𝟙 M.toQuotientSheaf, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  comp {M N P} f g := ⟨show M.toQuotientSheaf ⟶ P.toQuotientSheaf from
      CategoryStruct.comp (Y := N.toQuotientSheaf) f.toHom g.toHom,
    fun J t m => (congrArg (g.linear J) (f.map_rep J t m)).trans (g.map_rep J t _),
    fun J m => (congrArg (g.linear J) (f.map_sign J m)).trans (g.map_sign J _),
    fun J m => (congrArg (g.linear J) (f.map_differential J m)).trans (g.map_differential J _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end QuotientComplex

/-- The quasi-isomorphisms: the maps that are bijective on the homology of the sections over each
intersection of charts. -/
def quotientQuasiIsos (n : ℕ) : MorphismProperty (QuotientComplex n) := fun M N f =>
  ∀ J, Function.Bijective (endomorphismHomologyMap (A := quotientFunctions J.1)
    (d := M.differential.linear J) (d' := N.differential.linear J) (f.linear J)
    (f.map_differential J))

end OblomkovRozansky
