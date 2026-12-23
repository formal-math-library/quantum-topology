import Canon.Lemmas.OblomkovRozansky.QuotientCech
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Sections on the free flag Hilbert scheme

A section of a periodic complex on the free flag Hilbert scheme is a family of sections over the
charts which agree on the overlaps and which `B` fixes.  The homology of the complex of these
sections maps to the hypercohomology.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.globalSections P q t ε`: the sections of a degree and a parity.
* `OblomkovRozansky.PeriodicComplex.sectionHomologyFunctor n q t ε`: the homology of the sections.
* `OblomkovRozansky.PeriodicComplex.hypercohomologyFunctor n q t ε`: the hypercohomology.
* `OblomkovRozansky.PeriodicComplex.sectionsToHypercohomology n q t ε`: the natural map.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} (P : PeriodicComplex n)

/-- The sections on the free flag Hilbert scheme, of degree `q^q t^t` and parity `ε`: the families
of sections over the charts which agree on the overlaps and which `B` fixes. -/
def globalSections (q t : ℤ) (ε : ZMod 2) : Submodule ℂ (∀ w : ChartIndex n, P.Local {w}) where
  carrier := {x | (∀ v w, P.restriction {v} {v, w} (x v) = P.restriction {w} {v, w} (x w)) ∧
    ∀ w, x w ∈ P.quotientSections {w} ∧ P.localMap {w} P.sign (x w) = (-1 : ℂ) ^ ε.val • x w ∧
      ∀ s : ℂˣ × ℂˣ, P.localRep {w} ((), 1, s) (x w) =
        ((s.1 : ℂ) ^ (-q) * (s.2 : ℂ) ^ (-t)) • x w}
  add_mem' {x y} hx hy := ⟨fun v w => by
      rw [Pi.add_apply, Pi.add_apply, map_add, map_add, hx.1, hy.1],
    fun w => ⟨add_mem (hx.2 w).1 (hy.2 w).1, by
      rw [Pi.add_apply, map_add, (hx.2 w).2.1, (hy.2 w).2.1, smul_add], fun s => by
      rw [Pi.add_apply, map_add, (hx.2 w).2.2, (hy.2 w).2.2, smul_add]⟩⟩
  zero_mem' := ⟨fun v w => by simp, fun w => ⟨zero_mem _, by simp, fun s => by simp⟩⟩
  smul_mem' c x hx := ⟨fun v w => by
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, hx.1],
    fun w => ⟨Submodule.smul_mem _ c (hx.2 w).1, by
      rw [Pi.smul_apply, LinearMap.map_smul_of_tower, (hx.2 w).2.1, smul_comm], fun s => by
      rw [Pi.smul_apply, map_smul, (hx.2 w).2.2, smul_comm]⟩⟩

/-- The differential of the complex on families of sections over the charts. -/
def sectionDifferential : Module.End ℂ (∀ w : ChartIndex n, P.Local {w}) :=
  LinearMap.pi fun w => (P.localMap {w} P.differential).restrictScalars ℂ ∘ₗ LinearMap.proj w

/-- The closed sections of degree `q^q t^t` and parity `ε`. -/
def sectionCycles (q t : ℤ) (ε : ZMod 2) : Submodule ℂ (∀ w : ChartIndex n, P.Local {w}) :=
  P.globalSections q t ε ⊓ LinearMap.ker P.sectionDifferential

/-- The exact sections of degree `q^q t^t` and parity `ε`. -/
def sectionBoundaries (q t : ℤ) (ε : ZMod 2) : Submodule ℂ (∀ w : ChartIndex n, P.Local {w}) :=
  (P.globalSections q (t - 1) (ε + 1)).map P.sectionDifferential

/-- The homology of the complex of the sections on the free flag Hilbert scheme. -/
abbrev SectionHomology (q t : ℤ) (ε : ZMod 2) : Type :=
  P.sectionCycles q t ε ⧸ (P.sectionBoundaries q t ε).submoduleOf (P.sectionCycles q t ε)

variable {P} {Q R : PeriodicComplex n}

/-- The map on families of sections of a map of complexes. -/
def sectionMap (f : P ⟶ Q) : (∀ w : ChartIndex n, P.Local {w}) →ₗ[ℂ] ∀ w, Q.Local {w} :=
  LinearMap.pi fun w => (localHom {w} f.linear).restrictScalars ℂ ∘ₗ LinearMap.proj w

theorem sectionMap_apply (f : P ⟶ Q) (x : ∀ w : ChartIndex n, P.Local {w}) (w : ChartIndex n) :
    sectionMap f x w = localHom {w} f.linear (x w) :=
  rfl

theorem sectionMap_differential (f : P ⟶ Q) (x : ∀ w : ChartIndex n, P.Local {w}) :
    sectionMap f (P.sectionDifferential x) = Q.sectionDifferential (sectionMap f x) :=
  funext fun w => localHom_linear_differential f {w} (x w)

theorem sectionMap_mem (f : P ⟶ Q) {q t : ℤ} {ε : ZMod 2} {x : ∀ w : ChartIndex n, P.Local {w}}
    (hx : x ∈ P.globalSections q t ε) : sectionMap f x ∈ Q.globalSections q t ε := by
  refine ⟨fun v w => ?_, fun w => ⟨fun b => ?_, ?_, fun s => ?_⟩⟩
  · rw [sectionMap_apply, sectionMap_apply, ← localHom_restriction (by simp), hx.1,
      localHom_restriction (by simp)]
  · rw [sectionMap_apply, ← localHom_linear_localRep, (hx.2 w).1 b]
  · rw [sectionMap_apply, ← LinearMap.map_smul_of_tower, ← (hx.2 w).2.1]
    refine (localHom_comp {w} f.linear Q.sign _).symm.trans ?_
    rw [show Q.sign ∘ₗ f.linear = f.linear ∘ₗ P.sign from
      LinearMap.ext fun m => (f.map_sign m).symm]
    exact localHom_comp {w} P.sign f.linear _
  · rw [sectionMap_apply, ← localHom_linear_localRep, (hx.2 w).2.2 s, LinearMap.map_smul_of_tower]

/-- The map on the homology of the sections. -/
def sectionHomologyMap (f : P ⟶ Q) (q t : ℤ) (ε : ZMod 2) :
    P.SectionHomology q t ε →ₗ[ℂ] Q.SectionHomology q t ε :=
  Submodule.mapQ _ _
    ((sectionMap f).restrict fun x hx => ⟨sectionMap_mem f hx.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← sectionMap_differential, LinearMap.mem_ker.1 hx.2,
        map_zero]⟩)
    fun x ⟨y, hy, hyx⟩ => ⟨sectionMap f y, sectionMap_mem f hy, by
      rw [← sectionMap_differential, hyx]; rfl⟩

variable (n) in
/-- The homology of the sections on the free flag Hilbert scheme, as a functor. -/
def sectionHomologyFunctor (q t : ℤ) (ε : ZMod 2) : PeriodicComplex n ⥤ ModuleCat ℂ where
  obj P := ModuleCat.of ℂ (P.SectionHomology q t ε)
  map f := ModuleCat.ofHom (sectionHomologyMap f q t ε)
  map_id P := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun w => LinearMap.congr_fun
      (IsLocalizedModule.map_id (Submonoid.powers (coverFunction {w})) (P.toLocal {w})) _))
  map_comp f g := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun w => localHom_comp _ _ _ _))

variable (n) in
/-- The hypercohomology as a functor. -/
def hypercohomologyFunctor (q t : ℤ) (ε : ZMod 2) : PeriodicComplex n ⥤ ModuleCat ℂ where
  obj P := ModuleCat.of ℂ (P.Hypercohomology q t ε)
  map f := ModuleCat.ofHom (hypercohomologyMap f q t ε)
  map_id P := by rw [hypercohomologyMap_id]; rfl
  map_comp f g := by rw [hypercohomologyMap_comp]; rfl

/-- The hypercohomology inverts the quasi-isomorphisms on the stable locus. -/
theorem isInvertedBy_hypercohomologyFunctor (q t : ℤ) (ε : ZMod 2) :
    (stableQuasiIsos n).IsInvertedBy (hypercohomologyFunctor n q t ε) := fun _ _ _ hf =>
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_hypercohomologyMap hf q t ε)

variable (P) in
/-- A family of sections over the charts as a Čech cochain. -/
def ofSections : (∀ w : ChartIndex n, P.Local {w}) →ₗ[ℂ] ∀ J, P.Local J :=
  ∑ w, LinearMap.single ℂ P.Local {w} ∘ₗ LinearMap.proj w

theorem ofSections_singleton (x : ∀ w : ChartIndex n, P.Local {w}) (w : ChartIndex n) :
    P.ofSections x {w} = x w := by
  rw [ofSections, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single w]
  · exact Pi.single_eq_same (M := P.Local) {w} (x w)
  · intro v _ h
    exact Pi.single_eq_of_ne (fun e => h (Finset.singleton_injective e).symm) (x v)
  · exact fun h => (h (Finset.mem_univ w)).elim

theorem ofSections_of_card_ne (x : ∀ w : ChartIndex n, P.Local {w}) {J : Finset (ChartIndex n)}
    (hJ : J.card ≠ 1) : P.ofSections x J = 0 := by
  rw [ofSections, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun w _ => Pi.single_eq_of_ne
    (fun e => hJ (by rw [e, Finset.card_singleton])) (x w)

/-- A component of the differential on the quotient. -/
theorem quotientDifferential_apply (x : ∀ J, P.Local J) (J : Finset (ChartIndex n)) :
    P.quotientDifferential x J = (-1 : ℂ) ^ J.card • P.localMap J P.differential (x J) +
      ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
        P.restriction (J.erase i) J (x (J.erase i)) := by
  rw [quotientDifferential, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem restriction_ofSections (x : ∀ w : ChartIndex n, P.Local {w}) {K : Finset (ChartIndex n)}
    {u : ChartIndex n} (h : K = {u}) (J : Finset (ChartIndex n)) :
    P.restriction K J (P.ofSections x K) = P.restriction {u} J (x u) := by
  subst h
  rw [ofSections_singleton]

/-- On sections the Čech differential vanishes. -/
theorem quotientDifferential_ofSections {x : ∀ w : ChartIndex n, P.Local {w}}
    (hx : ∀ v w, P.restriction {v} {v, w} (x v) = P.restriction {w} {v, w} (x w)) :
    P.quotientDifferential (P.ofSections x) = -P.ofSections (P.sectionDifferential x) := by
  funext J
  rw [quotientDifferential_apply, Pi.neg_apply]
  by_cases h1 : J.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton, ofSections_singleton, ofSections_singleton,
      ofSections_of_card_ne x (J := ({w} : Finset (ChartIndex n)).erase w) (by simp), map_zero,
      smul_zero, add_zero, h1, pow_one, neg_one_smul]
    rfl
  rw [ofSections_of_card_ne x h1, map_zero, smul_zero, zero_add, ofSections_of_card_ne _ h1,
    neg_zero]
  by_cases h2 : J.card = 2
  · obtain ⟨v, w, hvw, rfl⟩ : ∃ v w, v < w ∧ J = {v, w} := by
      obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 h2
      exact (lt_or_gt_of_ne hvw).elim (fun h => ⟨v, w, h, rfl⟩)
        fun h => ⟨w, v, h, Finset.pair_comm _ _⟩
    have hv : (({v, w} : Finset (ChartIndex n)).filter (· < v)).card = 0 := by
      simp [Finset.filter_insert, Finset.filter_singleton, hvw.not_gt]
    have hw : (({v, w} : Finset (ChartIndex n)).filter (· < w)).card = 1 := by
      simp [Finset.filter_insert, Finset.filter_singleton, hvw]
    have ev : ({v, w} : Finset (ChartIndex n)).erase v = {w} := by
      rw [Finset.erase_insert (by simpa using hvw.ne)]
    have ew : ({v, w} : Finset (ChartIndex n)).erase w = {v} := by
      rw [Finset.pair_comm, Finset.erase_insert (by simpa using hvw.ne')]
    rw [Finset.sum_pair hvw.ne, hv, hw, restriction_ofSections x ev, restriction_ofSections x ew,
      hx, pow_zero, one_smul, pow_one, neg_one_smul, add_neg_cancel]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [ofSections_of_card_ne x fun h => h2 (by rw [← Finset.card_erase_add_one hi, h]), map_zero,
      smul_zero]

/-- Maps of complexes commute with the passage to cochains. -/
theorem ofSections_sectionMap (f : P ⟶ Q)
    (x : ∀ w : ChartIndex n, P.Local {w}) (J : Finset (ChartIndex n)) :
    Q.ofSections (sectionMap f x) J = localHom J f.linear (P.ofSections x J) := by
  by_cases hJ : J.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hJ
    rw [ofSections_singleton, ofSections_singleton, sectionMap_apply]
  · rw [ofSections_of_card_ne _ hJ, ofSections_of_card_ne _ hJ, map_zero]

theorem ofSections_mem {q t : ℤ} {ε : ZMod 2} {x : ∀ w : ChartIndex n, P.Local {w}}
    (hx : x ∈ P.globalSections q t ε) : P.ofSections x ∈ P.quotientCochains q t ε := by
  refine ⟨ofSections_of_card_ne x (by simp), fun J => ?_⟩
  by_cases hJ : J.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hJ
    obtain ⟨h1, h2, h3⟩ := hx.2 w
    rw [ofSections_singleton]
    refine ⟨h1, ?_, fun s => ?_⟩
    · rw [h2, hJ, pow_succ, pow_succ]
      simp
    · rw [h3, hJ, Nat.cast_one, sub_self, zero_sub]
  · rw [ofSections_of_card_ne x hJ]
    exact ⟨zero_mem _, by simp, fun s => by simp⟩

theorem ofSections_mem_cycles {q t : ℤ} {ε : ZMod 2} {x : ∀ w : ChartIndex n, P.Local {w}}
    (hx : x ∈ P.sectionCycles q t ε) : P.ofSections x ∈ P.quotientCycles q t ε :=
  ⟨ofSections_mem hx.1, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, quotientDifferential_ofSections hx.1.1,
      LinearMap.mem_ker.1 hx.2, map_zero, neg_zero]⟩

variable (P) in
/-- The map from the homology of the sections to the hypercohomology. -/
def ofSectionHomology (q t : ℤ) (ε : ZMod 2) :
    P.SectionHomology q t ε →ₗ[ℂ] P.QuotientHypercohomology q t ε :=
  Submodule.mapQ _ _ (P.ofSections.restrict fun _ hx => ofSections_mem_cycles hx)
    fun x ⟨y, hy, hyx⟩ => ⟨P.ofSections (-y), ofSections_mem (neg_mem hy), by
      rw [quotientDifferential_ofSections (neg_mem hy).1, map_neg, map_neg, neg_neg, hyx]
      rfl⟩

variable (n) in
/-- The natural map from the homology of the sections to the hypercohomology. -/
def sectionsToHypercohomology (q t : ℤ) (ε : ZMod 2) :
    sectionHomologyFunctor n q t ε ⟶ hypercohomologyFunctor n q t ε where
  app P := ModuleCat.ofHom (P.ofQuotientHypercohomology q t ε ∘ₗ P.ofSectionHomology q t ε)
  naturality P Q f := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun J => funext fun T => ?_))
    show Q.ofQuotient (Q.ofSections (sectionMap f x)) J T =
      cochainMap f (P.ofQuotient (P.ofSections x)) J T
    rw [cochainMap_apply, ofQuotient_apply, ofQuotient_apply, ofSections_sectionMap]
    by_cases hT : T = ∅
    · rw [hT, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hT, Pi.single_eq_of_ne hT, map_zero]

end OblomkovRozansky.PeriodicComplex
