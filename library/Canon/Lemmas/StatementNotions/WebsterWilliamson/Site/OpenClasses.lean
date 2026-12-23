import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.Line
import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.LocalClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AwayChart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SingleCover
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionAcyclic

/-!
# Torsion classes on an open substack

Let the semi-invariant function `c` be a smooth coordinate of the closed substack of the functions
in `Z`. Near every point of a chart, the torsion cocycles on the open part of the chart where `c` is
invertible extend to the chart in degree zero, and are coboundaries in the degrees after the first
one.

## Main definitions

* `WebsterWilliamson.QuotientStack.openSections`: the sections of a sheaf on the open parts.
* `WebsterWilliamson.QuotientStack.openCycles`: the torsion cocycles of degree zero as sections on
  the open parts.

## Main results

* `WebsterWilliamson.QuotientStack.exact_openCycles` and
  `WebsterWilliamson.QuotientStack.exact_openSections`: the classes in degree zero and in the
  degrees after the first one.
-/

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (c : SemiInvariant S) (Z : Set (SemiInvariant S))

namespace Chart

variable {p q : Chart S F}

/-- The map of the open parts of an étale chart is étale. -/
theorem IsEtale.mapAway {f : q ⟶ p} (hf : IsEtale f) : IsEtale (Chart.mapAway c f) :=
  (p.isEtale_awayMap c).of_comp
    (awayFunctor_map_comp c f ▸ (q.isEtale_awayMap c).comp hf)

variable {Z} in
/-- An étale algebra over a closed subscheme of a chart maps to the functions on the closed
subscheme of an étale chart. -/
theorem exists_isEtale_locusRing {P : PrimeSpectrum (p.locusRing Z)} {E : Type}
    [CommRing E] [Algebra (p.locusRing Z) E] [Algebra.Etale (p.locusRing Z) E]
    (hP : P ∈ Set.range (PrimeSpectrum.comap (algebraMap (p.locusRing Z) E))) :
    ∃ (q : Chart S F) (f : q ⟶ p) (ψ : E →+* q.locusRing Z), IsEtale f ∧
      P.comap (Ideal.Quotient.mk (p.locusIdeal Z)) ∈
        Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
          ∀ a, ψ (algebraMap (p.locusRing Z) E a) = locusAlgHom Z f a := by
  obtain ⟨Q, rfl⟩ := hP
  let : Algebra p.ring E := Algebra.compHom E (Ideal.Quotient.mk (p.locusIdeal Z))
  have : IsScalarTower p.ring (p.locusRing Z) E := .of_algebraMap_eq' rfl
  obtain ⟨B, _, _, _, P', hQ, ⟨ψ⟩⟩ := exists_etale_algHom_quotient (p.locusIdeal Z) E Q
  let q := p.ofEtale B
  let f : q ⟶ p := p.ofEtaleMap B
  let g : B →+* q.locusRing Z := Ideal.Quotient.mk (q.locusIdeal Z)
  have hg : ∀ b ∈ (p.locusIdeal Z).map (algebraMap p.ring B), g b = 0 := fun b hb ↦ by
    refine (Ideal.map_le_iff_le_comap (K := RingHom.ker g)).2 (fun a ha ↦ ?_) hb
    change Chart.locusAlgHom Z f (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  refine ⟨q, f, (Ideal.Quotient.lift _ g hg).comp ψ.toRingHom, p.isEtale_ofEtaleMap B, ⟨P', hQ⟩,
    fun a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact congr_arg (Ideal.Quotient.lift _ g hg) (ψ.commutes a)

omit [Fintype k] [Algebra.IsAlgebraic k F] in
variable {Z} in
theorem exists_comap_mk_eq {P : PrimeSpectrum p.ring} (hP : P ∈ p.locus Z) :
    ∃ P' : PrimeSpectrum (p.locusRing Z), P'.comap (Ideal.Quotient.mk (p.locusIdeal Z)) = P := by
  have h := range_comap_of_surjective _ (Ideal.Quotient.mk (p.locusIdeal Z))
    Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker] at h
  exact h.ge ((mem_locus_iff Z p).1 hP)

/-- The functions on the open part, as an algebra. -/
@[reducible] def awayAlgebra (p : Chart S F) :
    Algebra (p.locusRing Z) ((p.away c).locusRing Z) :=
  (locusAlgHom Z (p.awayMap c)).toRingHom.toAlgebra

attribute [local instance] awayAlgebra

/-- The functions on the closed subscheme of the open part of a chart. -/
theorem isLocalization_awayAlgebra (p : Chart S F) :
    IsLocalization.Away (Ideal.Quotient.mk (p.locusIdeal Z) (c.value p.point))
      ((p.away c).locusRing Z) := by
  let i : p.ring →ₐ[k] (p.away c).ring := (p.awayMap c).algHom
  have : IsLocalization.Away (c.value p.point) (p.away c).ring :=
    inferInstanceAs (IsLocalization.Away _ (Localization.Away (c.value p.point)))
  have h := IsLocalization.of_surjective (.powers (c.value p.point)) (p.away c).ring
    (Ideal.Quotient.mk (p.locusIdeal Z)) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk ((p.away c).locusIdeal Z)) Ideal.Quotient.mk_surjective rfl (by
      rw [Ideal.mk_ker, Ideal.mk_ker]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨d, hd, rfl⟩
      have h : i (d.value p.point) = d.value (p.away c).point := d.map_value i p.point
      change d.value (p.away c).point ∈ _
      rw [← h]
      exact Ideal.mem_map_of_mem (algebraMap p.ring (p.away c).ring) (value_mem_locusIdeal p hd))
  rwa [Submonoid.map_powers] at h

end Chart

open Chart

theorem pow_natCast_ne_zero (k F : Type*) [Field k] [Field F] [Algebra k F] (ℓ : ℕ) [NeZero (ℓ : k)]
    (m : ℕ) : ((ℓ ^ m : ℕ) : F) ≠ 0 := by
  have : NeZero (ℓ : F) := NeZero.nat_of_injective (algebraMap k F).injective
  rw [Nat.cast_pow]
  exact pow_ne_zero m (NeZero.ne _)

variable {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) (J : UnitsResolution.{0, 0} k)

attribute [local instance] awayAlgebra

variable {c Z J} in
/-- A class that vanishes near a point is a coboundary on an étale neighbourhood. -/
theorem exists_isTorsionBoundary_map {p : Chart S F} {P : PrimeSpectrum (p.locusRing Z)} {n N : ℕ}
    {x : J.obj n ((p.away c).locusRing Z)} (h : J.IsTorsionBoundaryAt N P x) :
    ∃ (q : Chart S F) (f : q ⟶ p), IsEtale f ∧ P.comap (Ideal.Quotient.mk (p.locusIdeal Z)) ∈
      Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        J.IsTorsionBoundary N n (J.map n (locusAlgHom Z (mapAway c f)) x) := by
  obtain ⟨E, _, _, _, hP, h⟩ := h
  obtain ⟨q, f, ψ, hf, hP', hψ⟩ := exists_isEtale_locusRing hP
  let i : q.locusRing Z →+* (q.away c).locusRing Z := (locusAlgHom Z (q.awayMap c)).toRingHom
  refine ⟨q, f, hf, hP', h _ (i.comp ψ) fun r ↦ ?_⟩
  have h : mapAway c f ≫ p.awayMap c = q.awayMap c ≫ f := awayFunctor_map_comp c f
  have e := congr(locusAlgHom Z $h r)
  rw [locusAlgHom_comp, locusAlgHom_comp] at e
  exact e.trans (congrArg i (hψ r).symm)

variable {c Z u J} in
/-- A class that vanishes near a point comes from the torsion elements near the point. -/
theorem exists_map_d_eq_torsionRestriction {p : Chart S F} {P : PrimeSpectrum (p.locusRing Z)}
    {n : ℕ} {x : PowerTorsion ℓ p.level (J.obj (n + 1) ((p.away c).locusRing Z))}
    (h : J.IsTorsionBoundaryAt (ℓ ^ p.level) P x.val) :
    ∃ (q : Chart S F) (f : q ⟶ p), IsEtale f ∧ P.comap (Ideal.Quotient.mk (p.locusIdeal Z)) ∈
      Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∃ z : PowerTorsion ℓ q.level (J.obj n ((q.away c).locusRing Z)),
          PowerTorsion.map le_rfl (J.d n _) z = torsionRestriction Z J.toFlasqueComplex (n + 1) u
            (mapAway c f) x := by
  obtain ⟨q, f, hf, hP, z, hz, hzx⟩ := exists_isTorsionBoundary_map h
  refine ⟨q, f, hf, hP, PowerTorsion.mk z (hf.level_eq ▸ hz), PowerTorsion.ext ?_⟩
  refine (PowerTorsion.val_map_rfl _ _).trans (hzx.trans ?_)
  exact (val_torsionRestriction_of_isEtale Z J.toFlasqueComplex _ u (hf.mapAway c) _).symm

variable {Z} in
/-- Near a point where not all functions in `Z` vanish the closed substack of `Z` has no functions.
-/
theorem exists_subsingleton_locusRing {p : Chart S F} {P : PrimeSpectrum p.ring}
    (hP : P ∉ p.locus Z) : ∃ (q : Chart S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        Subsingleton ((q.away c).locusRing Z) := by
  obtain ⟨d, hd, hdP⟩ : ∃ d ∈ Z, d.value p.point ∉ P.asIdeal := by
    by_contra! h
    exact hP h
  have hr := PrimeSpectrum.localization_away_comap_range
    (Localization.Away (d.value p.point)) (d.value p.point)
  let q := p.away d
  exact ⟨q, p.awayMap d, p.isEtale_awayMap d, hr.ge hdP,
    Ideal.Quotient.subsingleton_iff.2 (Ideal.eq_top_of_isUnit_mem _ (value_mem_locusIdeal _ hd)
      (openSubstack_of_hom F d.openPart (q.awayMap c) (p.openSubstack_away d)))⟩

variable (S F) in
/-- The direct image of the restriction to the open substack where `c` is invertible. -/
abbrev openSections : WeilSheaf S F ℤ_[ℓ] ⥤ WeilSheaf S F ℤ_[ℓ] :=
  restriction F ℤ_[ℓ] c.openPart ⋙ awaySections F c ℤ_[ℓ]

variable {c Z} (hc : ∀ p : Chart S F,
  IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z) (c.value p.point)))

variable (S F c Z) in
/-- The differential from the torsion elements to the torsion cocycles of degree one. -/
abbrev torsionBoundary : torsionSheaf S F Z J.toFlasqueComplex 0 u ⟶
    torsionCycles S F Z u J.toFlasqueComplex 1 :=
  kernelSheafLift (torsionDifferential_comp Z u J.toFlasqueComplex 0)

variable (S F c Z) in
/-- The torsion cocycles of degree zero as torsion elements on the open part. -/
abbrev openCycles : torsionCycles S F Z u J.toFlasqueComplex 0 ⟶
    (openSections S F c).obj (torsionSheaf S F Z J.toFlasqueComplex 0 u) :=
  kernelSheafι _ ≫ (awaySectionsAdjunction F c ℤ_[ℓ]).unit.app _

variable (S F c Z) in
theorem openCycles_comp :
    openCycles S F c Z u J ≫ (openSections S F c).map (torsionBoundary S F Z u J) = 0 :=
  (Category.assoc _ _ _).trans <|
  (congr_arg (_ ≫ ·) ((awaySectionsAdjunction F c ℤ_[ℓ]).unit.naturality _).symm).trans <|
  (Category.assoc _ _ _).symm.trans <| (congr_arg (· ≫ _) (kernelSheafι_lift
    (torsionDifferential_comp Z u J.toFlasqueComplex 0))).trans Limits.zero_comp

theorem val_openCycles {p : Chart S F}
    (x : (torsionCycles S F Z u J.toFlasqueComplex 0).obj.obj (.op p)) :
    PowerTorsion.val (m := p.level) (A := J.obj 0 ((p.away c).locusRing Z))
      ((openCycles S F c Z u J).hom.app (.op p) x) =
        J.map 0 (locusAlgHom Z (p.awayMap c)) (PowerTorsion.val (m := p.level)
          (A := J.obj 0 (p.locusRing Z)) x.1) := by
  have h := ConcreteCategory.congr_hom (awaySectionsAdjunction_unit_app (c := c) F ℤ_[ℓ]
    (torsionSheaf S F Z J.toFlasqueComplex 0 u) p) x.1
  exact (congr_arg (PowerTorsion.val (m := p.level) (A := J.obj 0 ((p.away c).locusRing Z)))
    h).trans (val_torsionRestriction_of_isEtale Z J.toFlasqueComplex 0 u (p.isEtale_awayMap c) _)

include hc in
/-- The torsion cocycles of degree zero embed in the torsion elements on the open part. -/
theorem mono_openCycles : Mono (openCycles S F c Z u J) := by
  refine mono_of_injective fun p ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  let p := p.unop
  have := isLocalization_awayAlgebra c Z p
  let y : PowerTorsion ℓ p.level (J.obj 0 (p.locusRing Z)) := x.1
  have hy : J.d 0 _ y.val = 0 :=
    (PowerTorsion.val_map_rfl _ y).symm.trans (congr_arg PowerTorsion.val x.2)
  obtain ⟨ζ, hζ⟩ := (J.d_eq_zero_iff y.val).1 hy
  have h : J.map 0 (locusAlgHom Z (p.awayMap c)) y.val = 0 :=
    (val_openCycles u J x).symm.trans (congr_arg (PowerTorsion.val (m := p.level)
      (A := J.obj 0 ((p.away c).locusRing Z))) hx)
  obtain ⟨ζ, rfl⟩ := Additive.ofMul.surjective ζ
  rw [← hζ, J.map_ε, ← map_zero (J.ε _)] at h
  have h' : algebraMap (p.locusRing Z) ((p.away c).locusRing Z) ζ =
      algebraMap (p.locusRing Z) _ 1 :=
    (congr_arg (fun a ↦ (a.toMul).1) (J.ε_injective _ h)).trans (map_one _).symm
  have h₁ : ζ = 1 := Units.ext (IsLocalization.injective ((p.away c).locusRing Z)
    (Submonoid.powers_le.2 (hc p).mem_nonZeroDivisors) h')
  refine Subtype.ext (PowerTorsion.ext (x := y) ?_)
  rw [← hζ, h₁]
  exact map_zero (J.ε _)

variable [IsAlgClosed F] [NeZero (ℓ : k)]

include hc in
/-- The torsion cocycles of degree zero on the open part are, near every point of the charts, those
on the whole chart. -/
theorem exact_openCycles : (ShortComplex.mk _ _ (openCycles_comp S F c Z u J)).Exact := by
  refine exact_of_exists_isEtale _ fun p y hy P ↦ ?_
  by_cases hP : P ∈ p.locus Z
  · obtain ⟨P, rfl⟩ := exists_comap_mk_eq hP
    have := isLocalization_awayAlgebra c Z p
    have hN := pow_natCast_ne_zero k F ℓ p.level
    let x : PowerTorsion ℓ p.level (J.obj 0 ((p.away c).locusRing Z)) := y
    have hx : J.d 0 _ x.val = 0 :=
      (PowerTorsion.val_map_rfl _ x).symm.trans (congr_arg (fun z ↦ PowerTorsion.val z.1) hy)
    obtain ⟨z, hNz, hz, h⟩ := J.exists_isTorsionBoundaryAt_sub (hc p)
      (pow_ne_zero p.level (Fact.out : ℓ.Prime).ne_zero)
      (by simpa using hN.isUnit.map (algebraMap F (p.locusRing Z)))
      (fun T _ _ _ _ _ _ ↦ J.isLineAcyclic T hN) P x.pow_smul_val hx
    obtain ⟨q, f, hf, hP, h⟩ := exists_isTorsionBoundary_map h
    let z' : (torsionCycles S F Z u J.toFlasqueComplex 0).obj.obj (.op p) :=
      ⟨PowerTorsion.mk (m := p.level) z hNz,
        PowerTorsion.ext ((PowerTorsion.val_map_rfl _ _).trans hz)⟩
    refine ⟨q, f, hf, hP, (torsionCycles S F Z u J.toFlasqueComplex 0).obj.map f.op z', ?_⟩
    refine (ConcreteCategory.congr_hom ((openCycles S F c Z u J).hom.naturality f.op) z').trans ?_
    let o : PowerTorsion ℓ p.level (J.obj 0 ((p.away c).locusRing Z)) :=
      (openCycles S F c Z u J).hom.app (.op p) z'
    have ho : o.val = J.map 0 (locusAlgHom Z (p.awayMap c)) z := val_openCycles u J z'
    have e : J.map 0 (locusAlgHom Z (mapAway c f)) o.val =
        J.map 0 (locusAlgHom Z (mapAway c f)) x.val := by
      rw [ho, eq_comm, ← sub_eq_zero, ← map_sub]
      exact h
    have h' := val_torsionRestriction_of_isEtale Z J.toFlasqueComplex 0 u (hf.mapAway c)
    exact PowerTorsion.ext (ℓ := ℓ) (m := q.level) (A := J.obj 0 ((q.away c).locusRing Z))
      ((h' o).trans (e.trans (h' x).symm))
  · obtain ⟨q, f, hf, hP, h⟩ := exists_subsingleton_locusRing c hP
    have := J.subsingleton_obj 0 ((q.away c).locusRing Z)
    exact ⟨q, f, hf, hP, 0, PowerTorsion.ext (this.elim _ _)⟩

include hc in
/-- On the open part the torsion elements are exact in the degrees after the first one, near every
point of the charts. -/
theorem exact_openSections (n : ℕ)
    (w : (openSections S F c).map (torsionDifferential S F Z u J.toFlasqueComplex (n + 1)) ≫
      (openSections S F c).map (torsionDifferential S F Z u J.toFlasqueComplex (n + 2)) = 0) :
    (ShortComplex.mk _ _ w).Exact := by
  refine exact_of_exists_isEtale _ fun p y hy P ↦ ?_
  by_cases hP : P ∈ p.locus Z
  · obtain ⟨P, rfl⟩ := exists_comap_mk_eq hP
    have := isLocalization_awayAlgebra c Z p
    have hN := pow_natCast_ne_zero k F ℓ p.level
    let x : PowerTorsion ℓ p.level (J.obj (n + 2) ((p.away c).locusRing Z)) := y
    have hx : J.d (n + 2) _ x.val = 0 :=
      (PowerTorsion.val_map_rfl _ x).symm.trans (congr_arg PowerTorsion.val hy)
    exact exists_map_d_eq_torsionRestriction (J.isTorsionBoundaryAt (hc p)
      (pow_ne_zero p.level (Fact.out : ℓ.Prime).ne_zero)
      (by simpa using hN.isUnit.map (algebraMap F (p.locusRing Z)))
      (fun T _ _ _ _ _ _ ↦ J.isLineAcyclic T hN) P x.pow_smul_val hx)
  · obtain ⟨q, f, hf, hP, h⟩ := exists_subsingleton_locusRing c hP
    have := J.subsingleton_obj (n + 2) ((q.away c).locusRing Z)
    exact ⟨q, f, hf, hP, 0, PowerTorsion.ext (this.elim _ _)⟩

end WebsterWilliamson.QuotientStack
