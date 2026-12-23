import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.KummerClass
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionMaps

/-!
# The Kummer class of a smooth coordinate

Let the semi-invariant function `c` be a smooth coordinate of the closed substack of the functions
in `Z`. On the open part where `c` is invertible the torsion classes of degree one are, near every
point of a chart, multiples of the Kummer class of `c`. So modulo the torsion elements they are the
constant sheaf on the zeros of `c`, with a Tate twist.

## Main definitions

* `WebsterWilliamson.QuotientStack.kummerClass`: the Kummer class.
* `WebsterWilliamson.QuotientStack.residue`: the map from the torsion classes of degree one to the
  constant sheaf on the zeros of `c`.

## Main results

* `WebsterWilliamson.QuotientStack.isLocalGenerator_kummerClass`: the Kummer class generates the
  torsion classes of degree one.
* `WebsterWilliamson.QuotientStack.residue_naturality`: the residue is natural in the closed
  substack.
-/

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {c : SemiInvariant S} {Z : Set (SemiInvariant S)} {ℓ : ℕ}
  [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ} {J : UnitsResolution.{0, 0} k}

section Definition

variable (c Z) in
/-- The function `c` on the open part where it is invertible. -/
def awayUnit (p : Chart S F) : ((p.away c).locusRing Z)ˣ :=
  IsUnit.unit (a := Ideal.Quotient.mk ((p.away c).locusIdeal Z)
    ((p.awayMap c).algHom (c.value p.point))) <| by
      rw [c.map_value]
      exact ((p.openSubstack_away c).map (Ideal.Quotient.mk _))

variable (c Z ℓ J) in
theorem exists_kummerRoot (p : Chart S F) :
    ∃ v : J.obj 0 ((p.away c).locusRing Z), ℓ ^ p.level • v = J.ε _ (.ofMul (awayUnit c Z p)) :=
  J.exists_nsmul_eq (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) _

variable (c Z ℓ J) in
/-- A root of the function `c`, among the elements of the resolution of the units. -/
def kummerRoot (p : Chart S F) : J.obj 0 ((p.away c).locusRing Z) :=
  (exists_kummerRoot c Z ℓ J p).choose

variable (c Z ℓ J) in
theorem pow_smul_kummerRoot (p : Chart S F) :
    ℓ ^ p.level • kummerRoot c Z ℓ J p = J.ε _ (.ofMul (awayUnit c Z p)) :=
  (exists_kummerRoot c Z ℓ J p).choose_spec

variable (c Z u J) in
/-- The Kummer class of the function `c`. -/
def kummerClass (p : Chart S F) :
    ((openSections S F c).obj (torsionCycles S F Z u J.toFlasqueComplex 1)).obj.obj (.op p) :=
  let x : PowerTorsion ℓ p.level (J.obj 1 ((p.away c).locusRing Z)) :=
    PowerTorsion.mk (J.d 0 _ (kummerRoot c Z ℓ J p)) (by
      rw [← map_nsmul, pow_smul_kummerRoot, J.d_eq_zero_iff]
      exact ⟨_, rfl⟩)
  ⟨x, PowerTorsion.ext ((PowerTorsion.val_map_rfl _ _).trans (J.d_d _ _))⟩

end Definition

attribute [local instance] awayAlgebra

variable [NeZero (ℓ : k)]

variable (c) in
/-- The classes that extend from the open part come from the torsion elements near every point. -/
theorem unit_mem_localImage {p : Chart S F}
    (y : (torsionCycles S F Z u J.toFlasqueComplex 1).obj.obj (.op p)) (P : PrimeSpectrum p.ring) :
    ((awaySectionsAdjunction F c ℤ_[ℓ]).unit.app _).hom.app (.op p) y ∈
      localImage ((openSections S F c).map (torsionBoundary S F Z u J)) p P := by
  let x : PowerTorsion ℓ p.level (J.obj 1 (p.locusRing Z)) := y.1
  have hx : J.d 1 _ x.val = 0 :=
    (PowerTorsion.val_map_rfl _ x).symm.trans (congr_arg PowerTorsion.val y.2)
  obtain ⟨q, f, hf, hP, z, hz⟩ := exists_isEtale_torsionRestriction_eq u J 0 hx P
  exact app_mem_localImage (φ := torsionBoundary S F Z u J)
    ((awaySectionsAdjunction F c ℤ_[ℓ]).unit.naturality (torsionBoundary S F Z u J))
    ⟨q, f, hf, hP, z, Subtype.ext hz⟩

/-- Near the points where not all functions vanish all classes come from the torsion elements. -/
theorem mem_localImage_of_notMem_locus {p : Chart S F} {P : PrimeSpectrum p.ring}
    (hP : P ∉ p.locus (insert c Z))
    (y : ((openSections S F c).obj (torsionCycles S F Z u J.toFlasqueComplex 1)).obj.obj (.op p)) :
    y ∈ localImage ((openSections S F c).map (torsionBoundary S F Z u J)) p P := by
  by_cases hc : c.value p.point ∈ P.asIdeal
  · obtain ⟨q, f, hf, hP, _⟩ := exists_subsingleton_locusRing c
      fun h ↦ hP (Set.forall_mem_insert.2 ⟨hc, h⟩)
    have := J.subsingleton_obj 1 ((q.away c).locusRing Z)
    exact ⟨q, f, hf, hP, 0, Subtype.ext (PowerTorsion.ext (this.elim _ _))⟩
  · have hr := PrimeSpectrum.localization_away_comap_range
      (Localization.Away (c.value p.point)) (c.value p.point)
    obtain ⟨Q, rfl⟩ : P ∈ Set.range (PrimeSpectrum.comap (p.awayMap c).algHom.toRingHom) :=
      hr.ge hc
    have h : mapAway c (p.awayMap c) = (p.away c).awayMap c :=
      (p.bijective_comp_awayMap c ((p.away c).openSubstack_away c)).1
        (awayFunctor_map_comp c (p.awayMap c))
    have hy := unit_mem_localImage c (u := u) (J := J) (Z := Z) (p := p.away c) y Q
    rw [awaySectionsAdjunction_unit_app, ← h] at hy
    exact mem_localImage_of_map_mem (p.isEtale_awayMap c) hy

/-- The restriction of the Kummer class along a morphism. -/
theorem map_kummerClass_sub_mem_localImage {p q : Chart S F} (f : q ⟶ p)
    (Q : PrimeSpectrum q.ring) :
    ((openSections S F c).obj (torsionCycles S F Z u J.toFlasqueComplex 1)).obj.map f.op
        (kummerClass c Z u J p) - (u ^ f.power : ℤ_[ℓ]ˣ).1 • kummerClass c Z u J q ∈
      localImage ((openSections S F c).map (torsionBoundary S F Z u J)) q Q := by
  have hf : mapAway c f ≫ p.awayMap c = q.awayMap c ≫ f := awayFunctor_map_comp c f
  let i : q.locusRing Z →ₐ[k] (q.away c).locusRing Z := locusAlgHom Z (q.awayMap c)
  let φ : (p.away c).locusRing Z →ₐ[k] (q.away c).locusRing Z := locusAlgHom Z (mapAway c f)
  obtain ⟨g, hg⟩ := associated_value c f
  let g' : (q.locusRing Z)ˣ := Units.map (Ideal.Quotient.mk (q.locusIdeal Z)) g
  obtain ⟨w, hw⟩ := J.exists_nsmul_eq (N := ℓ ^ q.level)
    (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) (J.ε _ (.ofMul g'))
  let t : J.obj 0 ((q.away c).locusRing Z) :=
    ℓ ^ (p.level - q.level) • J.map 0 φ (kummerRoot c Z ℓ J p) - kummerRoot c Z ℓ J q + J.map 0 i w
  have hu : Units.map (φ : _ →* (q.away c).locusRing Z) (awayUnit c Z p) *
      Units.map (i : _ →* (q.away c).locusRing Z) g' = awayUnit c Z q := by
    have e (a : p.ring) : (mapAway c f).algHom ((p.awayMap c).algHom a) =
      (q.awayMap c).algHom (f.algHom a) := congr(($hf).algHom a)
    refine Units.ext ?_
    change Ideal.Quotient.mk ((q.away c).locusIdeal Z) ((mapAway c f).algHom
      ((p.awayMap c).algHom _) * (q.awayMap c).algHom g) =
        Ideal.Quotient.mk _ ((q.awayMap c).algHom _)
    rw [e, ← map_mul, hg]
  have ht : ℓ ^ q.level • t = 0 := by
    have e := congr_arg (fun a ↦ J.ε ((q.away c).locusRing Z) (.ofMul a)) hu
    rw [ofMul_mul, map_add] at e
    rw [smul_add, smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' f.level_le, ← map_nsmul,
      ← map_nsmul, pow_smul_kummerRoot, pow_smul_kummerRoot, hw, J.map_ε, J.map_ε, ← e]
    exact sub_eq_zero.1 (by abel)
  let x : PowerTorsion ℓ q.level (J.obj 0 ((q.away c).locusRing Z)) := .mk t ht
  let y : (torsionCycles S F Z u J.toFlasqueComplex 1).obj.obj (.op q) :=
    ⟨PowerTorsion.mk (m := q.level) (J.d 0 (q.locusRing Z) w) (by
      rw [← map_nsmul, hw, J.d_eq_zero_iff]
      exact ⟨_, rfl⟩), PowerTorsion.ext ((PowerTorsion.val_map_rfl _ _).trans (J.d_d _ _))⟩
  convert Submodule.smul_mem _ (u ^ f.power : ℤ_[ℓ]ˣ).1 (sub_mem
    (app_mem_localImage_self ((openSections S F c).map (torsionBoundary S F Z u J)) q Q x)
    (unit_mem_localImage c y Q)) using 1
  let A : PowerTorsion ℓ q.level (J.obj 1 ((q.away c).locusRing Z)) :=
    PowerTorsion.map f.level_le (J.map 1 φ) (kummerClass c Z u J p).1
  let B : PowerTorsion ℓ q.level (J.obj 1 ((q.away c).locusRing Z)) := (kummerClass c Z u J q).1
  let A' : PowerTorsion ℓ q.level (J.obj 1 ((q.away c).locusRing Z)) :=
    PowerTorsion.map le_rfl (J.d 0 _) x
  let B' : PowerTorsion ℓ q.level (J.obj 1 ((q.away c).locusRing Z)) :=
    torsionRestriction Z J.toFlasqueComplex 1 u (q.awayMap c) y.1
  have h : A - B = A' - B' := PowerTorsion.ext <| by
    have hA : A.val = ℓ ^ (p.level - q.level) • J.map 1 φ (J.d 0 _ (kummerRoot c Z ℓ J p)) := rfl
    have hB : B.val = J.d 0 _ (kummerRoot c Z ℓ J q) := rfl
    have hA' : A'.val = J.d 0 _ t := PowerTorsion.val_map_rfl _ _
    have hB' : B'.val = J.map 1 i (J.d 0 _ w) :=
      val_torsionRestriction_of_isEtale Z J.toFlasqueComplex 1 u (q.isEtale_awayMap c) _
    rw [map_sub, map_sub, hA, hB, hA', hB', ← J.d_map, ← J.d_map, map_add, map_sub, map_nsmul,
      add_sub_cancel_right]
  refine Subtype.ext ?_
  change (u ^ (mapAway c f).power : ℤ_[ℓ]ˣ).1 • A - (u ^ f.power : ℤ_[ℓ]ˣ).1 • B = _ • (A' - B')
  rw [power_mapAway, ← smul_sub, h]
  rfl

variable (hc : ∀ p : Chart S F,
  IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z) (c.value p.point)))

include hc

omit [NeZero (ℓ : k)] in
/-- The order of the Kummer class. -/
theorem smul_kummerClass_mem_localImage_iff {p : Chart S F} {P : PrimeSpectrum p.ring}
    (hP : P ∈ p.locus (insert c Z)) (a : ℤ_[ℓ]) :
    a • kummerClass c Z u J p ∈ localImage ((openSections S F c).map (torsionBoundary S F Z u J)) p
      P ↔ a ∈ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level := by
  have happ := PadicInt.appr_spec p.level a
  rw [Ideal.span_singleton_pow, ← Nat.cast_pow]
  constructor
  · rintro ⟨q, f, hf, ⟨Q, rfl⟩, x, hx⟩
    have hf' : mapAway c f ≫ p.awayMap c = q.awayMap c ≫ f := awayFunctor_map_comp c f
    have hl : p.level = q.level := hf.level_eq.symm
    let φ := locusAlgHom Z (mapAway c f)
    let w : J.obj 0 ((q.away c).locusRing Z) := J.map 0 φ (kummerRoot c Z ℓ J p)
    let x' : PowerTorsion ℓ q.level (J.obj 0 ((q.away c).locusRing Z)) := x
    have hx' : ℓ ^ p.level • x'.val = 0 := by
      rw [hl]
      exact x'.pow_smul_val
    have hxw : J.d 0 _ x'.val = (a.appr p.level : ℤ) • J.d 0 _ w := by
      let y : PowerTorsion ℓ p.level (J.obj 1 ((p.away c).locusRing Z)) :=
        (a • kummerClass c Z u J p).1
      have hy : y.val = a.appr p.level • J.d 0 _ (kummerRoot c Z ℓ J p) :=
        PowerTorsion.val_smul a _
      refine (PowerTorsion.val_map_rfl _ x').symm.trans
        ((congr_arg (fun z ↦ PowerTorsion.val z.1) hx).trans ?_)
      refine (val_torsionRestriction_of_isEtale Z J.toFlasqueComplex 1 u (hf.mapAway c) y).trans
        ((congr_arg (J.map 1 φ) hy).trans ?_)
      rw [map_nsmul, ← J.d_map, natCast_zsmul]
    have hQ := (comap_mem_locus (insert c Z)).1 hP
    obtain ⟨Q', rfl⟩ := exists_comap_mk_eq fun d hd ↦ hQ d (Set.mem_insert_of_mem c hd)
    have := isLocalization_awayAlgebra c Z q
    let τ : ((q.away c).locusRing Z)ˣ :=
      Units.map (φ : (p.away c).locusRing Z →* (q.away c).locusRing Z) (awayUnit c Z p)
    have hτ : (τ : (q.away c).locusRing Z) =
        algebraMap (q.locusRing Z) _ (Ideal.Quotient.mk _ (f.algHom (c.value p.point))) :=
      congr(Ideal.Quotient.mk _ (($hf').algHom (c.value p.point)))
    have hdvd := J.dvd_of_isTorsionBoundary_zsmul (hc q) Q'.asIdeal (hQ c (Set.mem_insert c Z))
      (pow_ne_zero p.level (Fact.out : ℓ.Prime).ne_zero)
      ((associated_value c f).map (Ideal.Quotient.mk (q.locusIdeal Z))) hτ (u := w)
      (by rw [← map_nsmul, pow_smul_kummerRoot, J.map_ε]) ⟨x'.val, hx', hxw⟩
    obtain ⟨b, hb⟩ := Int.natCast_dvd_natCast.1 hdvd
    rw [← Nat.cast_pow] at happ
    rw [hb, Nat.cast_mul] at happ
    exact (Submodule.sub_mem_iff_left _
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))).1 happ
  · intro h
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 h
    let x : PowerTorsion ℓ p.level (J.obj 1 ((p.away c).locusRing Z)) :=
      (kummerClass c Z u J p).1
    have hx : (b * (ℓ ^ p.level : ℕ)) • x = 0 := by
      rw [mul_smul, Nat.cast_smul_eq_nsmul, x.pow_smul, smul_zero]
    have h : (b * (ℓ ^ p.level : ℕ)) • kummerClass c Z u J p = 0 := Subtype.ext hx
    rw [h]
    exact zero_mem _

variable [IsAlgClosed F]

/-- The torsion classes on the open part are, near every point, multiples of the Kummer class. -/
theorem exists_sub_smul_kummerClass_mem_localImage {p : Chart S F}
    (y : ((openSections S F c).obj (torsionCycles S F Z u J.toFlasqueComplex 1)).obj.obj (.op p))
    (P : PrimeSpectrum p.ring) : ∃ a : ℤ_[ℓ], y - a • kummerClass c Z u J p ∈
      localImage ((openSections S F c).map (torsionBoundary S F Z u J)) p P := by
  by_cases hP : P ∈ p.locus Z
  · obtain ⟨P, rfl⟩ := exists_comap_mk_eq hP
    have := isLocalization_awayAlgebra c Z p
    have hN := pow_natCast_ne_zero k F ℓ p.level
    let x : PowerTorsion ℓ p.level (J.obj 1 ((p.away c).locusRing Z)) := y.1
    have hx : J.d 1 _ x.val = 0 :=
      (PowerTorsion.val_map_rfl _ x).symm.trans (congr_arg PowerTorsion.val y.2)
    obtain ⟨m, hm⟩ := J.exists_isTorsionBoundaryAt_sub_zsmul (hc p)
      (pow_ne_zero p.level (Fact.out : ℓ.Prime).ne_zero)
      (by simpa using hN.isUnit.map (algebraMap F (p.locusRing Z)))
      (fun T _ _ _ _ _ _ ↦ J.isLineAcyclic T hN) P x.pow_smul_val hx (τ := awayUnit c Z p) rfl
      (pow_smul_kummerRoot c Z ℓ J p)
    let κ : PowerTorsion ℓ p.level (J.obj 1 ((p.away c).locusRing Z)) := (kummerClass c Z u J p).1
    have hκ : (x - (m : ℤ_[ℓ]) • κ).val = x.val - m • J.d 0 _ (kummerRoot c Z ℓ J p) := by
      have h : κ.val = J.d 0 _ (kummerRoot c Z ℓ J p) := rfl
      rw [Int.cast_smul_eq_zsmul, map_sub, map_zsmul, h]
    rw [← hκ] at hm
    obtain ⟨q, f, hf, hP, z, hz⟩ := exists_map_d_eq_torsionRestriction (u := u) hm
    exact ⟨m, q, f, hf, hP, z, Subtype.ext hz⟩
  · exact ⟨0, mem_localImage_of_notMem_locus (fun h ↦ hP fun d hd ↦ h d (.inr hd)) _⟩

/-- Near every point the Kummer class generates the torsion classes on the open part. -/
theorem isLocalGenerator_kummerClass :
    IsLocalGenerator ((openSections S F c).map (torsionBoundary S F Z u J))
      (Ideal.span {(ℓ : ℤ_[ℓ])}) u (insert c Z) fun p ↦ kummerClass c Z u J p where
  exists_sub_smul_mem _ y P := exists_sub_smul_kummerClass_mem_localImage hc y P
  smul_mem_iff hP a := smul_kummerClass_mem_localImage_iff hc hP a
  mem_of_notMem_locus hP y := mem_localImage_of_notMem_locus hP y
  map_sub_smul_mem f Q := map_kummerClass_sub_mem_localImage f Q

variable (u J) in
/-- The residue of a torsion class of degree one on the open part, along the zeros of a smooth
coordinate. -/
def residue : (openSections S F c).obj (torsionCycles S F Z u J.toFlasqueComplex 1) ⟶
    locallyConstantSheaf F (powerQuotients (Ideal.span {(ℓ : ℤ_[ℓ])})) (scalarAut _ u)
      (insert c Z) :=
  (isLocalGenerator_kummerClass hc).coefficient

variable (c u J) in
omit hc [NeZero (ℓ : k)] [IsAlgClosed F] in
theorem openCycles_naturality {Z' : Set (SemiInvariant S)} (h : Z ⊆ Z') :
    openCycles S F c Z u J ≫ (openSections S F c).map (torsionSheafMap F h u J.toFlasqueComplex 0) =
      torsionCyclesMap F h u J.toFlasqueComplex 0 ≫ openCycles S F c Z' u J :=
  (Category.assoc _ _ _).trans <|
    (congr_arg (_ ≫ ·) ((awaySectionsAdjunction F c ℤ_[ℓ]).unit.naturality _).symm).trans
      (Category.assoc _ _ _).symm

variable (c u J) in
omit hc [NeZero (ℓ : k)] [IsAlgClosed F] in
theorem openSections_map_torsionBoundary_naturality {Z' : Set (SemiInvariant S)} (h : Z ⊆ Z') :
    (openSections S F c).map (torsionBoundary S F Z u J) ≫
        (openSections S F c).map (torsionCyclesMap F h u J.toFlasqueComplex 1) =
      (openSections S F c).map (torsionSheafMap F h u J.toFlasqueComplex 0) ≫
        (openSections S F c).map (torsionBoundary S F Z' u J) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congr_arg _ (torsionSheafMap_comp_lift h u J.toFlasqueComplex 0).symm

variable (u J) in
/-- The residue is compatible with the restriction to a smaller closed substack. -/
theorem residue_naturality {Z' : Set (SemiInvariant S)} (h : Z ⊆ Z') (hc' : ∀ p : Chart S F,
    IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z') (c.value p.point))) :
    residue u J hc ≫ locallyConstantRestriction F (powerQuotients (Ideal.span {(ℓ : ℤ_[ℓ])}))
        (scalarAut _ u) (Set.insert_subset_insert h) =
      (openSections S F c).map (torsionCyclesMap F h u J.toFlasqueComplex 1) ≫ residue u J hc' := by
  refine (isLocalGenerator_kummerClass hc).coefficient_comp (isLocalGenerator_kummerClass hc') _
    (openSections_map_torsionBoundary_naturality c u J h) fun p P ↦ ?_
  let φ : (p.away c).locusRing Z →ₐ[k] (p.away c).locusRing Z' := locusRestriction h (p.away c)
  let t : J.obj 0 ((p.away c).locusRing Z') :=
    J.map 0 φ (kummerRoot c Z ℓ J p) - kummerRoot c Z' ℓ J p
  have ht : ℓ ^ p.level • t = 0 := by
    rw [smul_sub, ← map_nsmul, pow_smul_kummerRoot, pow_smul_kummerRoot, J.map_ε, sub_eq_zero]
    exact congr_arg (fun a ↦ J.ε _ (.ofMul a)) (Units.ext rfl)
  let x : PowerTorsion ℓ p.level (J.obj 0 ((p.away c).locusRing Z')) := .mk t ht
  let A : PowerTorsion ℓ p.level (J.obj 1 ((p.away c).locusRing Z')) :=
    PowerTorsion.map le_rfl (J.map 1 φ) (kummerClass c Z u J p).1
  let B : PowerTorsion ℓ p.level (J.obj 1 ((p.away c).locusRing Z')) := (kummerClass c Z' u J p).1
  have e : A - B = PowerTorsion.map le_rfl (J.d 0 _) x := PowerTorsion.ext <| by
    have hA : A.val = J.map 1 φ (J.d 0 _ (kummerRoot c Z ℓ J p)) := PowerTorsion.val_map_rfl _ _
    have hB : B.val = J.d 0 _ (kummerRoot c Z' ℓ J p) := rfl
    have hx : (PowerTorsion.map le_rfl (J.d 0 _) x).val = J.d 0 _ t := PowerTorsion.val_map_rfl _ _
    rw [map_sub, hA, hB, hx, map_sub, J.d_map]
  convert app_mem_localImage_self ((openSections S F c).map (torsionBoundary S F Z' u J)) p P x
    using 1
  exact Subtype.ext e

end WebsterWilliamson.QuotientStack
