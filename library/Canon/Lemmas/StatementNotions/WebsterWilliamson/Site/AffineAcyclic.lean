import Canon.Lemmas.StatementNotions.EtaleCohomology.AffineSpace
import Canon.Lemmas.StatementNotions.EtaleCohomology.PushAcyclic
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantFibres
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SingleCover
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionUnits

/-!
# Sheaves on affine bundles of quotient stacks

The fibre products of an affine bundle with the charts of its target are affine spaces over the
charts. They have the same locally constant functions and the same cohomology as the charts. So a
constant sheaf on the target is the direct image of its inverse image, and the higher direct images
vanish.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.chart`: the fibre product with a chart.
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.projection`: its projection to the chart.

## Main results

* `WebsterWilliamson.QuotientStack.isPushAcyclic_constantSheaf`: the constant sheaf on a closed
  substack has no higher direct images, if closed subschemes of the fibre products have the same
  cohomology as closed subschemes of the charts.
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.isIso_unit_locallyConstantSheaf`
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.isPushAcyclic_constantSheaf`
-/

universe w

open CategoryTheory Opposite StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

open Abelian (Ext)

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

/-- The polynomials with coefficients in a prime ideal form a prime ideal. -/
theorem isPrime_map_mvPolynomial {A ι : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] :
    (P.map (MvPolynomial.C : A →+* MvPolynomial ι A)).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).1
    ((MvPolynomial.quotientEquivQuotientMvPolynomial P).symm.toMulEquiv.isDomain _)

section Torsion

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F}
  (adj : chartMap hφ ⊣ v) {Z : Set (SemiInvariant T)} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The restriction along a morphism that keeps the scalars and the level is the image. -/
theorem val_torsionRestriction_of_power_eq (J : FlasqueComplex.{0, 0} k) {n : ℕ} (u : ℤ_[ℓ]ˣ)
    {p q : Chart T F} {f : p ⟶ q} (hf : f.power = 0) (hl : p.level = q.level)
    (x : PowerTorsion ℓ q.level (J.obj n (q.locusRing Z))) :
    (torsionRestriction Z J n u f x).val = J.map n (Chart.locusAlgHom Z f) x.val := by
  rw [torsionRestriction, hf, zpow_zero, Units.val_one, one_smul, PowerTorsion.val_map, hl,
    Nat.sub_self, pow_zero, one_smul]

variable {Z' : Set (SemiInvariant S)} (h : ∀ c ∈ Z, c.pullback φ ∈ Z')

/-- Functions on a closed substack of the target, as functions on a closed substack of the fibre
product. -/
def locusUnit (q : Chart T F) : q.locusRing Z →ₐ[k] (v.obj q).locusRing Z' :=
  (locusPullback hφ h (v.obj q)).comp (Chart.locusAlgHom Z (adj.counit.app q))

variable {adj h} [NeZero (ℓ : k)] {J : UnitsResolution.{0, 0} k} (u : ℤ_[ℓ]ˣ)

/-- The direct image of the torsion sheaves is exact, if closed subschemes of the fibre products
have the same cohomology as closed subschemes of the charts. -/
theorem exact_adjointSections (hp : ∀ q, (adj.counit.app q).power = 0)
    (hl : ∀ q, (v.obj q).level = q.level)
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) (locusUnit adj h q)) (n : ℕ) :
    ((ShortComplex.mk _ _ ((torsionResolution S F Z' u J).d_d n)).map
      (adjointSections ℤ_[ℓ] adj)).Exact := by
  let a := adjointSectionsAdjunction ℤ_[ℓ] adj
  let t (n : ℕ) := torsionPullback hφ h J.toFlasqueComplex n (F := F) u
  let d (n : ℕ) := torsionDifferential T F Z u J.toFlasqueComplex n
  have hd : d n ≫ a.homEquiv _ _ (t (n + 1)) = a.homEquiv _ _ (t n) ≫
      (adjointSections ℤ_[ℓ] adj).map (torsionDifferential S F Z' u J.toFlasqueComplex n) := by
    rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right]
    exact congrArg _ (torsionPullback_differential hφ h J.toFlasqueComplex n u)
  refine exact_of_isLocalBoundary hd _ fun q x hx ↦ ?_
  let p := v.obj q
  let x' : PowerTorsion ℓ p.level (J.obj (n + 1) (p.locusRing Z')) := x
  have hx' : J.d (n + 1) _ x'.val = 0 :=
    (PowerTorsion.val_map_rfl _ x').symm.trans (congr_arg PowerTorsion.val hx)
  have hpl : p.level = q.level := hl q
  obtain ⟨y, hNy, hy, z, hNz, hz⟩ := (hJ q).surjective (n + 1) x'.val (hpl ▸ x'.pow_smul_val) hx'
  let y' : PowerTorsion ℓ q.level (J.obj (n + 1) (q.locusRing Z)) := .mk y hNy
  let z' : PowerTorsion ℓ p.level (J.obj n (p.locusRing Z')) := .mk z (hpl.symm ▸ hNz)
  have hy' : ((a.homEquiv _ _ (t (n + 1))).hom.app (op q) y' : PowerTorsion ℓ p.level
      (J.obj (n + 1) (p.locusRing Z'))).val = J.map (n + 1) (locusUnit adj h q) y := by
    rw [a.homEquiv_unit]
    let r : PowerTorsion ℓ p.level (J.obj (n + 1) (((chartMap hφ).obj p).locusRing Z)) :=
      torsionRestriction Z J.toFlasqueComplex (n + 1) u (adj.counit.app q) y'
    have hr : r.val = J.map (n + 1) (Chart.locusAlgHom Z (adj.counit.app q)) y :=
      val_torsionRestriction_of_power_eq _ u (hp q) hpl y'
    exact (PowerTorsion.val_map_rfl _ r).trans ((congrArg _ hr).trans (J.map_comp _ _ _ y).symm)
  refine ⟨y', z', PowerTorsion.ext ((map_add _ _ _).trans
    ((congr($hy' + $(PowerTorsion.val_map_rfl _ z'))).trans (sub_eq_iff_eq_add'.1 hz.symm).symm)),
      fun P ↦ ?_⟩
  obtain ⟨q', f, hf, hP, w, hw⟩ := exists_isEtale_torsionRestriction_eq u J n (x := y') hy P
  exact ⟨q', f, ⟨w, hw⟩, hf, hP⟩

variable [IsAlgClosed F] (b : ℤ)

/-- The constant sheaf on a closed substack has no higher direct images, if closed subschemes of the
fibre products have the same cohomology as closed subschemes of the charts. -/
theorem isPushAcyclic_constantSheaf
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    (hp : ∀ q, (adj.counit.app q).power = 0) (hl : ∀ q, (v.obj q).level = q.level)
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) (locusUnit adj h q)) :
    IsPushAcyclic (inverseImage hφ ℤ_[ℓ]) (ObjectProperty.ofObj fun p : Chart T F ↦
      Sheaf.freeYoneda (etaleTopology T F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) 0
        (constantSheaf F ℓ Z' b) := by
  let u := (isUnit_natCard k ℓ).unit ^ (1 - b)
  have h := isPushAcyclic_of_exact (d := 0) (adjointSectionsAdjunction ℤ_[ℓ] adj)
    liftsLocally_freeYoneda (torsionResolution S F Z' u J)
      (by
        rintro _ ⟨q⟩ m n x
        let i := inverseImageFreeIso ℤ_[ℓ] adj q
        simpa using (congrArg ((Ext.mk₀ i.inv).comp · (zero_add _))
          (ext_freeYoneda_torsionSheaf_eq_zero
            ((Ext.mk₀ i.hom).comp x (zero_add _)))).trans (Ext.comp_zero ..))
      fun n ↦ exact_adjointSections u hp hl hJ (n + 0)
  exact h.of_iso (asIso (cocycleFunction F ℓ Z' J b))

end Torsion

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {ι : Type}

namespace Map.IsAffineBundle

variable (hφ : φ.IsAffineBundle ι) [Finite ι] (q : Chart T F)

instance : Algebra.FiniteType F (MvPolynomial ι q.ring) :=
  .trans (inferInstance : Algebra.FiniteType F q.ring) inferInstance

/-- The fibre product of an affine bundle with a chart: the functions are polynomials. -/
def chart : Chart S F := (hφ q.ring q.point).choose_spec.choose_spec.chart

/-- The projection to the chart. -/
def projection : (chartMap hφ.isSmooth).obj (hφ.chart q) ⟶ q :=
  (hφ q.ring q.point).choose_spec.choose_spec.projection hφ.isSmooth

theorem bijective_projection (p : Chart S F) :
    Function.Bijective fun f : p ⟶ hφ.chart q ↦ (chartMap hφ.isSmooth).map f ≫ hφ.projection q :=
  (hφ q.ring q.point).choose_spec.choose_spec.bijective_projection hφ.isSmooth p

variable {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M) (Z : Set (SemiInvariant T))

/-- The locally constant functions on an affine bundle over a chart are those on the chart. -/
theorem bijective_map_projection :
    Function.Bijective ((locallyConstantSheaf F M θ Z).obj.map (hφ.projection q).op) :=
  bijective_map_locallyConstantSheaf M θ Z (f := hφ.projection q) rfl
    (ρ := (MvPolynomial.aeval (0 : ι → q.ring)).toRingHom)
    (RingHom.ext fun _ ↦ MvPolynomial.aeval_C _ _) fun P _ ↦ isPrime_map_mvPolynomial P

variable (F)

/-- The fibre products with the charts of the target. -/
def adjunction : chartMap (F := F) hφ.isSmooth ⊣
    chartPullback hφ.isSmooth hφ.projection hφ.bijective_projection :=
  chartAdjunction _ _ _

variable {F} in
theorem counit_adjunction : (hφ.adjunction F).counit.app q = hφ.projection q :=
  (congrArg (· ≫ hφ.projection q) ((chartMap hφ.isSmooth).map_id _)).trans (Category.id_comp _)

/-- The locally constant functions on the target are the direct image of those on an affine
bundle. -/
theorem isIso_unit_locallyConstantSheaf : IsIso
    ((adjointSectionsAdjunction R (hφ.adjunction F)).unit.app (locallyConstantSheaf F M θ Z)) :=
  QuotientStack.isIso_unit_locallyConstantSheaf M θ Z _ fun q ↦
    (hφ.counit_adjunction q).symm ▸ hφ.bijective_map_projection q M θ Z

omit M θ in
variable {F} in
theorem locusIdeal_chart : ((chartMap hφ.isSmooth).obj (hφ.chart q)).locusIdeal Z =
    (q.locusIdeal Z).map (MvPolynomial.C : q.ring →+* MvPolynomial ι q.ring) := by
  let p := (chartMap hφ.isSmooth).obj (hφ.chart q)
  let f : p ⟶ q := hφ.projection q
  let I : Ideal (MvPolynomial ι q.ring) := (q.locusIdeal Z).map MvPolynomial.C
  let π : MvPolynomial ι q.ring →+* MvPolynomial ι q.ring ⧸ I := Ideal.Quotient.mk I
  have hπ (a : MvPolynomial ι q.ring) : π a = 0 ↔ a ∈ I := Ideal.Quotient.eq_zero_iff_mem
  refine le_antisymm (fun (a : MvPolynomial ι q.ring) ha ↦ (hπ a).1 ?_)
    (Ideal.map_le_iff_le_comap.2 fun a ha ↦ Chart.algHom_mem_locusIdeal Z f ha)
  exact Chart.map_eq_zero_of_mem_locusIdeal Z f π
    (fun b hb ↦ (hπ _).2 (Ideal.mem_map_of_mem _ hb)) ha

variable {F} in
/-- An affine bundle over a chart has the same cohomology as the chart. -/
theorem isTorsionEquiv_projection [IsAlgClosed F] (J : UnitsResolution.{0, 0} k) {N : ℕ}
    (hN : (N : F) ≠ 0) : J.IsTorsionEquiv N (Chart.locusAlgHom Z (hφ.projection q)) := by
  let p := (chartMap hφ.isSmooth).obj (hφ.chart q)
  let I := q.locusIdeal Z
  let I' : Ideal (MvPolynomial ι q.ring) := p.locusIdeal Z
  have hI : I.map (MvPolynomial.C : q.ring →+* MvPolynomial ι q.ring) = I' :=
    (hφ.locusIdeal_chart q Z).symm
  let e : MvPolynomial ι (q.ring ⧸ I) ≃ₐ[k] MvPolynomial ι q.ring ⧸ I' :=
    ((MvPolynomial.quotientEquivQuotientMvPolynomial I).restrictScalars k).trans
      (Ideal.quotientEquivAlgOfEq k hI)
  have h := (FlasqueComplex.isTorsionEquiv_algEquiv e).comp
    (J.isTorsionEquiv_mvPolynomial hN (q.locusRing Z) ι)
  let g : q.ring ⧸ I →ₐ[k] MvPolynomial ι q.ring ⧸ I' := Chart.locusAlgHom Z (hφ.projection q)
  have hg : g = (e : MvPolynomial ι (q.ring ⧸ I) →ₐ[k] MvPolynomial ι q.ring ⧸ I').comp
      (IsScalarTower.toAlgHom k (q.ring ⧸ I) (MvPolynomial ι (q.ring ⧸ I))) := by
    refine AlgHom.ext fun a ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (congrArg (Ideal.quotientEquivAlgOfEq k hI)
      ((MvPolynomial.quotientEquivQuotientMvPolynomial I).commutes a)).symm
  exact (congrArg (J.IsTorsionEquiv N) hg).mpr h

/-- The constant sheaves have no higher direct images along an affine bundle. -/
theorem isPushAcyclic_constantSheaf [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (b : ℤ)
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] :
    IsPushAcyclic (inverseImage hφ.isSmooth ℤ_[ℓ]) (ObjectProperty.ofObj fun p : Chart T F ↦
      Sheaf.freeYoneda (etaleTopology T F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) 0
        ((inverseImage hφ.isSmooth ℤ_[ℓ]).obj (constantSheaf F ℓ Z b)) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  let Z' := (fun c : SemiInvariant T ↦ c.pullback φ) '' Z
  have h : ∀ c ∈ Z, c.pullback φ ∈ Z' := fun c hc ↦ ⟨c, hc, rfl⟩
  have := isIso_locallyConstantPullback (F := F) (hφ := hφ.isSmooth) h
    (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])})))
    (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) subset_rfl
  refine (QuotientStack.isPushAcyclic_constantSheaf (adj := hφ.adjunction F) (h := h) (J := J) b
    (fun q ↦ ?_) (fun q ↦ rfl) fun q ↦ ?_).of_iso
      (asIso (locallyConstantPullback hφ.isSmooth h _ _)).symm
  · rw [hφ.counit_adjunction]
    rfl
  · have h₁ := hφ.isTorsionEquiv_projection q Z J (N := ℓ ^ q.level) (by
      rw [Nat.cast_pow, ← map_natCast (algebraMap k F)]
      exact pow_ne_zero _ ((map_ne_zero _).2 (NeZero.ne _)))
    rw [locusUnit, hφ.counit_adjunction]
    exact (FlasqueComplex.isTorsionEquiv_algEquiv (AlgEquiv.ofBijective _
      ⟨injective_locusPullback h subset_rfl _, surjective_locusPullback h _⟩)).comp h₁

end Map.IsAffineBundle

end WebsterWilliamson.QuotientStack
