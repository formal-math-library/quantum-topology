import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineAcyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LaurentCohomology

/-!
# The Kummer class of the coordinate of a line bundle

On a line bundle without its zero section, the torsion cocycles of degree one modulo the boundaries
of torsion elements are, over the base, the multiples of the Kummer class of the coordinate. So they
form a constant sheaf.

## Main definitions

* `WebsterWilliamson.QuotientStack.Character.kummerHom`: the isomorphism with the constant sheaf.

## Main results

* `WebsterWilliamson.QuotientStack.Character.injective_multiplesClass`: the order of the class.
* `WebsterWilliamson.QuotientStack.Character.exists_isEtale_multiplesClass_eq`: the class generates.
-/

open CategoryTheory StatementNotions.EtaleCohomology LaurentPolynomial Limits Opposite
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- Sections in the kernel of an exact sequence lift locally. -/
theorem exists_isEtale_app_eq_of_exact {R : Type} [Ring R]
    {C : ShortComplex (Sheaf (etaleTopology S F) (ModuleCat.{0} R))} (hC : C.Exact) {p : Chart S F}
    {x : C.X₂.obj.obj (op p)} (hx : C.g.hom.app _ x = 0) (P : PrimeSpectrum p.ring) :
    ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∃ y, C.f.hom.app (op q) y = C.X₂.obj.map f.op x := by
  have := hC.epi_kernelLift
  let i : kernelSheaf C.g ⟶ kernel C.g := kernel.lift _ _ (kernelSheafι_comp C.g)
  obtain ⟨ι, _, q, f, hf, hcov, h⟩ := exists_etale_app_eq (kernel.lift C.g C.f C.zero)
    (i.hom.app (op p) ⟨x, hx⟩)
  obtain ⟨j, hj⟩ := hcov P
  obtain ⟨y, hy⟩ := h j
  refine ⟨q j, f j, hf j, hj, y, ?_⟩
  have h₁ := congrArg ((kernel.ι C.g).hom.app (op (q j))) hy
  refine (congr(($(kernel.lift_ι C.g C.f C.zero)).hom.app (op (q j)) y)).symm.trans (h₁.trans ?_)
  refine (NatTrans.naturality_apply (kernel.ι C.g).hom (f j).op _).trans (congrArg _ ?_)
  exact congr(($(kernel.lift_ι C.g _ (kernelSheafι_comp C.g))).hom.app (op p) ⟨x, hx⟩)

namespace Character

variable (χ : Character S) {q : Chart S F} (J : UnitsResolution.{0, 0} k)

/-- The Kummer class of the coordinate, up to constants, has order `N`. -/
theorem dvd_of_zsmul_d_eq [Nontrivial q.ring] {N : ℕ} {a : (q.locusRing ∅)ˣ}
    {v : J.obj 0 ((χ.chart q).locusRing ∅)} (hv : N • v = J.ε _ (.ofMul
      (Units.map (χ.locusConstants q : q.locusRing ∅ →* _) a * χ.locusCoordinate q))) {m : ℤ}
    {w : J.obj 0 ((χ.chart q).locusRing ∅)} (hNw : N • w = 0) (h : m • J.d 0 _ v = J.d 0 _ w) :
    (N : ℤ) ∣ m := by
  let A := q.locusRing ∅
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.2 ((locusIdeal_empty q).trans_ne bot_ne_top)
  let g₀ : (χ.chart q).ring →ₐ[k] A[T;T⁻¹] :=
    χ.lift ((IsScalarTower.toAlgHom k A A[T;T⁻¹]).comp (Ideal.Quotient.mkₐ k _))
      (Units.map (algebraMap A A[T;T⁻¹] : A →* _) a⁻¹ * laurentUnit A)
  let g : (χ.chart q).locusRing ∅ →ₐ[k] A[T;T⁻¹] := Ideal.Quotient.liftₐ _ g₀ fun x hx ↦ by
    rw [locusIdeal_empty] at hx
    rw [Ideal.mem_bot.1 hx, map_zero]
  have hg : g.comp (χ.locusConstants q) = IsScalarTower.toAlgHom k A A[T;T⁻¹] :=
    Ideal.Quotient.algHom_ext _ (χ.lift_constants _ _)
  have hg' : Units.map (g : _ →* A[T;T⁻¹]) (χ.locusCoordinate q) =
      Units.map (algebraMap A A[T;T⁻¹] : A →* _) a⁻¹ * laurentUnit A :=
    χ.map_lift_coordinate _ _
  have hg'' : Units.map (g : _ →* A[T;T⁻¹]) (Units.map
      (χ.locusConstants q : q.locusRing ∅ →* (χ.chart q).locusRing ∅) a) =
      Units.map (algebraMap A A[T;T⁻¹] : A →* A[T;T⁻¹]) a := Units.ext congr($hg a)
  refine J.dvd_of_zsmul_d_eq (τ := laurentUnit A) rfl (v := J.map 0 g v) ?_ (w := J.map 0 g w) ?_ ?_
  · rw [← map_nsmul, hv, J.map_ε, map_mul, hg', hg'', map_inv, mul_inv_cancel_left]
  · rw [← map_nsmul, hNw, map_zero]
  · rw [J.d_map, J.d_map, ← h, map_zsmul]

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (u : ℤ_[ℓ]ˣ)

omit [NeZero (ℓ : k)] in
/-- The class of the coordinate has the order `ℓ ^ m` on charts of level `m`. -/
theorem injective_multiplesClass [Nontrivial q.ring] :
    Function.Injective (χ.multiplesClass u J q) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, Submodule.Quotient.mk (n : ℤ_[ℓ]) = r := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    refine ⟨r.appr q.level, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    rw [Ideal.span_singleton_pow]
    exact PadicInt.appr_spec _ _
  let v := χ.coordinateRoot ℓ J q
  have hC : (ShortComplex.mk _ _ (χ.kummerDifferential_projection F u J)).Exact :=
    ShortComplex.exact_cokernel _
  obtain ⟨P⟩ : Nonempty (PrimeSpectrum q.ring) := inferInstance
  obtain ⟨q', f, hf, ⟨P', -⟩, y, hy⟩ := exists_isEtale_app_eq_of_exact hC
    (x := kummerCocycle J ℓ q.level _ (n • v)) ((map_nsmul (χ.kummerClass u q) n v).trans
      ((Nat.cast_smul_eq_nsmul ℤ_[ℓ] n _).symm.trans hr)) P
  have : Nontrivial q'.ring := PrimeSpectrum.nontrivial P'
  let y' : PowerTorsion ℓ q'.level (J.obj 0 ((χ.chart q').locusRing ∅)) := y
  let φ := Chart.locusAlgHom ∅ (χ.chartHom f)
  have hy' : J.d 0 _ y'.val = J.map 1 φ (J.d 0 _ (n • v.1)) := by
    refine (PowerTorsion.val_map_rfl _ y').symm.trans
      ((congrArg (fun z ↦ PowerTorsion.val (Subtype.val z)) hy).trans ?_)
    exact val_torsionRestriction_of_power_eq (Z := ∅) (f := χ.chartHom f) J.toFlasqueComplex u
      hf.power_eq hf.level_eq _
  have hv : ℓ ^ q'.level • J.map 0 φ v.1 = J.ε _ (.ofMul
      (Units.map (χ.locusConstants q' : q'.locusRing ∅ →* (χ.chart q').locusRing ∅)
        (Units.map (Ideal.Quotient.mk (q'.locusIdeal ∅)).toMonoidHom (χ.value _ f.translation)) *
          χ.locusCoordinate q')) := by
    rw [← map_nsmul, hf.level_eq, χ.pow_smul_coordinateRoot, J.map_ε]
    exact congrArg (fun a ↦ J.ε _ (.ofMul a)) (χ.map_locusCoordinate f)
  have h := χ.dvd_of_zsmul_d_eq J hv (m := n) y'.pow_smul_val (by
    rw [hy', J.d_map, map_nsmul, map_nsmul, natCast_zsmul])
  rw [hf.level_eq] at h
  rw [Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[ℓ]) (Int.natCast_dvd_natCast.1 h)

variable [IsAlgClosed F]

/-- The sections of the quotient are locally multiples of the class of the coordinate. -/
theorem exists_isEtale_multiplesClass_eq (s : (χ.kummerQuotient F u J).obj.obj (op q))
    (P : PrimeSpectrum q.ring) : ∃ (q' : Chart S F) (f : q' ⟶ q), Chart.IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∃ r, χ.multiplesClass u J q' r = (χ.kummerQuotient F u J).obj.map f.op s := by
  obtain ⟨ι, _, q₁, f₁, hf₁, hcov, h⟩ := exists_etale_app_eq (χ.kummerProjection F u J) s
  obtain ⟨i, P, rfl⟩ := hcov P
  obtain ⟨z, hz⟩ := h i
  let z' : LinearMap.ker (PowerTorsion.map (ℓ := ℓ) (le_refl (q₁ i).level)
    (J.d 1 ((χ.chart (q₁ i)).locusRing ∅))) := z
  have hz' : J.d 1 _ z'.1.val = 0 :=
    (PowerTorsion.val_map_rfl _ z'.1).symm.trans (congrArg PowerTorsion.val z'.2)
  have hN : ((ℓ ^ (q₁ i).level : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (NeZero.ne _)
  obtain ⟨q', f, hf, ⟨P, rfl⟩, m, w, hw, h⟩ := exists_isEtale_eq_zsmul_add J hN
    (χ.pow_smul_coordinateRoot (ℓ := ℓ) (J := J)) z'.1.pow_smul_val hz' P
  refine ⟨q', f ≫ f₁ i, hf.comp (hf₁ i), ⟨P, rfl⟩, Submodule.Quotient.mk (m : ℤ_[ℓ]), ?_⟩
  let φ := Chart.locusAlgHom ∅ (χ.chartHom f)
  let v := (χ.coordinateRoot ℓ J (q₁ i)).1
  let c := Units.map (Ideal.Quotient.mk (q'.locusIdeal ∅)).toMonoidHom (χ.value _ f.translation)
  have hv : ℓ ^ q'.level • (m • J.map 0 φ v + w) = J.ε _ (.ofMul (Units.map (χ.locusConstants q' :
      q'.locusRing ∅ →* (χ.chart q').locusRing ∅) (c ^ m) * χ.locusCoordinate q' ^ m)) := by
    have h₁ : ℓ ^ q'.level • J.map 0 φ v = J.ε _ (.ofMul (Units.map (χ.locusConstants q' :
        q'.locusRing ∅ →* (χ.chart q').locusRing ∅) c * χ.locusCoordinate q')) := by
      rw [← map_nsmul, hf.level_eq, χ.pow_smul_coordinateRoot, J.map_ε]
      exact congrArg (fun a ↦ J.ε _ (.ofMul a)) (χ.map_locusCoordinate f)
    rw [smul_add, hf.level_eq, hw, add_zero, ← hf.level_eq, smul_comm, h₁, ← map_zsmul,
      ← ofMul_zpow, mul_zpow, map_zpow]
  have hz₁ : (χ.kummerQuotient F u J).obj.map (f ≫ f₁ i).op s =
      χ.kummerClass u q' ⟨_, mem_rootGroup.2 ⟨_, hv.symm⟩⟩ := by
    have h₂ : (χ.kummerQuotient F u J).obj.map (f ≫ f₁ i).op s =
        (χ.kummerQuotient F u J).obj.map f.op ((χ.kummerProjection F u J).hom.app _ z) :=
      (congr($((χ.kummerQuotient F u J).obj.map_comp (f₁ i).op f.op) s)).trans
        (congrArg ((χ.kummerQuotient F u J).obj.map f.op) hz.symm)
    refine h₂.trans ((NatTrans.naturality_apply (χ.kummerProjection F u J).hom f.op z).symm.trans
      (congrArg (χ.cocycleClass u q') (Subtype.ext (PowerTorsion.ext ?_))))
    refine (val_torsionRestriction_of_power_eq (Z := ∅) (f := χ.chartHom f) J.toFlasqueComplex u
      hf.power_eq hf.level_eq z'.1).trans (h.trans ?_)
    rw [← map_zsmul, ← map_add]
    rfl
  rw [hz₁, χ.kummerClass_eq_zsmul u hv]
  exact Int.cast_smul_eq_zsmul ℤ_[ℓ] m _

instance : Presheaf.IsLocallyInjective (etaleTopology S F) (χ.coordinateClass (F := F) u J) where
  equalizerSieve_mem {p} x y h P := by
    have : Nontrivial p.unop.ring := PrimeSpectrum.nontrivial P
    obtain rfl := χ.injective_multiplesClass J u h
    exact ⟨_, 𝟙 _, rfl, .id, P, rfl⟩

instance : Presheaf.IsLocallySurjective (etaleTopology S F) (χ.coordinateClass (F := F) u J) where
  imageSieve_mem {p} s P := by
    obtain ⟨q', f, hf, hP, r, hr⟩ := χ.exists_isEtale_multiplesClass_eq J u s P
    exact ⟨q', f, ⟨r, hr⟩, hf, hP⟩

variable {u} (ℓ) {b : ℤ} (hu : (isUnit_natCard k ℓ).unit ^ (-b) = u)

omit [IsAlgClosed F] in
include hu in
theorem exists_kummerHom : ∃ f : constantSheaf F ℓ ∅ b ⟶ χ.kummerQuotient F u J,
    ∀ (q : Chart S F) (r : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ q.level),
      f.hom.app (op q) (LocallyConstant.const (q.locus ∅) r) = χ.multiplesClass u J q r := by
  subst hu
  obtain ⟨f, hf⟩ := (bijective_constantHom _ _ _).2
    (χ.coordinateClass (F := F) ((isUnit_natCard k ℓ).unit ^ (-b)) J)
  exact ⟨f, fun q r ↦ congr(($hf).app (op q) r)⟩

/-- The map that takes the constant function one to the class of the coordinate. -/
def kummerHom : constantSheaf F ℓ ∅ b ⟶ χ.kummerQuotient F u J :=
  (χ.exists_kummerHom J ℓ hu).choose

omit [IsAlgClosed F] in
theorem kummerHom_const (q : Chart S F) (r : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ q.level) :
    (χ.kummerHom J ℓ hu).hom.app (op q) (LocallyConstant.const (q.locus ∅) r) =
      χ.multiplesClass u J q r :=
  (χ.exists_kummerHom J ℓ hu).choose_spec q r

instance : IsIso (χ.kummerHom (F := F) J ℓ hu) := by
  subst hu
  have h : constantHom _ _ ≫ (χ.kummerHom (F := F) J ℓ rfl).hom =
      χ.coordinateClass ((isUnit_natCard k ℓ).unit ^ (-b)) J :=
    NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext (LinearMap.ext
      (χ.kummerHom_const J ℓ rfl q.unop)))
  have h₁ := (etaleTopology S F).W_of_isLocallyBijective
    (χ.coordinateClass (F := F) ((isUnit_natCard k ℓ).unit ^ (-b)) J)
  rw [← h] at h₁
  exact ((etaleTopology S F).W_sheafToPresheaf_map_iff_isIso _).1
    ((etaleTopology S F).W.of_precomp _ _ ((etaleTopology S F).W_of_isLocallyBijective
      (constantHom _ _)) h₁)

end Character

end WebsterWilliamson.QuotientStack
