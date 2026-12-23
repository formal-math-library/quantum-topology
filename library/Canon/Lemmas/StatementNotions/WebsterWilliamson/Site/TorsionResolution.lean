import Canon.Lemmas.StatementNotions.EtaleCohomology.EtaleLift
import Canon.Lemmas.StatementNotions.EtaleCohomology.Torsion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionSheaf

/-!
# The complex of torsion sheaves

The torsion elements of a resolution of the units form a complex of sheaves on the charts of a
quotient stack that is exact in positive degrees, if `ℓ` is invertible: étale algebras over a closed
subscheme of a chart lift locally to étale algebras over the chart.

## Main definitions and results

* `WebsterWilliamson.QuotientStack.torsionDifferential`: the differentials.
* `WebsterWilliamson.QuotientStack.torsionCycles`: the sheaves of the cocycles.
* `WebsterWilliamson.QuotientStack.shortExact_torsionCycles`: exactness in positive degrees.
-/

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (Z : Set (SemiInvariant S)) {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

section Differential

variable (J : FlasqueComplex.{0, 0} k) (n : ℕ)

theorem torsionRestriction_map_d {p q : Chart S F} (f : p ⟶ q)
    (x : PowerTorsion ℓ q.level (J.obj n (q.locusRing Z))) :
    torsionRestriction Z J (n + 1) u f (PowerTorsion.map le_rfl (J.d n _) x) =
      PowerTorsion.map le_rfl (J.d n _) (torsionRestriction Z J n u f x) := by
  have h : (J.map (n + 1) (Chart.locusAlgHom Z f)).comp (J.d n _) =
      (J.d n _).comp (J.map n (Chart.locusAlgHom Z f)) :=
    AddMonoidHom.ext fun y ↦ (J.d_map n _ y).symm
  simp only [torsionRestriction, LinearMap.smul_apply, map_smul, PowerTorsion.map_map, h]

variable (S F) in
/-- The differentials of the torsion sheaves. -/
def torsionDifferential : torsionSheaf S F Z J n u ⟶ torsionSheaf S F Z J (n + 1) u :=
  ⟨{ app p := ModuleCat.ofHom (PowerTorsion.map le_rfl (J.d n (p.unop.locusRing Z)))
     naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (torsionRestriction_map_d Z u J n f.unop x).symm }⟩

theorem torsionDifferential_comp :
    torsionDifferential S F Z u J n ≫ torsionDifferential S F Z u J (n + 1) = 0 := by
  ext p x
  let x' : PowerTorsion ℓ p.unop.level (J.obj n (p.unop.locusRing Z)) := x
  refine PowerTorsion.ext ((PowerTorsion.val_map_rfl _ _).trans ?_)
  exact (congr_arg (J.d (n + 1) _) (PowerTorsion.val_map_rfl _ x')).trans (J.d_d _ _)

end Differential

variable [NeZero (ℓ : k)] (J : UnitsResolution.{0, 0} k) (n : ℕ)

variable {Z} in
/-- Torsion cocycles of positive degree are locally coboundaries of torsion elements. -/
theorem exists_isEtale_torsionRestriction_eq {p : Chart S F}
    {x : PowerTorsion ℓ p.level (J.obj (n + 1) (p.locusRing Z))} (hx : J.d (n + 1) _ x.val = 0)
    (P : PrimeSpectrum p.ring) : ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∃ y : PowerTorsion ℓ q.level (J.obj n (q.locusRing Z)),
          PowerTorsion.map le_rfl (J.d n _) y =
            torsionRestriction Z J.toFlasqueComplex (n + 1) u f x := by
  by_cases hP : p.locusIdeal Z ≤ P.asIdeal
  · have hℓ : IsUnit ((ℓ ^ p.level : ℕ) : p.locusRing Z) := by
      have : IsUnit ((ℓ ^ p.level : ℕ) : k) := by
        rw [Nat.cast_pow]
        exact (isUnit_iff_ne_zero.2 (NeZero.ne (ℓ : k))).pow _
      simpa using this.map (algebraMap k (p.locusRing Z))
    obtain ⟨T, _, _, _, _, _, _, y, hy, hyx⟩ := J.exists_cover_torsion
      (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) hℓ x.pow_smul_val hx
    obtain ⟨P', hP'⟩ : ∃ P' : PrimeSpectrum (p.locusRing Z),
        P'.comap (Ideal.Quotient.mk (p.locusIdeal Z)) = P := by
      have := range_comap_of_surjective _ (Ideal.Quotient.mk (p.locusIdeal Z))
        Ideal.Quotient.mk_surjective
      rw [Ideal.mk_ker] at this
      exact this.ge hP
    obtain ⟨Q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := p.locusRing Z) (B := T) P'
    let : Algebra p.ring T := Algebra.compHom T (Ideal.Quotient.mk (p.locusIdeal Z))
    have : IsScalarTower p.ring (p.locusRing Z) T := .of_algebraMap_eq' rfl
    obtain ⟨B, _, _, _, P', hQ, ⟨ψ⟩⟩ := exists_etale_algHom_quotient (p.locusIdeal Z) T Q
    let q := p.ofEtale B
    let f : q ⟶ p := p.ofEtaleMap B
    let g : B →+* q.locusRing Z := Ideal.Quotient.mk (q.locusIdeal Z)
    have hg : ∀ b ∈ (p.locusIdeal Z).map (algebraMap p.ring B), g b = 0 := fun b hb ↦ by
      refine (Ideal.map_le_iff_le_comap (K := RingHom.ker g)).2 (fun a ha ↦ ?_) hb
      change Chart.locusAlgHom Z f (Ideal.Quotient.mk _ a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    let φ : T →+* q.locusRing Z := (Ideal.Quotient.lift _ g hg).comp ψ.toRingHom
    have hφ (a : p.locusRing Z) : φ (algebraMap (p.locusRing Z) T a) = Chart.locusAlgHom Z f a := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact congr_arg (Ideal.Quotient.lift _ g hg) (ψ.commutes a)
    let φ' : T →ₐ[k] q.locusRing Z := ⟨φ, fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k (p.locusRing Z) T]
      exact (hφ _).trans (AlgHom.commutes _ c)⟩
    have hφ' : φ'.comp (IsScalarTower.toAlgHom k (p.locusRing Z) T) = Chart.locusAlgHom Z f :=
      AlgHom.ext hφ
    have hf := p.isEtale_ofEtaleMap B
    refine ⟨q, f, hf, ⟨P', hQ.trans hP'⟩, .mk (J.map n φ' y) ?_, PowerTorsion.ext ?_⟩
    · rw [← map_nsmul, hf.level_eq, hy, map_zero]
    · rw [PowerTorsion.val_map_rfl, PowerTorsion.val_mk, J.d_map, hyx, ← J.map_comp, hφ',
        val_torsionRestriction_of_isEtale _ _ _ _ hf]
  · obtain ⟨c, hc, hcP⟩ := SetLike.not_le_iff_exists.1 hP
    let f := p.ofEtaleMap (Localization.Away c)
    have hu : IsUnit (f.algHom c) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
    have : Subsingleton ((p.ofEtale (Localization.Away c)).locusRing Z) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.eq_top_of_isUnit_mem _
        (Chart.algHom_mem_locusIdeal Z f hc) hu)
    have := J.subsingleton_obj (n + 1) ((p.ofEtale (Localization.Away c)).locusRing Z)
    refine ⟨_, f, p.isEtale_ofEtaleMap _, ?_, 0, PowerTorsion.ext (Subsingleton.elim _ _)⟩
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away c) c).ge hcP

variable (S F) in
/-- The torsion cocycles in degree `n`. -/
abbrev torsionCycles (J : FlasqueComplex.{0, 0} k) (n : ℕ) :
    Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) :=
  kernelSheaf (torsionDifferential S F Z u J n)

variable (S F) in
/-- The torsion cocycles of a resolution of the units in degree `n + 1` are the quotient of the
torsion elements by the torsion cocycles in degree `n`. -/
theorem shortExact_torsionCycles :
    (ShortComplex.mk (kernelSheafι (torsionDifferential S F Z u J.toFlasqueComplex n))
      (kernelSheafLift (torsionDifferential_comp Z u J.toFlasqueComplex n))
      (kernelSheafι_lift _)).ShortExact := by
  refine shortExact_kernelSheaf _ fun p x hx ↦
    ⟨Presheaf.imageSieve (torsionDifferential S F Z u J.toFlasqueComplex n).hom x, fun P ↦ ?_,
      fun q f hf ↦ hf⟩
  let x' : PowerTorsion ℓ p.level (J.obj (n + 1) (p.locusRing Z)) := x
  have hx' : J.d (n + 1) _ x'.val = 0 :=
    (PowerTorsion.val_map_rfl _ x').symm.trans (congr_arg PowerTorsion.val hx)
  obtain ⟨q, f, hf, hP, y, hy⟩ := exists_isEtale_torsionRestriction_eq u J n hx' P
  exact ⟨q, f, ⟨y, hy⟩, hf, hP⟩

end WebsterWilliamson.QuotientStack
