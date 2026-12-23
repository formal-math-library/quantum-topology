import Canon.Lemmas.StatementNotions.EtaleCohomology.FamilyRetraction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PowerTorsion

/-!
# Torsion sheaves on a quotient stack

Let `J` be a flasque complex of functors on algebras, such as an injective resolution of the units.
Its torsion elements on the closed subscheme of a chart where given functions vanish form a complex
of sheaves of modules over the `ℓ`-adic integers on the charts. The level of a chart is the power of
`ℓ` that kills the elements, and a unit `u` twists the action of the Frobenius automorphism.

## Main definitions

* `WebsterWilliamson.QuotientStack.torsionSheaf`: the sheaf in degree `n`.
-/

open CategoryTheory TensorProduct StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (Z : Set (SemiInvariant S)) (J : FlasqueComplex.{0, 0} k) (n : ℕ)
  {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

/-- The map of torsion elements that a morphism of charts induces. -/
def torsionRestriction {p q : Chart S F} (f : p ⟶ q) :
    PowerTorsion ℓ q.level (J.obj n (q.locusRing Z)) →ₗ[ℤ_[ℓ]]
      PowerTorsion ℓ p.level (J.obj n (p.locusRing Z)) :=
  ((u ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
    PowerTorsion.map f.level_le (J.map n (Chart.locusAlgHom Z f))

theorem torsionRestriction_id {p : Chart S F}
    (x : PowerTorsion ℓ p.level (J.obj n (p.locusRing Z))) :
    torsionRestriction Z J n u (𝟙 p) x = x := by
  have h : J.map n (Chart.locusAlgHom Z (𝟙 p)) = .id _ :=
    AddMonoidHom.ext fun y ↦ by rw [Chart.locusAlgHom_id, J.map_id, AddMonoidHom.id_apply]
  rw [torsionRestriction, h, Chart.power_id, zpow_zero, Units.val_one, one_smul]
  exact PowerTorsion.map_id x

theorem torsionRestriction_comp {p q r : Chart S F} (f : p ⟶ q) (g : q ⟶ r)
    (x : PowerTorsion ℓ r.level (J.obj n (r.locusRing Z))) :
    torsionRestriction Z J n u (f ≫ g) x =
      torsionRestriction Z J n u f (torsionRestriction Z J n u g x) := by
  have h : J.map n (Chart.locusAlgHom Z (f ≫ g)) =
      (J.map n (Chart.locusAlgHom Z f)).comp (J.map n (Chart.locusAlgHom Z g)) :=
    AddMonoidHom.ext fun y ↦ by rw [Chart.locusAlgHom_comp, J.map_comp, AddMonoidHom.comp_apply]
  simp only [torsionRestriction, h, Chart.power_comp, zpow_add, Units.val_mul, mul_smul,
    LinearMap.smul_apply, map_smul, PowerTorsion.map_map]
  exact smul_comm _ _ _

/-- The underlying element of a restriction is an integral multiple of the image. -/
theorem val_torsionRestriction {p q : Chart S F} (f : p ⟶ q)
    (x : PowerTorsion ℓ q.level (J.obj n (q.locusRing Z))) : (torsionRestriction Z J n u f x).val =
      (((u ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).appr p.level * ℓ ^ (q.level - p.level)) •
        J.map n (Chart.locusAlgHom Z f) x.val := by
  rw [mul_smul]
  exact PowerTorsion.val_smul _ _

/-- The restriction along an étale morphism is the image. -/
theorem val_torsionRestriction_of_isEtale {p q : Chart S F} {f : p ⟶ q} (hf : Chart.IsEtale f)
    (x : PowerTorsion ℓ q.level (J.obj n (q.locusRing Z))) :
    (torsionRestriction Z J n u f x).val = J.map n (Chart.locusAlgHom Z f) x.val := by
  rw [torsionRestriction, hf.power_eq, zpow_zero, Units.val_one, one_smul, PowerTorsion.val_map,
    hf.level_eq, Nat.sub_self, pow_zero, one_smul]

variable (S F) in
/-- The presheaf of the torsion elements of a flasque complex. -/
def torsionPresheaf : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ] where
  obj p := .of ℤ_[ℓ] (PowerTorsion ℓ p.unop.level (J.obj n (p.unop.locusRing Z)))
  map f := ModuleCat.ofHom (torsionRestriction Z J n u f.unop)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ torsionRestriction_id Z J n u x
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    torsionRestriction_comp Z J n u g.unop f.unop x

variable {Z} in
/-- The functions on the closed subscheme of an étale base change, as functions on the base change
of the closed subscheme. -/
theorem exists_locusRing_baseChange {p q r s : Chart S F} {h' : s ⟶ r} {f' : s ⟶ q} {g : r ⟶ p}
    {f : q ⟶ p} (H : Chart.IsBaseChange h' f' g f) {B : Type} [CommRing B] [Algebra k B]
    (a : r.locusRing Z →ₐ[k] B) (b : q.ring →ₐ[k] B)
    (hab : (a.comp (Ideal.Quotient.mkₐ k _)).comp g.algHom = b.comp f.algHom) :
    ∃ c : s.locusRing Z →ₐ[k] B, c.comp (Chart.locusAlgHom Z h') = a ∧
      (c.comp (Ideal.Quotient.mkₐ k _)).comp f'.algHom = b := by
  obtain ⟨c, ⟨hc₁, hc₂⟩, -⟩ := H.2 B (a.comp (Ideal.Quotient.mkₐ k _)) b hab
  refine ⟨Ideal.Quotient.liftₐ _ c fun x hx ↦ Chart.map_eq_zero_of_mem_locusIdeal Z h' c.toRingHom
    (fun y hy ↦ ?_) hx, Ideal.Quotient.algHom_ext _ hc₁, hc₂⟩
  have h := congr($hc₁ y)
  refine h.trans ?_
  change a (Ideal.Quotient.mk _ y) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]

/-- A covering sieve contains a finite étale cover. -/
theorem exists_finite_etale_cover {p : Chart S F} {R : Sieve p} (hR : R ∈ etaleTopology S F p) :
    ∃ (ι : Type) (_ : Finite ι) (q : ι → Chart S F) (f : ∀ i, q i ⟶ p), (∀ i, R (f i)) ∧
      (∀ i, Chart.IsEtale (f i)) ∧
        ∀ P, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (f i).algHom.toRingHom) := by
  choose q f hf hf' hP using hR
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun P ↦ Set.range (PrimeSpectrum.comap (f P).algHom.toRingHom))
    (fun P ↦ (hf' P).isOpenMap_comap.isOpen_range) fun P _ ↦ Set.mem_iUnion.2 ⟨P, hP P⟩
  refine ⟨t, inferInstance, fun i ↦ q i, fun i ↦ f i, fun i ↦ hf i, fun i ↦ hf' i, fun P ↦ ?_⟩
  obtain ⟨i, hi, hP⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ P))
  exact ⟨⟨i, hi⟩, hP⟩

theorem isSheaf_torsionPresheaf :
    Presheaf.IsSheaf (etaleTopology S F) (torsionPresheaf S F Z J n u) := by
  refine isSheaf_of_isSheaf_forget fun p R hR x hx ↦ ?_
  let x' {q : Chart S F} (f : q ⟶ p) (hf : R f) :
    PowerTorsion ℓ q.level (J.obj n (q.locusRing Z)) := x f hf
  obtain ⟨ι, _, q, f, hf, hf', hcov⟩ := exists_finite_etale_cover hR
  let (i : ι) : Algebra p.ring (q i).ring := (f i).algHom.toRingHom.toAlgebra
  have (i : ι) : Algebra.Etale p.ring (q i).ring := (hf' i).etale
  obtain ⟨ρ, h₁, h₂⟩ := J.exists_retraction_family n p.ring (fun i ↦ (q i).ring) hcov
  have (i : ι) : IsScalarTower k p.ring (q i).ring :=
    .of_algebraMap_eq fun c ↦ ((f i).algHom.commutes c).symm
  -- functions on the closed subschemes of the cover
  let β (E : Type) [CommRing E] [Algebra k E] [Algebra p.ring E] [IsScalarTower k p.ring E]
      (i : ι) : (q i).ring →ₐ[k] E ⊗[p.ring] (q i).ring :=
    (Algebra.TensorProduct.includeRight (R := p.ring) (A := E)).restrictScalars k
  have hβ (E : Type) [CommRing E] [Algebra k E] [Algebra p.ring E] [IsScalarTower k p.ring E]
      (i : ι) (a : p.ring) : β E i ((f i).algHom a) = algebraMap p.ring E a ⊗ₜ 1 :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm
  let α (i : ι) : (q i).locusRing Z →ₐ[k] p.locusRing Z ⊗[p.ring] (q i).ring :=
    Ideal.Quotient.liftₐ _ (β _ i) fun a ha ↦ Chart.map_eq_zero_of_mem_locusIdeal Z (f i)
      (β _ i).toRingHom (fun b hb ↦ (hβ _ i b).trans (by
        rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hb,
          TensorProduct.zero_tmul])) ha
  let a₀ : J.obj n (p.locusRing Z) := ρ (p.locusRing Z) fun i ↦ J.map n (α i) (x' (f i) (hf i)).val
  have key {r : Chart S F} (g : r ⟶ p) (hg : R g) :
      (((u ^ g.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).appr r.level * ℓ ^ (p.level - r.level)) •
        J.map n (Chart.locusAlgHom Z g) a₀ = (x' g hg).val := by
    let : Algebra p.ring (r.locusRing Z) :=
      ((Ideal.Quotient.mk (r.locusIdeal Z)).comp g.algHom.toRingHom).toAlgebra
    have : IsScalarTower k p.ring (r.locusRing Z) :=
      .of_algebraMap_eq fun c ↦ congr_arg (Ideal.Quotient.mk _) (g.algHom.commutes c).symm
    let φ : p.locusRing Z →ₐ[p.ring] r.locusRing Z :=
      { (Chart.locusAlgHom Z g).toRingHom with commutes' := fun _ ↦ rfl }
    refine (congr_arg (_ • ·) (h₂ _ _ φ fun i ↦ J.map n (α i) (x' (f i) (hf i)).val)).trans ?_
    rw [← map_nsmul]
    refine (congr_arg (ρ _) (funext fun i ↦ ?_)).trans (h₁ _ (x' g hg).val)
    obtain ⟨s, h', f'', hh', H⟩ := (hf' i).exists_isBaseChange g
    obtain ⟨c, hc₁, hc₂⟩ := exists_locusRing_baseChange H
      (Algebra.TensorProduct.includeLeft : r.locusRing Z →ₐ[k] r.locusRing Z ⊗[p.ring] (q i).ring)
      (β _ i) (AlgHom.ext fun a ↦ (hβ _ i a).symm)
    have e : ((Algebra.TensorProduct.map φ (AlgHom.id p.ring (q i).ring)).restrictScalars k).comp
        (α i) = c.comp (Chart.locusAlgHom Z f'') := by
      refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun b ↦ Eq.trans ?_ congr($hc₂ b).symm)
      exact (Algebra.TensorProduct.map_tmul _ _ 1 b).trans (congr_arg (· ⊗ₜ b) (map_one φ))
    have hp : f''.power = g.power := by
      have : h'.power + g.power = f''.power + (f i).power := congr_arg Chart.Hom.power H.1
      rw [hh'.power_eq, (hf' i).power_eq] at this
      lia
    have hl : (q i).level - s.level = p.level - r.level := by rw [(hf' i).level_eq, hh'.level_eq]
    have hx' : torsionRestriction Z J n u h' (x' g hg) =
      torsionRestriction Z J n u f'' (x' (f i) (hf i)) := hx h' f'' hg (hf i) H.1
    replace hx' := congr_arg PowerTorsion.val hx'
    rw [val_torsionRestriction_of_isEtale Z J n u hh', val_torsionRestriction, hp, hl,
      hh'.level_eq] at hx'
    rw [← hc₁, J.map_comp, hx', map_nsmul, ← J.map_comp, ← e, J.map_comp]
    rfl
  have ha₀ : ℓ ^ p.level • a₀ = 0 := by
    rw [← map_nsmul]
    refine (congr_arg (ρ _) (funext fun i ↦ ?_)).trans (map_zero (ρ _))
    change ℓ ^ p.level • J.map n (α i) (x' (f i) (hf i)).val = 0
    rw [← map_nsmul, ← (hf' i).level_eq, PowerTorsion.pow_smul_val, map_zero]
  refine ⟨(PowerTorsion.mk a₀ ha₀ : PowerTorsion ℓ p.level (J.obj n (p.locusRing Z))),
    fun r g hg ↦ PowerTorsion.ext ((val_torsionRestriction Z J n u g _).trans (key g hg)),
    fun t ht ↦ PowerTorsion.ext ?_⟩
  let t' : PowerTorsion ℓ p.level (J.obj n (p.locusRing Z)) := t
  refine (h₁ _ t'.val).symm.trans (congr_arg (ρ _) (funext fun i ↦ ?_))
  have e : (Algebra.TensorProduct.includeLeft : p.locusRing Z →ₐ[k] p.locusRing Z ⊗[p.ring]
      (q i).ring) = (α i).comp (Chart.locusAlgHom Z (f i)) :=
    Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a ↦ (hβ _ i a).symm)
  have h : J.map n (Chart.locusAlgHom Z (f i)) t'.val = (x' (f i) (hf i)).val :=
    (val_torsionRestriction_of_isEtale Z J n u (hf' i) t').symm.trans
      (congr_arg PowerTorsion.val (ht (f i) (hf i)))
  rw [e, J.map_comp, h]

variable (S F) in
/-- The sheaf of the torsion elements of a flasque complex in degree `n`, on the closed subschemes
of the charts where the functions in `Z` vanish. -/
def torsionSheaf : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) :=
  ⟨torsionPresheaf S F Z J n u, isSheaf_torsionPresheaf Z J n u⟩

end WebsterWilliamson.QuotientStack
