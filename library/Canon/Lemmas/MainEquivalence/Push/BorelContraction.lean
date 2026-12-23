import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusProduct
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.LeviDatum.Conjugation
import Canon.Lemmas.MainEquivalence.NilpotentCone.ContractionFamily
import Canon.Lemmas.SatakeTheory.Parabolic.Standard
import Canon.MainEquivalence.LinePush

/-!
# Contractions of a Borel subgroup

A group that is its own attractor for a cocharacter is contracted by the cocharacter. For instance
the group is a Borel subgroup and the cocharacter is dominant.

## Main results

* `MainEquivalence.exists_contraction`: the contraction.
* `MainEquivalence.attractorIdeal_torusRestriction`: a Borel subgroup is the attractor of each
  dominant cocharacter.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic WithConv
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [Field k] {H L Λ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [AddCommGroup Λ]

section Contraction

variable {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
  (hl : attractorIdeal (innerAction φ) l = ⊥) {R : Type u} [CommRing R] [Algebra k R]

/-- A group that is its own attractor, as the attractor. -/
def attractorMap : H ⧸ attractorIdeal (innerAction φ) l →ₐc[k] H :=
  quotientHom (BialgHom.id k H) fun a ha => by rwa [hl] at ha

/-- The action of the affine line on points. -/
def contractPoint (s : R) (g : Points k H R) : Points k H R :=
  subgroupPoints _ (contract (innerAction φ) l s (Points.comap (attractorMap hl) g))

theorem pointHom_contractPoint (s : R) (g : Points k H R) {x : Λ} {a : H}
    (ha : a ∈ (innerAction φ).grading x) :
    pointHom (contractPoint hl s g) a = s ^ (l x).toNat * pointHom g a := by
  rcases lt_or_ge (l x) 0 with hx | hx
  · have h : a = 0 := by
      have := Ideal.subset_span (s := {a | ∃ x, l x < 0 ∧ a ∈ (innerAction φ).grading x})
        ⟨x, hx, ha⟩
      exact (hl.le this : a ∈ (⊥ : Ideal H))
    rw [h, map_zero, map_zero, mul_zero]
  · exact pointHom_contract_of_mem _ l s _ ha hx

/-- The action of the affine line. -/
def contractionAct : lineMonoid k ⊗ (Spec (.of H)).asOver (Spec (.of k)) ⟶
    (Spec (.of H)).asOver (Spec (.of k)) :=
  (lineMonoid k ◁ groupMap (attractorMap hl)) ≫
    contractionFamily (innerAction φ) l (AddMonoidAlgebra.single 1 1)

theorem lift_contractionAct (δ : AddMonoidAlgebra k ℕ →ₐ[k] R) (g : Points k H R) :
    lift (algHomEquivSpec δ) (algHomEquivSpec (pointHom g)) ≫ contractionAct hl =
      algHomEquivSpec (pointHom (contractPoint hl (δ (AddMonoidAlgebra.single 1 1)) g)) := by
  rw [contractionAct, lift_whiskerLeft_assoc, ← algHomEquivSpec_comp]
  exact lift_contractionFamily _ l _ δ (Points.comap (attractorMap hl) g)

theorem contractPoint_contractPoint (s s' : R) (g : Points k H R) :
    contractPoint hl s (contractPoint hl s' g) = contractPoint hl (s * s') g :=
  Units.ext (WithConv.ext (AlgHom.toLinearMap_injective (linearMap_ext_grading (innerAction φ)
    fun x b hb => (pointHom_contractPoint hl s _ hb).trans (Eq.trans (by
      rw [pointHom_contractPoint hl _ _ hb, mul_pow, mul_assoc])
        (pointHom_contractPoint hl _ _ hb).symm))))

omit hl in
variable (φ l) in
/-- The value of a cocharacter at the coordinate of the multiplicative group. -/
theorem cocharacterValue_toHomUnits : cocharacterValue φ l (AddMonoidAlgebra k ℤ)
    ((AddMonoidAlgebra.of k ℤ).toHomUnits (.ofAdd 1)) =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) := by
  refine congrArg algHomEquivSpec (AlgHom.ext fun a => ?_)
  refine DFunLike.congr_fun (f := AddMonoidAlgebra.lift k _ _ _)
    (g := (AddMonoidAlgebra.mapDomainBialgHom k l : _ →ₐ[k] AddMonoidAlgebra k ℤ))
    (algHom_ext_single fun x => ?_) (φ a)
  rw [AddMonoidAlgebra.lift_single, one_smul]
  refine Eq.trans ?_ (AddMonoidAlgebra.mapDomainBialgHom_single l x 1).symm
  change ((((AddMonoidAlgebra.of k ℤ).toHomUnits (.ofAdd 1)) ^ l x : (AddMonoidAlgebra k ℤ)ˣ) :
    AddMonoidAlgebra k ℤ) = _
  rw [← map_zpow, ← ofAdd_zsmul]
  simp

/-- **The contraction of a group that is its own attractor.** -/
def attractorContraction : Contraction ((Spec (.of H)).asOver (Spec (.of k))) where
  cocharacter := groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)
  isMonHom := inferInstance
  act := contractionAct hl
  isHomFamily y g h := by
    simp only [contractionAct, lift_whiskerLeft_assoc, MonObj.mul_comp]
    exact isHomFamily_contractionFamily _ l _ y _ _
  mul_act a b p := by
    refine hom_ext_affinePoints fun R _ _ w => ?_
    obtain ⟨α, hα⟩ := algHomEquivSpec.surjective (w ≫ a)
    obtain ⟨β, hβ⟩ := algHomEquivSpec.surjective (w ≫ b)
    obtain ⟨f, hf⟩ := algHomEquivSpec.surjective (w ≫ p)
    let g := Points.ofAlgHom k H f
    have hg : algHomEquivSpec (pointHom g) = w ≫ p := hf
    have hαβ : w ≫ (a * b) = algHomEquivSpec (toConv α * toConv β).ofConv := by
      rw [MonObj.comp_mul, ← hα, ← hβ]
      exact (map_mul (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k ℕ) (T := R))
        (toConv α) (toConv β)).symm
    rw [comp_lift_assoc, comp_lift_assoc, comp_lift_assoc, hαβ, ← hα, ← hβ, ← hg,
      lift_contractionAct, lift_contractionAct, lift_contractionAct, contractPoint_contractPoint]
    congr 3
    rw [AlgHom.convMul_apply, AddMonoidAlgebra.comul_single]
    simp
  units_act u p := by
    rw [contractionAct, lift_whiskerLeft_assoc]
    refine (contractionFamily_eq_conj φ l (R := AddMonoidAlgebra k ℤ)
      (e := AddMonoidAlgebra.mapDomainAlgHom k k (Nat.castAddMonoidHom ℤ))
      (u := (AddMonoidAlgebra.of k ℤ).toHomUnits (.ofAdd 1)) ?_ u _).trans ?_
    · simp
    · have h : p ≫ algHomEquivSpec (((attractorMap hl : _ →ₐc[k] H) : _ →ₐ[k] H).comp
          (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l))) = p :=
        (congrArg (p ≫ ·) algHomEquivSpec_id).trans (Category.comp_id p)
      rw [cocharacterValue_toHomUnits, Category.assoc, ← algHomEquivSpec_comp, h]

omit hl in
/-- A group on which a cocharacter is central is contracted trivially. -/
theorem contractionAct_eq_snd (h : fixedIdeal (innerAction φ) l = ⊥) :
    contractionAct (eq_bot_mono (attractorIdeal_le_fixedIdeal _ l) h) = snd _ _ := by
  refine hom_ext_affinePoints fun R _ _ w => ?_
  obtain ⟨δ, hδ⟩ := algHomEquivSpec.surjective (w ≫ fst _ _)
  obtain ⟨f, hf⟩ := algHomEquivSpec.surjective (w ≫ snd _ _)
  have hw : w = lift (algHomEquivSpec δ) (algHomEquivSpec (pointHom (Points.ofAlgHom k H f))) :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, hδ]) (by rw [lift_snd]; exact hf.symm)
  rw [hw, lift_contractionAct, lift_snd]
  congr 2
  refine Units.ext (WithConv.ext (AlgHom.toLinearMap_injective
    (linearMap_ext_grading (innerAction φ) fun x b hb => ?_)))
  refine (pointHom_contractPoint _ _ _ hb).trans (Eq.trans ?_ (AlgHom.toLinearMap_apply _ b).symm)
  by_cases hx : l x = 0
  · rw [hx, Int.toNat_zero, pow_zero, one_mul]
  · have : b = 0 := h.le (Ideal.subset_span (s := {a | ∃ x, l x ≠ 0 ∧ a ∈ _}) ⟨x, hx, hb⟩)
    rw [this, map_zero, mul_zero]

end Contraction

/-- **Contractions exist.** -/
theorem exists_contraction (φ : H →ₐc[k] AddMonoidAlgebra k Λ) {l : Λ →+ ℤ}
    (hl : attractorIdeal (innerAction φ) l = ⊥) (r : L →ₐc[k] H)
    (hr : fixedIdeal (innerAction (φ.comp r)) l = ⊥) :
    ∃ (c : Contraction ((Spec (.of H)).asOver (Spec (.of k))))
      (c' : Contraction ((Spec (.of L)).asOver (Spec (.of k)))),
      c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) ∧
        c'.act = snd _ _ ∧ c.IsCompatible c' (groupMap r) := by
  refine ⟨attractorContraction hl, attractorContraction
    (eq_bot_mono (attractorIdeal_le_fixedIdeal _ l) hr), rfl, contractionAct_eq_snd hr,
    (algHomEquivSpec_comp _ _).symm, ?_⟩
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (contractionAct_eq_snd hr)).symm
  rw [whiskerLeft_snd]
  refine hom_ext_affinePoints fun R _ _ w => ?_
  obtain ⟨δ, hδ⟩ := algHomEquivSpec.surjective (w ≫ fst _ _)
  obtain ⟨f, hf⟩ := algHomEquivSpec.surjective (w ≫ snd _ _)
  have hw : w = lift (algHomEquivSpec δ) (algHomEquivSpec (pointHom (Points.ofAlgHom k H f))) :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, hδ]) (by rw [lift_snd]; exact hf.symm)
  refine (congrArg (· ≫ _ ≫ _) hw).trans (((reassoc_of% lift_contractionAct hl δ _) _).trans ?_)
  rw [hw, lift_snd_assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  refine congrArg algHomEquivSpec (AlgHom.toLinearMap_injective
    (linearMap_ext_grading (innerAction (φ.comp r)) fun x b hb => ?_))
  have hb' : r b ∈ (innerAction φ).grading x :=
    map_mem_grading (s := .id Λ) (by rw [AddMonoidAlgebra.mapDomainBialgHom_id]; rfl) hb
  refine (pointHom_contractPoint hl _ _ hb').trans ?_
  by_cases hx : l x = 0
  · rw [hx, Int.toNat_zero, pow_zero, one_mul]
    rfl
  · have : b = 0 := hr.le (Ideal.subset_span (s := {a | ∃ x, l x ≠ 0 ∧ a ∈ _}) ⟨x, hx, hb⟩)
    rw [this, map_zero, map_zero, map_zero, mul_zero]

/-- A closed subgroup that contains a torus: its functions of a degree are restrictions of functions
of this degree. -/
theorem exists_mem_grading_of_surjective {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {c : H →ₐc[k] L}
    (hc : Function.Surjective c) {ψ : L →ₐc[k] AddMonoidAlgebra k Λ} (hψ : ψ.comp c = φ) {x : Λ}
    {b : L} (hb : b ∈ (innerAction ψ).grading x) : ∃ a ∈ (innerAction φ).grading x, c a = b := by
  classical
  obtain ⟨a, rfl⟩ := hc b
  refine ⟨((innerAction φ).coaction a).coeff x, (innerAction φ).coeff_coaction_mem a x, ?_⟩
  have h := (innerAction ψ).component_of_mem hb x
  rw [if_pos rfl] at h
  rw [← h]
  refine LinearMap.congr_fun (linearMap_ext_grading (innerAction φ)
    (f := (c : H →ₐ[k] L).toLinearMap ∘ₗ ((innerAction φ).grading x).subtype ∘ₗ
      (innerAction φ).component x)
    (g := ((innerAction ψ).grading x).subtype ∘ₗ (innerAction ψ).component x ∘ₗ
      (c : H →ₐ[k] L).toLinearMap) fun y d hd => ?_) a
  have hd' : c d ∈ (innerAction ψ).grading y := map_mem_grading (s := .id Λ)
    (by rw [AddMonoidAlgebra.mapDomainBialgHom_id, hψ]; rfl) hd
  change c ((innerAction φ).component x d : H) = ((innerAction ψ).component x (c d) : L)
  rw [(innerAction φ).component_of_mem hd, (innerAction ψ).component_of_mem hd']
  split_ifs
  · rfl
  · exact map_zero c

/-- **A Borel subgroup is its own attractor** for the dominant cocharacters. -/
theorem attractorIdeal_torusRestriction [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hH : IsReductive k H) (P : BorelTorus k H Λ) {l : Λ →+ ℤ} (hl : P.IsDominant l) :
    attractorIdeal (innerAction P.torusRestriction) l = ⊥ := by
  refine Ideal.span_eq_bot.2 fun b ⟨x, hx, hb⟩ => ?_
  obtain ⟨a, ha, rfl⟩ := exists_mem_grading_of_surjective (φ := P.torus)
    (c := Bialgebra.Quotient.mkBialgHom (R := k) P.borel) Ideal.Quotient.mk_surjective rfl hb
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((attractorIdeal_le_borel_iff hH P l).2 hl
    (Ideal.subset_span ⟨x, hx, ha⟩))

end MainEquivalence
