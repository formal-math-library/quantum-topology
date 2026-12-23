import Canon.Lemmas.Supplements.WebsterWilliamson.Reductions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf
import Canon.StatementNotions.WebsterWilliamson.Adic.ExtSystem

/-!
# Flat modules on a chart

The restriction of a system of flat modules over the rings `O / ℓ ^ m` to a chart of a quotient
stack, extended by zero, consists of flat modules. For a system is flat, if its sections of level
`m` that `ℓ` kills are locally multiples of `ℓ ^ (m - 1)`.

## Main definitions

* `WebsterWilliamson.HasLocalRoots J ℓ level P`: this property of a presheaf `P` on a site whose
  objects have levels.

## Main results

* `WebsterWilliamson.Adic.flatModule_chartRestriction`
-/

open CategoryTheory MonoidalCategory Opposite TensorProduct FurtherNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson (kernelSheaf kernelSheafι kernelSheafι_comp)

noncomputable section

namespace WebsterWilliamson

section Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]

/-- A property that holds locally on a covering holds locally. -/
theorem exists_covering_of_covering {X : C} {Q : ∀ ⦃Y : C⦄, (Y ⟶ X) → Prop}
    (h : ∃ T ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f → ∃ T' ∈ J Y, ∀ ⦃Z : C⦄ (g : Z ⟶ Y), T' g →
      Q (g ≫ f)) : ∃ T ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f → Q f := by
  obtain ⟨T, hT, h⟩ := h
  choose! T' hT' h using h
  exact ⟨_, J.bind_covering hT fun Y f hf ↦ hT' f hf,
    fun _ _ ⟨_, g, f, hf, hg, e⟩ ↦ e ▸ h f hf g hg⟩

variable (J) in
/-- Let the objects of a site have levels. A presheaf of modules has local roots, if the sections on
the objects of level `m` that `ℓ` kills are locally multiples by `ℓ ^ (m - 1)`. -/
def HasLocalRoots (ℓ : ℕ) (level : C → ℕ) (P : Cᵒᵖ ⥤ ModuleCat.{0} R) : Prop :=
  ∀ ⦃X : C⦄ (s : P.obj (op X)), ℓ • s = 0 → ∃ T ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f →
    ∃ t, ℓ ^ (level Y - 1) • t = P.map f.op s

variable {ℓ : ℕ} {level : C → ℕ}

/-- The tensor product of a presheaf with local roots with a presheaf of flat modules. -/
theorem HasLocalRoots.tensor {M : Cᵒᵖ ⥤ ModuleCat.{0} R} (hM : HasLocalRoots J ℓ level M)
    (P : Cᵒᵖ ⥤ ModuleCat.{0} R) [∀ X, Module.Flat R (P.obj X)] :
    HasLocalRoots J ℓ level (P ⊗ M) := fun X s hs ↦ by
  let μ : M.obj (op X) →ₗ[R] M.obj (op X) := (ℓ : R) • LinearMap.id
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact (P.obj (op X)) μ.exact_subtype_ker_map s).1 (by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]
    exact (Nat.cast_smul_eq_nsmul R ℓ s).trans hs)
  clear hs
  induction z with
  | zero => exact ⟨⊤, J.top_mem X, fun Y f _ ↦ ⟨0, (smul_zero _).trans
      ((map_zero ((P ⊗ M).map f.op).hom).symm.trans (congrArg _ (map_zero _).symm))⟩⟩
  | tmul a b =>
    obtain ⟨T, hT, h⟩ := hM b.1 ((Nat.cast_smul_eq_nsmul R ℓ b.1).symm.trans b.2)
    refine ⟨T, hT, fun Y f hf ↦ ?_⟩
    obtain ⟨t, ht⟩ := h f hf
    exact ⟨P.map f.op a ⊗ₜ t, (TensorProduct.tmul_smul ..).symm.trans congr(_ ⊗ₜ $ht)⟩
  | add x y hx hy =>
    obtain ⟨T, hT, h⟩ := hx
    obtain ⟨T', hT', h'⟩ := hy
    refine ⟨T ⊓ T', J.intersection_covering hT hT', fun Y f hf ↦ ?_⟩
    obtain ⟨t, ht⟩ := h f hf.1
    obtain ⟨t', ht'⟩ := h' f hf.2
    exact ⟨t + t', (smul_add ..).trans (congr($ht + $ht').trans
      ((map_add ((P ⊗ M).map f.op).hom _ _).symm.trans (congrArg _ (map_add _ x y).symm)))⟩

variable [HasSheafify J (ModuleCat.{0} R)] [J.WEqualsLocallyBijective (ModuleCat.{0} R)]

/-- The sheaf of a presheaf with local roots. -/
theorem HasLocalRoots.presheafToSheaf {P : Cᵒᵖ ⥤ ModuleCat.{0} R} (hP : HasLocalRoots J ℓ level P) :
    HasLocalRoots J ℓ level ((presheafToSheaf J _).obj P).obj := fun X s hs ↦ by
  let η := toSheafify J P
  let Q := ((CategoryTheory.presheafToSheaf J _).obj P).obj
  refine exists_covering_of_covering ⟨_, Presheaf.imageSieve_mem J η s, fun Y f ⟨t, ht⟩ ↦ ?_⟩
  have ht' : η.app (op Y) t = Q.map f.op s := ht
  have h₀ : η.app (op Y) (ℓ • t) = η.app (op Y) 0 := by
    rw [map_nsmul, ht', ← map_nsmul, hs, map_zero, map_zero]
  refine exists_covering_of_covering ⟨_, Presheaf.equalizerSieve_mem J η _ _ h₀, fun Z g hg ↦ ?_⟩
  have hg' : ℓ • P.map g.op t = 0 := by
    rw [← map_nsmul]
    exact hg.trans (map_zero _)
  obtain ⟨T, hT, h⟩ := hP _ hg'
  refine ⟨T, hT, fun W r hr ↦ ?_⟩
  obtain ⟨u, hu⟩ := h r hr
  refine ⟨η.app _ u, ?_⟩
  rw [← map_nsmul, hu, NatTrans.naturality_apply, NatTrans.naturality_apply, ht']
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, Q]

omit [J.WEqualsLocallyBijective (ModuleCat.{0} R)] in
/-- The elements of a sheaf of modules that `c ^ i` kills are multiples of `c ^ j`, if this holds
locally for its sections. -/
theorem hasRoots_of_locally {V : Sheaf J (ModuleCat.{0} R)} {c i j : ℕ} (h₀ : c ^ (i + j) • 𝟙 V = 0)
    (h : ∀ ⦃X : C⦄ (s : V.obj.obj (op X)), c ^ i • s = 0 →
      ∃ T ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f → ∃ t, c ^ j • t = V.obj.map f.op s) :
    HasRoots c i j V :=
  (Supplements.hasRoots_iff_exact h₀).2 ⟨by
    rw [Preadditive.comp_nsmul, Category.comp_id, smul_smul, ← pow_add, h₀],
    StatementNotions.WebsterWilliamson.exact_of_locally _ fun X s hs ↦ h s hs⟩

/-- If the elements of a sheaf of modules that `c ^ i` kills are multiples of `c ^ j`, then this
holds locally for its sections. -/
theorem exists_covering_of_hasRoots {V : Sheaf J (ModuleCat.{0} R)} {c i j : ℕ}
    (h : HasRoots c i j V) ⦃X : C⦄ {s : V.obj.obj (op X)} (hs : c ^ i • s = 0) :
    ∃ T ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f → ∃ t, c ^ j • t = V.obj.map f.op s := by
  let φ := c ^ i • 𝟙 V
  obtain ⟨Y, q, hq, y, hy⟩ := h (kernelSheafι φ) (by
    rw [← Category.comp_id (kernelSheafι φ), ← Preadditive.comp_nsmul, kernelSheafι_comp])
  have : Sheaf.IsLocallySurjective q := (Sheaf.isLocallySurjective_iff_epi' _ q).2 hq
  let s' : (kernelSheaf φ).obj.obj (op X) := ⟨s, hs⟩
  refine ⟨_, Presheaf.imageSieve_mem J q.hom s', fun Z f ⟨t, ht⟩ ↦ ⟨y.hom.app _ t, ?_⟩⟩
  exact congr(($hy).hom.app (op Z) t).symm.trans (congrArg ((kernelSheafι φ).hom.app (op Z)) ht)

end Site

namespace Adic

open QuotientStack

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ} {M : Charts.WeilSheaf S F R}
  (hM : IsModule ℓ ((toSystem S F R).obj M))

include hM

theorem hasRoots_of_hasLocalRoots (h : HasLocalRoots (S.etaleTopology F) ℓ Chart.level M.obj)
    (m : ℕ) : HasRoots ℓ 1 m (((toSystem S F R).obj M).obj.a.obj (op (m + 1))) :=
  hasRoots_of_locally (add_comm m 1 ▸ hM (m + 1)) fun q s hs ↦ by
    obtain ⟨T, hT, h⟩ := h (X := q.toChart (m + 1)) s (by rwa [pow_one] at hs)
    exact ⟨_, (LisseEtale.charts S F (m + 1)).cover_lift _ _ hT, fun r f hf ↦ h _ hf⟩

theorem hasLocalRoots_of_hasRoots
    (h : ∀ m : ℕ, HasRoots ℓ 1 m (((toSystem S F R).obj M).obj.a.obj (op (m + 1)))) :
    HasLocalRoots (S.etaleTopology F) ℓ Chart.level M.obj := fun p s hs ↦ by
  obtain hp | ⟨m, hp⟩ : p.level = 0 ∨ ∃ m, p.level = m + 1 :=
    p.level.eq_zero_or_eq_succ_pred.imp_right fun h ↦ ⟨_, h⟩
  · have h₀ := isModule_toSystem_iff.1 hM p s
    rw [hp, pow_zero, one_smul] at h₀
    exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun q f _ ↦ ⟨0, by rw [h₀, smul_zero, map_zero]⟩⟩
  · let v := LisseEtale.charts S F (m + 1)
    let i : p ⟶ v.obj (p.scheme 0) := p.toScheme 0 hp.le
    have : IsIso i := Chart.isIso_toScheme 0 hp
    let s' := M.obj.map (inv i).op s
    have hs' : M.obj.map i.op s' = s := by
      rw [← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← op_comp, IsIso.hom_inv_id, op_id,
        M.obj.map_id]
      rfl
    obtain ⟨T, hT, h⟩ := exists_covering_of_hasRoots (h m) (X := p.scheme 0) (s := s') (by
      rw [pow_one]
      exact (map_nsmul (M.obj.map (inv i).op).hom ℓ s).symm.trans
        ((congrArg _ hs).trans (map_zero _)))
    have hT' : T.functorPushforward v ∈ S.etaleTopology F (v.obj (p.scheme 0)) := fun P ↦ by
      obtain ⟨q, f, hf, hf', hP⟩ := hT P
      exact ⟨_, v.map f, ⟨q, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, ⟨rfl, rfl, hf'⟩, hP⟩
    refine ⟨_, GrothendieckTopology.pullback_stable _ i hT', fun q f ⟨r, g, a, hg, e⟩ ↦ ?_⟩
    obtain ⟨t, ht⟩ := h g hg
    let t' : M.obj.obj (op (v.obj r)) := t
    have ht' : ℓ ^ m • t' = M.obj.map (v.map g).op s' := ht
    have hq := f.level_le
    have h₁ : M.obj.map f.op s = ℓ ^ m • M.obj.map a.op t' := by
      rw [← hs', ← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← op_comp, e, op_comp,
        M.obj.map_comp, ConcreteCategory.comp_apply, ← map_nsmul, ht']
    exact ⟨ℓ ^ (m - (q.level - 1)) • M.obj.map a.op t', by
      rw [h₁, smul_smul, ← pow_add, Nat.add_sub_of_le (by lia)]⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The restriction of flat modules to a chart, extended by zero, consists of flat modules. -/
theorem flatModule_chartRestriction (X : Chart S F) {V : ModuleSystem S F E}
    (hV : flatModule S F E V) : flatModule S F E (((chartRestriction S F E).obj X).obj V) := by
  let e := (toSystem S F (IntegerRing E)).asEquivalence.counitIso.symm.app V.obj
  have hM := hasLocalRoots_of_hasRoots ((IsModule ℓ).prop_of_iso e V.property) fun m ↦
    Supplements.hasRoots_of_iso (hV m)
      ((forgetSystem S F _ ⋙ (evaluation _ _).obj (op (m + 1))).mapIso e)
  have (Y : (Chart S F)ᵒᵖ) :
      Module.Flat (IntegerRing E) ((yoneda.obj X ⋙ ModuleCat.free (IntegerRing E)).obj Y) :=
    inferInstanceAs (Module.Flat (IntegerRing E) (_ →₀ IntegerRing E))
  exact hasRoots_of_hasLocalRoots (((chartRestriction S F E).obj X).obj V).property
    (hM.tensor (yoneda.obj X ⋙ ModuleCat.free _)).presheafToSheaf

end Adic

end WebsterWilliamson
