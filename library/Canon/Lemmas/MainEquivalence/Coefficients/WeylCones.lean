import Canon.Lemmas.MainEquivalence.Coefficients.ConeExponents
import Canon.Lemmas.MainEquivalence.Coefficients.DerivedIsos

/-!
# Cones of a variable and of its derivative

Let `v` and `x` be elements of a `k`-algebra `D` with `x v = v x + 1`, where `k` has characteristic
zero, and `a` an element of `k` that is not an integer. On complexes of modules over `D` with
integral exponents for `v (x - 1) - a` the cones of `x` and of `v - 1` have the same cohomology.

## Main results

* `SatakeTheory.MainEquivalence.isCompl_exponentZero`: vectors with exponent zero.
* `SatakeTheory.MainEquivalence.nonempty_coneDerived_iso`: the cones.
-/

noncomputable section

universe w w' v' u' u

open CategoryTheory Limits DerivedGeometry DerivedCategory

namespace SatakeTheory.MainEquivalence

/-- Quotients of a module by two submodules with a common complement, natural. -/
theorem nonempty_iso_of_isCompl {X : Type u'} [Category.{v'} X] {R : Type*} [Ring R]
    {N F G : X ⥤ ModuleCat.{u} R} (π : N ⟶ F) (κ : N ⟶ G) (W : ∀ K, Submodule R (N.obj K))
    (hW : ∀ {K L} (f : K ⟶ L), ∀ x ∈ W K, N.map f x ∈ W L)
    (hπ : ∀ K, Function.Surjective (π.app K) ∧ IsCompl (LinearMap.ker (π.app K).hom) (W K))
    (hκ : ∀ K, Function.Surjective (κ.app K) ∧ IsCompl (LinearMap.ker (κ.app K).hom) (W K)) :
    Nonempty (F ≅ G) := by
  have h {F : X ⥤ ModuleCat.{u} R} {π : N ⟶ F}
      (hπ : ∀ K, Function.Surjective (π.app K) ∧ IsCompl (LinearMap.ker (π.app K).hom) (W K)) (K) :
      Function.Bijective ((π.app K).hom.domRestrict (W K)) := by
    obtain ⟨h₁, h₂⟩ := hπ K
    refine ⟨LinearMap.ker_eq_bot.1 ?_, fun x => ?_⟩
    · rw [LinearMap.ker_domRestrict, ← Submodule.disjoint_iff_comap_eq_bot]
      exact h₂.disjoint.symm
    · obtain ⟨y, rfl⟩ := h₁ x
      obtain ⟨a, ha, b, hb, rfl⟩ :=
        Submodule.mem_sup.1 (h₂.sup_eq_top.ge (Submodule.mem_top (x := y)))
      exact ⟨⟨b, hb⟩, by rw [map_add, show (π.app K) a = 0 from ha, zero_add]; rfl⟩
  let a (K) := LinearEquiv.ofBijective _ (h hπ K)
  let b (K) := LinearEquiv.ofBijective _ (h hκ K)
  refine ⟨NatIso.ofComponents (fun K => ((a K).symm ≪≫ₗ b K).toModuleIso) fun {K L} f => ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨⟨y, hy⟩, rfl⟩ := (a K).surjective x
  have h₁ : F.map f (a K ⟨y, hy⟩) = a L ⟨N.map f y, hW f y hy⟩ :=
    (ConcreteCategory.congr_hom (π.naturality f) y).symm
  show b L ((a L).symm (F.map f (a K ⟨y, hy⟩))) = G.map f (b K ((a K).symm (a K ⟨y, hy⟩)))
  rw [h₁, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (κ.naturality f) y

section Ring

variable {D D' : Type u} [Ring D] [Ring D'] {ρ : D' →+* D}

/-- The cohomology of complexes of modules maps to that of the cones of a scalar. -/
def toConeHomologyFunctor {q : D} (hq : ∀ r, Commute (ρ r) q) (p : ℤ) :
    HomologicalComplex.homologyFunctor (ModuleCat.{u} D) (.up ℤ) p ⋙ ModuleCat.restrictScalars ρ ⟶
      coneComplexes (scalarTransformation ρ q hq) ⋙ HomologicalComplex.homologyFunctor _ _ p where
  app K := toConeHomology (scalarTransformation ρ q hq) K p
  naturality _ _ f := toConeHomology_naturality (scalarTransformation ρ q hq) f p

/-- If a scalar is injective on the cohomology, the cohomology of its cone is the cokernel. -/
theorem surjective_toConeHomology {q : D} (hq : ∀ r, Commute (ρ r) q)
    {K : CochainComplex (ModuleCat.{u} D) ℤ} {p : ℤ}
    (h : ∀ x : K.homology (p + 1), q • x = 0 → x = 0) :
    Function.Surjective ((toConeHomologyFunctor hq p).app K) ∧
      LinearMap.ker ((toConeHomologyFunctor hq p).app K).hom =
        LinearMap.range ((scalarTransformation ρ q hq).app (K.homology p)).hom := by
  obtain ⟨d, ⟨w₁, h₁⟩, ⟨w₂, h₂⟩, w₃, -⟩ :=
    exists_exact_toConeHomology (scalarTransformation.{u} ρ q hq) K p
  refine ⟨fun x => (ShortComplex.moduleCat_exact_iff _).1 h₂ x (h _ ?_), ?_⟩
  · exact ConcreteCategory.congr_hom w₃ x
  · exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 h₁).symm

variable {v d α : D} (hρv : ∀ r, Commute (ρ r) v) (hρd : ∀ r, Commute (ρ r) d)
  (hρα : ∀ r, Commute (ρ r) α) (h : d * v = v * d + 1) (hv : Commute α v) (hd : Commute α d)
  (hα : ∀ n : ℤ, IsUnit (α + n)) (hD : ∀ n : ℤ, n ≠ 0 → IsUnit (n : D))

/-- The vectors with exponent zero. -/
def exponentZero (V : ModuleCat.{u} D) : Submodule D' ((ModuleCat.restrictScalars ρ).obj V) :=
  HasExponents.submodule ((scalarTransformation ρ (v * d - α)
    fun r => ((hρv r).mul_right (hρd r)).sub_right (hρα r)).app V).hom {0}

include h hv hd hα hD in
/-- **The vectors with exponent zero** are a complement of the multiples of `v - 1` and of those of
`d + 1`, and these elements act injectively. -/
theorem isCompl_exponentZero {V : ModuleCat.{u} D}
    (H : ∀ x : V, HasExponents .univ (Module.toModuleEnd ℤ V (v * d - α)) x) :
    ((∀ x : V, (v - 1) • x = 0 → x = 0) ∧ IsCompl (LinearMap.range ((scalarTransformation ρ (v - 1)
      fun r => (hρv r).sub_right (.one_right _)).app V).hom) (exponentZero hρv hρd hρα V)) ∧
    (∀ x : V, (d + 1) • x = 0 → x = 0) ∧ IsCompl (LinearMap.range ((scalarTransformation ρ (d + 1)
      fun r => (hρd r).add_right (.one_right _)).app V).hom) (exponentZero hρv hρd hρα V) := by
  let V' := (ModuleCat.restrictScalars ρ).obj V
  let e (q : D) (hq : ∀ r, Commute (ρ r) q) : Module.End D' V' :=
    ((scalarTransformation ρ q hq).app V).hom
  have hu {q : D} (hq : ∀ r, Commute (ρ r) q) (h : IsUnit q) : IsUnit (e q hq) := by
    obtain ⟨b, h₁, h₂⟩ := isUnit_iff_exists.1 h
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun (x : V) hx => ?_,
      fun (x : V) => ⟨b • x, ?_⟩⟩
    · have hx : q • x = 0 := hx
      have hx' : b • q • x = 0 := by rw [hx, smul_zero]
      rwa [smul_smul, h₂, one_smul] at hx'
    · show q • b • x = x
      rw [smul_smul, h₁, one_smul]
  have hz (n : ℤ) : (n : Module.End D' V') = e n fun r => Int.commute_cast _ _ :=
    LinearMap.ext fun (x : V) => (Module.End.intCast_apply n _).trans
      (Int.cast_smul_eq_zsmul D n x).symm
  have key := HasExponents.injective_and_isCompl (v := e v hρv) (d := e d hρd) (α := e α hρα)
    (fun n hn => hz n ▸ hu (q := n) (fun r => Int.commute_cast _ _) (hD n hn))
    (LinearMap.ext fun (x : V) => by
      show d • v • x = v • d • x + x
      rw [smul_smul, h, add_smul, one_smul, mul_smul])
    (LinearMap.ext fun (x : V) => by
      show α • v • x = v • α • x
      rw [smul_smul, hv.eq, mul_smul])
    (LinearMap.ext fun (x : V) => by
      show α • d • x = d • α • x
      rw [smul_smul, hd.eq, mul_smul])
    (fun n => by
      rw [hz]
      convert hu (q := α + n) (fun r => (hρα r).add_right (Int.commute_cast _ _)) (hα n)
      exact LinearMap.ext fun (x : V) => (add_smul α (n : D) x).symm)
    (fun x => by
      let i : V →+ V' := AddMonoidHom.id V
      refine (H x).map (f := i) 0 (fun y => ?_) fun _ _ => Set.mem_univ _
      show (v * d - α) • y + (0 : ℤ) • y = v • d • y - α • y
      rw [zero_smul, add_zero, sub_smul, mul_smul])
  have h₁ : e v hρv * e d hρd - e α hρα = e (v * d - α)
      fun r => ((hρv r).mul_right (hρd r)).sub_right (hρα r) :=
    LinearMap.ext fun (x : V) => by
      show v • d • x - α • x = (v * d - α) • x
      rw [sub_smul, mul_smul]
  have h₂ : e v hρv - 1 = e (v - 1) fun r => (hρv r).sub_right (.one_right _) :=
    LinearMap.ext fun (x : V) => by
      show v • x - x = (v - 1) • x
      rw [sub_smul, one_smul]
  have h₃ : e d hρd + 1 = e (d + 1) fun r => (hρd r).add_right (.one_right _) :=
    LinearMap.ext fun (x : V) => by
      show d • x + x = (d + 1) • x
      rw [add_smul, one_smul]
  rw [h₁, h₂, h₃] at key
  exact ⟨⟨(injective_iff_map_eq_zero _).1 key.1.1, key.1.2⟩,
    (injective_iff_map_eq_zero _).1 key.2.1, key.2.2⟩

variable [HasDerivedCategory.{w} (ModuleCat.{u} D)] [HasDerivedCategory.{w'} (ModuleCat.{u} D')]

include hρv hρd hρα h hv hd hα hD in
/-- The cones of `d + 1` and of `v - 1` have the same cohomology if no exponent is an integer. -/
theorem nonempty_iso_of_commute {q : D} (hq : ∀ r, Commute (ρ r) q) (hqv : q = v - 1) {x : D}
    (hx : ∀ r, Commute (ρ r) x) (hxd : x = d + 1) (p : ℤ) :
    Nonempty ((integralExponents (v * d - α)).ι ⋙ coneDerived (scalarTransformation ρ x hx) ⋙
        homologyFunctor _ p ≅
      (integralExponents (v * d - α)).ι ⋙ coneDerived (scalarTransformation ρ q hq) ⋙
        homologyFunctor _ p) := by
  subst hqv hxd
  let P := (integralExponents (v * d - α)).inverseImage (Q (C := ModuleCat.{u} D))
  let F {q : D} (hq : ∀ r, Commute (ρ r) q) : P.ι ⋙ Q ⋙ coneDerived (scalarTransformation ρ q hq) ⋙
      homologyFunctor _ p ≅ P.ι ⋙ coneComplexes (scalarTransformation ρ q hq) ⋙
        HomologicalComplex.homologyFunctor _ _ p :=
    Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerRight (coneDerivedFactors _) _ ≪≫
      Functor.isoWhiskerLeft (coneComplexes _) (homologyFunctorFactors _ p))
  have H (K : P.FullSubcategory) (p : ℤ) := isCompl_exponentZero hρv hρd hρα h hv hd hα hD
    (V := K.obj.homology p) (integralExponents_Q_iff.1 K.2 p)
  have hs {q : D} (hq : ∀ r, Commute (ρ r) q)
      (h : ∀ (K : P.FullSubcategory) (p : ℤ), (∀ x : K.obj.homology p, q • x = 0 → x = 0) ∧
        IsCompl (LinearMap.range ((scalarTransformation ρ q hq).app (K.obj.homology p)).hom)
          (exponentZero hρv hρd hρα (K.obj.homology p))) (K : P.FullSubcategory) :=
    have h' := surjective_toConeHomology hq (h K (p + 1)).1
    And.intro h'.1 (h'.2.symm ▸ (h K p).2)
  obtain ⟨i⟩ := nonempty_iso_of_isCompl (Functor.whiskerLeft P.ι (toConeHomologyFunctor hx p))
    (Functor.whiskerLeft P.ι (toConeHomologyFunctor hq p))
    (fun K => exponentZero hρv hρd hρα (K.obj.homology p))
    (fun f x hx => hx.map (f := ((ModuleCat.restrictScalars ρ).map
      (HomologicalComplex.homologyMap f.hom p)).hom) 0 (fun y => by
        rw [zero_smul, add_zero]
        exact (HomologicalComplex.homologyMap f.hom p).hom.map_smul _ y) (by simp))
    (hs _ fun K p => (H K p).2) (hs _ fun K p => (H K p).1)
  exact nonempty_ι_comp_iso (F _ ≪≫ i ≪≫ (F _).symm)

/-- **The cones of a derivative and of its variable minus one** have the same cohomology on
complexes without integral exponents. -/
theorem nonempty_coneDerived_iso {k : Type*} [Field k] [CharZero k] [Algebra k D] {v x q e : D}
    {a : k} (hρv : ∀ r, Commute (ρ r) v) (h : x * v = v * x + 1) (ha : ∀ n : ℤ, a ≠ n)
    (hqv : q = v - 1) (he : e = v * (x - 1) - algebraMap k D a) (hx : ∀ r, Commute (ρ r) x)
    (hq : ∀ r, Commute (ρ r) q) (p : ℤ) :
    Nonempty ((integralExponents e).ι ⋙ coneDerived (scalarTransformation ρ x hx) ⋙
        homologyFunctor _ p ≅
      (integralExponents e).ι ⋙ coneDerived (scalarTransformation ρ q hq) ⋙
        homologyFunctor _ p) := by
  subst he
  have hu {c : k} (hc : c ≠ 0) : IsUnit (algebraMap k D c) := (isUnit_iff_ne_zero.2 hc).map _
  refine nonempty_iso_of_commute hρv (fun r => (hx r).sub_right (.one_right _))
    (fun r => Algebra.commute_algebraMap_right a (ρ r)) ?_ (Algebra.commute_algebraMap_left a v)
    (Algebra.commute_algebraMap_left a _) (fun n => ?_) (fun n hn => ?_) hq hqv hx
    (sub_add_cancel _ _).symm p
  · rw [sub_mul, h, mul_sub, one_mul, mul_one]
    abel
  · have h := hu (c := a + n) fun h => ha (-n) (by
      rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left h)
    rwa [map_add, map_intCast] at h
  · have h := hu (c := n) (Int.cast_ne_zero.2 hn)
    rwa [map_intCast] at h

end Ring

end SatakeTheory.MainEquivalence

end
