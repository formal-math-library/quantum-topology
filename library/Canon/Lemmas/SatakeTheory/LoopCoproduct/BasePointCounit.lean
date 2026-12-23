/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.UnitLine
import Canon.Lemmas.LanglandsStatement.AmbientLevelZero
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Image
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Point
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Whole
import Canon.Lemmas.SatakeTheory.CompactDeRham.Point
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CoproductUnique

/-!
# The counit of the coproduct of `H*(Gr)`

The part of level zero of the affine Grassmannian `Gr` is its base point `Λ₀`, so the class of level
zero of a family in `H*(Gr)` is its restriction to `Λ₀`, a number. The delta module at `Λ₀` is the
unit of the convolution product, and `H*(Gr)` acts on its cohomology by these numbers. Hence they
are the counit of the coproduct.

## Main results

* `SatakeTheory.closedCohomology_point`: the cohomology of a rational point.
* `SatakeTheory.existsUnique_baseValue`: the restriction to the base point.
* `SatakeTheory.IsCoproduct.counit`: it is the counit of the coproduct.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake TopologicalSpace
open scoped DirectSum TensorProduct

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

section Unit

variable {C : Type*} [Category C] [MonoidalCategory C] {k : Type u} [CommRing k]
  (F : C ⥤ ModuleCat.{u} k) [F.LaxMonoidal] {A : C} (v : F.obj A)

/-- The product with the unit on the left. -/
theorem map_leftUnitor_μ_ε : (F.map (λ_ A).hom).hom ((Functor.LaxMonoidal.μ F (𝟙_ C) A).hom
    ((Functor.LaxMonoidal.ε F).hom (1 : k) ⊗ₜ[k] v)) = v := by
  have h := congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] v)) (Functor.LaxMonoidal.left_unitality F A)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h
  exact h.symm.trans (one_smul k v)

/-- The product with the unit on the right. -/
theorem map_rightUnitor_μ_ε : (F.map (ρ_ A).hom).hom ((Functor.LaxMonoidal.μ F A (𝟙_ C)).hom
    (v ⊗ₜ[k] (Functor.LaxMonoidal.ε F).hom (1 : k))) = v := by
  have h := congrArg (fun f => f.hom (v ⊗ₜ[k] (1 : k))) (Functor.LaxMonoidal.right_unitality F A)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h
  exact h.symm.trans (one_smul k v)

end Unit

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

section Point

attribute [local instance] preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
  preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion

/-- **The cohomology of a rational point** consists of the multiples of its unit. -/
theorem closedCohomology_point {Y : Over (Spec (CommRingCat.of k))} [IsIso Y.hom] [Smooth Y.hom]
    [IsProper Y.hom] {Z : Set Y.left} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    (∀ x : closedCohomology Y hZ 0, ∃ c : k, c • closedUnit hZ = x) ∧
      ∀ a ≠ 0, Subsingleton (closedCohomology Y hZ a) := by
  have : IsIso (Point.point k).hom := inferInstanceAs (IsIso (𝟙 _))
  let g : Y ⟶ Point.point k := Over.homMk Y.hom
  have : IsClosedImmersion g.left := inferInstanceAs (IsClosedImmersion Y.hom)
  have := RationalPoint.subsingleton (Point.point k)
  have himage : Set.univ = g.left '' Z := by
    obtain ⟨z, hz⟩ := hne
    exact (Set.eq_univ_of_forall (s := g.left '' Z) fun x => ⟨z, hz, Subsingleton.elim _ _⟩).symm
  have hc n : dimensionLocus Y n ≤ g.left ⁻¹ᵁ dimensionLocus (Point.point k) (n + 0) := by
    obtain _ | n := n
    · rw [add_zero, dimensionLocus_eq_top (Point.point k) 0]
      exact le_top
    · rw [dimensionLocus_eq_bot Y 0 n.succ_ne_zero]
      exact bot_le
  obtain ⟨e, -⟩ := exists_equiv_image (g := g) hZ isClosed_univ himage hc
  obtain ⟨e', -⟩ := exists_equiv_ext (Point.point k) isClosed_univ rfl
  let E (a : ℕ) := (e a).symm.trans (e' a)
  refine ⟨exists_smul_eq_of_finrank_eq_one ?_ (closedUnit_point_ne_zero hne hZ), fun a ha => ?_⟩
  · let f : k ≃ₗ[k] (structureModule (Point.point k) ⟶ structureModule (Point.point k)) :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 _)) bijective_smul_id
    exact ((E 0).trans ((Ext.linearEquiv₀ (R := k)).trans f.symm)).finrank_eq.trans
      (Module.finrank_self k)
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have := Ext.subsingleton_of_projective (structureModule (Point.point k))
      (structureModule (Point.point k)) a
    exact (E (a + 1)).toEquiv.subsingleton

end Point

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

omit [CharZero k] in
/-- The base point lies in the part of level zero of the affine Grassmannian. -/
theorem nonempty_grassmannianPart_zero : (grassmannianPart ρ 0).Nonempty :=
  ⟨_, subset_closure ⟨1, ⟨isBounded_one ρ 0, Set.mem_univ _⟩, rfl⟩⟩

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

variable (ρ γ) in
/-- **The restriction to the base point**: the class of level zero of each element of `H*(Gr)` is a
multiple of the unit. -/
theorem existsUnique_baseValue : ∃! ε : TotalCohomology ρ γ →ₗ[k] k,
    ∀ x, (x 0).1 0 = ε x • closedUnit (isClosed_grassmannianPart ρ 0) := by
  have := isIso_latticeAmbient_zero_hom (K := k) ρ
  let u := closedUnit (isClosed_grassmannianPart ρ 0)
  have hu : u ≠ 0 := closedUnit_point_ne_zero nonempty_grassmannianPart_zero _
  let f := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ u)
    ⟨smul_left_injective k hu, (closedCohomology_point _ nonempty_grassmannianPart_zero).1⟩
  let r : TotalCohomology ρ γ →ₗ[k] closedCohomology (ρ.latticeAmbient 0 k)
      (isClosed_grassmannianPart ρ 0) 0 :=
    { toFun x := (x 0).1 0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨f.symm ∘ₗ r, fun x => (f.apply_symm_apply (r x)).symm, fun ε hε => ?_⟩
  exact LinearMap.ext fun x => (f.symm_apply_eq.2 (hε x)).symm

section Action

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ in
/-- On the delta module at the base point the action of a class depends only on its restriction to
the base point. -/
theorem app_eq_of_isDeltaAtBasePoint {a : ℕ} {x y : LevelClasses ρ a} (hxy : x 0 = y 0)
    {η θ : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : IsActionOf ρ γ P x η)
    (hθ : IsActionOf ρ γ P y θ) {A : ρ.SatakeCategory P} (hA : IsDeltaAtBasePoint ρ P A) :
    η.app A = θ.app A := by
  obtain ⟨B, hB₀, hB₁, hB⟩ := exists_delta_satakeLevel_zero ρ P hG
  have h0 : P.IsDominant 0 := fun _ _ => le_rfl
  obtain ⟨i⟩ := (nonempty_iso_intersectionCohomologySystem_iff hG P ρ h0 h0
    (isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hA)
    (isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hB)).2 rfl
  have h := ((isActionOf_iff P).1 hη).app_eq_of_eq hγ ((isActionOf_iff P).1 hθ) (n := 0)
    (by simp only [pairedLevels, LinearEquiv.piCongrRight_apply, hxy]) B hB₁.le
    ((hasSatakeLevel_satakeLevel ρ P B).2 0 hB₀.le).1
  rw [← cancel_mono ((ρ.cohomology P γ).map i.hom), ← η.naturality, ← θ.naturality, h]

variable {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
  (hact : ∀ a x, IsActionOf ρ γ P x.1
    (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x)))
  {ε : TotalCohomology ρ γ →ₗ[k] k}
  (hε : ∀ x, (x 0).1 0 = ε x • closedUnit (isClosed_grassmannianPart ρ 0))

include hG hγ hact hε in
/-- **On the delta module at the base point a class acts by its value there.** -/
theorem act_app_of_isDeltaAtBasePoint (x : TotalCohomology ρ γ) {A : ρ.SatakeCategory P}
    (hA : IsDeltaAtBasePoint ρ P A) : (act x).app A = ε x • 𝟙 _ := by
  have := isIso_latticeAmbient_zero_hom (K := k) ρ
  have hZ := isClosed_grassmannianPart ρ 0
  let lof (a : ℕ) := DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, zero_smul]; rfl
  | add x y hx hy => rw [map_add, map_add, add_smul, ← hx, ← hy]; rfl
  | of a x =>
    have h := hε (lof a x)
    change (act (lof a x)).app A = ε (lof a x) • 𝟙 _
    by_cases ha : a = 0
    · subst ha
      let e : grassmannianCohomology ρ γ 0 := ⟨unitFamily ρ, unitFamily_mem γ⟩
      have he : act (lof 0 e) = 𝟙 _ := ((isActionOf_iff P).1 (hact 0 e)).unique hγ
        ((isActionOf_iff P).1 (isActionOf_unitFamily γ P))
      rw [DirectSum.lof_apply] at h
      refine (app_eq_of_isDeltaAtBasePoint hG hγ (y := (ε (lof 0 x) • e).1) h (hact 0 x)
        (hact 0 _) hA).trans ?_
      rw [map_smul, map_smul, he]
      rfl
    · have := (closedCohomology_point hZ nonempty_grassmannianPart_zero).2 a ha
      have h₀ : lof a x 0 = 0 := DirectSum.of_eq_of_ne _ _ _ (Ne.symm ha)
      rw [h₀] at h
      have h₁ : ε (lof a x) = 0 := (smul_eq_zero.1 h.symm).resolve_right
        (closedUnit_point_ne_zero nonempty_grassmannianPart_zero hZ)
      refine (app_eq_of_isDeltaAtBasePoint hG hγ (y := (0 : grassmannianCohomology ρ γ a).1)
        (Subsingleton.elim _ _) (hact a x) (hact a 0) hA).trans ?_
      rw [h₁, map_zero, map_zero, zero_smul]
      rfl

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Let the classes act on `u` by the numbers `ε`. Then on `u ⊗ v` an element `t` acts as its image
under `ε ⊗ id`. -/
theorem map_cupWith_left {A B : ρ.SatakeCategory P} (h : ∀ x, (act x).app A = ε x • 𝟙 _)
    (u : (ρ.cohomology P γ).obj A) (v : (ρ.cohomology P γ).obj B)
    (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ) :
    TensorProduct.map (cupWith act u) (cupWith act v) t =
      u ⊗ₜ[k] cupWith act v (TensorProduct.lid k _ (ε.rTensor _ t)) := by
  have hu (x) : cupWith act u x = ε x • u :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h x)) u
  induction t with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h', TensorProduct.tmul_add]
  | tmul x x' => simp [hu, TensorProduct.smul_tmul]

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The same on the other side. -/
theorem map_cupWith_right {A B : ρ.SatakeCategory P} (h : ∀ x, (act x).app B = ε x • 𝟙 _)
    (u : (ρ.cohomology P γ).obj A) (v : (ρ.cohomology P γ).obj B)
    (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ) :
    TensorProduct.map (cupWith act u) (cupWith act v) t =
      cupWith act u (TensorProduct.rid k _ (ε.lTensor _ t)) ⊗ₜ[k] v := by
  have hv (x) : cupWith act v x = ε x • v :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h x)) v
  induction t with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h', TensorProduct.add_tmul]
  | tmul x x' => simp [hv, TensorProduct.smul_tmul]

end Action

section Counit

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {O : Type u} [CommRing O]
  [HopfAlgebra k O] [ConnectedSpace (PrimeSpectrum O)] (hGd : IsReductive k O)
  {Pd : Pinning k O (Module.Dual ℤ X)} (hdual : P.IsDual Pd) {j : Fin ρ.count}
  (hj : ρ.IsAdjointRepresentation j) (hγ : ∀ n, IsFundamentalClass (γ n))
  [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Monoidal]

include hG hGd hdual hj hγ in
/-- **The restriction to the base point is the counit of `H*(Gr)`**: if `t` is the coproduct of `y`,
then `(ε ⊗ id) t = y = (id ⊗ ε) t` for the restriction `ε`. -/
theorem IsCoproduct.counit {y : TotalCohomology ρ γ}
    {t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ} (h : IsCoproduct ρ γ P.toBorelTorus y t)
    {ε : TotalCohomology ρ γ →ₗ[k] k}
    (hε : ∀ x, (x 0).1 0 = ε x • closedUnit (isClosed_grassmannianPart ρ 0)) :
    TensorProduct.lid k _ (ε.rTensor _ t) = y ∧ TensorProduct.rid k _ (ε.lTensor _ t) = y := by
  obtain ⟨hconv, act, hact, h⟩ := h
  have hu x := act_app_of_isDeltaAtBasePoint hG hγ hact hε x
    (A := 𝟙_ (ρ.SatakeCategory P.toBorelTorus)) (by obtain ⟨⟨c, rfl⟩, -⟩ := hconv; exact c.unit)
  have hinj := injective_of_isActionOf hG hGd hdual hj hγ hact
  let F := ρ.cohomology P.toBorelTorus γ
  have key {A B : ρ.SatakeCategory P.toBorelTorus} (f : A ⟶ B) (x : TotalCohomology ρ γ)
      (w : F.obj A) : cupWith act ((F.map f).hom w) x = (F.map f).hom (cupWith act w x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((act x).naturality f)) w
  constructor <;> refine hinj (NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (LinearMap.ext fun v => ?_)))
  · change cupWith act v _ = cupWith act v y
    conv_rhs => rw [← map_leftUnitor_μ_ε F v, key]
    exact ((congrArg _ ((h _ _ _ _).trans (congrArg _ (map_cupWith_left hu _ v t)))).trans
      (map_leftUnitor_μ_ε F _)).symm
  · change cupWith act v _ = cupWith act v y
    conv_rhs => rw [← map_rightUnitor_μ_ε F v, key]
    exact ((congrArg _ ((h _ _ _ _).trans (congrArg _ (map_cupWith_right hu v _ t)))).trans
      (map_rightUnitor_μ_ε F _)).symm

end Counit

end SatakeTheory
