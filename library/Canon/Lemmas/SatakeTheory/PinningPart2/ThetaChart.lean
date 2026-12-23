import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartExt
import Canon.Lemmas.LanglandsSatake.Pinning.ChartExtension
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage
import Canon.Lemmas.SatakeTheory.PinningPart2.RestrictedClass
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaCovers
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaDelta

/-!
# A class into a delta module restricted to a cell

On a chart `U` isomorphic to affine space let the sections of `A` be the delta module of the
coordinates in `S` and let `v` be a class of degree `|S|` from `O` to `A` that is non-zero on `U`.
Its sections over `U` are then the class of the flag up to a scalar, so on every cell of smaller
coordinate subspace the local de Rham cohomology of `A` is a line in one degree and composition
with the restriction of `v` maps it onto that of `O`.

## Main results

* `SatakeTheory.subsingleton_ext_deltaCell`: the cell sees `A` in one degree.
* `SatakeTheory.surjective_restrictedClass_comp_deltaCell`: the surjection.
-/

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
  Opposite DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake Semipurity
  SheafOfModules

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing SheafOfModules.hasExt
  Abelian.hasFiniteBiproducts

section General

universe v w

variable {C : Type w} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{u} C]

/-- Let an exact functor invert a transformation `G ⟶ 𝟭` at `A`. If the image of `G(v)` does not
kill a class, the image of `v` does not kill some class either. -/
theorem exists_comp_mapExactFunctor_ne_zero {G Ψ : C ⥤ C} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    (η : G ⟶ 𝟭 C) {O A Y B : C} {ι : B ⟶ A} (hB : B = G.obj A) (hι : HEq ι (η.app A))
    (hΨ : IsIso (Ψ.map ι)) {s q t : ℕ} (v : Ext.{u} O A s)
    (x : Ext.{u} (Ψ.obj (G.obj A)) Y q) (h : s + q = t)
    (hx : ((v.mapExactFunctor G).mapExactFunctor Ψ).comp x h ≠ 0) :
    ∃ b : Ext.{u} (Ψ.obj A) Y q, (v.mapExactFunctor Ψ).comp b h ≠ 0 := by
  subst hB
  obtain rfl := eq_of_heq hι
  have hnat := congrArg (fun z : Ext _ _ s => z.mapExactFunctor Ψ)
    (ExtExternal.mapExactFunctor_naturality η v)
  simp only [mapExactFunctor_id_of_enoughInjectives, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀] at hnat
  refine ⟨(Ext.mk₀ (inv (Ψ.map (η.app A)))).comp x (zero_add q), fun h0 => hx ?_⟩
  have h1 := congrArg (fun z => Ext.comp z
    ((Ext.mk₀ (inv (Ψ.map (η.app A)))).comp x (zero_add q)) h) hnat
  rw [Ext.comp_assoc (Ext.mk₀ _) _ _ (zero_add s) h (by omega)] at h1
  refine Eq.trans ?_ (h1.trans ((congrArg (fun z => (Ext.mk₀ (Ψ.map (η.app O))).comp z
    (zero_add t)) h0).trans (Ext.comp_zero _ _ _ _ _)))
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc]
  congr 1
  exact ((congrArg (fun f => (Ext.mk₀ f).comp x (zero_add q)) (IsIso.hom_inv_id _)).trans
    (Ext.mk₀_id_comp x)).symm

omit [EnoughInjectives C] in
/-- Composition with a class onto a line is surjective when it is not zero. -/
theorem surjective_comp_of_finrank_eq_one {k : Type*} [Field k] [Linear k C] {O A Y : C}
    {s q t : ℕ} {v : Ext.{u} O A s} {h : s + q = t} (ht : Module.finrank k (Ext.{u} O Y t) = 1)
    {b : Ext.{u} A Y q} (hb : v.comp b h ≠ 0) :
    Function.Surjective fun b : Ext.{u} A Y q => v.comp b h := fun z => by
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one ht hb z
  exact ⟨a • b, Ext.comp_smul _ b h a⟩

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

omit [CharZero k] [Smooth X.hom] in
/-- Maps out of finite sums of the free sheaf on an open are maps of their sections over it. -/
theorem bijective_sectionsAt_map_sumFreeOn (l : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective ((sectionsAt U).map : (sumFreeOn U l ⟶ M) → _) := by
  refine ⟨fun f g h => biproduct.hom_ext' _ _ fun i => sectionHom_ext U ?_, fun g => ?_⟩
  · exact congrArg (fun φ => φ.hom (sumFreeGenerator U i)) h
  · refine ⟨sumFreeDesc U fun i => g.hom (sumFreeGenerator U i),
      ModuleCat.hom_ext (LinearMap.ext_on_range (span_sumFreeGenerator U) fun i => ?_)⟩
    exact sumFreeDesc_generator U _ i

omit [CharZero k] [Smooth X.hom] in
/-- Finite sums of the free sheaf on an open have zero stalks outside it. -/
theorem isZero_stalkAb_sumFreeOn (l : ℕ) {x : X.left} (hx : x ∉ U) :
    IsZero ((stalkAb (differentialOperatorSheaf X) x).obj (sumFreeOn U l)) := by
  let F := stalkAb (differentialOperatorSheaf X) x
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biproduct.total, Functor.map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [F.map_comp]
  exact (congrArg (· ≫ F.map (biproduct.ι (fun _ => freeOn (differentialOperatorSheaf X) U) i))
    ((isZero_stalkAb_freeOn hx).eq_of_tgt _ 0)).trans zero_comp

/-- The chart modules living on an open, covered by finite sums of the free sheaf on it. -/
def chartTransport (hU : IsAffineOpen U) [IsNoetherianRing (differentialOperatorsOn X U)] :
    CoverTransport (sectionsAt U) where
  class' M := IsChartModule U M ∧
    ∀ x ∉ U, IsZero ((stalkAb (differentialOperatorSheaf X) x).obj M)
  generator F := ∃ l, F = sumFreeOn U l
  bijective_map F hF M := by
    obtain ⟨l, rfl⟩ := hF
    exact bijective_sectionsAt_map_sumFreeOn l M
  projective F hF := by
    obtain ⟨l, rfl⟩ := hF
    exact projective_sectionsAt_sumFreeOn U
  cover M hM := by
    obtain ⟨l, p, hK, hp, hepi⟩ := exists_chart_presentation hU hM.1
    let R := differentialOperatorSheaf X
    let T := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hT : T.Exact := T.exact_of_f_is_kernel (kernelIsKernel p)
    refine ⟨_, _, kernel.ι p, p, kernel.condition p, ⟨l, rfl⟩, ⟨hK, fun x hx =>
      IsZero.of_mono ((stalkAb R x).map (kernel.ι p)) (isZero_stalkAb_sumFreeOn l hx)⟩, ?_, ?_⟩
    · refine (shortExact_iff_stalkAb _).2 fun x => ShortComplex.ShortExact.mk'
        (hT.map_of_mono_of_preservesKernel (stalkAb R x) inferInstance inferInstance)
        (inferInstanceAs (Mono ((stalkAb R x).map (kernel.ι p)))) ?_
      by_cases hx : x ∈ U
      · exact hepi x hx
      · exact ⟨fun _ _ _ => (hM.2 x hx).eq_of_src _ _⟩
    · exact ShortComplex.ShortExact.mk'
        (hT.map_of_mono_of_preservesKernel (sectionsAt U) inferInstance inferInstance)
        (inferInstanceAs (Mono ((sectionsAt U).map (kernel.ι p))))
        ((ModuleCat.epi_iff_surjective _).2 hp)

/-- The part supported in an open of a chart module is one living on the open. -/
theorem class'_sectionsSupportedIn (hU : IsAffineOpen U)
    [IsNoetherianRing (differentialOperatorsOn X U)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M) :
    (chartTransport hU).class' (sectionsSupportedIn M U) :=
  ⟨isChartModule_of_bijective (sectionsSupportedInι M U)
    (fun _ hV => bijective_app_sectionsSupportedInι hV M) hM,
    fun _ hx => isZero_stalkAb_sectionsSupportedIn M hx⟩

omit [CharZero k] [Smooth X.hom] in
/-- The part supported in an open has the sections of the sheaf over it. -/
theorem isIso_sectionsAt_sectionsSupportedInι
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsIso ((sectionsAt U).map (sectionsSupportedInι M U)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_app_sectionsSupportedInι le_rfl M)

omit [CharZero k] [Smooth X.hom] in
/-- Extensions by zero from inside an open do not see the rest. -/
theorem isIso_extendByZero_map_sectionsSupportedInι {C : Set X.left} (hC : IsLocallyClosed C)
    (hCU : C ⊆ U) (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsIso ((extendByZero hC).map (sectionsSupportedInι M U)) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ C
  · have := isIso_stalkAb_sectionsSupportedInι M (hCU hx)
    have := isIso_stalkAb_extendByZeroπ hC (sectionsSupportedIn M U) hx
    have := isIso_stalkAb_extendByZeroπ hC M hx
    have := isIso_stalkAb_sectionsSupportedInι (sectionsSupportedIn M U)
      (U := coborderOpens hC) (subset_coborder hx)
    have := isIso_stalkAb_sectionsSupportedInι M (U := coborderOpens hC) (subset_coborder hx)
    have h₁ : IsIso ((stalkAb (differentialOperatorSheaf X) x).map
        (sectionsSupportedInMap (sectionsSupportedInι M U) (coborderOpens hC))) :=
      IsIso.of_isIso_fac_right (((stalkAb (differentialOperatorSheaf X) x).map_comp _ _).symm.trans
        ((congrArg (stalkAb (differentialOperatorSheaf X) x).map
            (sectionsSupportedInMap_ι _ _)).trans
          ((stalkAb (differentialOperatorSheaf X) x).map_comp _ _)))
    exact IsIso.of_isIso_fac_left
      (((stalkAb (differentialOperatorSheaf X) x).map_comp _ _).symm.trans
      ((congrArg (stalkAb (differentialOperatorSheaf X) x).map (extendByZeroπ_map hC _)).trans
        ((stalkAb (differentialOperatorSheaf X) x).map_comp _ _)))
  · exact (isZero_stalkAb_extendByZero hC _ hx).isIso (isZero_stalkAb_extendByZero hC _ hx) _

omit [CharZero k] [Smooth X.hom] in
/-- Finite sums of the free sheaf on an affine open have no higher extensions into the part
supported there of a quasi-coherent module. -/
theorem subsingleton_ext_sumFreeOn_sectionsSupportedIn (hU : IsAffineOpen U)
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hA : isQuasicoherentDModule X A) (l i : ℕ) :
    Subsingleton (Ext.{u} (sumFreeOn U l) (sectionsSupportedIn A U) (i + 1)) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  let G := sectionsSupportedInFunctor (R := differentialOperatorSheaf X) U
  have hP : IsIso (sectionsSupportedInι (sumFreeOn U l) U) := isIso_of_stalkAb _ fun x => by
    by_cases hx : x ∈ U
    · exact isIso_stalkAb_sectionsSupportedInι _ hx
    · exact (isZero_stalkAb_sectionsSupportedIn _ hx).isIso (isZero_stalkAb_sumFreeOn l hx) _
  have h0 : Subsingleton (Ext.{u} (sumFreeOn U l) A (i + 1)) :=
    subsingleton_ext_biproduct (𝟭 _) _ A (i + 1) fun _ =>
      subsingleton_ext_freeOn_of_isAffineOpen _ hU A hA i
  refine subsingleton_of_forall_eq 0 fun α => ?_
  have h1 : (α.comp (Ext.mk₀ (sectionsSupportedInι A U)) (add_zero (i + 1))).mapExactFunctor G =
      0 := by
    rw [Subsingleton.elim (α.comp _ _) 0]
    exact Ext.mapExactFunctor_zero G _ _ _
  have hself := isIso_sectionsSupportedInι_self U A le_rfl
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at h1
  have h2 : α.mapExactFunctor G = 0 := by
    have : IsIso (G.map (sectionsSupportedInι A U)) := by
      rw [show G.map (sectionsSupportedInι A U) = sectionsSupportedInι (sectionsSupportedIn A U) U
        from map_supportedι U A]
      exact hself
    have h3 := congrArg (fun z => Ext.comp z
      (Ext.mk₀ (inv (G.map (sectionsSupportedInι A U)))) (add_zero (i + 1))) h1
    exact ((Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans (by simp)).symm.trans
      (h3.trans (Ext.zero_comp _ _ _ _ _))
  have h4 := ExtExternal.mapExactFunctor_naturality (supportedι U) α
  rw [mapExactFunctor_id_of_enoughInjectives, h2, Ext.zero_comp] at h4
  have h5 := congrArg (fun z => (Ext.mk₀ (inv (sectionsSupportedInι (sumFreeOn U l) U))).comp z
    (zero_add (i + 1))) h4.symm
  exact ((Ext.mk₀_comp_mk₀_assoc _ _ _).trans ((congrArg
    (fun f => (Ext.mk₀ f).comp α (zero_add (i + 1))) (IsIso.inv_hom_id _)).trans
      (Ext.mk₀_id_comp α))).symm.trans (h5.trans (Ext.comp_zero _ _ _ _ _))

omit [CharZero k] [Smooth X.hom] in
/-- A class whose part supported in an open does not kill `x` after extension by zero from inside
the open does not kill some class either. -/
theorem exists_comp_ne_zero_of_supported {C : Set X.left} (hC : IsLocallyClosed C) (hCU : C ⊆ U)
    [PreservesFiniteLimits (extendByZero (R := differentialOperatorSheaf X) hC)]
    [PreservesFiniteColimits (extendByZero (R := differentialOperatorSheaf X) hC)]
    {O A Y : SheafOfModules.{u} (differentialOperatorSheaf X)} {s : ℕ} (v : Ext.{u} O A s)
    {q t : ℕ} (x : Ext.{u} ((extendByZero hC).obj ((sectionsSupportedInFunctor U).obj A)) Y q)
    (h : s + q = t)
    (hx : ((v.mapExactFunctor (sectionsSupportedInFunctor U)).mapExactFunctor
      (extendByZero hC)).comp x h ≠ 0) :
    ∃ (q' : ℕ) (b : Ext.{u} ((extendByZero hC).obj A) Y q'),
      (Strata.restrictedClass hC v).comp b rfl ≠ 0 := by
  subst h
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  exact ⟨q, exists_comp_mapExactFunctor_ne_zero (supportedι U) (ι := sectionsSupportedInι A U) rfl
    HEq.rfl (isIso_extendByZero_map_sectionsSupportedInι hC hCU A) v x rfl hx⟩

/-- A class of chart modules living on an open has a counterpart between their sections, which
detects it after extension by zero from a subset with concentrated local cohomology. -/
theorem exists_chart_counterpart (hU : IsAffineOpen U)
    [IsNoetherianRing (differentialOperatorsOn X U)]
    [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
    {C : Set X.left} (hC : IsLocallyClosed C) (hCU : C ⊆ U)
    [PreservesFiniteLimits (extendByZero (R := differentialOperatorSheaf X) hC)]
    [PreservesFiniteColimits (extendByZero (R := differentialOperatorSheaf X) hC)] (m : ℕ)
    (hgen : ∀ q, q ≠ m → Subsingleton (Ext.{u} ((extendByZero hC).obj
      (freeOn (differentialOperatorSheaf X) U)) (structureModule X) q))
    {M A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : (chartTransport hU).class' M)
    (hA : (chartTransport hU).class' A)
    (hext : ∀ l i, Subsingleton (Ext.{u} (sumFreeOn U l) A (i + 1))) {s : ℕ} (w : Ext.{u} M A s) :
    ∃ w' : Ext.{u} ((sectionsAt U).obj M) ((sectionsAt U).obj A) s,
      (w ≠ 0 → w' ≠ 0) ∧ ∀ (r : ℕ) (y : Ext.{u} ((sectionsAt U).obj A)
        (localExtModule U hC (structureModule X) m) r), w'.comp y rfl ≠ 0 →
          ∃ x : Ext.{u} ((extendByZero hC).obj A) (structureModule X) (m + r),
            (w.mapExactFunctor (extendByZero hC)).comp x
              (show s + (m + r) = m + (s + r) by omega) ≠ 0 := by
  let D := chartConcentration U hC (structureModule X) m hU hCU hgen
  obtain ⟨w', hw', hrel⟩ := CoverTransport.exists_transport (T := chartTransport hU)
    (Ψ := extendByZero hC) (O := structureModule X)
    (θ := fun M => (localTheta U hC (structureModule X) m M).toAddMonoidHom)
    (fun f x => localTheta_naturality U hC (structureModule X) m f x)
    (fun F hF q hq => by
      obtain ⟨l, rfl⟩ := hF
      exact D.subsingleton_generator _ ⟨l, ⟨rfl⟩⟩ q hq.ne')
    (fun F hF i => by
      obtain ⟨l, rfl⟩ := hF
      exact hext l i)
    s M hM w
  refine ⟨w', hw', fun r y hy => ?_⟩
  obtain ⟨x, hx⟩ := CoverTransport.exists_rel (T := chartTransport hU) (Ψ := extendByZero hC)
    (θ := fun M => (localTheta U hC (structureModule X) m M).toAddMonoidHom)
    (fun M hM => (D.bijective_theta hM.1).2) r _ hA y
  exact ⟨x, hrel r (s + r) rfl x y hx hy⟩

variable (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  (S : Set (Fin n)) {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hA : IsCoherentDModule A)
  (E : IsDeltaOn A hU c S)
  {m : ℕ} (e : Fin m ↪ Fin n) (hS : S ⊆ Set.range e) {C : Set X.left} (hC : IsLocallyClosed C)
  (hCeq : C = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))

omit [Smooth X.hom] in
include hU hCeq in
/-- The cell sees the free modules on the chart in one degree. -/
theorem subsingleton_ext_freeOn_cell [IsNoetherianRing Γ(X.left, U)] (q : ℕ) (hq : q ≠ m) :
    Subsingleton (Ext.{u} ((extendByZero hC).obj (freeOn (differentialOperatorSheaf X) U))
      (structureModule X) q) :=
  (exists_coordinateSocle_structureModule X hU c e hC hCeq).1.subsingleton q hq

include hU hpoly E hA hS hCeq in
/-- **A cell inside the support sees a delta module in one degree.** -/
theorem subsingleton_ext_deltaCell {q : ℕ} (hq : q + S.ncard ≠ 2 * m) :
    Subsingleton (Ext.{u} ((extendByZero hC).obj A) (structureModule X) q) := by
  have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  have : IsNoetherianRing Γ(X.left, U) :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin n) k)
      (AlgEquiv.ofBijective _ hpoly).toRingEquiv
  have hM := isChartModule_of_isCoherentDModule U hU hA
  rcases hq.lt_or_gt with h | h
  · obtain ⟨E⟩ := E
    exact subsingleton_ext_deltaModule hU c S e hS hM E hC hCeq h
  · have := isNoetherianRing_differentialOperatorsOn U hU c
    have hgen := subsingleton_ext_freeOn_cell hU c e hC hCeq
    have hCU : C ⊆ U := hCeq ▸ Set.sdiff_subset
    have hsm : S.ncard ≤ m := by
      classical
      refine le_trans (Set.ncard_le_ncard hS (Set.finite_range e)) ?_
      rw [Set.ncard_range_of_injective e.injective, Nat.card_fin]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ q by omega)
    obtain ⟨F⟩ := (chartConcentration U hC (structureModule X) m hU hCU hgen).nonempty_linearEquiv
      i _ hM
    have := subsingleton_ext_delta_of_gt hU c S E hpoly e hS hC hCeq (i := i) (by omega)
    exact F.toEquiv.subsingleton

variable [IsAlgClosed k] {s : ℕ} (hs : S.ncard = s) (v : Ext.{u} (structureModule X) A s)
  (hv : (Ext.mk₀ (sectionsSupportedInι (structureModule X) U)).comp v (zero_add s) ≠ 0)

include hU hpoly E hA hS hCeq hs hv in
/-- A class non-zero on the chart does not kill the line of the cell. -/
theorem exists_restrictedClass_comp_ne_zero :
    ∃ (q : ℕ) (b : Ext.{u} ((extendByZero hC).obj A) (structureModule X) q),
      (Strata.restrictedClass hC v).comp b rfl ≠ 0 := by
  classical
  have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  have : IsNoetherianRing Γ(X.left, U) :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin n) k)
      (AlgEquiv.ofBijective _ hpoly).toRingEquiv
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have hgen := subsingleton_ext_freeOn_cell hU c e hC hCeq
  have hCU : C ⊆ U := hCeq ▸ Set.sdiff_subset
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf X) hC
  let R := differentialOperatorSheaf X
  have := SheafOfModules.isGrothendieckAbelian R
  let G := sectionsSupportedInFunctor (R := R) U
  let Ψ := extendByZero (R := R) hC
  let O := structureModule X
  -- the class of the parts supported in the chart
  let w : Ext.{u} (G.obj O) (G.obj A) s := v.mapExactFunctor G
  have hw : w ≠ 0 := fun h => hv (by
    have hnat := ExtExternal.mapExactFunctor_naturality (supportedι U) v
    rw [mapExactFunctor_id_of_enoughInjectives] at hnat
    exact hnat.symm.trans ((congrArg (fun z => Ext.comp z _ (add_zero s)) h).trans
      (Ext.zero_comp _ _ _ _ _)))
  obtain ⟨w', hw', hrel⟩ := exists_chart_counterpart hU hC hCU m hgen (M := G.obj O) (A := G.obj A)
    (class'_sectionsSupportedIn hU (isChartModule_structureModule hU))
    (class'_sectionsSupportedIn hU (isChartModule_of_isCoherentDModule U hU hA))
    (subsingleton_ext_sumFreeOn_sectionsSupportedIn hU (isQuasicoherent_of_isCoherent hA)) w
  -- the sections over the chart
  let iO : (sectionsAt U).obj (G.obj O) ≅ (sectionsAt U).obj O :=
    @asIso _ _ _ _ _ (isIso_sectionsAt_sectionsSupportedInι (U := U) O)
  let iA : (sectionsAt U).obj (G.obj A) ≅ (sectionsAt U).obj A :=
    @asIso _ _ _ _ _ (isIso_sectionsAt_sectionsSupportedInι (U := U) A)
  obtain ⟨r, y, hr, hy⟩ := exists_comp_ne_zero_of_iso hU c S E hpoly e hS hC hCeq iO iA hs w'
    (hw' hw)
  obtain ⟨x, hx⟩ := hrel r y hy
  exact exists_comp_ne_zero_of_supported hC hCU v x (by omega) hx

include hU hpoly E hA hS hCeq hs hv in
/-- **On a cell inside the support the restricted class maps onto.** -/
theorem surjective_restrictedClass_comp_deltaCell (q r : ℕ) (hqr : s + q = r) :
    Function.Surjective fun b : Ext.{u} ((extendByZero hC).obj A) (structureModule X) q =>
      (Strata.restrictedClass hC v).comp b hqr := by
  obtain ⟨q₀, b, hb⟩ := exists_restrictedClass_comp_ne_zero hU c hpoly S hA E e hS hC hCeq hs v hv
  have hY : IsCellChart X C m := ⟨U, hU, n, c, hpoly, e, hCeq⟩
  obtain ⟨hzero, hfin, hrank⟩ := hY.ext_eq hC (s + q₀)
  have hdeg : s + q₀ = 2 * m := by
    by_contra h
    have := hzero h
    exact hb (Subsingleton.elim _ _)
  rw [if_pos hdeg] at hrank
  by_cases hq : q = q₀
  · subst hq hqr
    exact surjective_comp_of_finrank_eq_one hrank hb
  · have := (hY.ext_eq hC r).1 (by omega)
    exact fun z => ⟨0, Subsingleton.elim _ _⟩

end SatakeTheory

end
