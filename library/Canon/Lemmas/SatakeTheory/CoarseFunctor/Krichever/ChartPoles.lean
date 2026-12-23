import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerBasis
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleLifts

/-!
# Poles along the zeros of a function with one pole

Let `W₀` be the complement of a point of a curve, `W₁` a neighbourhood with a coordinate `s` and `f`
a function on `W₀` that has the form `v * s ^ (-m)` near the point, with an invertible function `v`.
The locus `W` where `f` does not vanish, with the point, is a chart, and poles along the zeros of
`f` are poles at the point: the product with powers of `f` carries one to the other.

## Main definitions

* `SatakeTheory.CoarseFunctor.chartPoles`: the operators with poles at the point, with the products
  with powers of `f` as maps.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_chartPoles_iso`: they are the operators with poles along the
  zeros of `f`.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.poleCoef_comp_gluedMap_function`: the products on
  coefficients.
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals
open ClassicalLanglands (ringRes_self)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W W₀ W₁ : X.left.Opens} (hW : IsAffineOpen W) (h₀ : IsAffineOpen W₀)
  (h₁ : IsAffineOpen W₁) {s : Γ(X.left, W₁)} (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s)
  {f : Γ(X.left, W₀)} (hf : W ⊓ W₀ ≤ X.left.basicOpen f) {v : Γ(X.left, W₁)ˣ} {m : ℕ}
  (hv : restrictSections X inf_le_left f *
    restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) = restrictSections X inf_le_right v.1)

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
include hv in
theorem pow_mul_polePower {a b : ℤ} (h : a ≤ b) :
    resOperators inf_le_left (functionOperator W₀ (f ^ (b - a).toNat)) * polePower hs (m * b) =
      polePower hs (m * a) *
        resOperators inf_le_right (functionOperator W₁ ((v : Γ(X.left, W₁)) ^ (b - a).toNat)) := by
  refine functionOperator_mul_polePower hs (n := m * (b - a).toNat) ?_ ?_
  · push_cast
    rw [Int.toNat_of_nonneg (sub_nonneg.2 h)]
    ring
  · rw [pow_mul, map_pow, map_pow, ← mul_pow, hv, map_pow]

/-- The operators with poles for equal bounds. -/
def polesIso {a b : ℤ} (h : a = b) :
    glued h₀ h₁ (polePower hs a) ≅ glued h₀ h₁ (polePower hs b) :=
  eqToIso (congrArg (fun n => glued h₀ h₁ (polePower hs n)) h)

theorem polesIso_comp_gluedMap {a a' b b' : ℤ} (ha : a' = a) (hb : b = b') {P₀ : OperatorsOn W₀}
    {P₁ : OperatorsOn W₁} (e : resOperators inf_le_left P₀ * polePower hs b =
      polePower hs a * resOperators inf_le_right P₁) :
    (polesIso h₀ h₁ hs ha).hom ≫ gluedMap h₀ h₁ e ≫ (polesIso h₀ h₁ hs hb).hom =
      gluedMap h₀ h₁ (σ := polePower hs a') (σ' := polePower hs b') (P₀ := P₀) (P₁ := P₁)
        (by rw [ha, ← hb, e]) := by
  subst ha hb
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **The operators with poles at the point**, with the products with the powers of `f` as maps. -/
def chartPoles : ℤ ⥤ DModule X where
  obj n := glued h₀ h₁ (polePower hs (m * n))
  map {a b} g := gluedMap h₀ h₁ (pow_mul_polePower hs hv (leOfHom g))
  map_id a := glued_hom_ext h₀ h₁
    (by rw [gluedMap_fst, sub_self, Int.toNat_zero, pow_zero, map_one, timesOperator_one,
      Category.comp_id, Category.id_comp])
    (by rw [gluedMap_snd, sub_self, Int.toNat_zero, pow_zero, map_one, timesOperator_one,
      Category.comp_id, Category.id_comp])
  map_comp {a b c} g g' := by
    have e : (c - a).toNat = (b - a).toNat + (c - b).toNat := by
      have := leOfHom g; have := leOfHom g'; lia
    refine glued_hom_ext h₀ h₁ ?_ ?_
    · rw [Category.assoc, gluedMap_fst, gluedMap_fst, gluedMap_fst_assoc, timesOperator_comp,
        ringRes_self, e, pow_add, map_mul]
    · rw [Category.assoc, gluedMap_snd, gluedMap_snd, gluedMap_snd_assoc, timesOperator_comp,
        ringRes_self, e, pow_add, map_mul]

variable (hVW : W₁ ≤ W)

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
include hv in
theorem resOperators_polePower_mul (n : ℤ) :
    resOperators (le_inf (inf_le_right.trans hVW) inf_le_left : W₀ ⊓ W₁ ≤ W ⊓ W₀) (polePower hf n) *
      polePower hs (m * n) =
        resOperators inf_le_right (functionOperator W₁ (v ^ n : Γ(X.left, W₁)ˣ)) := by
  have h : W₀ ⊓ W₁ ≤ W ⊓ W₀ := le_inf (inf_le_right.trans hVW) inf_le_left
  have e : Units.map (restrictSections X h).toMonoidHom (isUnit_restrictSections hf).unit *
      (isUnit_restrictSections hs).unit ^ m =
        Units.map (restrictSections X inf_le_right).toMonoidHom v := by
    refine Units.ext (Eq.trans ?_ hv)
    rw [map_pow]
    exact congrArg (· * _) (restrictSections_restrictSections X _ _ _)
  rw [polePower_eq, polePower_eq, resOperators_functionOperator, resOperators_functionOperator,
    ← map_mul]
  refine congrArg (functionOperator _) ?_
  have e' := congrArg (fun x => ((x ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁))) e
  rw [zpow_mul, zpow_natCast]
  simp only [mul_zpow, ← map_zpow, Units.val_mul] at e'
  exact e'

/-- Poles along the zeros of `f` as poles at the point. -/
def toChartPoles (n : ℤ) : glued hW h₀ (polePower hf n) ⟶ glued h₀ h₁ (polePower hs (m * n)) :=
  (isPullback_glued h₀ h₁ _).lift (gluedSnd hW h₀ _) (gluedFst hW h₀ _ ≫
    timesOperator hW h₁ hVW (functionOperator W₁ (v ^ n : Γ(X.left, W₁)ˣ))) (by
      have h : W₀ ⊓ W₁ ≤ W ⊓ W₀ := le_inf (inf_le_right.trans hVW) inf_le_left
      have e : timesOperator h₀ (h₀.inf h₁) inf_le_left (polePower hs (m * n)) =
          timesOperator h₀ (hW.inf h₀) inf_le_right 1 ≫
            timesOperator (hW.inf h₀) (h₀.inf h₁) h (polePower hs (m * n)) := by
        rw [timesOperator_comp, map_one, one_mul]
      rw [e, ← Category.assoc, ← (isPullback_glued hW h₀ (polePower hf n)).w, Category.assoc,
        timesOperator_comp, resOperators_polePower_mul hs hf hv hVW, Category.assoc,
        timesOperator_comp, mul_one])

@[reassoc]
theorem toChartPoles_fst (n : ℤ) :
    toChartPoles hW h₀ h₁ hs hf hv hVW n ≫ gluedFst h₀ h₁ _ = gluedSnd hW h₀ _ :=
  IsPullback.lift_fst _ _ _ _

@[reassoc]
theorem toChartPoles_snd (n : ℤ) : toChartPoles hW h₀ h₁ hs hf hv hVW n ≫ gluedSnd h₀ h₁ _ =
    gluedFst hW h₀ _ ≫ timesOperator hW h₁ hVW (functionOperator W₁ (v ^ n : Γ(X.left, W₁)ˣ)) :=
  IsPullback.lift_snd _ _ _ _

include h₀ h₁ in
omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
/-- Maps of D-modules that are invertible on the sections over two affine opens that cover the
scheme are invertible. -/
theorem isIso_of_operatorSections (h : W₀ ⊔ W₁ = ⊤) {M N : DModule X} (g : M ⟶ N)
    (hg₀ : IsIso ((operatorSections W₀).map g)) (hg₁ : IsIso ((operatorSections W₁).map g)) :
    IsIso g := by
  have key {W : X.left.Opens} (hW : IsAffineOpen W) (h : IsIso ((operatorSections W).map g)) :
      IsIso ((openSections hW).map g) :=
    inferInstanceAs (IsIso ((operatorsModulesEquiv hW).functor.map ((operatorSections W).map g)))
  refine isIso_of_openSections (W := fun b : Bool => bif b then W₀ else W₁)
    (by simpa using ⟨h₁, h₀⟩) (fun x => ?_) g (Bool.forall_bool.2 ⟨key h₁ hg₁, key h₀ hg₀⟩)
  obtain hx | hx : x ∈ W₀ ∨ x ∈ W₁ := (h.ge trivial : x ∈ W₀ ⊔ W₁)
  exacts [⟨true, hx⟩, ⟨false, hx⟩]

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
theorem isIso_operatorSections_of_comp {M N P : DModule X} {g : M ⟶ N} {p : N ⟶ P} {q : M ⟶ P}
    (e : g ≫ p = q) (hp : IsIso ((operatorSections W).map p))
    (hq : IsIso ((operatorSections W).map q)) : IsIso ((operatorSections W).map g) := by
  subst e
  rw [Functor.map_comp] at hq
  exact IsIso.of_isIso_comp_right _ ((operatorSections W).map p)

theorem isIso_toChartPoles (h : W₀ ⊔ W₁ = ⊤) (n : ℤ) :
    IsIso (toChartPoles hW h₀ h₁ hs hf hv hVW n) := by
  refine isIso_of_operatorSections h₀ h₁ h _
    (isIso_operatorSections_of_comp (toChartPoles_fst hW h₀ h₁ hs hf hv hVW n)
      (isIso_operatorSections_gluedFst h₀ h₁ _)
        (isIso_operatorSections_gluedSnd hW h₀ (Units.isUnit _)))
    (isIso_operatorSections_of_comp (toChartPoles_snd hW h₀ h₁ hs hf hv hVW n)
      (isIso_operatorSections_gluedSnd h₀ h₁ (Units.isUnit _)) ?_)
  have := isIso_operatorSections_gluedFst_of_le hW h₀ h₁ hVW (polePower hf n)
  have := isIso_operatorSections_timesOperator hW h₁ hVW inf_le_right
    ((v ^ n).isUnit.map (functionOperator W₁))
  rw [Functor.map_comp]
  infer_instance

include hVW in
/-- **Poles along the zeros of `f` are poles at the point.** -/
theorem nonempty_chartPoles_iso (h : W₀ ⊔ W₁ = ⊤) :
    Nonempty (poleModules hf hW h₀ ≅ chartPoles h₀ h₁ hs hv) := by
  let t (n : ℤ) := toChartPoles hW h₀ h₁ hs hf hv hVW n
  refine ⟨NatIso.ofComponents (fun n => @asIso _ _ _ _ (t n)
    (isIso_toChartPoles hW h₀ h₁ hs hf hv hVW h n)) fun {a b} g => ?_⟩
  change gluedMap hW h₀ (polePower_mul hf (leOfHom g)) ≫ t b =
    t a ≫ gluedMap h₀ h₁ (pow_mul_polePower hs hv (leOfHom g))
  refine glued_hom_ext h₀ h₁ ?_ ?_
  · rw [Category.assoc, Category.assoc, toChartPoles_fst, gluedMap_fst, gluedMap_snd,
      toChartPoles_fst_assoc]
  · rw [Category.assoc, Category.assoc, toChartPoles_snd, gluedMap_snd, gluedMap_fst_assoc,
      toChartPoles_snd_assoc, timesOperator_comp, timesOperator_comp, map_one, one_mul,
      ringRes_self, ← map_mul]
    refine congrArg (fun x => _ ≫ timesOperator hW h₁ hVW (functionOperator W₁ x)) ?_
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (sub_nonneg.2 (leOfHom g)), add_sub_cancel]

variable {hs} in
/-- The products with powers of `f` are invertible over the chart. -/
theorem isIso_operatorSections_chartPoles (i : poleModules hf hW h₀ ≅ chartPoles h₀ h₁ hs hv)
    {a b : ℤ} (g : a ⟶ b) : IsIso ((operatorSections W).map ((chartPoles h₀ h₁ hs hv).map g)) := by
  have e : gluedMap hW h₀ (polePower_mul hf (leOfHom g)) ≫ gluedFst hW h₀ _ =
      gluedFst hW h₀ (polePower hf a) := by
    rw [gluedMap_fst, timesOperator_one, Category.comp_id]
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight i (operatorSections W)) g).1
    (isIso_operatorSections_of_comp e (isIso_operatorSections_gluedFst hW h₀ _)
      (isIso_operatorSections_gluedFst hW h₀ _))

section Coefficients

variable {D : Type*} [Category* D] [Preadditive D] [Linear k D] {Φ : DModule X ⥤ D} {o : D}
  [∀ n : ℤ, IsIso (Φ.map (gluedSnd h₀ h₁ (polePower hs n)))]
  {δ : ℕ → (o ⟶ Φ.obj (extendOperators h₁))} {σ : Γ(X.left, W₁) →+* PowerSeries k}

/-- **Products with functions** with a pole change the coefficients by a power series. -/
theorem IsPowerBasis.poleCoef_comp_gluedMap_function (hδ : IsPowerBasis h₁ Φ σ s δ)
    (hσ : σ s = PowerSeries.X) {l : ℕ} {P₀ : OperatorsOn W₀} {v : Γ(X.left, W₁)}
    (e : resOperators inf_le_left P₀ * polePower hs (-(0 : ℕ)) =
      polePower hs (-l) * resOperators inf_le_right (functionOperator W₁ v)) (i : ℕ) :
    poleCoef h₀ h₁ hs δ l (i - l) ≫ Φ.map (gluedMap h₀ h₁ e) =
      ∑ p ∈ Finset.range (i + 1),
        PowerSeries.coeff (i - p) (σ v) • poleCoef h₀ h₁ hs δ (0 : ℕ) (p - (0 : ℕ)) := by
  refine (hδ.poleCoef_comp_gluedMap h₀ h₁ hs (d := l) (by simp) e
    (m := fun i b => (σ v).coeff (i + l - b).toNat) (fun j b => ?_) _).trans ?_
  · rw [coeff_functionOperator hσ]
    split_ifs with hb
    · exact congrArg (fun n => (σ v).coeff n) (by omega)
    · rfl
  · refine Finset.sum_nbij' Int.toNat (fun p : ℕ => (p : ℤ)) (fun b hb => ?_) (fun p hp => ?_)
      (fun b hb => ?_) (fun p _ => Int.toNat_natCast p) fun b hb => ?_
    · rw [Finset.mem_Icc] at hb
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.mem_Icc] at hb
      omega
    · rw [Finset.mem_Icc] at hb
      exact congrArg₂ (· • ·) (congrArg (fun n => PowerSeries.coeff n (σ v)) (by omega))
        (congrArg (poleCoef h₀ h₁ hs δ (0 : ℕ)) (by omega))

end Coefficients

end SatakeTheory.CoarseFunctor

end
