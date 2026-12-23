import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OperatorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerBasis

/-!
# Coefficients of functions near a point

Vectors dual to the powers of a coordinate on one affine neighbourhood of a point give the
coefficients of the power series of the functions on every neighbourhood.

## Main results

* `SatakeTheory.CoarseFunctor.exists_germ_add_pow_mul`: functions are polynomials in a coordinate up
  to multiples of its powers.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.comp_germ`: the coefficients.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite ClassicalLanglands
open DerivedGeometry.SmoothCrystals (operatorSections)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open Point (point)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ X}
  {W W' : X.left.Opens}

/-- **Functions near a point are polynomials in a coordinate**, up to multiples of its powers. -/
theorem exists_germ_add_pow_mul {hx : ratPointImage x ∈ W} {s : Γ(X.left, W)}
    (hs : IsUniformizerAt x (X.left.presheaf.germ W _ hx s)) (n : ℕ)
    (g : X.left.presheaf.stalk (ratPointImage x)) :
    ∃ (p : Γ(X.left, W)) (r : X.left.presheaf.stalk (ratPointImage x)),
      g = X.left.presheaf.germ W _ hx p + X.left.presheaf.germ W _ hx s ^ n * r := by
  induction n with
  | zero => exact ⟨0, g, by simp⟩
  | succ n ih =>
    obtain ⟨p, r, rfl⟩ := ih
    let c : k := Scheme.stalkClosedPointTo x.left r
    have hc : Scheme.stalkClosedPointTo x.left (constantsToStalk X _ c) = c :=
      congr($(constantsToStalk_stalkClosedPointTo x) c)
    have hm : r - constantsToStalk X _ c ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalRing.mem_maximalIdeal _).2 fun h =>
        (h.map (Scheme.stalkClosedPointTo x.left).hom).ne_zero (by
          rw [map_sub]
          exact sub_eq_zero.2 hc.symm)
    rw [← hs.span_eq, Ideal.mem_span_singleton'] at hm
    obtain ⟨r', hr'⟩ := hm
    refine ⟨p + BeilinsonDrinfeldGrassmannian.sectionsHom (k := k) W c * s ^ n, r', ?_⟩
    rw [map_add, map_mul, map_pow, germ_sectionsHom, ← sub_add_cancel r (constantsToStalk X _ c),
      ← hr']
    ring

variable [CharZero k] [Smooth X.hom] [X.left.IsSeparated]

/-- Maps from the operators to the sections over an affine open factor through the operators on
every larger affine open. -/
theorem extendUnit_comp_timesSectionHom (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ W)
    {M : DModule X} (m : M.obj.val.obj (op W')) :
    extendUnit hW (operatorModule X) ≫ timesSectionHom hW hW' h m =
      extendUnit hW' (operatorModule X) ≫ timesSectionHom hW' hW' le_rfl m :=
  ObjectProperty.hom_ext _ (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun r => by
      change timesSection h m V.unop (ringRes _ inf_le_right r) =
        timesSection le_rfl m V.unop (ringRes _ inf_le_right r)
      exact congrArg (fun P : OperatorsOn (W' ⊓ V.unop) =>
        P • resHom M.obj (inf_le_left : W' ⊓ V.unop ≤ W') m)
          ((ringRes_ringRes _ (inf_le_inf_right _ h) r).trans
            (ringRes_ringRes _ (inf_le_inf_right _ le_rfl) r).symm))))

/-- **The coefficients of functions near the point**, for vectors dual to the powers of a coordinate
`s` on another neighbourhood. -/
theorem IsPowerBasis.comp_germ {D : Type*} [Category* D] [Preadditive D] [Linear k D]
    {Φ : DModule X ⥤ D} [Φ.Additive] {u : D}
    (hΦ : ∀ {W : X.left.Opens} (_ : IsAffineOpen W) (_ : ratPointImage x ∈ W)
      {M N : DModule X} (f : M ⟶ N), IsIso ((operatorSections W).map f) → IsIso (Φ.map f))
    {W₁ : X.left.Opens} (h₁ : IsAffineOpen W₁) {hx₁ : ratPointImage x ∈ W₁}
    {s : Γ(X.left, W₁)} (hs : IsUniformizerAt x (X.left.presheaf.germ W₁ _ hx₁ s))
    {δ : ℕ → (u ⟶ Φ.obj (operatorModule X))}
    (hδ : IsPowerBasis h₁ Φ (seriesAt hs) s fun j => δ j ≫ Φ.map (extendUnit h₁ _))
    {W : X.left.Opens} (hW : IsAffineOpen W) (hx : ratPointImage x ∈ W)
    (f : Γ(X.left, W)) (j : ℕ) :
    δ j ≫ Φ.map (extendUnit hW _ ≫ timesFunction hW f) =
      (hs.expansion (X.left.presheaf.germ W _ hx f)).coeff j •
        δ 0 ≫ Φ.map (extendUnit hW _ ≫ timesFunction hW 1) := by
  obtain ⟨p, r, e⟩ := exists_germ_add_pow_mul hs (j + 1) (X.left.presheaf.germ W _ hx f)
  obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf r
  -- the equation between functions on an affine neighbourhood
  obtain ⟨W₂, h₂, hx₂, h, h', r, hf⟩ : ∃ (W₂ : X.left.Opens) (_ : IsAffineOpen W₂)
      (_ : ratPointImage x ∈ W₂) (h : W₂ ≤ W) (h' : W₂ ≤ W₁) (r : Γ(X.left, W₂)),
        restrictSections X h f = restrictSections X h' p +
          restrictSections X h' (s ^ (j + 1)) * r := by
    have hxV : ratPointImage x ∈ W₁ ⊓ U := ⟨hx₁, hxU⟩
    obtain ⟨T, hxT, i, i', hT⟩ := TopCat.Presheaf.germ_eq X.left.presheaf _ hx hxV f
      (restrictSections X inf_le_left p +
        restrictSections X inf_le_left (s ^ (j + 1)) * restrictSections X inf_le_right r) (by
        rw [map_add, map_mul]
        refine e.trans (congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) ?_ ?_))
        · exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
        · exact (map_pow _ _ _).symm.trans (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
        · exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm)
    obtain ⟨W₂, h₂, hx₂, hle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hxT
    have hU := (hle.trans i'.le).trans inf_le_right
    refine ⟨W₂, h₂, hx₂, hle.trans i.le, (hle.trans i'.le).trans inf_le_left,
      restrictSections X hU r, ?_⟩
    have hT' : restrictSections X i.le f = restrictSections X i'.le _ := hT
    simpa only [map_add, map_mul, restrictSections_restrictSections] using
      congrArg (restrictSections X hle) hT'
  -- the coefficients of sections over it
  let v (i : ℕ) (m : Γ(X.left, W₂)) : u ⟶ Φ.obj ((extendAffine h₂).obj
      (DModule.structureSheaf X)) :=
    (δ i ≫ Φ.map (extendUnit h₁ _)) ≫ Φ.map (timesSectionHom h₁ h₂ h' m)
  have hv {T : X.left.Opens} (hT : IsAffineOpen T) (hT₂ : W₂ ≤ T) (i : ℕ)
      (m : Γ(X.left, T)) : (δ i ≫ Φ.map (extendUnit hT _ ≫ timesFunction hT m)) ≫
        Φ.map (extendRestrict hT h₂ hT₂ (DModule.structureSheaf X)) =
          v i (restrictSections X hT₂ m) := by
    refine (Category.assoc _ _ _).trans ((congrArg (δ i ≫ ·) ((Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map ?_).trans (Φ.map_comp _ _)))).trans (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (extendUnit hT _ ≫ ·)
      (timesSectionHom_extendRestrict hT hT h₂ le_rfl hT₂ (M := DModule.structureSheaf X)
        m)).trans ?_)
    exact (extendUnit_comp_timesSectionHom hT h₂ hT₂ (M := DModule.structureSheaf X) _).trans
      (extendUnit_comp_timesSectionHom h₁ h₂ h' (M := DModule.structureSheaf X) _).symm
  have hσ : seriesAt hs s = PowerSeries.X := hs.expansion_self
  have h₃ : v j (restrictSections X h' (s ^ (j + 1)) * r) = 0 := by
    have e₁ : timesSectionHom h₁ h₂ h' (M := DModule.structureSheaf X)
        (restrictSections X h' (s ^ (j + 1)) * r) =
          timesOperator h₁ h₁ le_rfl (functionOperator W₁ (s ^ (j + 1))) ≫
            timesSectionHom h₁ h₂ h' (M := DModule.structureSheaf X) r := by
      refine Eq.trans (congrArg _ ?_) (timesOperator_comp_timesSectionHom h₁ h₁ h₂ le_rfl h'
        (M := DModule.structureSheaf X) _ r).symm
      rw [resOperators_functionOperator]
      exact (functionOperator_apply _ _).symm
    have e₂ := hδ.comp_map (functionOperator W₁ (s ^ (j + 1))) j 0 fun b _ => by
      rw [coeff_functionOperator hσ, map_pow, hσ, PowerSeries.coeff_X_pow]
      split_ifs <;> first | rfl | omega
    refine (congrArg (_ ≫ ·) ((congrArg Φ.map e₁).trans (Φ.map_comp _ _))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₂).trans ?_))
    rw [Finset.range_zero, Finset.sum_empty, Limits.zero_comp]
  have h₄ : v j (restrictSections X h' p) = (seriesAt hs p).coeff j • v 0 1 := by
    have e₁ (i : ℕ) (m : Γ(X.left, W₁)) : δ i ≫ Φ.map (extendUnit h₁ _ ≫ timesFunction h₁ m) =
        (δ i ≫ Φ.map (extendUnit h₁ _)) ≫ Φ.map (timesFunction h₁ m) :=
      (congrArg (δ i ≫ ·) (Φ.map_comp _ _)).trans (Category.assoc _ _ _).symm
    have e₂ : δ j ≫ Φ.map (extendUnit h₁ _ ≫ timesFunction h₁ p) = (seriesAt hs p).coeff j •
        δ 0 ≫ Φ.map (extendUnit h₁ _ ≫ timesFunction h₁ 1) :=
      (e₁ j p).trans ((hδ.comp_function hσ p j).trans (congrArg (_ • ·) (e₁ 0 1).symm))
    rw [← hv h₁, e₂, Linear.smul_comp, hv, map_one]
  have h₅ : (hs.expansion (X.left.presheaf.germ W _ hx f)).coeff j =
      (seriesAt hs p).coeff j := by
    rw [e, map_add, map_mul, map_pow, hs.expansion_self, map_add, PowerSeries.coeff_X_pow_mul',
      if_neg (by omega), add_zero]
    rfl
  have hΦ' := hΦ h₂ hx₂ _ (isIso_operatorSections_extendRestrict hW h₂ h
    (DModule.structureSheaf X) inf_le_right)
  rw [← cancel_mono (Φ.map (extendRestrict hW h₂ h (DModule.structureSheaf X))),
    Linear.smul_comp, hv, hv, hf, h₅, map_one, ← h₄]
  have e₀ (a b : Γ(X.left, W₂)) : timesSectionHom h₁ h₂ h' (M := DModule.structureSheaf X) (a + b) =
      timesSectionHom h₁ h₂ h' (M := DModule.structureSheaf X) a +
        timesSectionHom h₁ h₂ h' (M := DModule.structureSheaf X) b :=
    ObjectProperty.hom_ext _ (extendSection_add (M := (DModule.structureSheaf X).obj) h' a b)
  refine Eq.trans ?_ ((congrArg (v j _ + ·) h₃).trans (add_zero _))
  exact (congrArg (_ ≫ ·) ((congrArg Φ.map (e₀ _ _)).trans Φ.map_add)).trans
    (Preadditive.comp_add _ _ _ _ _ _)

end SatakeTheory.CoarseFunctor

end
