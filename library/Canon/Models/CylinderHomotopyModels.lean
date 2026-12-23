import Canon.Models.SpectrumSmashPlus
import Canon.Models.WirthmullerSpectra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Models for homotopies between maps of orthogonal `G`-spectra

Spectra `X ∧ A₊`, maps between them and a `C₂`-spectrum with a non-trivial action, used to test
the cylinder on an orthogonal `G`-spectrum and the homotopies between maps of such spectra.
-/

open CategoryTheory OnePoint SpectrumSmashPlus

noncomputable section

namespace CylinderHomotopyModels

universe u

/-- `X ∧ A₊` for an orthogonal spectrum `X` and a space `A`. -/
abbrev smashO (X : OrthogonalSpectrum.{u}) (A : TopCat.{u}) : OrthogonalSpectrum.{u} :=
  smashPlus (hG := locallyCompactSpace_orthogonalGroup) X A

/-- The map `x ↦ x ∧ a` from `X` to `X ∧ A₊`. -/
abbrev inclO (X : OrthogonalSpectrum.{u}) {A : TopCat.{u}} (a : A) : X ⟶ smashO X A :=
  pointInclusion (hG := locallyCompactSpace_orthogonalGroup) X a

/-- The map `X → Y` that is constant at the base points. -/
def zeroHom (X Y : OrthogonalSpectrum.{u}) : X ⟶ Y :=
  ⟨fun n _ => Y.base n, fun _ => continuous_const, fun _ => rfl,
    fun n A _ => (Y.act_base n A).symm, fun n m k h _ v => (Y.σ_base n m k h v).symm⟩

/-- The projection `X ∧ A₊ → X`, `x ∧ a ↦ x`. -/
def proj (X : OrthogonalSpectrum.{u}) (A : TopCat.{u}) : smashO X A ⟶ X :=
  lift (hG := locallyCompactSpace_orthogonalGroup) (fun _ => 𝟙 X) fun _ => continuous_snd

/-- The sphere spectrum. -/
abbrev sphere : OrthogonalSpectrum.{0} := WirthmullerSanity.sphereSpectrum

/-- The point `0` of `S⁰`, the level `0` of the sphere spectrum. -/
def zeroPt : sphere.X 0 := ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))

theorem zeroPt_ne_base : zeroPt ≠ sphere.base 0 :=
  OnePoint.coe_ne_infty _

/-- `S⁰` is discrete. -/
theorem discreteTopology_sphereZero : DiscreteTopology (sphere.X 0) :=
  haveI : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
  inferInstanceAs (DiscreteTopology (OnePoint (Fin 0 → ℝ)))

/-- The concatenation of two paths `φ`, `ψ` in a set `M`: `φ` at double speed, then `ψ`. -/
def concat {M : Type*} (φ ψ : unitInterval → M) (t : unitInterval) : M :=
  if (t : ℝ) ≤ 1 / 2 then φ (Set.projIcc 0 1 zero_le_one (2 * t))
  else ψ (Set.projIcc 0 1 zero_le_one (2 * t - 1))

theorem concat_zero {M : Type*} (φ ψ : unitInterval → M) : concat φ ψ 0 = φ 0 := by
  have h : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
    rw [Set.Icc.coe_zero, mul_zero]
    exact Set.projIcc_left zero_le_one
  have h' : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  exact (if_pos h').trans (congrArg φ h)

theorem concat_one {M : Type*} (φ ψ : unitInterval → M) : concat φ ψ 1 = ψ 1 := by
  have h : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
    rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact Set.projIcc_right zero_le_one
  have h' : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  exact (if_neg h').trans (congrArg ψ h)

/-- Two paths of maps `A → B` that are continuous in `(t, a)` and meet, `φ 1 = ψ 0`, concatenate
to such a path. -/
theorem continuous_concat {M A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (ev : M → A → B) {φ ψ : unitInterval → M}
    (hφ : Continuous fun p : unitInterval × A => ev (φ p.1) p.2)
    (hψ : Continuous fun p : unitInterval × A => ev (ψ p.1) p.2) (h : φ 1 = ψ 0) :
    Continuous fun p : unitInterval × A => ev (concat φ ψ p.1) p.2 := by
  have e : (fun p : unitInterval × A => ev (concat φ ψ p.1) p.2) = fun p =>
      if (p.1 : ℝ) ≤ 1 / 2 then ev (φ (Set.projIcc 0 1 zero_le_one (2 * p.1))) p.2
      else ev (ψ (Set.projIcc 0 1 zero_le_one (2 * p.1 - 1))) p.2 :=
    funext fun p => apply_ite (fun m => ev m p.2) _ _ _
  have c₁ : Continuous fun p : unitInterval × A =>
      (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.1), p.2) :=
    (continuous_projIcc.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd
  have c₂ : Continuous fun p : unitInterval × A =>
      (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.1 - 1), p.2) :=
    (continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd
  rw [e]
  refine Continuous.if_le (hφ.comp c₁) (hψ.comp c₂)
    (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
  have e₁ : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ)) = 1 := by
    rw [hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact Set.projIcc_right zero_le_one
  have e₂ : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1) = 0 := by
    rw [hp, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
    exact Set.projIcc_left zero_le_one
  simp only [e₁, e₂, h]

/-- The punctured plane `ℂ ∖ {0}`. -/
abbrev Punctured : Type := {z : ℂ // z ≠ 0}

/-- Complex conjugation on the punctured plane. -/
def conjMap : C(Punctured, Punctured) :=
  ⟨fun z => ⟨(starRingEnd ℂ) z.1, (map_ne_zero _).2 z.2⟩,
    (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _⟩

theorem conjMap_comp_conjMap :
    TopCat.ofHom conjMap ≫ TopCat.ofHom conjMap = 𝟙 (TopCat.of Punctured) :=
  TopCat.hom_ext (ContinuousMap.ext fun _ => Subtype.ext (Complex.conj_conj _))

/-- `C₂ = ℤˣ` acting on the punctured plane, `-1` by complex conjugation. -/
def conjAction : Action TopCat.{0} ℤˣ where
  V := TopCat.of Punctured
  ρ :=
    { toFun := fun u => if u = 1 then 𝟙 _ else TopCat.ofHom conjMap
      map_one' := if_pos rfl
      map_mul' := fun u v => by
        have h : (-1 : ℤˣ) ≠ 1 := by decide
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;>
          simp [h, End.mul_def, conjMap_comp_conjMap] }

theorem conjAction_ρ_neg_one : conjAction.ρ (-1) = TopCat.ofHom conjMap :=
  (if_neg (by decide) :
    (if (-1 : ℤˣ) = 1 then 𝟙 (TopCat.of Punctured) else TopCat.ofHom conjMap) = _)

/-- The orthogonal `C₂`-spectrum `𝕊 ∧ (ℂ ∖ {0})₊`, with `-1` acting by complex conjugation on the
punctured plane. -/
def twisted : OrthogonalGSpectrum.{0} ℤˣ :=
  ⟨((smashPlusFunctor (hG := locallyCompactSpace_orthogonalGroup) sphere).mapAction ℤˣ).obj
    conjAction, fun n => continuous_prod_of_discrete_left.mpr fun g =>
      ((((smashPlusFunctor (hG := locallyCompactSpace_orthogonalGroup) sphere).mapAction ℤˣ).obj
        conjAction).ρ g).continuous_f n⟩

/-- The points `1` and `-1` of the punctured plane, fixed by conjugation. -/
def onePt : Punctured := ⟨1, one_ne_zero⟩

/-- The point `-1` of the punctured plane. -/
def negOnePt : Punctured := ⟨-1, neg_ne_zero.2 one_ne_zero⟩

/-- The upper half circle `t ↦ e^{πit}` from `1` to `-1` in the punctured plane. -/
def arc (t : unitInterval) : Punctured :=
  ⟨Complex.exp (Real.pi * t * Complex.I), Complex.exp_ne_zero _⟩

theorem continuous_arc : Continuous arc :=
  (Complex.continuous_exp.comp ((continuous_const.mul
    (Complex.continuous_ofReal.comp continuous_subtype_val)).mul continuous_const)).subtype_mk _

theorem arc_zero : arc 0 = onePt :=
  Subtype.ext (by simp [arc, onePt])

theorem arc_one : arc 1 = negOnePt :=
  Subtype.ext (by simp [arc, negOnePt, Complex.exp_pi_mul_I])

/-- The unit interval as an object of `TopCat`. -/
abbrev Interval : TopCat.{0} := TopCat.of (ULift.{0} unitInterval)

/-- The map `𝕊 ∧ I₊ → 𝕊 ∧ (ℂ ∖ {0})₊`, `x ∧ t ↦ x ∧ e^{πit}`. -/
def arcHomotopy : smashO sphere Interval ⟶ twisted.obj.V :=
  lift (hG := locallyCompactSpace_orthogonalGroup) (fun t : Interval => inclO sphere (arc t.down))
    fun _ => continuous_quot_mk.comp (continuous_snd.prodMk
      (continuous_inl.comp (continuous_arc.comp (continuous_uliftDown.comp continuous_fst))))

theorem incl_zero_comp_arcHomotopy :
    inclO sphere (ULift.up (0 : unitInterval) : Interval) ≫ arcHomotopy = inclO sphere onePt :=
  SpectrumSmashPlus.hom_ext (funext fun _ => funext fun _ =>
    congrArg (fun z => SmashProduct.mk _ _ _ (Sum.inl z)) arc_zero)

theorem incl_one_comp_arcHomotopy :
    inclO sphere (ULift.up (1 : unitInterval) : Interval) ≫ arcHomotopy = inclO sphere negOnePt :=
  SpectrumSmashPlus.hom_ext (funext fun _ => funext fun _ =>
    congrArg (fun z => SmashProduct.mk _ _ _ (Sum.inl z)) arc_one)

/-- `-1` acts on `𝕊 ∧ (ℂ ∖ {0})₊` by `x ∧ z ↦ x ∧ z̄`. -/
theorem twisted_ρ_neg_one_mk (n : ℕ) (x : sphere.X n) (z : Punctured) :
    (twisted.obj.ρ (-1)).f n (SmashProduct.mk _ _ x (Sum.inl z)) =
      SmashProduct.mk _ _ x (Sum.inl (conjMap z)) := by
  have h : twisted.obj.ρ (-1) = (smashPlusFunctor (hG := locallyCompactSpace_orthogonalGroup)
      sphere).map (TopCat.ofHom conjMap) :=
    congrArg (smashPlusFunctor (hG := locallyCompactSpace_orthogonalGroup) sphere).map
      conjAction_ρ_neg_one
  rw [h]
  rfl

/-- The inclusion `𝕊 → 𝕊 ∧ (ℂ ∖ {0})₊` at a real point commutes with the `C₂`-actions, the trivial
one on the sphere spectrum. -/
theorem incl_comp_twisted_ρ (z : Punctured) (hz : conjMap z = z) (g : ℤˣ) :
    inclO sphere z ≫ twisted.obj.ρ g = inclO sphere z := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one]
    exact Category.comp_id _
  · exact SpectrumSmashPlus.hom_ext (funext fun n => funext fun x =>
      (twisted_ρ_neg_one_mk n x z).trans (congrArg (fun w => SmashProduct.mk _ _ x (Sum.inl w)) hz))

theorem conjMap_onePt : conjMap onePt = onePt :=
  Subtype.ext (by simp [conjMap, onePt])

theorem conjMap_negOnePt : conjMap negOnePt = negOnePt :=
  Subtype.ext (by simp [conjMap, negOnePt])

/-- The `C₂`-map `𝕊 → 𝕊 ∧ (ℂ ∖ {0})₊`, `x ↦ x ∧ 1`, from the sphere spectrum with the trivial
action. -/
def inclOne : WirthmullerSanity.sphereK ℤˣ ⟶ twisted :=
  ObjectProperty.homMk ⟨inclO sphere onePt, fun g =>
    (Category.id_comp _).trans (incl_comp_twisted_ρ onePt conjMap_onePt g).symm⟩

/-- The `C₂`-map `𝕊 → 𝕊 ∧ (ℂ ∖ {0})₊`, `x ↦ x ∧ (-1)`. -/
def inclNegOne : WirthmullerSanity.sphereK ℤˣ ⟶ twisted :=
  ObjectProperty.homMk ⟨inclO sphere negOnePt, fun g =>
    (Category.id_comp _).trans (incl_comp_twisted_ρ negOnePt conjMap_negOnePt g).symm⟩

/-- The function on `S⁰ ∧ (ℂ ∖ {0})₊` that is `Re z` at `0 ∧ z` and `1` at the base point. -/
def realPart : twisted.obj.V.X 0 → ℝ :=
  Quot.lift (fun q : sphere.X 0 × (Punctured ⊕ PUnit.{1}) =>
    OnePoint.elim q.1 1 fun _ => Sum.elim (fun z : Punctured => z.1.re) (fun _ => 1) q.2)
    fun q q' h => by
      have e (r : sphere.X 0 × (Punctured ⊕ PUnit.{1}))
          (hr : r.1 = sphere.base 0 ∨ r.2 = Sum.inr PUnit.unit) :
          OnePoint.elim r.1 1
            (fun _ => Sum.elim (fun z : Punctured => z.1.re) (fun _ => (1 : ℝ)) r.2) = 1 := by
        obtain ⟨x, z⟩ := r
        induction x using OnePoint.rec with
        | infty => rfl
        | coe a =>
          rcases hr with hr | hr
          · exact (OnePoint.coe_ne_infty a hr).elim
          · exact congrArg (Sum.elim (fun z : Punctured => z.1.re) fun _ => (1 : ℝ)) hr
      exact (e q h.1).trans (e q' h.2).symm

theorem continuous_realPart : Continuous realPart := by
  have := discreteTopology_sphereZero
  refine continuous_quot_lift _ (continuous_prod_of_discrete_left.mpr fun x => ?_)
  induction x using OnePoint.rec with
  | infty => exact continuous_const
  | coe a => exact (Complex.continuous_re.comp continuous_subtype_val).sumElim continuous_const

/-- The points of `S⁰ ∧ (ℂ ∖ {0})₊` where `realPart` vanishes are the `0 ∧ z` with `Re z = 0`. -/
theorem exists_of_realPart_eq_zero {p : twisted.obj.V.X 0} (h : realPart p = 0) :
    ∃ (x : sphere.X 0) (z : Punctured),
      x ≠ sphere.base 0 ∧ z.1.re = 0 ∧ p = SmashProduct.mk _ _ x (Sum.inl z) := by
  induction p using Quot.inductionOn with
  | h q =>
    obtain ⟨x, z⟩ := q
    induction x using OnePoint.rec with
    | infty => exact (one_ne_zero h).elim
    | coe a =>
      rcases z with z | z
      · exact ⟨((a : OnePoint (Fin 0 → ℝ)) : sphere.X 0), z, OnePoint.coe_ne_infty a, h, rfl⟩
      · exact (one_ne_zero h).elim

/-- No path of points fixed by `-1` joins `0 ∧ 1` to `0 ∧ (-1)` in `S⁰ ∧ (ℂ ∖ {0})₊`: the fixed
points other than the base point are the `0 ∧ z` with `z` real. -/
theorem no_fixed_path (γ : unitInterval → twisted.obj.V.X 0) (hγ : Continuous γ)
    (hfix : ∀ t, (twisted.obj.ρ (-1)).f 0 (γ t) = γ t)
    (h₀ : γ 0 = (inclO sphere onePt).f 0 zeroPt)
    (h₁ : γ 1 = (inclO sphere negOnePt).f 0 zeroPt) : False := by
  have hc : Continuous (realPart ∘ γ) := continuous_realPart.comp hγ
  have e₀ : (realPart ∘ γ) 0 = 1 := (congrArg realPart h₀).trans Complex.one_re
  have e₁ : (realPart ∘ γ) 1 = -1 :=
    (congrArg realPart h₁).trans ((Complex.neg_re 1).trans (congrArg Neg.neg Complex.one_re))
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ Set.range (realPart ∘ γ) :=
    intermediate_value_univ 1 0 hc ⟨by rw [e₁]; norm_num, by rw [e₀]; norm_num⟩
  obtain ⟨x, z, hx, hre, hp⟩ := exists_of_realPart_eq_zero ht
  have hz : conjMap z = z := by
    by_contra hne
    refine smash_mk_inl_ne hx hne ((twisted_ρ_neg_one_mk 0 x z).symm.trans ?_)
    have hf := hfix t
    rwa [hp] at hf
  have him : z.1.im = 0 := by
    have := congrArg (fun w : Punctured => w.1.im) hz
    simp only [conjMap, ContinuousMap.coe_mk, Complex.conj_im] at this
    linarith
  exact z.2 (Complex.ext hre him)

end CylinderHomotopyModels
