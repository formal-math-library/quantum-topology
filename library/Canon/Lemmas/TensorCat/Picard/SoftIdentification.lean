/-
Two extensions with isomorphic identifications of the base that are not equivalent.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.CentralQuotient
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.FunctorCommutator
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.TensorCat.Picard.CrossedExtension
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum.Prime
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The monoidality of the identification of the base

The rational graded vector spaces of the quaternion group `Q₈`, graded by `Q₈/{±1}`, extend the
lines of the centre. Rescaling the tensor structure of the identification of those lines by the
symmetric cocycle with value `2` at `(-1, -1)` gives a second extension. The identity carries one
identification to the other up to a natural isomorphism, but no equivalence does so up to a
monoidal one: the restriction of a 2-cocycle of `Q₈` to the centre has square class `1`.

* `TensorCat.SoftIdentification.isSquare_centre`: the square class.
* `TensorCat.SoftIdentification.exists_iso_not_isEquivalent`: the two extensions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open Functor.LaxMonoidal Functor.OplaxMonoidal QuaternionGroup

namespace TensorCat.SoftIdentification

open VecG

/-- The quaternion group. -/
abbrev Q8 : Type := QuaternionGroup 2

/-- The group with two elements. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- A 2-cocycle of the quaternion group, restricted to the centre, has square class `1`. -/
theorem isSquare_centre {M : Type*} [CommGroup M] (ψ : Q8 → Q8 → M)
    (h : ∀ x y z, ψ y z * ψ x (y * z) = ψ x y * ψ (x * y) z) :
    IsSquare (ψ (a 2) (a 2) * ψ (a 0) (a 0)) := by
  let j := fun x y => Additive.ofMul (ψ x y)
  have H : ∀ p q r s t : Q8, q * r = s → p * q = t →
      j q r + j p s = j p q + j t r := fun p q r s t hs ht => by
    subst hs ht; exact congrArg Additive.ofMul (h p q r)
  have h₁ := H (a 2) (a 1) (a 1) (a 2) (a 3) (by decide) (by decide)
  have h₂ := H (a 3) (a 0) (a 0) (a 0) (a 3) (by decide) (by decide)
  have h₃ := H (a 3) (a 3) (a 1) (a 0) (a 2) (by decide) (by decide)
  have h₄ := H (a 3) (xa 1) (xa 2) (a 3) (xa 2) (by decide) (by decide)
  have h₅ := H (xa 1) (xa 2) (xa 1) (a 1) (a 3) (by decide) (by decide)
  have h₆ := H (xa 2) (xa 1) (a 1) (xa 2) (a 1) (by decide) (by decide)
  refine ⟨ψ (a 2) (a 1) * ψ (xa 2) (xa 1) / ψ (xa 1) (xa 2), Additive.ofMul.injective ?_⟩
  change j (a 2) (a 2) + j (a 0) (a 0) =
    j (a 2) (a 1) + j (xa 2) (xa 1) - j (xa 1) (xa 2) +
      (j (a 2) (a 1) + j (xa 2) (xa 1) - j (xa 1) (xa 2))
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄ - h₅ + h₆

/-- The quotient by the centre. -/
def quotientFun : Q8 → Two × Two
  | .a i => (Multiplicative.ofAdd ((i.val : ℕ) : ZMod 2), 1)
  | .xa i => (Multiplicative.ofAdd ((i.val : ℕ) : ZMod 2), Multiplicative.ofAdd 1)

/-- A section of the quotient. -/
def liftFun (g : Two × Two) : Q8 :=
  if g.2 = 1 then (if g.1 = 1 then a 0 else a 1) else (if g.1 = 1 then xa 0 else xa 1)

/-- The quotient by the centre, with a section. -/
def centreSection : CentralSection Q8 (Two × Two) where
  toMonoidHom := MonoidHom.mk' quotientFun (by decide +kernel)
  lift := liftFun
  map_lift := by decide +kernel
  mem_center b hb := Subgroup.mem_center_iff.2 (by
    revert b
    decide +kernel)

/-- The total category. -/
abbrev Total : Type 1 := VecG ℚ (1 : mulCocycles₃ Q8 ℚˣ)

/-- `Vec_{Q₈}` over the quotient. -/
abbrev total : BraidedGCrossedFusion.{0, 0, 0, 1} ℚ (Two × Two) where
  carrier := Total
  crossed := centralQuotient centreSection

/-- The trivial abelian cocycle. -/
def baseCocycle : mulAbelianCocycles₃ Two ℚˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun _ _ => 1) (fun _ _ _ => (one_mul 1).symm)
    (fun _ _ _ => (one_mul 1).symm)

/-- The lines of the centre. -/
abbrev Base : Type 1 := VecG ℚ (mulAbelianCocycles₃.toCocycle baseCocycle)

/-- The centre. -/
def centreHom : CocycleHom (mulAbelianCocycles₃.toCocycle baseCocycle)
    (1 : mulCocycles₃ Q8 ℚˣ) where
  toMonoidHom := MonoidHom.mk' (fun x => if x = 1 then a 0 else a 2) (by decide +kernel)
  map_cocycle _ _ _ := rfl

/-- The symmetric cocycle with value `2` at the generators. -/
def rescale (x y : Two) : ℚˣ := if x ≠ 1 ∧ y ≠ 1 then Units.mk0 2 two_ne_zero else 1

theorem rescale_cocycle (x y z : Two) :
    rescale y z * rescale x (y * z) = rescale x y * rescale (x * y) z := by
  revert x y z
  decide +kernel

theorem rescale_symm (x y : Two) : rescale x y = rescale y x := by
  simp only [rescale, and_comm]

/-- The inclusion of the lines. -/
abbrev push : Base ⥤ Total := pushforward centreHom

/-- Relabelling with the rescaled tensor structure. -/
@[implicit_reducible] def rescaleMonoidal :
    (relabel (ω := mulAbelianCocycles₃.toCocycle baseCocycle)
      (mulAbelianCocycles₃.toCocycle baseCocycle)).Monoidal :=
  relabelMonoidal rescale fun x y z => by
    simpa only [mul_assoc, mul_right_inj] using rescale_cocycle x y z

/-- The inclusion, rescaled. -/
def push' : Base ⥤ Total :=
  relabel (ω := mulAbelianCocycles₃.toCocycle baseCocycle)
    (mulAbelianCocycles₃.toCocycle baseCocycle) ⋙ push

instance : push'.Monoidal :=
  letI := rescaleMonoidal
  inferInstanceAs (relabel _ ⋙ push).Monoidal

theorem push_mem (X : Base) : total.crossed.grading.component 1 (push.obj X) := fun i => by
  have : ∀ x : Two, centreSection.toMonoidHom (centreHom.toMonoidHom x) = 1 := by decide +kernel
  exact this (X.deg i)

theorem push'_mem (X : Base) : total.crossed.grading.component 1 (push'.obj X) :=
  push_mem ((relabel _).obj X)

/-- The unit isomorphism has the entries of the identity. -/
theorem mat_unitIso (Y : Total) (i j : Y.ι) :
    mat ((centralQuotient centreSection (k := ℚ)).action.unitIso.hom.app Y) i j =
      if i = j then 1 else 0 := by
  have h0 := (centralQuotient centreSection (k := ℚ)).action.map_unitIso_hom_app Y
  simp only [NatTrans.comp_app, GroupAction.congrIso_hom_app] at h0
  have h1 : conjMap (centreSection.lift 1)
        ((centralQuotient centreSection (k := ℚ)).action.unitIso.hom.app Y) =
      (liftCompApp centreSection 1 1 Y).hom ≫
        eqToHom (congrArg (fun m => conjObj (centreSection.lift m) Y)
          (one_mul (1 : Two × Two))) := h0
  rw [eqToHom_conjObj (congrArg centreSection.lift (one_mul (1 : Two × Two))) Y, liftCompApp_hom,
    mono_comp_mono] at h1
  have h := congrFun (congrFun (congrArg mat h1) i) j
  erw [mat_mono_apply] at h
  refine h.trans ?_
  by_cases hij : i = j
  · rw [if_pos hij]; exact (if_pos hij).trans (mul_one 1)
  · rw [if_neg hij]; exact if_neg hij

/-- On the lines of the centre the crossed braiding exchanges the factors. -/
theorem mat_trivialBraiding (X : Total) (hX : total.crossed.grading.component 1 X) (Y : Total)
    (p : X.ι × Y.ι) (q : Y.ι × X.ι) :
    mat (total.crossed.trivialBraiding X hX Y).hom p q =
      if (p.2, p.1) = q then 1 else 0 := by
  rw [BraidedGCrossed.trivialBraiding_hom]
  change mat ((liftCrossedIso centreSection 1 X hX Y).hom ≫
    (centralQuotient centreSection (k := ℚ)).action.unitIso.hom.app Y ▷ X) p q = _
  erw [liftCrossedIso_hom, mat_mono_comp, mat_whiskerRight]
  rw [mat_unitIso]
  obtain ⟨i, j⟩ := p
  obtain ⟨j', i'⟩ := q
  change (1 : ℚ) * (if i = i' then (if j = j' then (1 : ℚ) else 0) else 0) = _
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- An identification of the lines whose tensor structure has symmetric scalars, as an
extension. -/
def extensionOf (F : Base ⥤ Total) [F.Monoidal] [F.Additive] [F.Linear ℚ] [F.Full] [F.Faithful]
    (hm : ∀ X, total.crossed.grading.component 1 (F.obj X))
    (hs : ∀ Y : Total, total.crossed.grading.component 1 Y → ∃ X, Nonempty (F.obj X ≅ Y))
    (hb : ∀ X Y : Base, μ F X Y ≫ F.map (β_ X Y).hom =
      (total.crossed.trivialBraiding (F.obj X) (hm X) (F.obj Y)).hom ≫ μ F Y X) :
    BraidedGCrossedExtension ℚ (Two × Two) Base :=
  letI P := total.crossed.grading.component 1
  letI := SubcategoryLift.monoidal P F hm
  haveI := SubcategoryLift.additive P F hm
  haveI := SubcategoryLift.linear (k := ℚ) P F hm
  haveI : (P.lift F hm).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := hs Y.obj Y.property
    exact ⟨X, ⟨P.isoMk e⟩⟩⟩
  haveI : (P.lift F hm).IsEquivalence := { }
  { total := total
    isFaithful := (gradingOfHom_isFaithful_iff centreSection.toMonoidHom).2
      fun g => ⟨_, centreSection.map_lift g⟩
    emb := P.lift F hm
    isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    isEquivalence := inferInstance
    map_braiding := fun X Y => ObjectProperty.hom_ext _ (hb X Y) }

theorem centreHom_injective : Function.Injective centreHom.toMonoidHom := by decide +kernel

instance : push.Full := pushforward_full centreHom centreHom_injective

theorem push_surj (Y : Total) (hY : total.crossed.grading.component 1 Y) :
    ∃ X, Nonempty (push.obj X ≅ Y) := by
  have h : ∀ b : Q8, centreSection.toMonoidHom b = 1 → ∃ x, centreHom.toMonoidHom x = b := by
    decide +kernel
  exact (essImage_pushforward_iff centreHom Y).2 fun i => h _ (hY i)

/-- The extension with the inclusion. -/
def plain : BraidedGCrossedExtension ℚ (Two × Two) Base :=
  extensionOf push push_mem push_surj fun X Y => by
    apply hom_ext
    rintro ⟨i, j⟩ ⟨j', i'⟩
    change mat ((pushμ centreHom X Y).hom ≫ pushMap _ _ (β_ X Y).hom) (i, j) (j', i') =
      mat ((total.crossed.trivialBraiding _ _ _).hom ≫ (pushμ centreHom Y X).hom) (i, j) (j', i')
    erw [mat_pushμ_hom_comp, mat_comp_pushμ_hom, mat_trivialBraiding, braiding_hom_eq,
      pushMap_mono, mat_mono_apply]
    rfl

instance : push'.Additive := inferInstanceAs (relabel _ ⋙ push).Additive

instance : push'.Linear ℚ := inferInstanceAs ((relabel _ ⋙ push).Linear ℚ)

instance : push'.Full := inferInstanceAs (relabel _ ⋙ push).Full

instance : push'.Faithful := inferInstanceAs (relabel _ ⋙ push).Faithful

theorem μ_push' (X Y : Base) (p q : X.ι × Y.ι) :
    mat (μ push' X Y) p q =
      if p = q then ((rescale (X.deg p.1) (Y.deg p.2) : ℚˣ) : ℚ) else 0 := by
  change mat ((pushμ centreHom _ _).hom ≫ pushMap _ _ (tensorator rescale X Y).hom) p q = _
  rw [mat_pushμ_hom_comp]
  rfl

/-- The extension with the rescaled inclusion. -/
def rescaled : BraidedGCrossedExtension ℚ (Two × Two) Base :=
  extensionOf push' push'_mem
    (fun Y hY => by
      obtain ⟨X, ⟨e⟩⟩ := push_surj Y hY
      exact ⟨X, ⟨e⟩⟩)
    fun X Y => by
      apply hom_ext
      rintro ⟨i, j⟩ ⟨j', i'⟩
      change mat (μ push' X Y ≫ push'.map (β_ X Y).hom) (i, j) (j', i') =
        mat ((total.crossed.trivialBraiding _ _ _).hom ≫ μ push' Y X) (i, j) (j', i')
      erw [mat_comp_apply, mat_comp_apply, Finset.sum_eq_single (i, j),
        Finset.sum_eq_single (j, i)]
      · erw [μ_push', μ_push', mat_trivialBraiding, if_pos rfl]
        change _ * mat (β_ X Y).hom (i, j) (j', i') = _
        rw [braiding_hom_eq, mat_mono_apply, rescale_symm (X.deg i)]
        simp [baseCocycle, mulAbelianCocycles₃.ofBicharacter]
        rfl
      · intro b _ hb
        erw [mat_trivialBraiding, if_neg (Ne.symm hb), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
      · intro b _ hb
        erw [μ_push', if_neg (Ne.symm hb), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h

/-- The generator. -/
abbrev gen : Two := Multiplicative.ofAdd 1

/-- The lines of the centre. -/
abbrev line (x : Two) : Base := single ℚ _ x

/-- The product of two lines. -/
def lineMul (x y : Two) : line x ⊗ line y ≅ line (x * y) := singleMulIso x y _ rfl

/-- No monoidal autoequivalence carries the inclusion to the rescaled one monoidally. -/
theorem false_of_monoidal_identification (F' : Total ⥤ Total) [F'.Monoidal] [F'.Additive]
    [F'.Linear ℚ] [F'.IsEquivalence] (θ : ∀ X : Base, F'.obj (push.obj X) ≅ push'.obj X)
    (hn : ∀ {X Y : Base} (f : X ⟶ Y),
      F'.map (push.map f) ≫ (θ Y).hom = (θ X).hom ≫ push'.map f)
    (ht : ∀ X Y : Base, (μ F' (push.obj X) (push.obj Y) ≫ F'.map (μ push X Y)) ≫ (θ (X ⊗ Y)).hom =
      ((θ X).hom ⊗ₘ (θ Y).hom) ≫ μ push' X Y) : False := by
  obtain ⟨c, hc0, hc, hcm⟩ := exists_cocycle_of_monoidal F'
    fun g => nonempty_unique_ι_obj_single F' g
  let ψ : Q8 → Q8 → ℚˣ := fun x y => Units.mk0 (c x y) (hc0 x y)
  obtain ⟨r, hr⟩ := isSquare_centre ψ fun x y z => Units.ext (hc x y z).symm
  have u : ∀ g, Unique (F'.obj (trivLine g)).ι :=
    fun g => (nonempty_unique_ι_obj_single F' g).some
  let ι := centreHom.toMonoidHom
  -- the entries of the identification
  let t : ∀ x, F'.obj (trivLine (ι x)) ⟶ trivLine (ι x) := fun x => (θ (line x)).hom
  let t' : ∀ x, trivLine (ι x) ⟶ F'.obj (trivLine (ι x)) := fun x => (θ (line x)).inv
  let d : Two → ℚ := fun x => mat (t x) (u (ι x)).default PUnit.unit
  have hd : ∀ x (i : (F'.obj (trivLine (ι x))).ι), mat (t x) i PUnit.unit = d x := fun x i => by
    rw [(u (ι x)).uniq i]
  have hd0 : ∀ x, d x ≠ 0 := fun x h0 => by
    have e : t x ≫ t' x = 𝟙 _ := (θ (line x)).hom_inv_id
    have h := congrArg (fun f => mat f (u (ι x)).default (u (ι x)).default) e
    rw [mat_comp_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl), hd, h0, zero_mul,
      mat_id_apply_self] at h
    exact zero_ne_one h
  have key : ∀ x y : Two, c (ι x) (ι y) * d (x * y) = d x * d y * rescale x y := fun x y => by
    have e : μ push (line x) (line y) ≫ push.map (lineMul x y).hom =
        (singleMulIso (k := ℚ) (ι x) (ι y) (ι (x * y)) (map_mul _ _ _)).hom := by
      apply hom_ext
      rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
      change mat ((pushμ centreHom _ _).hom ≫ pushMap _ _ (lineMul x y).hom) _ _ = _
      erw [mat_pushμ_hom_comp, mat_singleMulIso_hom]
      all_goals rfl
    let p : trivLine (k := ℚ) (ι x) ⊗ trivLine (ι y) ⟶ trivLine (ι (x * y)) :=
      μ push' (line x) (line y) ≫ push'.map (lineMul x y).hom
    have h' : (μ F' (trivLine (ι x)) (trivLine (ι y)) ≫
          F'.map (singleMulIso (ι x) (ι y) (ι (x * y)) (map_mul _ _ _)).hom) ≫ t (x * y) =
        (t x ⊗ₘ t y) ≫ p := by
      have h2 := congrArg (· ≫ push'.map (lineMul x y).hom) (ht (line x) (line y))
      simp only [Category.assoc, ← hn] at h2
      rw [← e]
      erw [F'.map_comp, Category.assoc, Category.assoc]
      exact h2
    have hp : mat p (PUnit.unit, PUnit.unit) PUnit.unit = (rescale x y : ℚˣ) := by
      change mat (μ push' (line x) (line y) ≫ push'.map (lineMul x y).hom) _ _ = _
      erw [mat_comp_of_forall_eq _ _ _ _ ((PUnit.unit, PUnit.unit) : PUnit × PUnit) (fun _ => rfl),
        μ_push', if_pos rfl]
      change _ * mat (lineMul x y).hom _ _ = _
      rw [lineMul, mat_singleMulIso_hom, mul_one]
    have h3 := congrArg (fun f => mat f ((u (ι x)).default, (u (ι y)).default) PUnit.unit) h'
    rw [mat_comp_of_forall_eq _ _ _ _ (u (ι (x * y))).default (u (ι (x * y))).uniq, hcm, hd,
      mat_comp_of_forall_eq _ _ _ _ ((PUnit.unit, PUnit.unit) : PUnit × PUnit) (fun _ => rfl),
      mat_tensorHom, hp] at h3
    exact h3
  have k₁ : c (a 0) (a 0) * d 1 = d 1 * d 1 * 1 := key 1 1
  have k₂ : c (a 2) (a 2) * d 1 = d gen * d gen * 2 := key gen gen
  have hr' : c (a 2) (a 2) * c (a 0) (a 0) = (r : ℚ) * r := congrArg Units.val hr
  have hg := hd0 gen
  have h₀ : c (a 0) (a 0) = d 1 := mul_right_cancel₀ (hd0 1) (k₁.trans (mul_one _))
  rw [h₀] at hr'
  have hs : IsSquare (2 : ℚ) := ⟨(r : ℚ) / d gen, by
    field_simp
    linear_combination hr' - k₂⟩
  rw [Rat.isSquare_iff] at hs
  exact Nat.prime_two.not_isSquare (Int.isSquare_natCast_iff.1 hs.1)

/-- **The identification must be carried monoidally.** -/
theorem exists_iso_not_isEquivalent :
    (∃ F : BraidedGCrossed.Hom plain.total.crossed rescaled.total.crossed,
        F.functor.IsEquivalence ∧
          Nonempty ((plain.emb ⋙ (plain.total.crossed.grading.component 1).ι) ⋙ F.functor ≅
            rescaled.emb ⋙ (rescaled.total.crossed.grading.component 1).ι)) ∧
      ¬ plain.IsEquivalent rescaled := by
  refine ⟨⟨BraidedGCrossed.Hom.id _, inferInstanceAs (𝟭 _).IsEquivalence,
    ⟨Functor.rightUnitor _ ≪≫ NatIso.ofComponents (fun X => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)⟩⟩, ?_⟩
  rintro ⟨F, hF, θ, hθ⟩
  let F' : Total ⥤ Total := F.functor
  let _ : F'.Monoidal := F.monoidal
  have : F'.Additive := F.isTensorFunctor.1
  have : F'.Linear ℚ := F.isTensorFunctor.2.1
  have : F'.IsEquivalence := hF
  refine false_of_monoidal_identification F' (fun X => θ.app X) (fun f => θ.hom.naturality f)
    fun X Y => ?_
  have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) X Y
  rw [Functor.LaxMonoidal.comp_μ] at h
  have h₁ : μ (plain.emb ⋙ (plain.total.crossed.grading.component 1).ι) X Y = μ push X Y :=
    Category.id_comp (μ push X Y)
  have h₂ : μ (rescaled.emb ⋙ (rescaled.total.crossed.grading.component 1).ι) X Y = μ push' X Y :=
    Category.id_comp (μ push' X Y)
  rw [h₂] at h
  rw [← h₁]
  exact h

end TensorCat.SoftIdentification

end
