import Canon.Lemmas.RefinedNotions.HarmonicSpinors.Local
import Canon.Lemmas.Supergeometry.BumpFunctions

/-!
# Dual bases of harmonic spinors

## Main results

* `RefinedNotions.HarmonicSpinor.exists_dual`: near each point there are harmonic spinors that are dual
  to a frame of the family, and the others are their combinations.
-/

open TopologicalSpace

noncomputable section

universe u

namespace RefinedNotions

open Supermanifold OddFamily

variable {P S T : Supermanifold.{u}} {Y : OddFamily S} {U V O : Opens S.space} {k : ℕ}

namespace HarmonicSpinor

/-- Harmonic spinors with the same values in a frame of the family are equal over the parameters of
this frame. -/
theorem coeff_eq_of_frame {ψ ψ' : HarmonicSpinor Y U} (φ₀ : Y.Frame P k) (h₀ : φ₀.IsOver U)
    (hψ : ∀ i, ψ.coeff (φ₀.map i) h₀ = ψ'.coeff (φ₀.map i) h₀) {f : Hom T S} {r : Hom T P}
    (hr : f = φ₀.base.comp r) (φ : Isometry f (line T) Y)
    (h : ⊤ ≤ Opens.comap f.toContinuousMap U) : ψ.coeff φ h = ψ'.coeff φ h := by
  refine Subtype.ext (eq_of_onGlobal_incl fun t => ?_)
  obtain ⟨i, hi, -⟩ := φ₀.2 (r t) (φ.map t)
    ((congrArg (fun k : Hom (oddLine T) S => k.toContinuousMap t) φ.proj_comp).trans
      (congrArg (fun k : Hom T S => k.toContinuousMap t) hr))
  obtain ⟨W, ht, H⟩ := (φ₀.map i).exists_comp_eq φ hr hi.symm
  obtain ⟨g, hg⟩ := H W le_rfl
  have hW : ⊤ ≤ Opens.comap (f.comp (T.incl W)).toContinuousMap U := fun t _ => h (x := t.1) trivial
  refine ⟨W, ht, ?_⟩
  have hr' : f.comp (T.incl W) = φ₀.base.comp (r.comp (T.incl W)) :=
    congrArg (Hom.comp · (T.incl W)) hr
  rw [← ψ.coeff_comp_one φ _ h hW, ← ψ'.coeff_comp_one φ _ h hW,
    ψ.coeff_of_eq (φ := φ₀.map i) hr' hg h₀ hW, ψ'.coeff_of_eq (φ := φ₀.map i) hr' hg h₀ hW, hψ]

/-- Harmonic spinors that agree over the members of an open cover are equal. -/
theorem ext_of_cover {ψ ψ' : HarmonicSpinor Y U} (H : ∀ x ∈ U, ∃ V : Opens S.space, x ∈ V ∧
    ∀ {T : Supermanifold.{u}} {f : Hom T S} (φ : Isometry f (line T) Y)
      (h : ⊤ ≤ Opens.comap f.toContinuousMap U), ⊤ ≤ Opens.comap f.toContinuousMap V →
        ψ.coeff φ h = ψ'.coeff φ h) : ψ = ψ' := by
  refine ext fun {T f} φ h => Subtype.ext (eq_of_onGlobal_incl fun t => ?_)
  obtain ⟨V, ht, hV⟩ := H (f t) (h trivial)
  have hW : ⊤ ≤ Opens.comap (f.comp (T.incl (Opens.comap f.toContinuousMap V))).toContinuousMap U :=
    fun t _ => h (x := t.1) trivial
  refine ⟨Opens.comap f.toContinuousMap V, ht, ?_⟩
  rw [← ψ.coeff_comp_one φ _ h hW, ← ψ'.coeff_comp_one φ _ h hW]
  exact congrArg Subtype.val (hV _ hW fun t _ => t.2)

theorem onGlobal_eq_zero {χ : S.functions ⊤} (hχ : S.restrict (le_top : O ≤ ⊤) χ = 0) {f : Hom T S}
    (hO : ⊤ ≤ Opens.comap f.toContinuousMap O) : f.onGlobal χ = 0 :=
  (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r χ) (f.pullTo_comp_restrict hO le_top)).symm.trans
    ((congrArg (f.pullTo hO) hχ).trans (map_zero (f.pullTo hO).toAlgHom))

/-- A harmonic spinor over `V`, multiplied by an even function that is zero outside `V`, is the
restriction of a harmonic spinor over a larger set. -/
theorem exists_cutOff (ψ : HarmonicSpinor Y V) (hVO : V ⊔ O = ⊤) (χ : evenElements (S.functions ⊤))
    (hχ : S.restrict (le_top : O ≤ ⊤) χ = 0) : ∃ ω : HarmonicSpinor Y U,
      ∀ {T : Supermanifold.{u}} {f : Hom T S} (φ : Isometry f (line T) Y)
        (h : ⊤ ≤ Opens.comap f.toContinuousMap U),
          (∀ hV : ⊤ ≤ Opens.comap f.toContinuousMap V,
            (ω.coeff φ h : T.functions ⊤) = f.onGlobal χ.1 * ψ.coeff φ hV) ∧
          (⊤ ≤ Opens.comap f.toContinuousMap O → (ω.coeff φ h : T.functions ⊤) = 0) := by
  obtain ⟨ω, hω⟩ := exists_of_local (Y := Y) (U := U) (fun {T f} φ b =>
      (∃ hV : ⊤ ≤ Opens.comap f.toContinuousMap V, b = f.onGlobal χ.1 * ψ.coeff φ hV) ∨
        (⊤ ≤ Opens.comap f.toContinuousMap O ∧ b = 0))
    (by
      rintro T f φ b (⟨hV, rfl⟩ | ⟨-, rfl⟩)
      · exact (onEven f.onGlobal χ * ψ.coeff φ hV).2
      · exact map_zero _)
    (by
      rintro T f φ b b' (⟨hV, rfl⟩ | ⟨hO, rfl⟩) (⟨hV', rfl⟩ | ⟨hO', rfl⟩)
      exacts [rfl, by rw [onGlobal_eq_zero hχ hO', zero_mul],
        by rw [onGlobal_eq_zero hχ hO, zero_mul], rfl])
    (by
      rintro T T' f f' φ φ' r g b rfl hφ' (⟨hV, rfl⟩ | ⟨hO, rfl⟩)
      · refine Or.inl ⟨fun t _ => hV (x := r t) trivial, ?_⟩
        rw [ψ.coeff_of_eq rfl hφ' hV fun t _ => hV (x := r t) trivial, Hom.onGlobal_comp_apply,
          ← mul_assoc, ← (T'.functions ⊤).even_comm _ (r.onGlobal (f.onGlobal χ.1)) g.parity_sign,
          mul_assoc]
        exact congrArg _ (map_mul r.onGlobal.toAlgHom _ _)
      · exact Or.inr ⟨fun t _ => hO (x := r t) trivial,
          (congrArg _ (map_zero r.onGlobal.toAlgHom)).trans (mul_zero _)⟩)
    (by
      intro T f φ h t
      rcases (hVO.ge trivial : f t ∈ V ⊔ O) with ht | ht
      · exact ⟨Opens.comap f.toContinuousMap V, ht, _, Or.inl ⟨fun t _ => t.2, rfl⟩⟩
      · exact ⟨Opens.comap f.toContinuousMap O, ht, _, Or.inr ⟨fun t _ => t.2, rfl⟩⟩)
  exact ⟨ω, fun φ h => ⟨fun hV => hω h (Or.inl ⟨hV, rfl⟩), fun hO => hω h (Or.inr ⟨hO, rfl⟩)⟩⟩

/-- An even function on `V`, multiplied by an even function that is zero outside `V`, is the
restriction of an even function on a larger set. -/
theorem exists_function_cutOff (hVU : V ≤ U) (hVO : V ⊔ O = ⊤) (χ : evenElements (S.functions ⊤))
    (hχ : S.restrict (le_top : O ≤ ⊤) χ = 0) (a : evenElements ((S.sub V).functions ⊤)) :
    ∃ c : evenElements (S.functions U), ∀ h : ⊤ ≤ Opens.comap (S.incl V).toContinuousMap U,
      (S.incl V).pullTo h c.1 = (S.incl V).onGlobal χ.1 * a := by
  let x : evenElements ((S.sub V).functions ⊤) := onEven (S.incl V).onGlobal χ * a
  have hU : U ≤ subImage (⊤ : Opens V) ⊔ U ⊓ O := fun t ht =>
    (hVO.ge (trivial : t ∈ (⊤ : Opens S.space))).imp (fun h => ⟨⟨t, h⟩, trivial, rfl⟩) fun h =>
      ⟨ht, h⟩
  obtain ⟨z, hz, -⟩ := (functionsSheaf S).exists_glue_two (subImage_top_le hVU) inf_le_left hU
    (x := x.1) (y := 0) (by
      have h₀ : S.restrict (inf_le_left : subImage (⊤ : Opens V) ⊓ (U ⊓ O) ≤ _)
          ((S.incl V).onGlobal χ.1) = 0 := by
        rw [incl_onGlobal, S.restrict_restrict,
          ← S.restrict_restrict (inf_le_right.trans inf_le_right) le_top, hχ]
        exact map_zero (S.restrict _).toAlgHom
      refine (map_mul (S.restrict _).toAlgHom _ _).trans ((congrArg (· * _) h₀).trans ?_)
      exact (zero_mul _).trans (map_zero (S.restrict _).toAlgHom).symm)
  refine ⟨⟨evenPart z, parity_evenPart _⟩, fun h => ?_⟩
  have e : S.restrict (subImage_top_le hVU) (evenPart z : S.functions U) = x.1 := by
    refine (map_evenPart (S.restrict _) _).trans ((congrArg evenPart hz).trans ?_)
    rw [evenPart, x.2, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  exact (S.restrict_restrict _ _ _).trans e

/-- The value in a spin frame is additive. -/
def coeffHom {f : Hom T S} (φ : Isometry f (line T) Y) (h : ⊤ ≤ Opens.comap f.toContinuousMap U) :
    HarmonicSpinor Y U →+ evenElements (T.functions ⊤) where
  toFun ψ := ψ.coeff φ h
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Near each point there are harmonic spinors that are dual to a frame of the family, and the
multiples of the others by a function that is one near the point are their combinations. -/
theorem exists_dual (hY : IsProperMap Y.proj.toContinuousMap) {x : S.space} (hx : x ∈ U) :
    ∃ (V : Opens S.space) (hV : V ≤ U) (k : ℕ) (φ : Y.Frame (S.sub V) k) (hφ : φ.IsOver U)
      (ω : Fin k → HarmonicSpinor Y U) (χ : evenElements (S.functions U)), x ∈ V ∧
        φ.base = S.incl V ∧ S.restrict hV χ = 1 ∧
        (∀ i j, (ω i).coeff (φ.map j) hφ = if i = j then 1 else 0) ∧
        ∀ ψ : HarmonicSpinor Y U, ∃ c : Fin k → evenElements (S.functions U),
          χ • ψ = ∑ j, c j • ω j := by
  obtain ⟨V₀, k, φ₀, hxV₀, hφ₀⟩ := exists_frame hY x
  let V₁ : Opens S.space := V₀ ⊓ U
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : Y.Frame (S.sub V₁) k, φ₁.base = S.incl V₁ :=
    ⟨φ₀.comp (S.inclusion inf_le_left),
      (congrArg (Hom.comp · _) hφ₀).trans (incl_comp_inclusion _)⟩
  have h₁ : φ₁.IsOver V₁ := by
    rw [Frame.IsOver, hφ₁]
    exact fun t _ => t.2
  have h₁U : φ₁.IsOver U := fun t _ => (h₁ (x := t) trivial).2
  obtain ⟨b, V, O, hxV, hV, hVO, hb₁, hb₀⟩ := exists_bump (W := V₁) ⟨hxV₀, hx⟩
  let χ₀ : evenElements (S.functions ⊤) := ⟨evenPart b, parity_evenPart b⟩
  have hχ₁ : S.restrict (le_top : V ≤ ⊤) χ₀.1 = 1 := by
    refine (map_evenPart (S.restrict le_top) b).trans ?_
    rw [hb₁, evenPart, map_one, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hχ₀ : S.restrict (le_top : O ≤ ⊤) χ₀.1 = 0 := by
    refine (map_evenPart (S.restrict le_top) b).trans ?_
    rw [hb₀, evenPart, map_zero, add_zero, smul_zero]
  choose η hη using fun j => (bijective_coords φ₁ hφ₁ h₁).2 (Pi.single j 1)
  have hη' (i j) : (η i).coeff (φ₁.map j) h₁ = if i = j then 1 else 0 :=
    (congrFun (hη i) j).trans ((Pi.single_apply i 1 j).trans (if_congr eq_comm rfl rfl))
  choose ω hω using fun j => exists_cutOff (U := U) (η j) hVO χ₀ hχ₀
  let φ : Y.Frame (S.sub V) k := φ₁.comp (S.inclusion hV)
  have hφ : φ.base = S.incl V := (congrArg (Hom.comp · _) hφ₁).trans (incl_comp_inclusion _)
  have hVU : V ≤ U := fun t ht => (hV ht).2
  have hφU : φ.IsOver U := by
    rw [Frame.IsOver, hφ]
    exact fun t _ => hVU t.2
  refine ⟨V, hVU, k, φ, hφU, ω, ⟨S.restrict le_top (χ₀ * χ₀ : S.functions ⊤), ?_⟩, hxV, hφ, ?_,
    fun i j => ?_, fun ψ => ?_⟩
  · exact ((S.restrict le_top).map_parity _).symm.trans (congrArg (S.restrict le_top) (χ₀ * χ₀).2)
  · refine (S.restrict_restrict _ _ _).trans ((map_mul (S.restrict le_top).toAlgHom _ _).trans ?_)
    exact (congrArg₂ (· * ·) hχ₁ hχ₁).trans (one_mul 1)
  · refine Subtype.ext (((ω i).coeff_comp_one (φ₁.map j) (S.inclusion hV) h₁U hφU).trans ?_)
    rw [((hω i) (φ₁.map j) h₁U).1 h₁, hη']
    refine (map_mul (S.inclusion hV).onGlobal.toAlgHom _ _).trans ?_
    have e : (S.inclusion hV).onGlobal (φ₁.base.onGlobal χ₀.1) = 1 := by
      rw [← Hom.onGlobal_comp_apply, hφ₁, incl_comp_inclusion, incl_onGlobal,
        ← S.restrict_restrict (subImage_top_le le_rfl) le_top, hχ₁]
      exact map_one (S.restrict _).toAlgHom
    refine (congrArg (· * _) e).trans ((one_mul _).trans ?_)
    split_ifs
    exacts [map_one (S.inclusion hV).onGlobal.toAlgHom, map_zero (S.inclusion hV).onGlobal.toAlgHom]
  · choose c hc using fun j => exists_function_cutOff inf_le_right hVO χ₀ hχ₀
      (ψ.coeff (φ₁.map j) h₁U)
    refine ⟨c, ext_of_cover fun s hs => ?_⟩
    let χ : evenElements (S.functions U) := onEven (S.restrict le_top) (χ₀ * χ₀)
    have hχ {T : Supermanifold.{u}} {f : Hom T S} (h : ⊤ ≤ Opens.comap f.toContinuousMap U) :
        onEven (f.pullTo h) χ = onEven f.onGlobal χ₀ * onEven f.onGlobal χ₀ :=
      Eq.trans (b := onEven f.onGlobal (χ₀ * χ₀)) (Subtype.ext (congrArg
        (fun r : SuperCommAlgebra.Hom _ _ => r (χ₀ * χ₀).1) (f.pullTo_comp_restrict h le_top)))
          (map_mul (onEven f.onGlobal) χ₀ χ₀)
    have hsum {T : Supermanifold.{u}} {f : Hom T S} (φ : Isometry f (line T) Y)
        (h : ⊤ ≤ Opens.comap f.toContinuousMap U) : (∑ j, c j • ω j).coeff φ h =
          ∑ j, onEven (f.pullTo h) (c j) * (ω j).coeff φ h :=
      map_sum (coeffHom φ h) _ _
    rcases (hVO.ge trivial : s ∈ V₁ ⊔ O) with h | h
    · refine ⟨V₁, h, fun {T f} φ hφ hfV => coeff_eq_of_frame φ₁ h₁U (fun i => ?_)
        (r := f.lift fun _ => hfV trivial) (hφ₁ ▸ (incl_comp_lift _ _).symm) φ hφ⟩
      have hωi (j) : (ω j).coeff (φ₁.map i) h₁U =
          if j = i then onEven φ₁.base.onGlobal χ₀ else 0 := by
        refine Subtype.ext (((hω j (φ₁.map i) h₁U).1 h₁).trans ?_)
        rw [hη']
        split_ifs
        exacts [mul_one _, mul_zero _]
      have hV₁ : ⊤ ≤ Opens.comap (S.incl V₁).toContinuousMap U := fun t _ => t.2.2
      have hci : onEven (φ₁.base.pullTo h₁U) (c i) =
          onEven φ₁.base.onGlobal χ₀ * ψ.coeff (φ₁.map i) h₁U :=
        Subtype.ext ((congrArg (fun r : SuperCommAlgebra.Hom _ _ => r (c i).1)
          (Hom.pullTo_congr hφ₁ h₁U hV₁)).trans ((hc i hV₁).trans
            (congrArg (· * _) (congrArg (fun f : Hom _ _ => f.onGlobal χ₀.1) hφ₁.symm))))
      refine (congrArg (· * ψ.coeff (φ₁.map i) h₁U) (hχ h₁U)).trans (Eq.trans ?_ (hsum _ _).symm)
      simp only [hωi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hci]
      ring
    · refine ⟨O, h, fun {T f} φ hφ hfO => ?_⟩
      have h₀ : onEven f.onGlobal χ₀ = 0 := Subtype.ext (onGlobal_eq_zero hχ₀ hfO)
      have hω₀ (j) : (ω j).coeff φ hφ = 0 := Subtype.ext ((hω j φ hφ).2 hfO)
      refine (congrArg (· * ψ.coeff φ hφ) (hχ hφ)).trans (Eq.trans ?_ (hsum _ _).symm)
      simp only [h₀, hω₀, mul_zero, zero_mul, Finset.sum_const_zero]

end HarmonicSpinor

end RefinedNotions

end
