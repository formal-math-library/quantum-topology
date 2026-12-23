/-
The twists of dimension 0|1 on disjoint unions.
-/
import Canon.Lemmas.Supergeometry.MultiplierLaws
import Canon.Lemmas.Supergeometry.TwistSections

/-!
# Products of sections of the twist

Sections of the twist on the parts of a disjoint union of families have exactly one product.

## Main results

* `Supermanifold.OddFamily.exists_union_frame`: frames of the parts make up a frame of the union.
* `Supermanifold.OddFamily.TwistSection.ext_of_union`: a section on the union is determined by its
  coefficients in such frames.
* `Supermanifold.OddFamily.TwistSection.existsUnique_isProduct`: products exist and are unique.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.OddFamily

open SuperCommAlgebra (OddIsometry)
open Supermanifold.OddFamily.Frame (IsChange)

variable {S T T' : Supermanifold.{u}} {Y₁ Y₂ Y : OddFamily S} {i₁ : Isometry (.id S) Y₁ Y}
  {i₂ : Isometry (.id S) Y₂ Y} {U : Opens S.space} {n : ℤ} {k k₁ k₂ : ℕ}

/-- Frames of the two parts make up a frame of the disjoint union. -/
theorem exists_union_frame
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (φ₁ : Y₁.Frame T k₁) (φ₂ : Y₂.Frame T k₂) (hb : φ₁.base = φ₂.base) :
    ∃ φ : Y.Frame T (k₁ + k₂),
      φ₁.IsImage i₁ (Fin.castAdd k₂) φ ∧ φ₂.IsImage i₂ (Fin.natAdd k₁) φ := by
  obtain ⟨⟨f, m₁⟩, h₁⟩ := φ₁
  obtain ⟨⟨f', m₂⟩, h₂⟩ := φ₂
  obtain rfl : f = f' := hb
  have hp₁ (x : Y₁.total.space) : Y.proj.toContinuousMap (i₁.map.toContinuousMap x) =
      Y₁.proj.toContinuousMap x :=
    congrArg (fun k : Hom Y₁.total S => k.toContinuousMap x) i₁.proj_comp
  have hp₂ (x : Y₂.total.space) : Y.proj.toContinuousMap (i₂.map.toContinuousMap x) =
      Y₂.proj.toContinuousMap x :=
    congrArg (fun k : Hom Y₂.total S => k.toContinuousMap x) i₂.proj_comp
  refine ⟨⟨⟨(Hom.id S).comp f, Fin.addCases (fun i => i₁.comp (m₁ i)) fun i => i₂.comp (m₂ i)⟩,
    fun t y hy => ?_⟩, ⟨rfl, fun i => ?_⟩, rfl, fun i => ?_⟩
  · obtain ⟨x | x, rfl⟩ := h.2 y
    · obtain ⟨i, hi, hu⟩ := h₁ t x ((hp₁ x).symm.trans hy)
      refine ⟨Fin.castAdd k₂ i, ?_, fun j => ?_⟩
      · simp only [Fin.addCases_left]
        exact congrArg i₁.map.toContinuousMap hi
      · refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
        · simp only [Fin.addCases_left] at hj
          exact congrArg _ (hu j (Sum.inl_injective (h.1 (a₁ := .inl _) (a₂ := .inl x) hj)))
        · simp only [Fin.addCases_right] at hj
          exact (Sum.inr_ne_inl (h.1 (a₁ := .inr _) (a₂ := .inl x) hj)).elim
    · obtain ⟨i, hi, hu⟩ := h₂ t x ((hp₂ x).symm.trans hy)
      refine ⟨Fin.natAdd k₁ i, ?_, fun j => ?_⟩
      · simp only [Fin.addCases_right]
        exact congrArg i₂.map.toContinuousMap hi
      · refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
        · simp only [Fin.addCases_left] at hj
          exact (Sum.inl_ne_inr (h.1 (a₁ := .inl _) (a₂ := .inr x) hj)).elim
        · simp only [Fin.addCases_right] at hj
          exact congrArg _ (hu j (Sum.inr_injective (h.1 (a₁ := .inr _) (a₂ := .inr x) hj)))
  · simp only [Frame.map, Fin.addCases_left]
    rfl
  · simp only [Frame.map, Fin.addCases_right]
    rfl

/-- Changes of frames of the parts make up a change of frames of the disjoint union. -/
theorem isChange_union {φ₁ : Y₁.Frame T k₁} {φ₂ : Y₂.Frame T k₂} {φ : Y.Frame T (k₁ + k₂)}
    (h₁ : φ₁.IsImage i₁ (Fin.castAdd k₂) φ) (h₂ : φ₂.IsImage i₂ (Fin.natAdd k₁) φ)
    {φ₁' : Y₁.Frame T' k₁} {φ₂' : Y₂.Frame T' k₂} {φ' : Y.Frame T' (k₁ + k₂)}
    (h₁' : φ₁'.IsImage i₁ (Fin.castAdd k₂) φ') (h₂' : φ₂'.IsImage i₂ (Fin.natAdd k₁) φ')
    {r : Hom T' T} {σ₁ : Equiv.Perm (Fin k₁)} {σ₂ : Equiv.Perm (Fin k₂)}
    {g₁ : Fin k₁ → OddIsometry (T'.functions ⊤)} {g₂ : Fin k₂ → OddIsometry (T'.functions ⊤)}
    (c₁ : IsChange φ₁ φ₁' r σ₁ g₁) (c₂ : IsChange φ₂ φ₂' r σ₂ g₂) :
    IsChange φ φ' r (finSumFinEquiv.permCongr (σ₁.sumCongr σ₂)) (Fin.append g₁ g₂) := by
  refine ⟨?_, fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i⟩
  · rw [h₁'.1, h₁.1, c₁.1]
    rfl
  · have e : finSumFinEquiv.permCongr (σ₁.sumCongr σ₂) (Fin.castAdd k₂ i) =
      Fin.castAdd k₂ (σ₁ i) := by simp [Equiv.permCongr_apply]
    rw [e, h₁'.2, h₁.2, c₁.2, Fin.append_left]
    rfl
  · have e : finSumFinEquiv.permCongr (σ₁.sumCongr σ₂) (Fin.natAdd k₁ i) =
      Fin.natAdd k₁ (σ₂ i) := by simp [Equiv.permCongr_apply]
    rw [e, h₂'.2, h₂.2, c₂.2, Fin.append_right]
    rfl

theorem twistFactor_append (σ₁ : Equiv.Perm (Fin k₁)) (σ₂ : Equiv.Perm (Fin k₂))
    (g₁ : Fin k₁ → OddIsometry (T.functions ⊤)) (g₂ : Fin k₂ → OddIsometry (T.functions ⊤)) :
    twistFactor n (finSumFinEquiv.permCongr (σ₁.sumCongr σ₂)) (Fin.append g₁ g₂) =
      twistFactor n σ₁ g₁ * twistFactor n σ₂ g₂ := by
  have h {k : ℕ} (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry (T.functions ⊤)) :
      twistFactor n σ g = multiplier n σ fun i => lineIsometry (.id T) (g i) :=
    (multiplier_lineIsometry n _ σ g).symm
  rw [h, h, h, ← multiplier_append]
  exact congrArg _ (funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i)

theorem commute_twistFactor (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry (T.functions ⊤))
    (a : T.functions ⊤) : Commute (twistFactor n σ g) a := by
  have := commute_multiplier n σ (fun i => lineIsometry (.id T) (g i)) a
  rwa [multiplier_lineIsometry] at this

theorem iterate_parity_twistFactor (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry (T.functions ⊤)) (m : ℕ) :
    (T.functions ⊤).parity^[m] (twistFactor n σ g) = twistFactor n σ g := by
  refine Function.iterate_fixed ?_ m
  have := parity_multiplier n σ fun i => lineIsometry (.id T) (g i)
  rwa [multiplier_lineIsometry] at this

theorem Frame.IsImage.comp {f : Hom T' T} {φ₁ : Y₁.Frame T k₁} {φ : Y.Frame T k}
    {e : Fin k₁ → Fin k} (h : φ₁.IsImage i₁ e φ) : (φ₁.comp f).IsImage i₁ e (φ.comp f) :=
  ⟨congrArg (Hom.comp · f) h.1, fun i => congrArg (Hom.comp · (oddLineMap f 1)) (h.2 i)⟩

/-- A frame over `U`, composed with a map of the parameters. -/
theorem Frame.IsOver.comp {φ : Y.Frame T k} (h : φ.IsOver U) (f : Hom T' T) :
    (φ.comp f).IsOver U :=
  fun t _ => h (x := f.toContinuousMap t) trivial

namespace TwistSection

/-- Near each point a frame of a disjoint union of proper families is obtained by a change from
frames of the parts. -/
theorem exists_union_change (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap)
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (φ : Y.Frame T k) (t : T.space) : ∃ (W : Opens T.space) (k₁ k₂ : ℕ) (hk : k₁ + k₂ = k)
      (φ₁ : Y₁.Frame (T.sub W) k₁) (φ₂ : Y₂.Frame (T.sub W) k₂) (φ₀ : Y.Frame (T.sub W) k)
      (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry ((T.sub W).functions ⊤)), t ∈ W ∧
        φ₁.base = φ.base.comp (T.incl W) ∧ φ₂.base = φ.base.comp (T.incl W) ∧
        φ₁.IsImage i₁ (fun i => (Fin.castAdd k₂ i).cast hk) φ₀ ∧
        φ₂.IsImage i₂ (fun i => (Fin.natAdd k₁ i).cast hk) φ₀ ∧
          IsChange φ₀ (φ.comp (T.incl W)) (.id _) σ g := by
  obtain ⟨V₁, k₁, φ₁, ht₁, e₁⟩ := exists_frame hY₁ (φ.base.toContinuousMap t)
  obtain ⟨V₂, k₂, φ₂, ht₂, e₂⟩ := exists_frame hY₂ (φ.base.toContinuousMap t)
  let W := Opens.comap φ.base.toContinuousMap (V₁ ⊓ V₂)
  let r₁ : Hom (T.sub W) (S.sub V₁) := (φ.base.comp (T.incl W)).lift fun x => x.2.1
  let r₂ : Hom (T.sub W) (S.sub V₂) := (φ.base.comp (T.incl W)).lift fun x => x.2.2
  have hr₁ : (φ₁.comp r₁).base = φ.base.comp (T.incl W) :=
    (congrArg (Hom.comp · r₁) e₁).trans (incl_comp_lift _ _)
  have hr₂ : (φ₂.comp r₂).base = φ.base.comp (T.incl W) :=
    (congrArg (Hom.comp · r₂) e₂).trans (incl_comp_lift _ _)
  obtain ⟨φ₀, h₁, h₂⟩ := exists_union_frame h (φ₁.comp r₁) (φ₂.comp r₂) (hr₁.trans hr₂.symm)
  have hr : φ.base.comp (T.incl W) = φ₀.base.comp (.id _) := by
    rw [h₁.1, hr₁]
    rfl
  obtain rfl : k = k₁ + k₂ := φ₀.card_eq (φ.comp (T.incl W)) hr ⟨t, ht₁, ht₂⟩
  obtain ⟨O, j, σ, g, hO, hj, c⟩ := φ₀.exists_change_incl φ hr ⟨t, ht₁, ht₂⟩
  refine ⟨O, k₁, k₂, rfl, (φ₁.comp r₁).comp j, (φ₂.comp r₂).comp j, φ₀.comp j, σ, g, hO, ?_, ?_,
    h₁.comp, h₂.comp, .of_comp ((Hom.id_comp j).trans (Hom.comp_id j).symm ▸ c)⟩
  · exact (congrArg (Hom.comp · _) hr₁).trans (congrArg φ.base.comp hj)
  · exact (congrArg (Hom.comp · _) hr₂).trans (congrArg φ.base.comp hj)

/-- A section on a disjoint union is determined by its coefficients in the frames that are made up
of frames of the parts. -/
theorem ext_of_union (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap)
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    {s s' : Y.TwistSection n U} (H : ∀ {T : Supermanifold.{u}} {k₁ k₂ : ℕ} (φ₁ : Y₁.Frame T k₁)
      (φ₂ : Y₂.Frame T k₂) (φ : Y.Frame T (k₁ + k₂)), φ₁.IsOver U → φ₂.IsOver U →
        ∀ hφ : φ.IsOver U, φ₁.IsImage i₁ (Fin.castAdd k₂) φ → φ₂.IsImage i₂ (Fin.natAdd k₁) φ →
          s.coeff φ hφ = s'.coeff φ hφ) : s = s' :=
  ext fun {T k} φ hφ => eq_of_onGlobal_incl fun t => by
    obtain ⟨W, k₁, k₂, rfl, φ₁, φ₂, φ₀, σ, g, ht, e₁, e₂, h₁, h₂, c⟩ :=
      exists_union_change hY₁ hY₂ h φ t
    have hW : (φ.comp (T.incl W)).IsOver U := hφ.comp _
    have hU₁ : φ₁.IsOver U := fun x _ => e₁ ▸ hW (x := x) trivial
    have hU₂ : φ₂.IsOver U := fun x _ => e₂ ▸ hW (x := x) trivial
    have hU₀ : φ₀.IsOver U := fun x _ => h₁.1 ▸ hU₁ (x := x) trivial
    refine ⟨W, ht, ?_⟩
    rw [← s.coeff_comp φ _ hφ hW, ← s'.coeff_comp φ _ hφ hW, s.coeff_of_isChange c hU₀ hW,
      s'.coeff_of_isChange c hU₀ hW, H φ₁ φ₂ φ₀ hU₁ hU₂ hU₀ h₁ h₂]

variable (i₁ i₂) in
/-- The value in the frame `φ` of the product of the sections `s₁` and `s₂` on the parts, if `φ` is
obtained by a change from frames of the parts. -/
def ProductValue (s₁ : Y₁.TwistSection n U) (s₂ : Y₂.TwistSection n U) {T : Supermanifold.{u}}
    {k : ℕ} (φ : Y.Frame T k) (b : T.functions ⊤) : Prop :=
  ∃ (k₁ k₂ : ℕ) (hk : k₁ + k₂ = k) (φ₁ : Y₁.Frame T k₁) (φ₂ : Y₂.Frame T k₂) (φ₀ : Y.Frame T k)
    (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry (T.functions ⊤)) (hU₁ : φ₁.IsOver U)
    (hU₂ : φ₂.IsOver U), φ₁.IsImage i₁ (fun i => (Fin.castAdd k₂ i).cast hk) φ₀ ∧
      φ₂.IsImage i₂ (fun i => (Fin.natAdd k₁ i).cast hk) φ₀ ∧ IsChange φ₀ φ (.id T) σ g ∧
        b = twistFactor n σ g * (s₁.coeff φ₁ hU₁ *
          (T.functions ⊤).parity^[n.natAbs * k₁] (s₂.coeff φ₂ hU₂))

variable {s₁ : Y₁.TwistSection n U} {s₂ : Y₂.TwistSection n U}

theorem onGlobal_iterate_parity (f : Hom T' T) (m : ℕ) (a : T.functions ⊤) :
    f.onGlobal ((T.functions ⊤).parity^[m] a) = (T'.functions ⊤).parity^[m] (f.onGlobal a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => exact (ih _).trans (congrArg _ (f.onGlobal.map_parity a))

theorem ProductValue.change {φ : Y.Frame T k} {φ' : Y.Frame T' k} {f : Hom T' T}
    {σ' : Equiv.Perm (Fin k)} {g' : Fin k → OddIsometry (T'.functions ⊤)} {b : T.functions ⊤}
    (c : IsChange φ φ' f σ' g') (hb : ProductValue i₁ i₂ s₁ s₂ φ b) :
    ProductValue i₁ i₂ s₁ s₂ φ' (twistFactor n σ' g' * f.onGlobal b) := by
  obtain ⟨k₁, k₂, hk, φ₁, φ₂, φ₀, σ, g, hU₁, hU₂, h₁, h₂, hc, rfl⟩ := hb
  have e : (Hom.id T).comp f = f.comp (.id T') := (Hom.id_comp f).trans (Hom.comp_id f).symm
  refine ⟨k₁, k₂, hk, φ₁.comp f, φ₂.comp f, φ₀.comp f, σ * σ',
    fun i => (g (σ' i)).map f.onGlobal * g' i, hU₁.comp f, hU₂.comp f, h₁.comp, h₂.comp,
      (e ▸ hc.trans c).of_comp, ?_⟩
  rw [twistFactor_mul σ' σ g' fun i => (g i).map f.onGlobal, s₁.coeff_comp φ₁ f hU₁ (hU₁.comp f),
    s₂.coeff_comp φ₂ f hU₂ (hU₂.comp f), mul_assoc, ← onGlobal_iterate_parity]
  refine congrArg (_ * ·) ((map_mul f.onGlobal.toAlgHom _ _).trans ?_)
  exact congrArg₂ (· * ·) (map_twistFactor _ _ _) (map_mul f.onGlobal.toAlgHom _ _)

theorem base_eq {φ₁ : Y₁.Frame T k₁} {φ₀ φ : Y.Frame T k} {e : Fin k₁ → Fin k}
    {σ : Equiv.Perm (Fin k)} {g : Fin k → OddIsometry (T.functions ⊤)} (h : φ₁.IsImage i₁ e φ₀)
    (c : IsChange φ₀ φ (.id T) σ g) : φ₁.base = φ.base :=
  (c.1.trans ((Hom.comp_id _).trans (h.1.trans (Hom.id_comp _)))).symm

theorem ProductValue.unique {φ : Y.Frame T k} {b b' : T.functions ⊤}
    (hb : ProductValue i₁ i₂ s₁ s₂ φ b) (hb' : ProductValue i₁ i₂ s₁ s₂ φ b') : b = b' := by
  obtain ⟨k₁, k₂, hk, φ₁, φ₂, φ₀, σ, g, hU₁, hU₂, h₁, h₂, hc, rfl⟩ := hb
  obtain ⟨l₁, l₂, hl, φ₁', φ₂', φ₀', σ', g', hU₁', hU₂', h₁', h₂', hc', rfl⟩ := hb'
  refine eq_of_onGlobal_incl fun t => ?_
  have e₁ : φ₁'.base = φ₁.base.comp (.id T) :=
    (base_eq h₁' hc').trans ((base_eq h₁ hc).symm.trans (Hom.comp_id _).symm)
  have e₂ : φ₂'.base = φ₂.base.comp (.id T) :=
    (base_eq h₂' hc').trans ((base_eq h₂ hc).symm.trans (Hom.comp_id _).symm)
  obtain rfl : l₁ = k₁ := φ₁.card_eq φ₁' e₁ t
  obtain rfl : l₂ = k₂ := φ₂.card_eq φ₂' e₂ t
  subst hk
  obtain ⟨W₁, ht₁, σ₁, g₁, c₁⟩ := φ₁.exists_change φ₁' e₁ t
  obtain ⟨W₂, ht₂, σ₂, g₂, c₂⟩ := φ₂.exists_change φ₂' e₂ t
  refine ⟨W₁ ⊓ W₂, ⟨ht₁, ht₂⟩, ?_⟩
  have d₁ := c₁.comp (T.inclusion (inf_le_left : W₁ ⊓ W₂ ≤ W₁))
  have d₂ := c₂.comp (T.inclusion (inf_le_right : W₁ ⊓ W₂ ≤ W₂))
  rw [Frame.comp_comp, incl_comp_inclusion, Hom.id_comp, incl_comp_inclusion] at d₁ d₂
  let j := T.incl (W₁ ⊓ W₂)
  have ej : (Hom.id T).comp j = j.comp (.id _) := (Hom.id_comp j).trans (Hom.comp_id j).symm
  have d := (isChange_union h₁ h₂ h₁'.comp h₂'.comp d₁ d₂).trans (ej ▸ hc'.comp j).of_comp
  have c := hc.comp j
  rw [ej] at c
  have hf {a b : T.functions ⊤} : j.onGlobal (a * b) = j.onGlobal a * j.onGlobal b :=
    map_mul j.onGlobal.toAlgHom a b
  have hm {k : ℕ} (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry (T.functions ⊤)) :
      j.onGlobal (twistFactor n σ g) = twistFactor n σ fun i => (g i).map j.onGlobal :=
    map_twistFactor _ _ _
  have hi {k : ℕ} (σ : Equiv.Perm (Fin k))
      (g : Fin k → OddIsometry ((T.sub (W₁ ⊓ W₂)).functions ⊤)) : (twistFactor n σ fun i =>
        (g i).map (Hom.id _).onGlobal) = twistFactor n σ g :=
    (map_twistFactor _ _ _).symm.trans (Hom.onGlobal_id_apply _)
  have hp (m : ℕ) (a b : (T.sub (W₁ ⊓ W₂)).functions ⊤) :
      ((T.sub (W₁ ⊓ W₂)).functions ⊤).parity^[m] (a * b) =
        ((T.sub (W₁ ⊓ W₂)).functions ⊤).parity^[m] a *
          ((T.sub (W₁ ⊓ W₂)).functions ⊤).parity^[m] b :=
    iterate_map_mul _ m a b
  rw [hf, hf, hf, hf, hm, hm, onGlobal_iterate_parity, onGlobal_iterate_parity,
    ← s₁.coeff_comp φ₁' _ hU₁' (hU₁'.comp _), ← s₂.coeff_comp φ₂' _ hU₂' (hU₂'.comp _),
    s₁.coeff_of_isChange d₁ hU₁ (hU₁'.comp _), s₂.coeff_of_isChange d₂ hU₂ (hU₂'.comp _),
    c.twistFactor_eq d]
  rw [twistFactor_mul σ' _ _ fun i => OddIsometry.map (Hom.id _).onGlobal (Fin.append _ _ i), hi,
    twistFactor_append, mul_assoc, hp, iterate_parity_twistFactor]
  exact congrArg (_ * ·) ((commute_twistFactor σ₂ _ _).mul_mul_mul_comm _ _)

theorem ProductValue.of_isImage {φ₁ : Y₁.Frame T k₁} {φ₂ : Y₂.Frame T k₂} {φ : Y.Frame T (k₁ + k₂)}
    (hU₁ : φ₁.IsOver U) (hU₂ : φ₂.IsOver U) (h₁ : φ₁.IsImage i₁ (Fin.castAdd k₂) φ)
    (h₂ : φ₂.IsImage i₂ (Fin.natAdd k₁) φ) : ProductValue i₁ i₂ s₁ s₂ φ
      (s₁.coeff φ₁ hU₁ * (T.functions ⊤).parity^[n.natAbs * k₁] (s₂.coeff φ₂ hU₂)) :=
  ⟨k₁, k₂, rfl, φ₁, φ₂, φ, 1, fun _ => 1, hU₁, hU₂, h₁, h₂,
    ⟨rfl, fun i => (congrArg (φ.map i).map.comp (oddLineMap_id T)).symm⟩,
    ((congrArg (· * _) twistFactor_one).trans (one_mul _)).symm⟩

/-- **The twist takes disjoint unions to products**: sections on the two parts of a disjoint union
of proper families have exactly one product. -/
theorem existsUnique_isProduct (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap)
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (s₁ : Y₁.TwistSection n U) (s₂ : Y₂.TwistSection n U) :
    ∃! s : Y.TwistSection n U, IsProduct i₁ i₂ s₁ s₂ s := by
  obtain ⟨s, hs⟩ := exists_of_local (n := n) (U := U)
    (fun φ b => ProductValue i₁ i₂ s₁ s₂ φ b) ProductValue.unique ProductValue.change
    fun {T _} φ hφ t => by
      obtain ⟨W, k₁, k₂, hk, φ₁, φ₂, φ₀, σ, g, ht, e₁, e₂, h₁, h₂, c⟩ :=
        exists_union_change hY₁ hY₂ h φ t
      have hW : (φ.comp (T.incl W)).IsOver U := hφ.comp _
      exact ⟨W, ht, _, k₁, k₂, hk, φ₁, φ₂, φ₀, σ, g, fun x _ => e₁ ▸ hW (x := x) trivial,
        fun x _ => e₂ ▸ hW (x := x) trivial, h₁, h₂, c, rfl⟩
  refine ⟨s, fun φ₁ φ₂ φ hU₁ hU₂ hU h₁ h₂ => hs hU (.of_isImage hU₁ hU₂ h₁ h₂), fun s' hs' =>
    ext_of_union hY₁ hY₂ h fun φ₁ φ₂ φ hU₁ hU₂ hU h₁ h₂ => ?_⟩
  exact (hs' φ₁ φ₂ φ hU₁ hU₂ hU h₁ h₂).trans (hs hU (.of_isImage hU₁ hU₂ h₁ h₂)).symm

end TwistSection

end Supermanifold.OddFamily

end
