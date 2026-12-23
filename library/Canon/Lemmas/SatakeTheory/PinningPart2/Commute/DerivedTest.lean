import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Canon.Lemmas.CategoryTheory.Preadditive.DualityRetract

/-!
# Classes of a closed part acting on shifted maps

Let `p : A ⟶ A'` be a map and `χ` an additive map on classes out of `A'`. Two shifted maps out of
`A` are a cup pair when the first lifts along `p` and every composite of the second is the value of
`χ` on the composite of the lift. Where lifts are unique and shifted maps are detected by their
composites, cup pairs respect every relation by composition with a shifted map.

For this a right adjoint supplies a bijection from shifted maps into its values and a duality
supplies the detection.

## Main definitions

* `SatakeTheory.IsCupPair`: cup pairs of shifted maps.

## Main results

* `SatakeTheory.IsCupPair.of_eq_comp`: cup pairs respect composition with a shifted map.
* `SatakeTheory.bijective_map_comp_counit`, `SatakeTheory.eq_zero_of_natDuality`.
-/

noncomputable section

universe t v v' u u'

open CategoryTheory Limits Category

namespace SatakeTheory

section Counit

variable {D : Type u} [Category.{v} D] {E : Type u'} [Category.{v'} E] [HasShift D ℤ]
  [HasShift E ℤ] {F : D ⥤ E} [F.CommShift ℤ] {R : E ⥤ D} (adj : F ⊣ R)

/-- Shifted maps into the value of a right adjoint are the shifted maps out of the images. -/
theorem bijective_map_comp_counit (W : D) (K : E) (i : ℤ) :
    Function.Bijective fun v : ShiftedHom W (R.obj K) i =>
      (v.map F).comp (.mk₀ 0 rfl (show F.obj (R.obj K) ⟶ K from adj.counit.app K)) (zero_add i) := by
  let u : (W⟦-i⟧)⟦i⟧ ≅ W := (shiftEquiv D i).counitIso.app W
  let g : (W⟦-i⟧ ⟶ R.obj K) ≃ (F.obj W ⟶ K⟦i⟧) :=
    (adj.homEquiv _ _).symm.trans ((shiftEquiv E i).fullyFaithfulFunctor.homEquiv.trans
      ((((F.mapIso u).symm ≪≫ (F.commShiftIso i).app _).symm).homCongr (Iso.refl _)))
  let h : (W⟦-i⟧ ⟶ R.obj K) ≃ (W ⟶ (R.obj K)⟦i⟧) :=
    (shiftEquiv D i).fullyFaithfulFunctor.homEquiv.trans (u.homCongr (Iso.refl _))
  refine (Function.Bijective.of_comp_iff _ h.bijective).1 ?_
  convert g.bijective using 1
  funext y
  have hg : g y = F.map u.inv ≫ (F.commShiftIso i).hom.app _ ≫
      (F.map y ≫ adj.counit.app K)⟦i⟧' := by
    simp only [g, Equiv.trans_apply, Adjunction.homEquiv_counit]
    exact (congrArg ((F.map u.inv ≫ (F.commShiftIso i).hom.app _) ≫ ·) (comp_id _)).trans
      (assoc _ _ _)
  have hh : h y = u.inv ≫ y⟦i⟧' := congrArg (u.inv ≫ ·) (comp_id _)
  rw [Function.comp_apply, hg, hh]
  simp [ShiftedHom.comp_mk₀, ShiftedHom.map]

end Counit

section Detection

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- A map that composes to zero with every map to the dual object vanishes. -/
theorem eq_zero_of_natDuality {k : Type t} [CommRing k] [Linear k D] {P : ObjectProperty D}
    {A B Y : D} (h : HasNatDuality P k A B) (hA : P A) (hY : P Y) (v : A ⟶ Y)
    (hv : ∀ w : Y ⟶ B, v ≫ w = 0) : v = 0 := by
  obtain ⟨Φ, hbij, hnat⟩ := h
  refine (hbij Y hY).1 (LinearMap.ext fun w => ?_)
  rw [← id_comp v, hnat hA hY, hv, ← id_comp (0 : A ⟶ Y), hnat hA hY, zero_comp]

variable [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- A shifted map that composes to zero with every shifted map to the dual degree vanishes. -/
theorem eq_zero_of_natDuality_shifted {k : Type t} [CommRing k] [Linear k D] {P : ObjectProperty D}
    {A B Y : D} {q t : ℤ} (h : HasNatDuality P k A (B⟦t⟧)) (hA : P A) (hY : P (Y⟦q⟧))
    (v : ShiftedHom A Y q)
    (hv : ∀ (l : ℤ) (w : ShiftedHom Y B l) (e : l + q = t), v.comp w e = 0) : v = 0 :=
  eq_zero_of_natDuality h hA hY v fun w => by
    let e := (shiftFunctorAdd' D (t - q) q t (by omega)).app B
    obtain ⟨w', hw'⟩ := (shiftFunctor D q).map_surjective (w ≫ e.hom)
    have h0 := hv (t - q) w' (by omega)
    simp only [ShiftedHom.comp, hw', assoc] at h0
    rw [show e.hom ≫ (shiftFunctorAdd' D (t - q) q t (by omega)).inv.app B = 𝟙 _ from
      e.hom_inv_id, comp_id] at h0
    exact h0

end Detection

section CupPair

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] {A A' B : D} (p : A ⟶ A') {s t : ℤ}
  (χ : ShiftedHom A' B s →+ ShiftedHom A B t) (a : ℤ)

/-- The second of two shifted maps is the cup product of the first: the first lifts along `p` and
the composites of the second are the values of `χ` on those of the lift. -/
def IsCupPair {Y : D} {m m' : ℤ} (v : ShiftedHom A Y m) (v' : ShiftedHom A Y m') : Prop :=
  m' = m + a ∧ ∃ g : ShiftedHom A' Y m, p ≫ g = v ∧
    ∀ (l : ℤ) (w : ShiftedHom Y B l) (h : l + m = s) (h' : l + m' = t),
      v'.comp w h' = χ (g.comp w h)

variable {p χ a}

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- Zero is the cup product of zero. -/
theorem IsCupPair.zero {Y : D} {m m' : ℤ} (h : m' = m + a) :
    IsCupPair p χ a (0 : ShiftedHom A Y m) (0 : ShiftedHom A Y m') :=
  ⟨h, 0, comp_zero, fun l w h h' => by simp⟩

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- Cup pairs add. -/
theorem IsCupPair.add {Y : D} {m m' : ℤ} {v₁ v₂ : ShiftedHom A Y m} {u₁ u₂ : ShiftedHom A Y m'}
    (h₁ : IsCupPair p χ a v₁ u₁) (h₂ : IsCupPair p χ a v₂ u₂) :
    IsCupPair p χ a (v₁ + v₂) (u₁ + u₂) := by
  obtain ⟨hm, g₁, hg₁, hw₁⟩ := h₁
  obtain ⟨-, g₂, hg₂, hw₂⟩ := h₂
  exact ⟨hm, g₁ + g₂, by rw [Preadditive.comp_add, hg₁, hg₂],
    fun l w h h' => by simp [hw₁ l w h h', hw₂ l w h h']⟩

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- Sums of cup pairs are cup pairs. -/
theorem IsCupPair.sum {Y : D} {m m' : ℤ} (hm : m' = m + a) {ι : Type*} (S : Finset ι)
    (v : ι → ShiftedHom A Y m) (u : ι → ShiftedHom A Y m')
    (h : ∀ i ∈ S, IsCupPair p χ a (v i) (u i)) :
    IsCupPair p χ a (∑ i ∈ S, v i) (∑ i ∈ S, u i) := by
  induction S using Finset.cons_induction with
  | empty => simpa using IsCupPair.zero hm
  | cons i S hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i S)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- A shifted map after a cup pair gives a cup pair. -/
theorem IsCupPair.comp {Y Y' : D} {m m' d n n' : ℤ} {v : ShiftedHom A Y m}
    {v' : ShiftedHom A Y m'} (h : IsCupPair p χ a v v') (f : ShiftedHom Y Y' d) (hn : d + m = n)
    (hn' : d + m' = n') : IsCupPair p χ a (v.comp f hn) (v'.comp f hn') := by
  obtain ⟨hm, g, hg, hw⟩ := h
  refine ⟨by omega, g.comp f hn, ?_, fun l w h h' => ?_⟩
  · rw [← hg]
    simp [ShiftedHom.comp, assoc]
  · rw [ShiftedHom.comp_assoc v' f w hn' (rfl : l + d = _) (by omega),
      hw _ _ (by omega) (by omega), ShiftedHom.comp_assoc g f w hn (rfl : l + d = _) (by omega)]

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- **Cup pairs respect relations by composition with a shifted map**, when lifts are unique and
shifted maps are detected by their composites. -/
theorem IsCupPair.of_eq_comp {Y : D} {m m' d n n' : ℤ} {v : ShiftedHom A Y m}
    {v' : ShiftedHom A Y m'} {u : ShiftedHom A Y n} {u' : ShiftedHom A Y n'}
    (hv : IsCupPair p χ a v v') (hu : IsCupPair p χ a u u')
    (huniq : ∀ g : ShiftedHom A' Y n, p ≫ g = 0 → g = 0)
    (hdet : ∀ z : ShiftedHom A Y n',
      (∀ (l : ℤ) (w : ShiftedHom Y B l) (e : l + n' = t), z.comp w e = 0) → z = 0)
    (hst : s + a = t) (θ : ShiftedHom Y Y d) (hn : d + m = n) (hn' : d + m' = n')
    (he : u = v.comp θ hn) : u' = v'.comp θ hn' := by
  obtain ⟨-, g, hg, hw⟩ := hu
  obtain ⟨hm, g₀, hg₀, hw₀⟩ := hv.comp θ hn hn'
  have hgg : g = g₀ := sub_eq_zero.1 (huniq _ (by rw [Preadditive.comp_sub, hg, hg₀, he, sub_self]))
  subst hgg
  refine sub_eq_zero.1 (hdet _ fun l w e => ?_)
  rw [sub_eq_add_neg, ShiftedHom.add_comp, ShiftedHom.neg_comp, hw l w (by omega) e,
    hw₀ l w (by omega) e, add_neg_cancel]

end CupPair

end SatakeTheory

end
