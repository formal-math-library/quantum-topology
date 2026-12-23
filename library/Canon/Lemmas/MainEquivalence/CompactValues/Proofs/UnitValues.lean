import Canon.Lemmas.CategoryTheory.Triangulated.CoyonedaSupport
import Canon.Lemmas.LanglandsTheory.PushAmplitude.SpencerTriangle
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Values over a field

In the derived category of a field each object is a sum of shifts of the unit.  So an additive
functor which keeps sums is determined by its values at the unit, and the maps from a compact object
to the value at the unit have dimension one in degree zero and vanish elsewhere, if there is an
object at which they agree with the maps from the unit, as a finitely generated module over
operators.

## Main results

* `MainEquivalence.bijective_of_addEquiv`
* `MainEquivalence.bijective_shift_of_addEquiv`
-/

universe w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace MainEquivalence

variable {U : Type*} [Category* U] [Preadditive U] [HasShift U ℤ]
  [∀ n : ℤ, (shiftFunctor U n).Additive] [HasZeroObject U] [Pretriangulated U]
  [HasCoproducts.{w} U] [LocallySmall.{w} U] {I : U} {K : Type*} [Field K] {ρ : K →+* End I}
  (hρ : Function.Bijective ρ) (hI : factorsFiniteSums.{w} U I)
  (hgen : ∀ X : U, (∀ (n : ℤ) (f : I⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hsh : ∀ a b : ℤ, a ≠ b → ∀ f : I⟦a⟧ ⟶ I⟦b⟧, f = 0)
  {D : Type*} [Category* D] [Preadditive D] [HasCoproducts.{w} D] {F : U ⥤ D} [F.Additive]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {P : D} (hP : factorsFiniteSums.{w} D P)

include hρ hI hgen hsh hP

/-- Linear forms on the maps to the value at the unit extend to all objects. -/
theorem existsUnique_extension (l : (P ⟶ F.obj I) →+ (I ⟶ I))
    (hl : ∀ x c, l (x ≫ F.map c) = l x ≫ c) {V : U} (x : P ⟶ F.obj V) :
    ∃! f : I ⟶ V, ∀ p : V ⟶ I, f ≫ p = l (x ≫ F.map p) := by
  obtain ⟨J, n, i, ⟨hi⟩⟩ := SatakeTheory.exists_isColimit_shifts hρ hI hgen hsh V
  let Y (j : J) : U := I⟦n j⟧
  let e : V ≅ ∐ Y := hi.coconePointUniqueUpToIso (coproductIsCoproduct _)
  let z : I⟦(0 : ℤ)⟧ ≅ I := (shiftFunctorZero U ℤ).app I
  have hto {j : J} (hj : n j ≠ 0) (f : Y j ⟶ I) : f = 0 :=
    (cancel_mono z.inv).1 ((hsh _ _ hj _).trans zero_comp.symm)
  have hfrom {j : J} (hj : n j ≠ 0) (f : I ⟶ Y j) : f = 0 :=
    (cancel_epi z.hom).1 ((hsh _ _ hj.symm _).trans comp_zero.symm)
  let y {j : J} (hj : n j = 0) : Y j ≅ I := eqToIso (congrArg (fun n : ℤ => I⟦n⟧) hj) ≪≫ z
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset J, x ≫ F.map e.hom = ∑ j ∈ s, (x ≫ F.map e.hom) ≫
      F.map (sigmaProj Y j ≫ Sigma.ι Y j) := exists_eq_sum_coyoneda_comp hP F Y (x ≫ F.map e.hom)
  let f (j : J) : I ⟶ V := if hj : n j = 0 then
    l (x ≫ F.map (e.hom ≫ sigmaProj Y j ≫ (y hj).hom)) ≫ (y hj).inv ≫ Sigma.ι Y j ≫ e.inv else 0
  have key (p : V ⟶ I) : (∑ j ∈ s, f j) ≫ p = l (x ≫ F.map p) := by
    have h : x ≫ F.map p = (x ≫ F.map e.hom) ≫ F.map (e.inv ≫ p) := by
      rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id_assoc]
    rw [h, hs, Preadditive.sum_comp, Preadditive.sum_comp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : n j = 0
    · rw [show f j = _ from dif_pos hj, Category.assoc, ← hl]
      simp
    · have h0 := hto hj (Sigma.ι Y j ≫ e.inv ≫ p)
      rw [show f j = 0 from dif_neg hj, zero_comp, Category.assoc, Category.assoc, ← F.map_comp,
        Category.assoc, h0, comp_zero, F.map_zero, comp_zero, comp_zero, map_zero]
  refine ⟨_, key, fun g hg => sub_eq_zero.1 ?_⟩
  generalize hd : g - ∑ j ∈ s, f j = d
  have hd' (p : V ⟶ I) : d ≫ p = 0 := by
    rw [← hd, Preadditive.sub_comp, hg, key, sub_self]
  obtain ⟨t, ht⟩ := hI Y (d ≫ e.hom)
  refine (cancel_mono e.hom).1 (ht.symm.trans (Eq.trans ?_ zero_comp.symm))
  rw [sigmaRestrict, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  suffices (d ≫ e.hom) ≫ sigmaProj Y j = 0 by rw [← Category.assoc, this, zero_comp]
  by_cases hj : n j = 0
  · refine (cancel_mono (y hj).hom).1 (Eq.trans ?_ zero_comp.symm)
    rw [Category.assoc, Category.assoc, hd']
  · exact hfrom hj _

omit hP [HasCoproducts.{w} D] in
/-- Each map from the unit that is not zero splits. -/
theorem exists_retraction_of_ne_zero {V : U} {s : I ⟶ V} (hs : s ≠ 0) :
    ∃ p : V ⟶ I, s ≫ p = 𝟙 I := by
  by_contra! h
  refine hs ((existsUnique_extension hρ hI hgen hsh (F := 𝟭 U) hI (.id _) (fun _ _ => rfl) s).unique
    (fun _ => rfl) fun p => ?_)
  obtain ⟨a, ha⟩ := hρ.2 (s ≫ p)
  obtain rfl | ha' := eq_or_ne a 0
  · exact zero_comp.trans ((map_zero ρ).symm.trans ha)
  · refine (h (p ≫ (ρ a⁻¹ : I ⟶ I)) ?_).elim
    rw [← Category.assoc, ← ha]
    exact (map_mul ρ a⁻¹ a).symm.trans (by rw [inv_mul_cancel₀ ha', map_one]; rfl)

/-- There are no maps to the values, if there are none to those at the shifts of the unit. -/
theorem eq_zero_of_forall_unit_shift (h : ∀ (n : ℤ) (x : P ⟶ F.obj (I⟦n⟧)), x = 0) {V : U}
    (x : P ⟶ F.obj V) : x = 0 := by
  obtain ⟨J, n, i, ⟨hi⟩⟩ := SatakeTheory.exists_isColimit_shifts hρ hI hgen hsh V
  let Y (j : J) : U := I⟦n j⟧
  let e : V ≅ ∐ Y := hi.coconePointUniqueUpToIso (coproductIsCoproduct _)
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset J, x ≫ F.map e.hom = ∑ j ∈ s, (x ≫ F.map e.hom) ≫
      F.map (sigmaProj Y j ≫ Sigma.ι Y j) := exists_eq_sum_coyoneda_comp hP F Y (x ≫ F.map e.hom)
  refine (cancel_mono (F.map e.hom)).1 (hs.trans (Eq.trans ?_ zero_comp.symm))
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [F.map_comp, ← Category.assoc, h (n j) ((x ≫ F.map e.hom) ≫ F.map (sigmaProj Y j)), zero_comp]

/-- **An object with finitely generated values counts dimensions.**  If the maps from `P` to the
value at `V` are those from the unit to `V`, as a finitely generated module over operators, then
each map from `P` to the value at the unit which is not zero induces a bijection at `V`. -/
theorem bijective_of_addEquiv {η : P ⟶ F.obj I} (hη : η ≠ 0) {V : U} {Γ : Type*} [CommRing Γ]
    (γ : Γ →+* End V) {κ : Type*} [Fintype κ] (g : κ → (I ⟶ V))
    (hg : ∀ f : I ⟶ V, ∃ c : κ → Γ, ∑ i, g i ≫ (γ (c i) : V ⟶ V) = f)
    (ψ : (P ⟶ F.obj V) ≃+ (I ⟶ V))
    (hψ : ∀ x c, ψ (x ≫ F.map (γ c : V ⟶ V)) = ψ x ≫ (γ c : V ⟶ V)) :
    Function.Bijective fun f : I ⟶ V => η ≫ F.map f := by
  let φ : End I →+* End (F.obj I) :=
    { toFun c := F.map (c : I ⟶ I), map_one' := F.map_id I, map_mul' a b := F.map_comp b a
      map_zero' := F.map_zero I I, map_add' _ _ := F.map_add }
  let : Module K (P ⟶ F.obj I) := .compHom _ (φ.comp ρ)
  obtain ⟨c, hc⟩ := Module.Projective.exists_dual_eq_one K hη
  let l : (P ⟶ F.obj I) →+ (I ⟶ I) := ρ.toAddMonoidHom.comp c.toAddMonoidHom
  have hl (x : P ⟶ F.obj I) (a : I ⟶ I) : l (x ≫ F.map a) = l x ≫ a := by
    obtain ⟨a, rfl⟩ := hρ.2 a
    exact (congrArg ρ (c.map_smul a x)).trans (map_mul ρ a (c x))
  have hlη : l η = 𝟙 I := (congrArg ρ hc).trans (map_one ρ)
  choose β hβ hβ' using fun x : P ⟶ F.obj V => existsUnique_extension hρ hI hgen hsh hP l hl x
  have hβη (f : I ⟶ V) : β (η ≫ F.map f) = f := (hβ' _ _ fun p => by
    rw [Category.assoc, ← F.map_comp, hl, hlη, Category.id_comp]).symm
  suffices h : Function.Injective β from
    ⟨fun f g h => (hβη f).symm.trans ((congrArg β h).trans (hβη g)), fun x => ⟨β x, h (hβη _)⟩⟩
  let : Module Γ (I ⟶ V) := .compHom _ γ
  have : Module.Finite Γ (I ⟶ V) := .of_surjective (Fintype.linearCombination Γ g) hg
  let T : (I ⟶ V) →ₗ[Γ] (I ⟶ V) :=
    { toFun f := β (ψ.symm f)
      map_add' f g := (hβ' _ _ fun p => by
        rw [map_add, Preadditive.add_comp, Preadditive.add_comp, hβ, hβ, map_add]).symm
      map_smul' a f := by
        have h : ψ.symm (f ≫ (γ a : V ⟶ V)) = ψ.symm f ≫ F.map (γ a : V ⟶ V) := by
          rw [AddEquiv.symm_apply_eq, hψ, ψ.apply_symm_apply]
        refine ((congrArg β h).trans (hβ' _ (β (ψ.symm f) ≫ (γ a : V ⟶ V)) fun p => ?_).symm)
        rw [Category.assoc, hβ, F.map_comp, Category.assoc] }
  have hT : Function.Injective T := OrzechProperty.injective_of_surjective_endomorphism T fun f =>
    ⟨ψ (η ≫ F.map f), (congrArg β (ψ.symm_apply_apply _)).trans (hβη f)⟩
  refine fun x y h => ψ.injective (hT ?_)
  exact (congrArg β (ψ.symm_apply_apply x)).trans (h.trans (congrArg β (ψ.symm_apply_apply y)).symm)

/-- **One object counts the dimensions of all shifts.** -/
theorem bijective_shift_of_addEquiv [HasShift D ℤ] [F.CommShift ℤ] {η : P ⟶ F.obj I} (hη : η ≠ 0)
    {V : U} {s : I ⟶ V} (hs : s ≠ 0) {Γ : Type*} [CommRing Γ] (γ : Γ →+* End V) {n : ℤ}
    {κ : Type*} [Fintype κ] (g : κ → (I ⟶ V⟦n⟧))
    (hg : ∀ f, ∃ c : κ → Γ, ∑ i, g i ≫ (γ (c i) : V ⟶ V)⟦n⟧' = f)
    (ψ : (P ⟶ (F.obj V)⟦n⟧) ≃+ (I ⟶ V⟦n⟧))
    (hψ : ∀ x c, ψ (x ≫ (F.map (γ c : V ⟶ V))⟦n⟧' ) = ψ x ≫ (γ c : V ⟶ V)⟦n⟧' ) :
    Function.Bijective fun f : I ⟶ I⟦n⟧ => η ≫ F.map f := by
  let i : (P ⟶ F.obj (V⟦n⟧)) ≃+ (P ⟶ (F.obj V)⟦n⟧) :=
    .mk' ((F.commShiftIso n).app V).homToEquiv fun _ _ => Preadditive.add_comp ..
  have h : Function.Bijective fun f : I ⟶ V⟦n⟧ => η ≫ F.map f := by
    refine bijective_of_addEquiv hρ hI hgen hsh hP hη
      (LanglandsTheory.imageScalar (shiftFunctor U n) γ) g hg (i.trans ψ) fun x c => ?_
    refine (congrArg ψ ?_).trans (hψ _ c)
    change (x ≫ F.map ((γ c : V ⟶ V)⟦n⟧' )) ≫ (F.commShiftIso n).hom.app V =
      (x ≫ (F.commShiftIso n).hom.app V) ≫ (F.map (γ c : V ⟶ V))⟦n⟧'
    rw [Category.assoc, Category.assoc, F.commShiftIso_hom_naturality]
  obtain ⟨p, hp⟩ := exists_retraction_of_ne_zero hρ hI hgen hsh hs
  replace hp : s⟦n⟧' ≫ p⟦n⟧' = 𝟙 (I⟦n⟧) := by
    rw [← Functor.map_comp, hp, (shiftFunctor U n).map_id]
  refine ⟨fun f g h' => ?_, fun x => ?_⟩
  · have := h.1 (a₁ := f ≫ s⟦n⟧' ) (a₂ := g ≫ s⟦n⟧' ) (by
      simp only [Functor.map_comp, ← Category.assoc]
      exact congrArg (· ≫ _) h')
    rw [← Category.comp_id f, ← hp, ← Category.assoc, this, Category.assoc, hp, Category.comp_id]
  · obtain ⟨f, hf⟩ := h.2 (x ≫ F.map (s⟦n⟧' ))
    refine ⟨f ≫ p⟦n⟧' , ?_⟩
    dsimp only at hf ⊢
    rw [F.map_comp, ← Category.assoc, hf, Category.assoc, ← F.map_comp, hp, F.map_id,
      Category.comp_id]

end MainEquivalence

end
