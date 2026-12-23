import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedPairs
import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedValues

/-!
# Products of added values

Two values added to an object are convolved to one, the value at their tensor product.  This is
natural and associative.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.mulAdded`: the convolution of a value and an added one.
* `SatakeTheory.OneLabelFunctor.convolve`: the convolution of two added values.
* `SatakeTheory.OneLabelFunctor.convolve_assoc`: it is associative.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P)

theorem exists_toPair (V W : C) : ∃ θ : F.add hP (F.toFunctor.obj V) W ⟶ F.pair V W,
    P.IsStronglyCocartesian pairAdded θ ∧ θ ≫ F.fst V W = F.base hP _ W ∧
      θ ≫ F.snd V W = F.added hP _ W := by
  have h₁ := F.isStronglyCocartesian_fst V W
  have h₂ := F.isStronglyCocartesian_snd V W
  have hV := F.obj_toFunctor V
  have h₁' : P.IsStronglyCocartesian (pairAdded ≫ firstSteps 1) (F.base hP (F.toFunctor.obj V) W) :=
    pairAdded_firstSteps.symm ▸ F.isStronglyCocartesian_base hP hV
  have h₂' : P.IsStronglyCocartesian (pairAdded ≫ lastSteps 1)
      (F.added hP (F.toFunctor.obj V) W) :=
    pairAdded_lastSteps.symm ▸ F.isStronglyCocartesian_added hP hV
  obtain ⟨θ, ⟨hθ, e₁, e₂⟩, -⟩ := hP.hasStepTuples.existsUnique_pair (F.fst V W) (F.snd V W)
    pairAdded (F.base hP (F.toFunctor.obj V) W) (F.added hP _ W)
  rw [← e₁] at h₁'
  rw [← e₂] at h₂'
  exact ⟨θ, hP.hasStepTuples.isStronglyCocartesian_pair (F.fst V W) (F.snd V W) pairAdded θ, e₁, e₂⟩

/-- Two values as a pair. -/
def toPair (V W : C) : F.add hP (F.toFunctor.obj V) W ⟶ F.pair V W :=
  (F.exists_toPair hP V W).choose

theorem isStronglyCocartesian_toPair (V W : C) :
    P.IsStronglyCocartesian pairAdded (F.toPair hP V W) := (F.exists_toPair hP V W).choose_spec.1

@[reassoc (attr := simp)]
theorem toPair_fst (V W : C) : F.toPair hP V W ≫ F.fst V W = F.base hP _ W :=
  (F.exists_toPair hP V W).choose_spec.2.1

@[reassoc (attr := simp)]
theorem toPair_snd (V W : C) : F.toPair hP V W ≫ F.snd V W = F.added hP _ W :=
  (F.exists_toPair hP V W).choose_spec.2.2

/-- The convolution of a value and an added one. -/
def mulAdded (V W : C) : F.add hP (F.toFunctor.obj V) W ⟶ F.toFunctor.obj (V ⊗ W) :=
  F.toPair hP V W ≫ F.mul V W

theorem isStronglyCocartesian_mulAdded (V W : C) :
    P.IsStronglyCocartesian joinAdded (F.mulAdded hP V W) :=
  isStronglyCocartesian_comp (F.isStronglyCocartesian_toPair hP V W)
    (F.isStronglyCocartesian_mul V W) pairAdded_convolveSteps.symm

@[reassoc]
theorem mulAdded_natural {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    F.addMap hP (F.toFunctor.map f) g ≫ F.mulAdded hP V' W' =
      F.mulAdded hP V W ≫ F.toFunctor.map (f ⊗ₘ g) := by
  obtain ⟨h, hh, h₁, h₂⟩ := exists_map_pair (F := F) hP f g
  have e : F.addMap hP (F.toFunctor.map f) g ≫ F.toPair hP V' W' = F.toPair hP V W ≫ h :=
    pair_ext hP (by simp [h₁]) (by simp [h₂])
  rw [mulAdded, reassoc_of% e, F.mul_natural f g h h₁ h₂, mulAdded, Category.assoc]

variable {X : FactorisationOperad.{w}} {A B : 𝒳}

theorem obj_add (hA : P.obj A = X) (V : C) : P.obj (F.add hP A V) = addStep X := by
  have := F.isStronglyCocartesian_base hP hA (V := V)
  exact IsHomLift.domain_eq P (forgetStep X) (F.base hP A V)

theorem exists_convolve (A : 𝒳) (V W : C) :
    ∃ θ : F.add hP (F.add hP A V) W ⟶ F.add hP A (V ⊗ W),
    P.IsStronglyCocartesian (convolveAdded (P.obj A)) θ ∧
      θ ≫ F.base hP A (V ⊗ W) = F.base hP _ W ≫ F.base hP A V ∧
        θ ≫ F.added hP A (V ⊗ W) = F.addMap hP (F.added hP A V) (𝟙 W) ≫ F.mulAdded hP V W := by
  have hp := F.isStronglyCocartesian_base hP (A := A) (V := V) rfl
  have hq := F.isStronglyCocartesian_added hP (A := A) (V := V) rfl
  have h₁ : P.IsStronglyCocartesian (convolveAdded (P.obj A) ≫ forgetStep (P.obj A))
      (F.base hP (F.add hP A V) W ≫ F.base hP A V) :=
    isStronglyCocartesian_comp (F.isStronglyCocartesian_base hP (F.obj_add hP rfl V)) hp
      (convolveAdded_forgetStep _)
  have h₂ : P.IsStronglyCocartesian (convolveAdded (P.obj A) ≫ addedStep (P.obj A))
      (F.addMap hP (F.added hP A V) (𝟙 W) ≫ F.mulAdded hP V W) :=
    isStronglyCocartesian_comp (F.isStronglyCocartesian_addMap hP hq W)
      (F.isStronglyCocartesian_mulAdded hP V W) (convolveAdded_addedStep _)
  obtain ⟨θ, ⟨hθ, e₁, e₂⟩, -⟩ := hP.existsUnique_added (F.isStronglyCocartesian_base hP rfl)
    (F.isStronglyCocartesian_added hP rfl) h₁.toIsHomLift h₂.toIsHomLift
  exact ⟨θ, hP.isStronglyCocartesian_added (F.isStronglyCocartesian_base hP rfl)
    (F.isStronglyCocartesian_added hP rfl) hθ (e₁ ▸ h₁) (e₂ ▸ h₂), e₁, e₂⟩

/-- The convolution of two added values. -/
def convolve (A : 𝒳) (V W : C) : F.add hP (F.add hP A V) W ⟶ F.add hP A (V ⊗ W) :=
  (F.exists_convolve hP A V W).choose

theorem isStronglyCocartesian_convolve (hA : P.obj A = X) (V W : C) :
    P.IsStronglyCocartesian (convolveAdded X) (F.convolve hP A V W) :=
  hA ▸ (F.exists_convolve hP A V W).choose_spec.1

@[reassoc (attr := simp)]
theorem convolve_base (A : 𝒳) (V W : C) :
    F.convolve hP A V W ≫ F.base hP A (V ⊗ W) = F.base hP _ W ≫ F.base hP A V :=
  (F.exists_convolve hP A V W).choose_spec.2.1

@[reassoc (attr := simp)]
theorem convolve_added (A : 𝒳) (V W : C) : F.convolve hP A V W ≫ F.added hP A (V ⊗ W) =
    F.addMap hP (F.added hP A V) (𝟙 W) ≫ F.mulAdded hP V W :=
  (F.exists_convolve hP A V W).choose_spec.2.2

@[reassoc]
theorem convolve_natural (a : A ⟶ B) {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    F.addMap hP (F.addMap hP a f) g ≫ F.convolve hP B V' W' =
      F.convolve hP A V W ≫ F.addMap hP a (f ⊗ₘ g) :=
  add_ext (by simp) (by
    simp only [Category.assoc, convolve_added, addMap_added, convolve_added_assoc,
      ← F.mulAdded_natural hP f g, addMap_comp_assoc, Category.comp_id, Category.id_comp])

@[reassoc]
theorem convolve_natural_left (a : A ⟶ B) (V W : C) :
    F.addMap hP (F.addMap hP a (𝟙 V)) (𝟙 W) ≫ F.convolve hP B V W =
      F.convolve hP A V W ≫ F.addMap hP a (𝟙 (V ⊗ W)) := by
  simpa using F.convolve_natural hP a (𝟙 V) (𝟙 W)

@[reassoc]
theorem convolve_natural_middle (A : 𝒳) {V V' : C} (f : V ⟶ V') (W : C) :
    F.addMap hP (F.addMap hP (𝟙 A) f) (𝟙 W) ≫ F.convolve hP A V' W =
      F.convolve hP A V W ≫ F.addMap hP (𝟙 A) (f ▷ W) := by
  simpa using F.convolve_natural hP (𝟙 A) f (𝟙 W)

@[reassoc]
theorem convolve_natural_right (A : 𝒳) (V : C) {W W' : C} (f : W ⟶ W') :
    F.addMap hP (𝟙 (F.add hP A V)) f ≫ F.convolve hP A V W' =
      F.convolve hP A V W ≫ F.addMap hP (𝟙 A) (V ◁ f) := by
  simpa [addMap_id] using F.convolve_natural hP (𝟙 A) (𝟙 V) f

/-- The convolution of added values is associative at the value of an object. -/
theorem mulAdded_assoc (U V W : C) : F.addMap hP (F.mulAdded hP U V) (𝟙 W) ≫
    F.mulAdded hP (U ⊗ V) W ≫ F.toFunctor.map (α_ U V W).hom =
      F.convolve hP (F.toFunctor.obj U) V W ≫ F.mulAdded hP U (V ⊗ W) := by
  obtain ⟨k, hf, hl, hjf, hjl⟩ := exists_threeAdded.{w}
  have hU := F.obj_toFunctor U
  obtain ⟨T, t, ht⟩ := hP.hasImages k (F.add hP (F.add hP (F.toFunctor.obj U) V) W)
    (F.obj_add hP (F.obj_add hP hU V) W)
  have he : Epi t := epi_of_isStronglyCocartesian (fun _ => rfl) ht
  have hb := F.isStronglyCocartesian_base hP (F.obj_add hP hU V) (V := W)
  have ha := F.isStronglyCocartesian_addMap hP (F.isStronglyCocartesian_added hP hU (V := V)) W
  have hm := F.isStronglyCocartesian_addMap hP (F.isStronglyCocartesian_mulAdded hP U V) W
  obtain ⟨a, ha', ea⟩ := exists_fac ht (isHomLift_comp hb.toIsHomLift
    (F.isStronglyCocartesian_toPair hP U V).toIsHomLift rfl) hf.symm
  obtain ⟨b, hb', eb⟩ := exists_fac ht (isHomLift_comp ha.toIsHomLift
    (F.isStronglyCocartesian_toPair hP V W).toIsHomLift rfl) hl.symm
  obtain ⟨l, hl', el⟩ := exists_fac ht (isHomLift_comp hm.toIsHomLift
    (F.isStronglyCocartesian_toPair hP (U ⊗ V) W).toIsHomLift rfl) hjf.symm
  obtain ⟨r, hr', er⟩ := exists_fac ht (isHomLift_comp
    (F.isStronglyCocartesian_convolve hP hU V W).toIsHomLift
      (F.isStronglyCocartesian_toPair hP U (V ⊗ W)).toIsHomLift rfl) hjl.symm
  have h := F.mul_assoc a b l r ((cancel_epi t).1 (by simp [reassoc_of% ea, reassoc_of% eb]))
    ((cancel_epi t).1 (by simp [reassoc_of% ea, reassoc_of% el, mulAdded]))
    ((cancel_epi t).1 (by simp [reassoc_of% eb, reassoc_of% el]))
    ((cancel_epi t).1 (by simp [reassoc_of% ea, reassoc_of% er]))
    ((cancel_epi t).1 (by simp [reassoc_of% eb, reassoc_of% er, mulAdded]))
  simpa [reassoc_of% el, reassoc_of% er, mulAdded] using t ≫= h

/-- **Convolution of added values is associative.** -/
theorem convolve_assoc (A : 𝒳) (U V W : C) :
    F.addMap hP (F.convolve hP A U V) (𝟙 W) ≫ F.convolve hP A (U ⊗ V) W ≫
      F.addMap hP (𝟙 A) (α_ U V W).hom =
        F.convolve hP (F.add hP A U) V W ≫ F.convolve hP A U (V ⊗ W) := by
  refine add_ext (by simp) ?_
  have h := F.convolve_natural hP (F.added hP A U) (𝟙 V) (𝟙 W)
  rw [id_tensorHom_id] at h
  simp only [Category.assoc, addMap_added, convolve_added_assoc, convolve_added, ← reassoc_of% h,
    ← F.mulAdded_assoc hP]
  simp only [addMap_comp_assoc, convolve_added, Category.comp_id]

end OneLabelFunctor

end SatakeTheory
