import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.GradedAgreement
import Canon.Lemmas.SatakeTheory.CrystalMaps.FieldSums

/-!
# Maps given on the maps from one shift of a generator

Let `O` be a compact generator of a triangulated category, with a field as endomorphisms and without
maps between different shifts of `O`.  Let `Q` be a faithful functor that keeps coproducts.  If a
map `Q d ⟶ Q d'` carries the images of the maps `O⟦i⟧ ⟶ d` bijectively to those of the maps
`O⟦i⟧ ⟶ d'`, then it becomes invertible under all functors that kill the other shifts of `O`.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_map_desc_of_basis`: the part of an object in one degree.
* `SatakeTheory.CoarseFunctor.isIso_map_of_shifts`: the criterion.
-/

universe w

open CategoryTheory Category Limits Pretriangulated LanglandsTheory CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C] {O : C} {K : Type*} [Field K] {ρ : K →+* End O}
  (hρ : Function.Bijective ρ) (hc : factorsFiniteSums.{w} C O)
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)

include hρ hc hgen hO

/-- **The part of an object in one degree**, given by a basis, for functors that kill the shifts of
the generator in all other degrees. -/
theorem isIso_map_desc_of_basis {A : Type*} [Category* A] (F : C ⥤ A)
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {i : ℤ}
    (hF : ∀ n : ℤ, n ≠ i → IsZero (F.obj (O⟦n⟧))) {V : C} {B : Type w}
    (b : letI := scalarModule ρ i V; Module.Basis B K (O⟦i⟧ ⟶ V)) :
    IsIso (F.map (Sigma.desc fun j : B => letI := scalarModule ρ i V; (b j : O⟦i⟧ ⟶ V))) := by
  classical
  let : ∀ n : ℤ, Module K (O⟦n⟧ ⟶ V) := fun n => scalarModule ρ n V
  suffices h : ∀ f : ∀ n : ℤ, Σ B : Type w, Module.Basis B K (O⟦n⟧ ⟶ V),
      IsIso (F.map (Sigma.desc (f := fun _ : (f i).1 => O⟦i⟧) fun j => (f i).2 j)) by
    have : ∀ n : ℤ, Small.{w} (Module.Free.ChooseBasisIndex K (O⟦n⟧ ⟶ V)) := fun n =>
      small_of_injective (Module.Free.chooseBasis K (O⟦n⟧ ⟶ V)).injective
    have := h (Function.update (fun n => ⟨_, (Module.Free.chooseBasis K (O⟦n⟧ ⟶ V)).reindex
      (equivShrink _)⟩) i ⟨B, b⟩)
    rwa [Function.update_self] at this
  intro f
  obtain ⟨hV⟩ := nonempty_isColimit_of_basis hρ hc hgen hO fun n => (f n).2
  let π := Sigma.desc (f := fun _ : (f i).1 => O⟦i⟧) fun j => (f i).2 j
  let r : V ⟶ ∐ fun _ : (f i).1 => O⟦i⟧ := Cofan.IsColimit.desc hV fun j =>
    if h : j.1 = i then eqToHom (by rw [h]) ≫ Sigma.ι (fun _ : (f i).1 => O⟦i⟧) (h ▸ j.2) else 0
  have hr (j : (f i).1) : (f i).2 j ≫ r = Sigma.ι (fun _ : (f i).1 => O⟦i⟧) j :=
    (Cofan.IsColimit.fac hV _ ⟨i, j⟩).trans (by simp)
  have h₁ : π ≫ r = 𝟙 _ := Sigma.hom_ext _ _ fun j => by
    rw [Sigma.ι_desc_assoc, hr, comp_id]
  have h₂ : IsIso (F.map (r ≫ π)) := isIso_map_of_agrees hV (a := 𝟙 V) fun ⟨n, j⟩ => by
    by_cases h : n = i
    · subst h
      right
      rw [comp_id, ← assoc]
      exact (congrArg (· ≫ π) (hr j)).trans (Sigma.ι_desc _ _)
    · exact Or.inl (hF n h)
  rw [F.map_comp] at h₂
  have h₃ : F.map π ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, h₁, F.map_id]
  have : IsSplitEpi (F.map r) := ⟨⟨F.map π, h₃⟩⟩
  have : Mono (F.map r) := mono_of_mono _ (F.map π)
  have := isIso_of_mono_of_isSplitEpi (F.map r)
  exact IsIso.of_isIso_fac_right h₃

/-- **Maps given on the maps from one shift of the generator** become invertible under functors that
kill all other shifts. -/
theorem isIso_map_of_shifts {T A : Type*} [Category* T] [Preadditive T] [Category* A] {Q : C ⥤ T}
    [Q.Faithful] [Q.Additive] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q] {H : T ⥤ A}
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {i : ℤ}
    (hH : ∀ n : ℤ, n ≠ i → IsZero (H.obj (Q.obj (O⟦n⟧)))) {d d' : C} {φ : Q.obj d ⟶ Q.obj d'}
    (e : (O⟦i⟧ ⟶ d) ≃ (O⟦i⟧ ⟶ d')) (he : ∀ s, Q.map s ≫ φ = Q.map (e s)) : IsIso (H.map φ) := by
  let := scalarModule ρ i d
  let := scalarModule ρ i d'
  let l : (O⟦i⟧ ⟶ d) ≃ₗ[K] (O⟦i⟧ ⟶ d') :=
    { e with
      map_add' := fun s t => Q.map_injective <| by
        simp [← he, Preadditive.add_comp]
      map_smul' := fun a s => Q.map_injective <| by
        change Q.map (e ((shiftScalar ρ i a : O⟦i⟧ ⟶ O⟦i⟧) ≫ s)) =
          Q.map ((shiftScalar ρ i a : O⟦i⟧ ⟶ O⟦i⟧) ≫ e s)
        rw [← he, Q.map_comp, Q.map_comp, assoc, he] }
  have : Small.{w} (Module.Free.ChooseBasisIndex K (O⟦i⟧ ⟶ d)) :=
    small_of_injective (Module.Free.chooseBasis K (O⟦i⟧ ⟶ d)).injective
  let b := (Module.Free.chooseBasis K (O⟦i⟧ ⟶ d)).reindex (equivShrink.{w} _)
  have h₁ := isIso_map_desc_of_basis hρ hc hgen hO (Q ⋙ H) hH b
  have h₂ := isIso_map_desc_of_basis hρ hc hgen hO (Q ⋙ H) hH (b.map l)
  have h : Q.map (Sigma.desc fun j => b j) ≫ φ = Q.map (Sigma.desc fun j => b.map l j) :=
    Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit Q _ _
      (coproductIsCoproduct fun _ => O⟦i⟧)) _ _ fun j => by
        simp only [Cofan.inj, Cofan.mk_ι_app]
        rw [← assoc, ← Q.map_comp, ← Q.map_comp, Sigma.ι_desc, Sigma.ι_desc, he]
        rfl
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h₁ h₂
    ((H.map_comp _ _).symm.trans (congrArg H.map h))

end SatakeTheory.CoarseFunctor

end
