import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedPairs
import Canon.Lemmas.SatakeTheory.Unique.Lines.LineFactors
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique
import Canon.Lemmas.SatakeTheory.Unique.Values.JoinedMaps

/-!
# Full faithfulness after a localisation

Let the objects over one step be restricted to a smaller space, such that the action of a base
object extends the restrictions of values back to the whole.  A monoidal functor to these objects is
fully faithful after the restriction as soon as it is so on the maps to the unit.

## Main results

* `SatakeTheory.OneLabelFunctor.exists_joinAdded_of_isConvolution`: convolutions as joins.
* `SatakeTheory.OneLabelFunctor.bijective_map_of_unit`: full faithfulness after a localisation.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P)

/-- **A convolution with a value** is the join of the value as an added step. -/
theorem exists_joinAdded_of_isConvolution {z L : 𝒳} {W : C}
    (h : IsConvolution P z (F.toFunctor.obj W) L) :
    ∃ m : F.add hP z W ⟶ L, P.IsStronglyCocartesian joinAdded m := by
  have hz : P.obj z = steps 1 := h.obj_eq 0
  have h' : IsProduct P (fun _ : Fin 2 => true) true ![z, F.toFunctor.obj W] L := by
    rwa [show (fun _ : Fin 2 => true) = ![true, true] by decide]
  obtain ⟨hu, T, π, φ, hπ, hφ⟩ := h'
  rw [← convolveSteps_one] at hφ
  have hb := F.isStronglyCocartesian_base hP (V := W) hz
  have ha := F.isStronglyCocartesian_added hP (V := W) hz
  have e₀ : pairAdded.{w} ≫ positionMap (steps 2) (0 : Fin 2) = forgetStep (steps 1) :=
    firstSteps_eq ▸ pairAdded_firstSteps
  have e₁ : pairAdded.{w} ≫ positionMap (steps 2) (1 : Fin 2) = addedStep (steps 1) :=
    lastSteps_eq ▸ pairAdded_lastSteps
  have hT : P.obj T = steps 2 := IsHomLift.domain_eq P (convolveSteps 1) φ
  let ψ : ∀ b : Fin 2, F.add hP z W ⟶ (![z, F.toFunctor.obj W] : Fin 2 → 𝒳) b :=
    Fin.cons (F.base hP z W) (Fin.cons (F.added hP z W) finZeroElim)
  have hψ : ∀ b : Fin 2, P.IsStronglyCocartesian (pairAdded ≫ positionMap (steps 2) b) (ψ b) :=
    Fin.forall_fin_two.2 ⟨e₀ ▸ hb, e₁ ▸ ha⟩
  obtain ⟨k, ⟨hk, e⟩, -⟩ := hP.hasMembers pairAdded
    (IsHomLift.domain_eq P (forgetStep (steps 1)) (F.base hP z W)) hT π hπ ψ
      fun b => (hψ b).toIsHomLift
  have hk' : P.IsStronglyCocartesian pairAdded k :=
    hP.isStronglyCocartesian_of_members hπ hk fun b => (e b).symm ▸ hψ b
  exact ⟨k ≫ φ, isStronglyCocartesian_comp hk' hφ pairAdded_convolveSteps.symm⟩

variable {F hP} {𝒰 : Type*} [Category* 𝒰] {R : P.Fiber (steps 1) ⥤ 𝒰} {Λ : Type*} [CommMonoid Λ]
  {a : Λ → 𝒳} {α : Λ}

/-- **Full faithfulness after a localisation** is full faithfulness on the maps to the unit. -/
theorem bijective_map_of_unit [LeftRigidCategory C] (hF : F.KeepsUnits hP)
    (hend : ∀ {W : C} (g : W ⟶ W) [Mono g], IsIso g) (hone : IsBaseUnit P (a 1))
    (hmul : ∀ c d, IsBaseProduct P (a c) (a d) (a (c * d)))
    (hR : ∀ W : C, ∃ (L : P.Fiber (steps 1)) (u : F.toFiber.obj W ⟶ L), IsIso (R.map u) ∧
      IsAction P (a α) (F.toFunctor.obj W) L.1 ∧
        ∀ V : C, Function.Bijective fun f : F.toFiber.obj V ⟶ L => R.map f)
    (hunit : ∀ V : C, Function.Bijective fun f : V ⟶ 𝟙_ C => R.map (F.toFiber.map f)) (V W : C) :
    Function.Bijective fun f : V ⟶ W => R.map (F.toFiber.map f) := by
  choose L u hu hL hLb using hR
  have hmap : ∀ {V W : C} {g g' : V ⟶ W}, F.toFiber.map g ≫ u W = F.toFiber.map g' ≫ u W →
      R.map (F.toFiber.map g) = R.map (F.toFiber.map g') := fun {V W g g'} h => by
    have := hu W
    rw [← cancel_mono (R.map (u W)), ← R.map_comp, h, R.map_comp]
  have H : ∀ {V : C} (f : F.toFunctor.obj V ⟶ (L (𝟙_ C)).1), P.IsHomLift (𝟙 (steps 1)) f →
      ∃! g : V ⟶ 𝟙_ C, F.toFunctor.map g ≫ (u (𝟙_ C)).1 = f := fun {V} f hf => by
    have := hu (𝟙_ C)
    obtain ⟨g, hg⟩ := (hunit V).2 (R.map ⟨f, hf⟩ ≫ inv (R.map (u (𝟙_ C))))
    refine ⟨g, congrArg Subtype.val ((hLb (𝟙_ C) V).1 (a₁ := F.toFiber.map g ≫ u (𝟙_ C))
      (a₂ := ⟨f, hf⟩) (by simp [hg])), fun g' h' => (hunit V).1 (Eq.trans ?_ hg.symm)⟩
    rw [IsIso.eq_comp_inv, ← R.map_comp]
    exact congrArg R.map (Subtype.ext h')
  -- joins of values after the localisation of the unit
  have hs : ∀ W : C, ∃ s : F.toFiber.obj W ⟶ L W, ∀ {V : C} (f : F.toFiber.obj V ⟶ L W),
      ∃! g : V ⟶ W, F.toFiber.map g ≫ s = f := fun W => by
    obtain ⟨m, hm⟩ := F.exists_joinAdded_of_isConvolution hP ((isConvolution_iff hP (hL (𝟙_ C))
      (hone.isAction hP (F.obj_eq W)) (hmul α 1) ((F.isConvolution _ W).of_iso
        (F.toFunctor.mapIso (λ_ W)) (F.isHomLift_map _))).2 ((mul_one α).symm ▸ hL W))
    obtain ⟨s, hs, h⟩ := F.exists_joinedMap (u (𝟙_ C)).2 hm
    refine ⟨⟨s, hs⟩, fun f => ?_⟩
    obtain ⟨g, hg, hgu⟩ := existsUnique_map_comp_joinedMap F (W' := ᘁW) h hF (L _).2 hm hs (u _).2
      H f.2
    exact ⟨g, Subtype.ext hg, fun g' h' => hgu g' (congrArg Subtype.val h')⟩
  choose s hs using hs
  have hf : ∀ {V W : C} {g g' : V ⟶ W}, R.map (F.toFiber.map g) = R.map (F.toFiber.map g') →
      g = g' := fun {V W g g'} h => (hs W (F.toFiber.map g' ≫ s W)).unique
    ((hLb W V).1 (by simp only [R.map_comp, h])) rfl
  obtain ⟨g, hg, -⟩ := hs W (u W)
  have : Mono g := ⟨fun {V} i i' h => hf (hmap (by
    rw [← hg, ← F.toFiber.map_comp_assoc, h, F.toFiber.map_comp_assoc]))⟩
  have := hend g
  have := hu W
  refine ⟨fun _ _ => hf, fun φ => ?_⟩
  obtain ⟨f, hf⟩ := (hLb W V).2 (φ ≫ R.map (u W))
  obtain ⟨h, rfl, -⟩ := hs W f
  refine ⟨h ≫ inv g, (cancel_mono (R.map (u W))).1 (Eq.trans ?_ hf)⟩
  change R.map (F.toFiber.map (h ≫ inv g)) ≫ R.map (u W) = _
  rw [← R.map_comp, ← hg, ← F.toFiber.map_comp_assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

end SatakeTheory.OneLabelFunctor
