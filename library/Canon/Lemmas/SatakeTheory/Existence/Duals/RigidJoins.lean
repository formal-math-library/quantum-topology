import Canon.Lemmas.SatakeTheory.Existence.Duals.Mates
import Canon.Lemmas.SatakeTheory.Existence.Duals.ValueJoins

/-!
# Rigidity of joins of values from that of joins of units

Let the value at the unit give an object over a colour of Hecke kind back when it is joined after
it, and a join of values also when it is joined before it, and let all values have duals.  If the
maps from joins of units to the objects of a class are determined by a restriction, or extend from
it, then the same holds for the maps from all joins of values.  Here the class is closed under
joining values after its objects, as the class of all joins of values is.  So joins of pairs of
values over two labels are rigid as soon as the maps from joins of units are those over labels
apart.

## Main results

* `SatakeTheory.OneLabelFunctor.IsValueJoin.injOn`, `SatakeTheory.OneLabelFunctor.IsValueJoin.surjOn`:
  maps from joins of values and their restrictions.
* `SatakeTheory.OneLabelFunctor.IsValueJoin.subsingleton`: uniqueness of maps from joins of values.
* `SatakeTheory.OneLabelFunctor.isRigid_of_units`: rigidity over two labels.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P} {p : ℕ}
  {V : Fin p → C} {c d : FactorisationColour.{w}} {hc : c.isHecke = true}

/-- The join of a value after a join of values. -/
theorem IsValueJoin.attach {f : steps p ⟶ single c} {M L : 𝒳} (hM : F.IsValueJoin V f M) {W : C}
    {j : c.Label} {o : Equiv.Perm (Fin 2)} {m : F.add hP M W ⟶ L}
    (hm : P.IsStronglyCocartesian (attachStep hc j o) m) :
    ∃ (V' : Fin (p + 1) → C) (f' : steps (p + 1) ⟶ single c), F.IsValueJoin V' f' L := by
  obtain ⟨T, a, hT, ha⟩ := hM
  obtain ⟨U, hU⟩ := exists_isValueTuple (F := F) hP (Fin.cons W V : Fin (p + 1) → C)
  obtain ⟨t, ht⟩ := hU.exists_select hP (g := Fin.succEmb p) hT
  obtain ⟨π, hπ⟩ := hU.2 0
  obtain ⟨k, θ, hθ, -⟩ := exists_toAdd hP (index_select_ne Fin.succ_ne_zero)
    (isStronglyCocartesian_comp ht ha rfl) hπ
  exact ⟨_, _, U, θ ≫ m, hU, isStronglyCocartesian_comp hθ hm rfl⟩

variable [RightRigidCategory C] (hF : F.KeepsUnits hP) (hF' : F.KeepsUnitsFirst hP)
include hF hF'

/-- **Maps from joins of values are unique**, when maps from joins of units are. -/
theorem IsValueJoin.subsingleton {𝒩 : ObjectProperty 𝒳}
    (h𝒩 : ∀ {M L : 𝒳} {V : C} {j : c.Label} {m : F.add hP M V ⟶ L}, 𝒩 M →
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m → 𝒩 L)
    (H : ∀ {m : ℕ} {f : steps m ⟶ single c} {J : 𝒳}, F.IsValueJoin (fun _ => 𝟙_ C) f J →
      ∀ {M : 𝒳}, 𝒩 M → {f : J ⟶ M | P.IsHomLift (𝟙 (single c)) f}.Subsingleton)
    {f : steps p ⟶ single c} {J M : 𝒳} (hJ : F.IsValueJoin V f J) (hM : 𝒩 M) :
    {f : J ⟶ M | P.IsHomLift (𝟙 (single c)) f}.Subsingleton := by
  refine hJ.induction (hc := hc) hF' (Q := fun J => ∀ {M : 𝒳}, 𝒩 M →
    {f : J ⟶ M | P.IsHomLift (𝟙 (single c)) f}.Subsingleton) H
      (fun {N J V j i} hN hi h {M} hM f hf f' hf' => ?_) hM
  have hMc : P.obj M = single c :=
    have : P.IsHomLift (𝟙 (single c)) f := hf
    IsHomLift.codomain_eq P (𝟙 (single c)) f
  obtain ⟨L, m, hm⟩ := hP.hasImages (attachStep hc j (Equiv.swap 0 1)) (F.add hP M Vᘁ)
    (F.obj_add hP hMc _)
  have hid : Sends (𝟙 (single c)) (0 : Fin 1) j (0 : Fin 1) j := ⟨rfl, rfl⟩
  obtain ⟨a, ⟨ha, hfa⟩, -⟩ := existsUnique_isMate hF hN hi hid hm hf
  obtain ⟨a', ⟨ha', hfa'⟩, -⟩ := existsUnique_isMate hF hN hi hid hm hf'
  obtain rfl := h (h𝒩 hM hm) ha ha'
  exact (existsUnique_isMate_right hF hN hi hid hm hMc ha).unique ⟨hf, hfa⟩ ⟨hf', hfa'⟩

section Joins

variable (hd : d.isHecke = true) {s : single c ⟶ single d} {𝒩 : ObjectProperty 𝒳}
  (h𝒩 : ∀ {M L : 𝒳} {V : C} {j : c.Label} {m : F.add hP M V ⟶ L}, 𝒩 M →
    P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m → 𝒩 L)
  {f : steps p ⟶ single c} {J M M' : 𝒳} (hJ : F.IsValueJoin V f J) {ρ : M ⟶ M'} (hM : 𝒩 M)
  (hρ : P.IsStronglyCocartesian s ρ)
include hd h𝒩 hJ hM hρ

/-- **Maps from joins of values are determined by a restriction**, when maps from joins of units
are. -/
theorem IsValueJoin.injOn (H : ∀ {m : ℕ} {f : steps m ⟶ single c} {J : 𝒳},
      F.IsValueJoin (fun _ => 𝟙_ C) f J → ∀ {M M' : 𝒳} {ρ : M ⟶ M'}, 𝒩 M →
        P.IsStronglyCocartesian s ρ →
          Set.InjOn (fun f : J ⟶ M => f ≫ ρ) {f | P.IsHomLift (𝟙 (single c)) f}) :
    Set.InjOn (fun f : J ⟶ M => f ≫ ρ) {f | P.IsHomLift (𝟙 (single c)) f} := by
  refine hJ.induction (hc := hc) hF' (Q := fun J => ∀ {M M' : 𝒳} {ρ : M ⟶ M'}, 𝒩 M →
    P.IsStronglyCocartesian s ρ → Set.InjOn (fun f : J ⟶ M => f ≫ ρ)
      {f | P.IsHomLift (𝟙 (single c)) f}) H (fun {N J V j i} hN hi h {M M' ρ} hM hρ => ?_) hM hρ
  obtain ⟨L, m, hm⟩ := hP.hasImages (attachStep hc j (Equiv.swap 0 1)) (F.add hP M Vᘁ)
    (F.obj_add hP (IsHomLift.domain_eq P s ρ) _)
  exact injOn_attach hd hF hN hi hm hρ fun hρ' => h (h𝒩 hM hm) hρ'

/-- **Maps from joins of values extend from a restriction**, when maps from joins of units do. -/
theorem IsValueJoin.surjOn (H : ∀ {m : ℕ} {f : steps m ⟶ single c} {J : 𝒳},
      F.IsValueJoin (fun _ => 𝟙_ C) f J → ∀ {M M' : 𝒳} {ρ : M ⟶ M'}, 𝒩 M →
        P.IsStronglyCocartesian s ρ → Set.SurjOn (fun f : J ⟶ M => f ≫ ρ)
          {f | P.IsHomLift (𝟙 (single c)) f} {f | P.IsHomLift s f}) :
    Set.SurjOn (fun f : J ⟶ M => f ≫ ρ) {f | P.IsHomLift (𝟙 (single c)) f}
      {f | P.IsHomLift s f} := by
  refine hJ.induction (hc := hc) hF' (Q := fun J => ∀ {M M' : 𝒳} {ρ : M ⟶ M'}, 𝒩 M →
    P.IsStronglyCocartesian s ρ → Set.SurjOn (fun f : J ⟶ M => f ≫ ρ)
      {f | P.IsHomLift (𝟙 (single c)) f} {f | P.IsHomLift s f}) H
        (fun {N J V j i} hN hi h {M M' ρ} hM hρ => ?_) hM hρ
  obtain ⟨L, m, hm⟩ := hP.hasImages (attachStep hc j (Equiv.swap 0 1)) (F.add hP M Vᘁ)
    (F.obj_add hP (IsHomLift.domain_eq P s ρ) _)
  exact surjOn_attach hd hF hN hi hm hρ fun hρ' => h (h𝒩 hM hm) hρ'

end Joins

/-- **Joins of pairs of values are rigid** when maps from joins of units are those over labels
apart. -/
theorem isRigid_of_units (H : ∀ {m : ℕ} {f : steps m ⟶ single twoLabels} {J : 𝒳},
      F.IsValueJoin (fun _ => 𝟙_ C) f J → ∀ {p : ℕ} {V : Fin p → C} {g : steps p ⟶ single twoLabels}
        {M M' : 𝒳} {ρ : M ⟶ M'}, F.IsValueJoin V g M →
          P.IsStronglyCocartesian (separateLabels 1) ρ → Set.BijOn (fun f : J ⟶ M => f ≫ ρ)
            {f | P.IsHomLift (𝟙 (single twoLabels)) f} {f | P.IsHomLift (separateLabels 1) f}) :
    F.IsRigid := by
  intro V W V' W' o o' J K K' a b ρ ha hb hρ g hg
  have key : ∀ {V W J} {o : Equiv.Perm (Fin 2)} {a : F.pair V W ⟶ J},
      P.IsStronglyCocartesian (joinSteps 1 o) a → F.IsValueJoin ![V, W] (joinSteps 1 o) J :=
    fun {V W J o a} ha => ⟨_, a, ⟨obj_pair V W, fun b => match b with
      | 0 => ⟨_, isStronglyCocartesian_fst' V W⟩
      | 1 => ⟨_, isStronglyCocartesian_snd' V W⟩⟩, ha⟩
  let 𝒩 : ObjectProperty 𝒳 := fun M =>
    ∃ (p : ℕ) (V : Fin p → C) (g : steps p ⟶ single twoLabels), F.IsValueJoin V g M
  have h𝒩 : ∀ {M L : 𝒳} {V : C} {j : twoLabels.Label} {m : F.add hP M V ⟶ L}, 𝒩 M →
      P.IsStronglyCocartesian (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) m → 𝒩 L :=
    fun ⟨_, _, _, hM⟩ hm => ⟨_, hM.attach hm⟩
  obtain ⟨f, hf, h⟩ := (key ha).surjOn hF hF' rfl h𝒩 ⟨_, _, _, key hb⟩ hρ
    (fun hJ _ _ _ ⟨_, _, _, hM⟩ hρ => (H hJ hM hρ).surjOn) hg
  exact ⟨f, ⟨hf, h⟩, fun f' hf' => (key ha).injOn hF hF' rfl h𝒩 ⟨_, _, _, key hb⟩ hρ
    (fun hJ _ _ _ ⟨_, _, _, hM⟩ hρ => (H hJ hM hρ).injOn) hf'.1 hf (hf'.2.trans h.symm)⟩

end SatakeTheory.OneLabelFunctor
