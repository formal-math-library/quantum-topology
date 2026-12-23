import Canon.Lemmas.SatakeTheory.Existence.Duals.Mates
import Canon.Lemmas.SatakeTheory.Existence.Duals.ValueJoins
import Canon.Lemmas.SatakeTheory.Existence.PureObjects
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Purity of joins of values

Let a class of objects over one colour of Hecke kind be closed under joining values, as the objects
supported on a diagonal are.  The join of a value after a pure object is pure: by duality its maps
to and from the class are those of the object.  So all joins of values are pure if joins of units
are.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.KeepsPurity`: the hypotheses on the class.
* `SatakeTheory.OneLabelFunctor.KeepsPurity.attach`: the join of a value after a pure object.
* `SatakeTheory.OneLabelFunctor.IsValueJoin.isPure`: joins of values.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] {F : OneLabelFunctor C P} {hP : HasTuples P}
  {c : FactorisationColour.{w}} {hc : c.isHecke = true}

/-- A class of objects over a colour and a relation between them, which are kept when values are
joined after the objects. -/
structure KeepsPurity (F : OneLabelFunctor C P) (hP : HasTuples P) (hc : c.isHecke = true)
    (𝒵 : ObjectProperty (P.Fiber (single c)))
    (R : P.Fiber (single c) → P.Fiber (single c) → Prop) : Prop where
  mem {N J : P.Fiber (single c)} {V : C} {j : c.Label} {i : F.add hP N.1 V ⟶ J.1} :
    P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i → 𝒵 N → 𝒵 J
  rel {N N' J J' : P.Fiber (single c)} {V : C} {j : c.Label} {i : F.add hP N.1 V ⟶ J.1}
    {i' : F.add hP N'.1 V ⟶ J'.1} :
    P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i →
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i' → R N N' → R J J'

variable {𝒵 : ObjectProperty (P.Fiber (single c))}
  {R : P.Fiber (single c) → P.Fiber (single c) → Prop} [RightRigidCategory C] [LeftRigidCategory C]
  (hZ : KeepsPurity F hP hc 𝒵 R) (hF : F.KeepsUnits hP)

include hF hZ

/-- **The join of a value after a pure object is pure.** -/
theorem KeepsPurity.attach {N J : P.Fiber (single c)} {V : C} {j : c.Label}
    {i : F.add hP N.1 V ⟶ J.1} (hi : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i)
    (h : IsPure 𝒵 R N) : IsPure 𝒵 R J := by
  have hid : Sends (𝟙 (single c)) (0 : Fin 1) j (0 : Fin 1) j := ⟨rfl, rfl⟩
  obtain ⟨G, G', γ, τ, hG, hG', hR, hin, hout⟩ := h
  have himg (M : P.Fiber (single c)) (W : C) : ∃ (L : P.Fiber (single c)) (m : F.add hP M.1 W ⟶ L.1),
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m := by
    obtain ⟨L, m, hm⟩ :=
      hP.hasImages (attachStep hc j (Equiv.swap 0 1)) (F.add hP M.1 W) (F.obj_add hP M.2 W)
    exact ⟨⟨L, IsHomLift.codomain_eq P (attachStep hc j (Equiv.swap 0 1)) m⟩, m, hm⟩
  -- the joins of the value after the maps of `N`
  have hfac {M M' A A' : P.Fiber (single c)} (g : M ⟶ M') {a : F.add hP M.1 V ⟶ A.1}
      (ha : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) a)
      {a' : F.add hP M'.1 V ⟶ A'.1}
      (ha' : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) a') :
      ∃ g' : A ⟶ A', F.addMap hP g.1 (𝟙 V) ≫ a' = a ≫ g'.1 := by
    obtain ⟨g', hg', e⟩ := exists_fac (f' := attachStep hc j (Equiv.swap 0 1)) (g := 𝟙 _) ha
      (isHomLift_comp (F.isHomLift_addMap hP g.2 _) ha'.toIsHomLift
        (by rw [mapStep_id, Category.id_comp])) (Category.comp_id _).symm
    exact ⟨⟨g', hg'⟩, e.symm⟩
  obtain ⟨A, a, ha⟩ := himg G V
  obtain ⟨A', a', ha'⟩ := himg G' V
  obtain ⟨γ', eγ⟩ := hfac γ ha hi
  obtain ⟨τ', eτ⟩ := hfac τ hi ha'
  refine ⟨A, A', γ', τ', hZ.mem ha hG, hZ.mem ha' hG', hZ.rel ha ha' hR, fun M hM => ?_,
    fun M hM f => ?_⟩
  · obtain ⟨B, b, hb⟩ := himg M (ᘁV)
    have hB := hin B (hZ.mem hb hM)
    refine ⟨fun g g' e => ?_, fun h => ?_⟩
    · obtain ⟨f, ⟨hf, hfg⟩, -⟩ := existsUnique_isMate_right hF M.2 hb hid ha G.2 g.2
      obtain ⟨f', ⟨hf', hfg'⟩, -⟩ := existsUnique_isMate_right hF M.2 hb hid ha G.2 g'.2
      have hff : (⟨f, hf⟩ : B ⟶ G) = ⟨f', hf'⟩ := hB.1 (Subtype.ext
        ((existsUnique_isMate_right hF M.2 hb hid hi N.2 (g ≫ γ').2).unique
          ⟨((⟨f, hf⟩ : B ⟶ G) ≫ γ).2, hfg.comp eγ⟩
          ⟨((⟨f', hf'⟩ : B ⟶ G) ≫ γ).2, (show g ≫ γ' = g' ≫ γ' from e) ▸ hfg'.comp eγ⟩))
      obtain rfl : f = f' := congrArg Subtype.val hff
      exact Subtype.ext ((existsUnique_isMate hF M.2 hb hid ha hf).unique ⟨g.2, hfg⟩ ⟨g'.2, hfg'⟩)
    · obtain ⟨f, ⟨hf, hfh⟩, -⟩ := existsUnique_isMate_right hF M.2 hb hid hi N.2 h.2
      obtain ⟨f₀, e⟩ := hB.2 ⟨f, hf⟩
      obtain rfl : f₀.1 ≫ γ.1 = f := congrArg Subtype.val e
      obtain ⟨h₀, ⟨hh₀, hfh₀⟩, -⟩ := existsUnique_isMate hF M.2 hb hid ha f₀.2
      exact ⟨⟨h₀, hh₀⟩, Subtype.ext ((existsUnique_isMate hF M.2 hb hid hi hf).unique
        ⟨((⟨h₀, hh₀⟩ : M ⟶ A) ≫ γ').2, hfh₀.comp eγ⟩ ⟨h.2, hfh⟩)⟩
  · obtain ⟨L, m, hm⟩ := himg M (Vᘁ)
    obtain ⟨h, ⟨hh, hfh⟩, -⟩ := existsUnique_isMate hF N.2 hi hid hm f.2
    obtain ⟨h', e⟩ := hout L (hZ.mem hm hM) ⟨h, hh⟩
    obtain rfl : τ.1 ≫ h'.1 = h := congrArg Subtype.val e
    obtain ⟨f', ⟨hf', hfh'⟩, -⟩ := existsUnique_isMate_right hF G'.2 ha' hid hm M.2 h'.2
    exact ⟨⟨f', hf'⟩, Subtype.ext ((existsUnique_isMate_right hF N.2 hi hid hm M.2 hh).unique
      ⟨(τ' ≫ (⟨f', hf'⟩ : A' ⟶ M)).2, hfh'.comp_left hF N.2 τ.2 eτ⟩ ⟨f.2, hfh⟩)⟩

/-- **Joins of values are pure** when joins of units are. -/
theorem IsValueJoin.isPure (hF' : F.KeepsUnitsFirst hP)
    (h₀ : ∀ {m : ℕ} {f : steps m ⟶ single c} {J : P.Fiber (single c)},
      F.IsValueJoin (fun _ => 𝟙_ C) f J.1 → IsPure 𝒵 R J) {p : ℕ} {V : Fin p → C}
    {f : steps p ⟶ single c} {J : P.Fiber (single c)} (hJ : F.IsValueJoin V f J.1) :
    IsPure 𝒵 R J :=
  hJ.induction (hc := hc) hF' (Q := fun J => ∀ h : P.obj J = single c, IsPure 𝒵 R ⟨J, h⟩)
    (fun hJ _ => h₀ hJ) (fun hN hi h _ => hZ.attach hF hi (h hN)) J.2

end SatakeTheory.OneLabelFunctor
