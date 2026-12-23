import Canon.Lemmas.PDG.Derived.ConeHomotopy
import Canon.Lemmas.PDG.Derived.QuasiIso
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# The calculus of fractions of quasi-isomorphisms of p-DG modules

The push-out of a quasi-isomorphism `s : X → X'` along `f : X → Y` is the cone of
`(s, -f) : X → X' × Y`. The map of `Y` into it is split with cokernel the cone of `s`, hence a
quasi-isomorphism. So the quasi-isomorphisms admit a left calculus of fractions in the homotopy
category.
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {X : Mod A}

namespace Mod

/-- The projection of the cone of a map into a product to the cone of its first component. -/
def coneFst {X' Y : Mod A} (s : X ⟶ X') (f : X ⟶ Y) : cone (prodLift s f) ⟶ cone s where
  toLinearMap := ((LinearMap.fst A.carrier X'.carrier Y.carrier).prodMap
    (LinearMap.id : (Fin (p - 1) → X.carrier) →ₗ[A.carrier] _))
  map_mem e x hx := ⟨(Submodule.mem_prod.1 hx).1.1, (Submodule.mem_prod.1 hx).2⟩
  map_d x := Prod.ext (congrArg (X'.d x.1.1 + ·) <|
    (map_sum (LinearMap.fst k X'.carrier Y.carrier) (fun l : Fin (p - 1) =>
      (if l.val + 1 = p - 1 then (s.toLinearMap (x.2 l), f.toLinearMap (x.2 l)) else 0 :
        X'.carrier × Y.carrier)) _).trans <| Finset.sum_congr rfl fun l _ => by
      split_ifs <;> rfl) rfl

end Mod

open PDG.Mod

/-- A quasi-isomorphism can be pushed out along any morphism, up to homotopy. -/
theorem exists_isQuasiIso_pushout {X' Y : Mod A} {s : X ⟶ X'} (hs : IsQuasiIso s) (f : X ⟶ Y) :
    ∃ (C : Mod A) (t : Y ⟶ C) (g : X' ⟶ C), IsQuasiIso t ∧ homotopic A (f ≫ t) (s ≫ g) := by
  refine ⟨cone (prodLift s (-f)), prodInr X' Y ≫ coneIncl _, prodInl X' Y ≫ coneIncl _, ?_, ?_⟩
  · refine (isQuasiIso_splitMono_iff (v := coneFst s (-f))
      (r := (LinearMap.snd k X'.carrier Y.carrier).comp
        (LinearMap.fst k (X'.carrier × Y.carrier) (Fin (p - 1) → X.carrier)))
      (σ := (LinearMap.inl k X'.carrier Y.carrier).prodMap LinearMap.id)
      (fun e c hc => (Submodule.mem_prod.1 hc).1.2)
      (fun e x hx => ⟨⟨(Submodule.mem_prod.1 hx).1, zero_mem _⟩, (Submodule.mem_prod.1 hx).2⟩)
      ?_ (fun x => rfl) ?_).2 ((isQuasiIso_iff_cone s).1 hs)
    · intro y
      rfl
    · intro c
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact zero_add _
      · exact add_zero _
      · exact zero_add _
  · refine (IsNullHomotopic.neg (isNullHomotopic_comp_coneIncl (prodLift s (-f)))).congr fun m => ?_
    set L := (coneIncl (prodLift s (-f))).toLinearMap
    have e : -((prodLift s (-f)).toLinearMap m) =
        (prodInr X' Y).toLinearMap (f.toLinearMap m) -
          (prodInl X' Y).toLinearMap (s.toLinearMap m) :=
      Prod.ext (zero_sub _).symm (show -(-f.toLinearMap m) = f.toLinearMap m - 0 by simp)
    exact (map_neg L _).symm.trans ((congrArg L e).trans (map_sub L _ _))

/-- Morphisms that agree after a quasi-isomorphism agree followed by one. -/
theorem exists_isQuasiIso_comp_homotopic {X' Y : Mod A} {s : X ⟶ X'} (hs : IsQuasiIso s)
    {f₁ f₂ : X' ⟶ Y} (h : homotopic A (s ≫ f₁) (s ≫ f₂)) :
    ∃ (C : Mod A) (t : Y ⟶ C), IsQuasiIso t ∧ homotopic A (f₁ ≫ t) (f₂ ≫ t) := by
  obtain ⟨g, hg⟩ := exists_coneIncl_comp_eq s (f₁ - f₂)
    (IsNullHomotopic.congr h fun m => by simp)
  obtain ⟨c, hc, hc'⟩ := (isQuasiIso_iff_cone s).1 hs
  have h0 : IsQuasiIso (0 : cone s ⟶ cone s) :=
    ⟨0, fun _ _ _ => zero_mem _, fun _ => (map_zero (cone s).d).symm,
      (IsNullHomotopic.neg ⟨c, hc, hc'⟩).congr fun _ => (zero_sub _).symm,
      (IsNullHomotopic.neg ⟨c, hc, hc'⟩).congr fun _ => (zero_sub _).symm⟩
  obtain ⟨C, t, g', ht, htg⟩ := exists_isQuasiIso_pushout h0 g
  refine ⟨C, t, ht, ?_⟩
  refine ((IsNullHomotopic.comp_right htg (coneIncl s).toLinearMap (coneIncl s).map_mem
    (coneIncl s).map_d).congr fun m => ?_)
  have := congrArg (fun φ : X' ⟶ Y => φ.toLinearMap m) hg
  simp only [comp_toLinearMap, LinearMap.comp_apply, zero_toLinearMap, LinearMap.zero_apply,
    map_zero, sub_zero, sub_toLinearMap, LinearMap.sub_apply] at this ⊢
  rw [this, map_sub]

instance : (quasiIso A).HasLeftCalculusOfFractions where
  exists_leftFraction := by
    intro X Y φ
    obtain ⟨s, hs, hes⟩ := φ.hs
    obtain ⟨f, hf⟩ := (toHomotopy A).map_surjective φ.f
    obtain ⟨C, t, g, ht, htg⟩ := exists_isQuasiIso_pushout hs f
    refine ⟨.mk ((toHomotopy A).map g) ((toHomotopy A).map t)
      ⟨t, ht, rfl⟩, ?_⟩
    change φ.f ≫ (toHomotopy A).map t = φ.s ≫ (toHomotopy A).map g
    rw [← hes, ← hf]
    exact (((toHomotopy A).map_comp f t).symm.trans
      ((functor_map_eq_iff _ _).2 htg)).trans ((toHomotopy A).map_comp s g)
  ext := by
    intro X' X Y φ₁ φ₂ σ hσ he
    obtain ⟨s, hs, rfl⟩ := hσ
    obtain ⟨f₁, rfl⟩ := (toHomotopy A).map_surjective φ₁
    obtain ⟨f₂, rfl⟩ := (toHomotopy A).map_surjective φ₂
    obtain ⟨C, t, ht, htf⟩ := exists_isQuasiIso_comp_homotopic hs (f₁ := f₁) (f₂ := f₂)
      ((functor_map_eq_iff _ _).1 ((((toHomotopy A).map_comp s f₁).trans he).trans
        ((toHomotopy A).map_comp s f₂).symm))
    exact ⟨_, (toHomotopy A).map t, ⟨t, ht, rfl⟩,
      (((toHomotopy A).map_comp f₁ t).symm.trans
        ((functor_map_eq_iff _ _).2 htf)).trans ((toHomotopy A).map_comp f₂ t)⟩

end PDG
