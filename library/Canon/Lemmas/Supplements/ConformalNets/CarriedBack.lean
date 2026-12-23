/-
Defects carried back along isomorphisms of the two nets.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Defects carried back along isomorphisms of the nets

A functor on bicoloured intervals from `A'` to `B'` is carried back along isomorphisms `α : A → A'`
and `β : B → B'` of nets to one from `A` to `B`: the algebras and the maps of genuinely bicoloured
intervals stay, white intervals enter through `α` and black ones through `β`. A defect stays a
defect. The isomorphisms of defects over `α` and `β` are those over the two fixed nets to the
functor carried back, and the isomorphisms over fixed nets are those over the identities.

## Main definitions

* `Supplements.carriedBack α β D`: the functor carried back.
* `Supplements.carriedBackIso α β D`: its isomorphism to `D` over `α` and `β`.
* `Supplements.isoOverEquiv α β D D'`: isomorphisms over `α` and `β` are those over fixed nets to
  the functor carried back.
* `Supplements.isoEquivOverId D E`: isomorphisms over fixed nets are those over the identities.

## Main results

* `Supplements.exists_defectIsoOver_iff_exists_iso`: the two kinds of isomorphisms have the same
  components.
* `Supplements.isDefect_carriedBack`: a defect carried back is a defect.
-/

open VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- An oriented homomorphism after a homomorphism of von Neumann algebras is oriented in the same
way. -/
theorem isOrientedHom_comp {M N P : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : N.Elements →ₗ[ℂ] P.Elements} (hφ : IsOrientedHom p φ) (f : NormalStarAlgHom M.alg N.alg) :
    IsOrientedHom (M := M) p (φ.comp f.toStarAlgHom.toAlgHom.toLinearMap) where
  map_one := (congrArg φ (map_one f.toStarAlgHom)).trans hφ.map_one
  map_star x := (congrArg φ (map_star f.toStarAlgHom x)).trans (hφ.map_star _)
  map_mul h x y := (congrArg φ (map_mul f.toStarAlgHom x y)).trans (hφ.map_mul h _ _)
  map_mul_rev h x y := (congrArg φ (map_mul f.toStarAlgHom x y)).trans (hφ.map_mul_rev h _ _)
  normal := IsNormalMap.comp hφ.normal f

variable {A A' B B' : Net}

/-- The functor `D` on bicoloured intervals carried back along isomorphisms `α` and `β` of nets: the
algebras are those of `D`, white intervals enter through `α` and black intervals through `β`. -/
def carriedBack (α : NetIso A A') (β : NetIso B B') (D : BicolouredNet A' B') :
    BicolouredNet A B where
  alg := D.alg
  map := D.map
  white {K _} g := (D.white g).comp (α.hom K).toStarAlgHom.toAlgHom.toLinearMap
  black {K _} g := (D.black g).comp (β.hom K).toStarAlgHom.toAlgHom.toLinearMap
  map_oriented := D.map_oriented
  white_oriented {K _} g := isOrientedHom_comp (D.white_oriented g) (α.hom K)
  black_oriented {K _} g := isOrientedHom_comp (D.black_oriented g) (β.hom K)
  map_injective := D.map_injective
  map_id := D.map_id
  map_comp := D.map_comp
  white_comp g f x := (D.white_comp g f _).trans (congrArg (D.white g) (α.natural f x).symm)
  black_comp g f x := (D.black_comp g f _).trans (congrArg (D.black g) (β.natural f x).symm)
  map_white f g _ := D.map_white f g _
  map_black f g _ := D.map_black f g _

variable (α : NetIso A A') (β : NetIso B B') (D : BicolouredNet A' B')

/-- White intervals enter the functor carried back through the isomorphism of the white nets. -/
theorem carriedBack_white {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
    (x : (A.alg K).Elements) : (carriedBack α β D).white g x = D.white g (α.hom K x) :=
  rfl

/-- Black intervals enter the functor carried back through the isomorphism of the black nets. -/
theorem carriedBack_black {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
    (x : (B.alg K).Elements) : (carriedBack α β D).black g x = D.black g (β.hom K x) :=
  rfl

/-- The functor carried back is isomorphic to the given one over the two isomorphisms of nets, by
the identity on every genuinely bicoloured interval. -/
def carriedBackIso : DefectIsoOver α β (carriedBack α β D) D :=
  ⟨fun I => NormalStarAlgHom.id (D.alg I).alg, fun _ => Function.bijective_id, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Isomorphisms over isomorphisms of the nets are isomorphisms over fixed nets**, to the functor
carried back. -/
def isoOverEquiv (D : BicolouredNet A B) (D' : BicolouredNet A' B') :
    DefectIsoOver α β D D' ≃ BicolouredNet.Iso D (carriedBack α β D') where
  toFun δ := ⟨δ.hom, δ.bijective, δ.natural, δ.natural_white, δ.natural_black⟩
  invFun ε := ⟨ε.hom, ε.bijective, ε.natural, ε.natural_white, ε.natural_black⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An isomorphism over isomorphisms of the nets has the components of the one over fixed nets. -/
theorem isoOverEquiv_hom (D : BicolouredNet A B) (D' : BicolouredNet A' B')
    (δ : DefectIsoOver α β D D') : (isoOverEquiv α β D D' δ).hom = δ.hom :=
  rfl

/-- **Isomorphisms of defects over any isomorphisms `α` and `β` of the two nets are those over the
fixed nets** to the target carried back along `α` and `β`, with the same components. -/
theorem exists_defectIsoOver_iff_exists_iso (D : BicolouredNet A B) (D' : BicolouredNet A' B')
    (f : ∀ I, NormalStarAlgHom (D.alg I).alg (D'.alg I).alg) :
    (∃ δ : DefectIsoOver α β D D', δ.hom = f) ↔
      ∃ ε : BicolouredNet.Iso D (carriedBack α β D'), ε.hom = f :=
  (isoOverEquiv α β D D').exists_congr fun _ => Iff.rfl

/-- **Isomorphisms of defects over two fixed nets are the natural isomorphisms over the identities
of the two nets.** -/
def isoEquivOverId (D E : BicolouredNet A B) :
    BicolouredNet.Iso D E ≃ DefectIsoOver (NetIso.id A) (NetIso.id B) D E where
  toFun δ := ⟨δ.hom, δ.bijective, δ.natural, δ.natural_white, δ.natural_black⟩
  invFun ε := ⟨ε.hom, ε.bijective, ε.natural, ε.natural_white, ε.natural_black⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An isomorphism over two fixed nets has the components of the one over the identities. -/
theorem isoEquivOverId_hom (D E : BicolouredNet A B) (δ : BicolouredNet.Iso D E) :
    (isoEquivOverId D E δ).hom = δ.hom :=
  rfl

variable {D}

/-- **A defect carried back along isomorphisms of the nets is a defect.** -/
theorem isDefect_carriedBack (h : D.IsDefect) : (carriedBack α β D).IsDefect where
  locality_white f g hd x _ := h.locality_white f g hd x _
  locality_black f g hd x _ := h.locality_black f g hd x _
  locality_white_white f g hd _ _ := h.locality_white_white f g hd _ _
  locality_black_black f g hd _ _ := h.locality_black_black f g hd _ _
  locality_white_black f g _ _ := h.locality_white_black f g _ _
  additivity f g hc := h.additivity f g hc
  additivity_white {_ _ L} f g hc := by
    have hr : Set.range (fun y => ((carriedBack α β D).white g y).1) =
        Set.range fun y => (D.white g y).1 :=
      (α.bijective L).2.range_comp fun y => (D.white g y).1
    rw [hr]
    exact h.additivity_white f g hc
  additivity_black {_ _ L} f g hc := by
    have hr : Set.range (fun y => ((carriedBack α β D).black g y).1) =
        Set.range fun y => (D.black g y).1 :=
      (β.bijective L).2.range_comp fun y => (D.black g y).1
    rw [hr]
    exact h.additivity_black f g hc
  vacuumSectorLo I _ h₁ h₂ hp := by
    obtain ⟨S, Φ, hn, hs, ht⟩ := h.vacuumSectorLo I h₁ h₂ hp
    exact ⟨S, Φ.comp (α.hom _).toStarAlgHom, IsNormalMap.comp hn (α.hom _),
      fun x => (congrArg Φ (α.natural _ x)).trans (hs _),
      fun x => (congrArg Φ (α.natural _ x)).trans (ht _)⟩
  vacuumSectorHi I _ h₁ h₂ hp := by
    obtain ⟨S, Φ, hn, hs, ht⟩ := h.vacuumSectorHi I h₁ h₂ hp
    exact ⟨S, Φ.comp (β.hom _).toStarAlgHom, IsNormalMap.comp hn (β.hom _),
      fun x => (congrArg Φ (β.natural _ x)).trans (hs _),
      fun x => (congrArg Φ (β.natural _ x)).trans (ht _)⟩

end Supplements
