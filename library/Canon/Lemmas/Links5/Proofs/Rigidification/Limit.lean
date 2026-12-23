/-
The limit of a coherent functor over the elements of a functor is the coherent limit of its diagram.
-/
import Canon.Lemmas.Links5.Proofs.Rigidification.Inverse
import Mathlib.CategoryTheory.Elements

/-!
# The limit of a coherent functor is the coherent limit of its diagram

The simplices of the coherent limit of a homotopy coherent diagram are families over sequences of
morphisms. In the proofs, the limit of a coherent functor consists of families over chains of
arrows.

## Main definitions

* `Links5.Rigidification.toLim`: the map from the coherent limit to the limit of the proofs.

## Main results

* `Links5.Rigidification.isIso_toLim`: over the elements of a functor it is an isomorphism.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial CobordismGeneral.CoherentLimits Published5

namespace Links5.Rigidification

universe w w'

variable {P : Type} [SmallCategory P] {W : P ⥤ Type}

/-- A chain of arrows with an element at its first vertex, as a chain of arrows of elements. -/
def liftChain {n : ℕ} (c : ComposableArrows P n) (w : W.obj c.left) :
    ComposableArrows W.Elements n where
  obj i := ⟨c.obj i, W.map (c.map (homOfLE (Fin.zero_le i))) w⟩
  map f := CategoryOfElements.homMk _ _ (c.map f)
    ((W.map_comp_apply _ _ w).symm.trans (congrArg (W.map · w) (c.map_comp _ f).symm))
  map_id i := Subtype.ext (c.map_id i)
  map_comp f g := Subtype.ext (c.map_comp f g)

/-- A chain of arrows of elements is determined by its arrows and its first vertex. -/
theorem liftChain_comp_π {n : ℕ} (c : ComposableArrows W.Elements n) :
    liftChain (c ⋙ CategoryOfElements.π W) c.left.2 = c := by
  let F := CategoryOfElements.π W
  have h (i : Fin (n + 1)) : (liftChain (c ⋙ F) c.left.2).obj i = c.obj i :=
    Sigma.ext rfl (heq_of_eq (c.map (homOfLE (Fin.zero_le i))).2)
  refine CategoryTheory.Functor.ext h fun i j f => F.map_injective ?_
  refine Eq.trans ?_ ((F.map_comp (eqToHom (h i)) _).trans (congrArg₂ (· ≫ ·) (eqToHom_map F (h i))
    ((F.map_comp (c.map f) _).trans (congrArg (F.map (c.map f) ≫ ·) (eqToHom_map F _))))).symm
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {I : Type w} [Category.{w'} I] {D : CoherentFunctor P I} {d : I} {K : SSet.{0}}

/-- A compatible family over the chains of arrows of elements. -/
theorem isCompatible_liftChain {ψ : (D.restrict (CategoryOfElements.π W)).Family d K}
    (h : (D.restrict (CategoryOfElements.π W)).IsCompatible ψ) :
    ElementFamily.IsCompatible (D := D) (W := W) fun n c w => ψ n (liftChain c w) := by
  intro m' m θ c w q x p a
  refine (h m' m θ (liftChain c w) q x p a).trans ?_
  refine congrArg (fun b => (D.act c (θ (Fin.last m')) (Fin.last m) d).app q (p, b)) ?_
  exact eq_of_heq (CoherentFunctor.family_congr _ ψ
    (liftChain_comp_π (θ.monotone.functor ⋙ liftChain c w)).symm q x a)

section Section

variable {Q : Type} [SmallCategory Q] (G : Q ⥤ P) (s : ∀ X : Q, W.obj (G.obj X))
  (hs : ∀ ⦃X Y : Q⦄ (f : X ⟶ Y), W.map (G.map f) (s X) = s Y)

include hs in
/-- Restriction of a compatible family along a functor with elements at its values. -/
theorem isCompatible_restrict {Φ : ElementFamily D d W K} (h : Φ.IsCompatible) :
    (D.restrict G).IsCompatible (d := d) (K := K) fun _ c => Φ (c ⋙ G) (s c.left) := by
  intro m' m θ c q x p u
  exact (h θ (c ⋙ G) (s c.left) x p u).trans (congrArg (fun v =>
    (D.act (c ⋙ G) (θ (Fin.last m')) (Fin.last m) d).app q
      (p, (Φ (θ.monotone.functor ⋙ c ⋙ G) v).app q (x, u)))
        (hs (c.map (homOfLE (Fin.zero_le (θ 0))))))

variable (D d) in
/-- The map from a coherent limit to the limit of the proofs. The value at a chain of arrows is that
at the sequence of these arrows. -/
noncomputable def toLim :
    (diagram D d).coherentLimit.obj (op W) ⟶ (D.restrict G).lim.obj d where
  app _ := ↾fun φ => ⟨fun _ c => ofChainFamily φ.1 (c ⋙ G) (s c.left),
    isCompatible_restrict G s hs (isCompatible_ofChainFamily φ.2)⟩
  naturality _ _ _ := rfl

end Section

variable (W D d) in
/-- **The coherent limit over the elements of `W` is the limit of the proofs** over the category of
elements. -/
theorem isIso_toLim :
    IsIso (toLim D d (CategoryOfElements.π W) Sigma.snd fun _ _ f => f.2) := by
  have (q : SimplexCategoryᵒᵖ) :
      IsIso ((toLim D d (CategoryOfElements.π W) Sigma.snd fun _ _ f => f.2).app q) := by
    rw [isIso_iff_bijective, Function.bijective_iff_has_inverse]
    refine ⟨fun ψ => ⟨ElementFamily.toChainFamily fun n c w => ψ.1 n (liftChain c w),
      (isCompatible_liftChain ψ.2).isCoherent⟩, fun φ => Subtype.ext ?_, fun ψ => Subtype.ext ?_⟩
    · refine Eq.trans ?_ (toChainFamily_ofChainFamily φ.1)
      refine congrArg ElementFamily.toChainFamily ?_
      funext n c w
      exact congrArg (ofChainFamily φ.1 c)
        ((congrArg (W.map · w) (c.map_id 0)).trans (W.map_id_apply _ w))
    · funext n c
      exact (congrArg (fun Φ : ElementFamily D d W _ => Φ (c ⋙ CategoryOfElements.π W) c.left.2)
        (ofChainFamily_toChainFamily fun n c w => ψ.1 n (liftChain c w))).trans
          (eq_of_heq (congr_arg_heq (ψ.1 n) (liftChain_comp_π c)))
  exact NatIso.isIso_of_isIso_app _

/-- The limits over isomorphic categories are isomorphic. -/
theorem isIso_limRestrict {Q : Type} [SmallCategory Q] (D : CoherentFunctor P I) (E : Q ⥤ P)
    (R : P ⥤ Q) (h₁ : R ⋙ E = 𝟭 P) (h₂ : E ⋙ R = 𝟭 Q) : IsIso (D.limRestrict E) := by
  have key {P : Type} [SmallCategory P] (D : CoherentFunctor P I) {F : P ⥤ P} (h : F = 𝟭 P) :
      IsIso (D.limRestrict F) := by
    subst h
    exact inferInstanceAs (IsIso (𝟙 D.lim))
  let g := (D.restrict E).limRestrict R
  have i₁ : IsIso (D.limRestrict E ≫ g) := key D h₁
  have i₂ : IsIso (g ≫ ((D.restrict E).restrict R).limRestrict E) := key (D.restrict E) h₂
  have : Mono g := mono_of_mono g (((D.restrict E).restrict R).limRestrict E)
  have : IsSplitEpi g := .mk' ⟨inv (D.limRestrict E ≫ g) ≫ D.limRestrict E, by simp⟩
  have : IsIso g := isIso_of_mono_of_isSplitEpi g
  exact IsIso.of_isIso_comp_right _ g

end Links5.Rigidification
