/-
The comparison of the transposed evaluation of the internal Hom and the transposed
coevaluation of the internal co-Hom of a bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.CohomCompatibility
import Canon.Lemmas.TensorCat.Dual.PairingAdjunction

/-!
# The comparison `m₁ ⊙ᵣ K' ⟶ H' ⊙ₗ m₂` of transposed evaluation and coevaluation

Let `M` be a bimodule category, with a left action of `A` and a right action of `B`, and let
`ih` and `ch` be choices of internal Homs `Hom(m₁, m)` in `A` (`TensorCat.InternalHom`) and of
internal co-Homs `⟨m₂, m⟩` in `B` (`TensorCat.CoHom`). For a left dual `H'` of `Hom(m₁, m)` and
a left dual `K'` of `⟨m₂, m⟩`, the transposed evaluation `m₁ ⟶ H' ⊙ₗ m`
(`TensorCat.pairingEv`), the middle associator and the transposed coevaluation
`m ⊙ᵣ K' ⟶ m₂` (`TensorCat.pairingCoev`) compose to a morphism

`TensorCat.pairingCoassoc ih ch m₁ m m₂ H' K' : m₁ ⊙ᵣ K' ⟶ H' ⊙ₗ m₂`.

On the opposite category of `M`, on which `B` acts on the left and `A` on the right through
left duals, this is the comparison between the two bracketings of the pairings
`(m₂, m) ↦ ⟨m₂, m⟩` and `(m, m₁) ↦ Hom(m₁, m)`. Everything is stated in `M`, for arbitrary
exact pairings; a mate of `f : c ⟶ d` is a morphism `f' : d' ⟶ c'` of the duals with
`c ◁ f' ≫ ε_ c' c = f ▷ d' ≫ ε_ d' d`.

## Main results

* `pairingEv_mate`, `pairingCoev_mate`: the transposed evaluation followed by a mate of a
  morphism into the internal Hom, and a mate of a morphism out of the internal co-Hom
  followed by the transposed coevaluation, are the transposes of these morphisms. From
  them: naturality (`pairingEv_naturality`, `pairingCoev_naturality`) and the compatibility
  of the transposed evaluation with the lineator, the right lineator, the balancing and the
  unit of the internal Hom (`pairingEv_tau`,
  `pairingEv_ihomBalancing`, `pairingEv_unit`) and of the transposed coevaluation with the
  lineator, the left lineator and the balancing of the internal co-Hom (`pairingCoev_sigma`,
  `pairingCoev_leftLineator`, `pairingCoev_balancing`).
* The comparison is natural in its three variables (`pairingCoassoc_naturality`).
* It takes the balancing of the internal co-Hom to the lineator of the internal Hom
  (`pairingCoassoc_tau`) and the lineator of the internal co-Hom to the balancing of the
  internal Hom (`pairingCoassoc_ihomBalancing`).
* It is compatible with the left lineator of the internal co-Hom
  (`pairingCoassoc_leftLineator`) and with the right lineator of the internal Hom
  (`pairingCoassoc_ihomRightLineator`).
* The transposed coevaluation is the comparison for `Hom(m, m)` followed by the mate of the
  unit of the internal Hom (`pairingCoassoc_unit`).

The left lineator `⟨m₂ ⊙ᵣ b', m⟩ ⟶ b ⊗ ⟨m₂, m⟩` and the balancing
`⟨a' ⊙ₗ m₂, m⟩ ⟶ ⟨m₂, a ⊙ₗ m⟩` of the internal co-Hom enter as any morphisms with the stated
effect on coevaluations.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

section Left

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M]

open MonoidalLeftAction Ostrik

/-- The triangle identity of acting by an object `a` and a left dual `a'` of it: the unit at
`a' ⊙ₗ x` followed by the counit at `x` acted on by `a'` is the identity. -/
@[reassoc]
theorem actionLeftUnit_comp_actionLeftCounit (a a' : A) [ExactPairing a' a] (x : M) :
    actionLeftUnit a a' (a' ⊙ₗ x) ≫ a' ⊴ₗ actionLeftCounit a a' x = 𝟙 (a' ⊙ₗ x) :=
  (actionLeftAdjunction M a' a).right_triangle_components x

variable (ih : ∀ m₁ m : M, InternalHom A m₁ m)

/-- The transposed evaluation is the unit `m₁ ⟶ H' ⊙ₗ Hom(m₁, m) ⊙ₗ m₁` followed by the
evaluation acted on by `H'`. -/
theorem pairingEv_eq (m₁ m : M) (H' : A) [ExactPairing H' (ih m₁ m).obj] :
    pairingEv ih m₁ m H' = actionLeftUnit (ih m₁ m).obj H' m₁ ≫ H' ⊴ₗ (ih m₁ m).ev :=
  rfl

/-- The transposed evaluation followed by a mate `f'` of a morphism `f : c ⟶ Hom(m₁, m)` is
the transpose of `f`: the unit `m₁ ⟶ c' ⊙ₗ c ⊙ₗ m₁` followed by the evaluation of `f` acted
on by `c'`. -/
theorem pairingEv_mate {c c' : A} [ExactPairing c' c] (m₁ m : M) (H' : A)
    [ExactPairing H' (ih m₁ m).obj] (f : c ⟶ (ih m₁ m).obj) (f' : H' ⟶ c')
    (hf : c ◁ f' ≫ ε_ c' c = f ▷ H' ≫ ε_ H' (ih m₁ m).obj) :
    pairingEv ih m₁ m H' ≫ f' ⊵ₗ m =
      actionLeftUnit c c' m₁ ≫ c' ⊴ₗ (f ⊵ₗ m₁ ≫ (ih m₁ m).ev) := by
  rw [actionLeftUnit_eq, ← ihomTransposeEquiv_symm_apply, Equiv.eq_symm_apply,
    ihomTransposeEquiv_mate ih f f' hf, ihomTransposeEquiv_pairingEv, Category.comp_id]

/-- The transposed evaluations are natural in the two variables of the internal Hom: a mate
`φ'` of the morphism `Hom(m₁, m) ⟶ Hom(m₁', m')` induced by `g : m ⟶ m'` and `h : m₁' ⟶ m₁`
carries the transposed evaluation of `Hom(m₁', m')` to that of `Hom(m₁, m)`, between `h`
and `g`. -/
theorem pairingEv_naturality {m₁ m₁' m m' : M} (g : m ⟶ m') (h : m₁' ⟶ m₁) (H' G' : A)
    [ExactPairing H' (ih m₁ m).obj] [ExactPairing G' (ih m₁' m').obj] (φ' : G' ⟶ H')
    (hφ : (ih m₁ m).obj ◁ φ' ≫ ε_ H' (ih m₁ m).obj =
      (ihomMap (ih m₁) g ≫ ihomPre ih h m') ▷ G' ≫ ε_ G' (ih m₁' m').obj) :
    pairingEv ih m₁' m' G' ≫ φ' ⊵ₗ m' = h ≫ pairingEv ih m₁ m H' ≫ H' ⊴ₗ g := by
  rw [pairingEv_mate ih m₁' m' G' _ φ' hφ, comp_actionHomLeft, Category.assoc, ihomPre_ev,
    ← action_exchange_assoc, ihomMap_ev, actionHomRight_comp, actionHomRight_comp,
    ← actionLeftUnit_naturality_assoc, pairingEv_eq, Category.assoc]

/-- The transposed evaluations and the lineator of the internal Hom for the left action: a
mate `t'` of the lineator `a ⊗ Hom(m₁, m) ⟶ Hom(m₁, a ⊙ₗ m)` carries the transposed
evaluation of `Hom(m₁, a ⊙ₗ m)` to that of `Hom(m₁, m)` followed by the unit
`m ⟶ a' ⊙ₗ a ⊙ₗ m`. -/
theorem pairingEv_tau (a a' : A) [ExactPairing a' a] (m₁ m : M) (H' G' : A)
    [ExactPairing H' (ih m₁ m).obj] [ExactPairing G' (ih m₁ (a ⊙ₗ m)).obj]
    (t' : G' ⟶ H' ⊗ a')
    (ht : (a ⊗ (ih m₁ m).obj) ◁ t' ≫ ε_ (H' ⊗ a') (a ⊗ (ih m₁ m).obj) =
      tau (ih m₁) a m ▷ G' ≫ ε_ G' (ih m₁ (a ⊙ₗ m)).obj) :
    pairingEv ih m₁ (a ⊙ₗ m) G' ≫ t' ⊵ₗ (a ⊙ₗ m) =
      pairingEv ih m₁ m H' ≫ H' ⊴ₗ actionLeftUnit a a' m ≫ (αₗ H' a' (a ⊙ₗ m)).inv := by
  rw [pairingEv_mate ih m₁ (a ⊙ₗ m) G' (tau (ih m₁) a m) t' ht, tau_ev,
    actionLeftUnit_tensor, pairingEv_eq]
  simp only [Category.assoc]
  rw [← actionHomRight_comp, Iso.inv_hom_id_assoc, tensor_actionHomRight,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc,
    ← actionLeftUnit_naturality, actionHomRight_comp, Category.assoc]

/-- The transposed evaluation of `Hom(m, m)` followed by a mate `u'` of the unit
`𝟙 ⟶ Hom(m, m)` of the internal Hom is the unit constraint of the action. -/
theorem pairingEv_unit (m : M) (H' : A) [ExactPairing H' (ih m m).obj] (u' : H' ⟶ 𝟙_ A)
    (hu : 𝟙_ A ◁ u' ≫ ε_ (𝟙_ A) (𝟙_ A) = (ih m m).unit ▷ H' ≫ ε_ H' (ih m m).obj) :
    pairingEv ih m m H' ≫ u' ⊵ₗ m = (λₗ m).inv := by
  rw [pairingEv_mate ih m m H' (ih m m).unit u' hu, InternalHom.unit_ev, actionLeftUnit_unit,
    Category.assoc, actionUnitIso_inv_naturality, Iso.hom_inv_id, Category.comp_id]

end Left

section Right

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

open MonoidalRightAction

/-- The triangle identity of acting on the right by an object `b` and a left dual `b'` of
it: the unit at `x` acted on by `b'`, followed by the counit at `x ⊙ᵣ b'`, is the
identity. -/
@[reassoc]
theorem actionRightUnit_comp_actionRightCounit (b b' : B) [ExactPairing b' b] (x : M) :
    actionRightUnit b b' x ⊵ᵣ b' ≫ actionRightCounit b b' (x ⊙ᵣ b') = 𝟙 (x ⊙ᵣ b') :=
  (actionRightAdjunction M b' b).left_triangle_components x

variable (ch : ∀ m₁ m : M, CoHom B m₁ m)

/-- A mate `f'` of a morphism `f : ⟨m₂, m⟩ ⟶ c` followed by the transposed coevaluation is
the transpose of `f`: the coevaluation followed by `f`, acted on by `c'`, followed by the
counit `(m₂ ⊙ᵣ c) ⊙ᵣ c' ⟶ m₂`. -/
theorem pairingCoev_mate {c c' : B} [ExactPairing c' c] (m₂ m : M) (K' : B)
    [ExactPairing K' (ch m₂ m).obj] (f : (ch m₂ m).obj ⟶ c) (f' : c' ⟶ K')
    (hf : (ch m₂ m).obj ◁ f' ≫ ε_ K' (ch m₂ m).obj = f ▷ c' ≫ ε_ c' c) :
    m ⊴ᵣ f' ≫ pairingCoev ch m₂ m K' =
      ((ch m₂ m).coev ≫ m₂ ⊴ᵣ f) ⊵ᵣ c' ≫ actionRightCounit c c' m₂ := by
  rw [← cohomTransposeEquiv_id, ← cohomTransposeEquiv_mate ch f f' hf, Category.id_comp,
    cohomTransposeEquiv_apply]

/-- The transposed coevaluations are natural in the two variables of the internal co-Hom: a
mate `ψ'` of the morphism `⟨m₂, m⟩ ⟶ ⟨m₂', m'⟩` induced by `f : m₂' ⟶ m₂` and `g : m ⟶ m'`
carries the transposed coevaluation of `⟨m₂', m'⟩`, between `g` and `f`, to that of
`⟨m₂, m⟩`. -/
theorem pairingCoev_naturality {m₂ m₂' m m' : M} (f : m₂' ⟶ m₂) (g : m ⟶ m') (K' L' : B)
    [ExactPairing K' (ch m₂ m).obj] [ExactPairing L' (ch m₂' m').obj] (ψ' : L' ⟶ K')
    (hψ : (ch m₂ m).obj ◁ ψ' ≫ ε_ K' (ch m₂ m).obj =
      CoHom.map ch f g ▷ L' ≫ ε_ L' (ch m₂' m').obj) :
    m ⊴ᵣ ψ' ≫ pairingCoev ch m₂ m K' = g ⊵ᵣ L' ≫ pairingCoev ch m₂' m' L' ≫ f := by
  rw [pairingCoev_mate ch m₂ m K' _ ψ' hψ, CoHom.coev_map, comp_actionHomLeft,
    comp_actionHomLeft, Category.assoc, Category.assoc, actionRightCounit_naturality,
    pairingCoev, Category.assoc]

/-- The transposed coevaluations and the left lineator of the internal co-Hom: for a
morphism `lam : ⟨m₂ ⊙ᵣ b', m⟩ ⟶ b ⊗ ⟨m₂, m⟩` that carries the coevaluation of
`⟨m₂ ⊙ᵣ b', m⟩` to that of `⟨m₂, m⟩` followed by the coevaluation of the exact pairing, a
mate `l'` of `lam` carries the transposed coevaluation of `⟨m₂ ⊙ᵣ b', m⟩` to that of
`⟨m₂, m⟩` acted on by `b'`. -/
theorem pairingCoev_leftLineator (b b' : B) [ExactPairing b' b] (m₂ m : M) (K' L' : B)
    [ExactPairing K' (ch m₂ m).obj] [ExactPairing L' (ch (m₂ ⊙ᵣ b') m).obj]
    (lam : (ch (m₂ ⊙ᵣ b') m).obj ⟶ b ⊗ (ch m₂ m).obj)
    (hlam : (ch (m₂ ⊙ᵣ b') m).coev ≫ (m₂ ⊙ᵣ b') ⊴ᵣ lam =
      (ch m₂ m).coev ≫ actionRightCoev b b' m₂ (ch m₂ m).obj)
    (l' : K' ⊗ b' ⟶ L')
    (hl : (ch (m₂ ⊙ᵣ b') m).obj ◁ l' ≫ ε_ L' (ch (m₂ ⊙ᵣ b') m).obj =
      lam ▷ (K' ⊗ b') ≫ ε_ (K' ⊗ b') (b ⊗ (ch m₂ m).obj)) :
    m ⊴ᵣ l' ≫ pairingCoev ch (m₂ ⊙ᵣ b') m L' =
      (αᵣ m K' b').hom ≫ pairingCoev ch m₂ m K' ⊵ᵣ b' := by
  have key : ((ch m₂ m).coev ≫ actionRightUnit b b' m₂ ⊵ᵣ (ch m₂ m).obj) ⊵ᵣ K' ≫
      actionRightCounit (ch m₂ m).obj K' ((m₂ ⊙ᵣ b') ⊙ᵣ b) =
        pairingCoev ch m₂ m K' ≫ actionRightUnit b b' m₂ := by
    rw [comp_actionHomLeft, Category.assoc, actionRightCounit_naturality, pairingCoev,
      Category.assoc]
  rw [pairingCoev_mate ch (m₂ ⊙ᵣ b') m L' lam l' hl, hlam, actionHomLeft_tensor,
    Category.assoc, Category.assoc, actionRightCounit_tensor, actionRightCoev,
    ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [key, comp_actionHomLeft, Category.assoc, actionRightUnit_comp_actionRightCounit,
    Category.comp_id]

end Right

section Sigma

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
  [MonoidalRightAction B M] (ch : ∀ m₁ m : M, CoHom B m₁ m)

open MonoidalRightAction

/-- The transposed coevaluations and the lineator of the internal co-Hom for the right
action: a mate `s'` of the lineator `⟨m₂, m ⊙ᵣ b⟩ ⟶ ⟨m₂, m⟩ ⊗ b` carries the transposed
coevaluation of `⟨m₂, m ⊙ᵣ b⟩` to the counit `(m ⊙ᵣ b) ⊙ᵣ b' ⟶ m` followed by that of
`⟨m₂, m⟩`. -/
theorem pairingCoev_sigma (b b' : B) [ExactPairing b' b] (m₂ m : M) (K' L' : B)
    [ExactPairing K' (ch m₂ m).obj] [ExactPairing L' (ch m₂ (m ⊙ᵣ b)).obj]
    (s' : b' ⊗ K' ⟶ L')
    (hs : (ch m₂ (m ⊙ᵣ b)).obj ◁ s' ≫ ε_ L' (ch m₂ (m ⊙ᵣ b)).obj =
      CoHom.sigma ch m₂ m b ▷ (b' ⊗ K') ≫ ε_ (b' ⊗ K') ((ch m₂ m).obj ⊗ b)) :
    (m ⊙ᵣ b) ⊴ᵣ s' ≫ pairingCoev ch m₂ (m ⊙ᵣ b) L' =
      (αᵣ (m ⊙ᵣ b) b' K').hom ≫ actionRightCounit b b' m ⊵ᵣ K' ≫
        pairingCoev ch m₂ m K' := by
  rw [pairingCoev_mate ch m₂ (m ⊙ᵣ b) L' (CoHom.sigma ch m₂ m b) s' hs, CoHom.coev_sigma,
    actionHomLeft_tensor, Category.assoc, Category.assoc, actionRightCounit_tensor,
    ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, actionRightCounit_naturality, comp_actionHomLeft,
    Category.assoc, pairingCoev]

end Sigma

section Bimodule

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M]

open BimoduleCategory Ostrik

/-- The middle associator is natural in the object acting on the left. -/
@[reassoc]
private theorem middleAssocIso_hom_left {a a' : A} (f : a ⟶ a') (m : M)
    (b : B) :
    (f ⊵ₗ m) ⊵ᵣ b ≫ (middleAssocIso a' m b).hom = (middleAssocIso a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b) := by
  have h := middleAssocIso_hom_naturality f (𝟙 m) (𝟙 b)
  simpa using h

/-- The middle associator is natural in the object acted on. -/
@[reassoc]
private theorem middleAssocIso_hom_middle (a : A) {m m' : M} (g : m ⟶ m')
    (b : B) :
    (a ⊴ₗ g) ⊵ᵣ b ≫ (middleAssocIso a m' b).hom = (middleAssocIso a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b) := by
  have h := middleAssocIso_hom_naturality (𝟙 a) g (𝟙 b)
  simpa using h

/-- The middle associator is natural in the object acting on the right. -/
@[reassoc]
private theorem middleAssocIso_hom_right (a : A) (m : M)
    {b b' : B} (h : b ⟶ b') :
    (a ⊙ₗ m) ⊴ᵣ h ≫ (middleAssocIso a m b').hom = (middleAssocIso a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h) := by
  have h' := middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) h
  simpa using h'

variable (ih : ∀ m₁ m : M, InternalHom A m₁ m) (ch : ∀ m₁ m : M, CoHom B m₁ m)

/-- The transposed evaluations and the balancing of the internal Hom: a mate `β'` of the
balancing `Hom(m₁, m ⊙ᵣ b) ⟶ Hom(m₁ ⊙ᵣ b', m)` carries the transposed evaluation of
`Hom(m₁ ⊙ᵣ b', m)` to that of `Hom(m₁, m ⊙ᵣ b)` acted on by `b'`, followed by the counit
`(m ⊙ᵣ b) ⊙ᵣ b' ⟶ m`. -/
theorem pairingEv_ihomBalancing (b b' : B) [ExactPairing b' b] (m₁ m : M) (H' G' : A)
    [ExactPairing H' (ih m₁ (m ⊙ᵣ b)).obj] [ExactPairing G' (ih (m₁ ⊙ᵣ b') m).obj]
    (β' : G' ⟶ H')
    (hβ : (ih m₁ (m ⊙ᵣ b)).obj ◁ β' ≫ ε_ H' (ih m₁ (m ⊙ᵣ b)).obj =
      ihomBalancing ih b b' m₁ m ▷ G' ≫ ε_ G' (ih (m₁ ⊙ᵣ b') m).obj) :
    pairingEv ih (m₁ ⊙ᵣ b') m G' ≫ β' ⊵ₗ m =
      pairingEv ih m₁ (m ⊙ᵣ b) H' ⊵ᵣ b' ≫ (middleAssocIso H' (m ⊙ᵣ b) b').hom ≫
        H' ⊴ₗ actionRightCounit b b' m := by
  rw [pairingEv_mate ih (m₁ ⊙ᵣ b') m G' (ihomBalancing ih b b' m₁ m) β' hβ,
    ihomBalancing_ev, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.actionHomRight_comp, reassoc_of% actionLeftUnit_actionObj,
    ← middleAssocIso_hom_middle_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ← pairingEv_eq]

/-- The transposed coevaluations and the balancing of the internal co-Hom: for a morphism
`bal : ⟨a' ⊙ₗ m₂, m⟩ ⟶ ⟨m₂, a ⊙ₗ m⟩` that carries the coevaluation of `⟨a' ⊙ₗ m₂, m⟩` to
the unit `m ⟶ a' ⊙ₗ a ⊙ₗ m` followed by the coevaluation of `⟨m₂, a ⊙ₗ m⟩`, a mate `β'` of
`bal` carries the transposed coevaluation of `⟨a' ⊙ₗ m₂, m⟩` to the unit followed by that of
`⟨m₂, a ⊙ₗ m⟩` acted on by `a'`. -/
theorem pairingCoev_balancing (a a' : A) [ExactPairing a' a] (m₂ m : M) (K' L' : B)
    [ExactPairing K' (ch m₂ (a ⊙ₗ m)).obj] [ExactPairing L' (ch (a' ⊙ₗ m₂) m).obj]
    (bal : (ch (a' ⊙ₗ m₂) m).obj ⟶ (ch m₂ (a ⊙ₗ m)).obj)
    (hbal : (ch (a' ⊙ₗ m₂) m).coev ≫ (a' ⊙ₗ m₂) ⊴ᵣ bal =
      actionLeftUnit a a' m ≫ a' ⊴ₗ (ch m₂ (a ⊙ₗ m)).coev ≫
        (middleAssocIso a' m₂ (ch m₂ (a ⊙ₗ m)).obj).inv)
    (β' : K' ⟶ L')
    (hβ : (ch (a' ⊙ₗ m₂) m).obj ◁ β' ≫ ε_ L' (ch (a' ⊙ₗ m₂) m).obj =
      bal ▷ K' ≫ ε_ K' (ch m₂ (a ⊙ₗ m)).obj) :
    m ⊴ᵣ β' ≫ pairingCoev ch (a' ⊙ₗ m₂) m L' =
      actionLeftUnit a a' m ⊵ᵣ K' ≫ (middleAssocIso a' (a ⊙ₗ m) K').hom ≫
        a' ⊴ₗ pairingCoev ch m₂ (a ⊙ₗ m) K' := by
  have h₁ : (middleAssocIso a' m₂ (ch m₂ (a ⊙ₗ m)).obj).inv ⊵ᵣ K' ≫
      actionRightCounit (ch m₂ (a ⊙ₗ m)).obj K' (a' ⊙ₗ m₂) =
        (middleAssocIso a' (m₂ ⊙ᵣ (ch m₂ (a ⊙ₗ m)).obj) K').hom ≫
          a' ⊴ₗ actionRightCounit (ch m₂ (a ⊙ₗ m)).obj K' m₂ := by
    rw [← actionRightCounit_actionObj, Iso.hom_inv_id_assoc]
  rw [pairingCoev_mate ch (a' ⊙ₗ m₂) m L' bal β' hβ, hbal,
    MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, Category.assoc, h₁,
    middleAssocIso_hom_middle_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, pairingCoev]

/-- The comparison `m₁ ⊙ᵣ K' ⟶ H' ⊙ₗ m₂`, for a left dual `H'` of the internal Hom
`Hom(m₁, m)` and a left dual `K'` of the internal co-Hom `⟨m₂, m⟩` of a bimodule category:
the transposed evaluation `m₁ ⟶ H' ⊙ₗ m` acted on by `K'`, the middle associator, and the
transposed coevaluation `m ⊙ᵣ K' ⟶ m₂` acted on by `H'`. -/
def pairingCoassoc (m₁ m m₂ : M) (H' : A) (K' : B) [ExactPairing H' (ih m₁ m).obj]
    [ExactPairing K' (ch m₂ m).obj] : m₁ ⊙ᵣ K' ⟶ H' ⊙ₗ m₂ :=
  pairingEv ih m₁ m H' ⊵ᵣ K' ≫ (middleAssocIso H' m K').hom ≫ H' ⊴ₗ pairingCoev ch m₂ m K'

/-- The comparison is natural in its three variables: for `f : m₂' ⟶ m₂`, `g : m ⟶ m'` and
`h : m₁' ⟶ m₁`, a mate `φ'` of the morphism `Hom(m₁, m) ⟶ Hom(m₁', m')` induced by `g` and
`h` and a mate `ψ'` of the morphism `⟨m₂, m⟩ ⟶ ⟨m₂', m'⟩` induced by `f` and `g` intertwine
the two comparisons. -/
theorem pairingCoassoc_naturality {m₁ m₁' m m' m₂ m₂' : M} (f : m₂' ⟶ m₂) (g : m ⟶ m')
    (h : m₁' ⟶ m₁) (H' G' : A) (K' L' : B) [ExactPairing H' (ih m₁ m).obj]
    [ExactPairing G' (ih m₁' m').obj] [ExactPairing K' (ch m₂ m).obj]
    [ExactPairing L' (ch m₂' m').obj] (φ' : G' ⟶ H')
    (hφ : (ih m₁ m).obj ◁ φ' ≫ ε_ H' (ih m₁ m).obj =
      (ihomMap (ih m₁) g ≫ ihomPre ih h m') ▷ G' ≫ ε_ G' (ih m₁' m').obj)
    (ψ' : L' ⟶ K')
    (hψ : (ch m₂ m).obj ◁ ψ' ≫ ε_ K' (ch m₂ m).obj =
      CoHom.map ch f g ▷ L' ≫ ε_ L' (ch m₂' m').obj) :
    h ⊵ᵣ L' ≫ m₁ ⊴ᵣ ψ' ≫ pairingCoassoc ih ch m₁ m m₂ H' K' =
      pairingCoassoc ih ch m₁' m' m₂' G' L' ≫ φ' ⊵ₗ m₂' ≫ H' ⊴ₗ f := by
  have e₁ := pairingEv_naturality ih g h H' G' φ' hφ
  have e₂ := pairingCoev_naturality ch f g K' L' ψ' hψ
  unfold pairingCoassoc
  simp only [Category.assoc]
  rw [MonoidalRightAction.action_exchange_assoc,
    middleAssocIso_hom_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, e₂,
    MonoidalLeftAction.action_exchange_assoc,
    ← middleAssocIso_hom_left_assoc]
  conv_rhs => rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e₁]
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc]
  rw [middleAssocIso_hom_middle_assoc]

/-- The comparison takes the balancing of the internal co-Hom to the lineator of the internal
Hom for the left action: for a morphism `bal : ⟨a' ⊙ₗ m₂, m⟩ ⟶ ⟨m₂, a ⊙ₗ m⟩` with the stated
effect on coevaluations, a mate `β'` of `bal` and a mate `t'` of the lineator
`a ⊗ Hom(m₁, m) ⟶ Hom(m₁, a ⊙ₗ m)` intertwine the two comparisons, up to the associator of
the left action. -/
theorem pairingCoassoc_tau (a a' : A) [ExactPairing a' a] (m₁ m m₂ : M) (H' G' : A)
    (K' L' : B) [ExactPairing H' (ih m₁ m).obj] [ExactPairing G' (ih m₁ (a ⊙ₗ m)).obj]
    [ExactPairing K' (ch m₂ (a ⊙ₗ m)).obj] [ExactPairing L' (ch (a' ⊙ₗ m₂) m).obj]
    (bal : (ch (a' ⊙ₗ m₂) m).obj ⟶ (ch m₂ (a ⊙ₗ m)).obj)
    (hbal : (ch (a' ⊙ₗ m₂) m).coev ≫ (a' ⊙ₗ m₂) ⊴ᵣ bal =
      actionLeftUnit a a' m ≫ a' ⊴ₗ (ch m₂ (a ⊙ₗ m)).coev ≫
        (middleAssocIso a' m₂ (ch m₂ (a ⊙ₗ m)).obj).inv)
    (β' : K' ⟶ L')
    (hβ : (ch (a' ⊙ₗ m₂) m).obj ◁ β' ≫ ε_ L' (ch (a' ⊙ₗ m₂) m).obj =
      bal ▷ K' ≫ ε_ K' (ch m₂ (a ⊙ₗ m)).obj)
    (t' : G' ⟶ H' ⊗ a')
    (ht : (a ⊗ (ih m₁ m).obj) ◁ t' ≫ ε_ (H' ⊗ a') (a ⊗ (ih m₁ m).obj) =
      tau (ih m₁) a m ▷ G' ≫ ε_ G' (ih m₁ (a ⊙ₗ m)).obj) :
    m₁ ⊴ᵣ β' ≫ pairingCoassoc ih ch m₁ m (a' ⊙ₗ m₂) H' L' =
      pairingCoassoc ih ch m₁ (a ⊙ₗ m) m₂ G' K' ≫ t' ⊵ₗ m₂ ≫ (αₗ H' a' m₂).hom := by
  have e₁ := pairingEv_tau ih a a' m₁ m H' G' t' ht
  have e₂ := pairingCoev_balancing ch a a' m₂ m K' L' bal hbal β' hβ
  have hp : (αₗ H' a' (a ⊙ₗ m)).inv ⊵ᵣ K' ≫ (middleAssocIso (H' ⊗ a') (a ⊙ₗ m) K').hom ≫
      (αₗ H' a' ((a ⊙ₗ m) ⊙ᵣ K')).hom =
        (middleAssocIso H' (a' ⊙ₗ a ⊙ₗ m) K').hom ≫
          H' ⊴ₗ (middleAssocIso a' (a ⊙ₗ m) K').hom := by
    rw [← pentagon_left, ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  unfold pairingCoassoc
  simp only [Category.assoc]
  rw [MonoidalRightAction.action_exchange_assoc,
    middleAssocIso_hom_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, e₂,
    MonoidalLeftAction.action_exchange_assoc,
    ← middleAssocIso_hom_left_assoc]
  conv_rhs => rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e₁]
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hp, middleAssocIso_hom_middle_assoc]

/-- The comparison takes the lineator of the internal co-Hom for the right action to the
balancing of the internal Hom: a mate `s'` of the lineator `⟨m₂, m ⊙ᵣ b⟩ ⟶ ⟨m₂, m⟩ ⊗ b` and
a mate `β'` of the balancing `Hom(m₁, m ⊙ᵣ b) ⟶ Hom(m₁ ⊙ᵣ b', m)` intertwine the two
comparisons, up to the associator of the right action. -/
theorem pairingCoassoc_ihomBalancing (b b' : B) [ExactPairing b' b] (m₁ m m₂ : M) (H' G' : A)
    (K' L' : B) [ExactPairing H' (ih m₁ (m ⊙ᵣ b)).obj] [ExactPairing G' (ih (m₁ ⊙ᵣ b') m).obj]
    [ExactPairing K' (ch m₂ m).obj] [ExactPairing L' (ch m₂ (m ⊙ᵣ b)).obj]
    (s' : b' ⊗ K' ⟶ L')
    (hs : (ch m₂ (m ⊙ᵣ b)).obj ◁ s' ≫ ε_ L' (ch m₂ (m ⊙ᵣ b)).obj =
      CoHom.sigma ch m₂ m b ▷ (b' ⊗ K') ≫ ε_ (b' ⊗ K') ((ch m₂ m).obj ⊗ b))
    (β' : G' ⟶ H')
    (hβ : (ih m₁ (m ⊙ᵣ b)).obj ◁ β' ≫ ε_ H' (ih m₁ (m ⊙ᵣ b)).obj =
      ihomBalancing ih b b' m₁ m ▷ G' ≫ ε_ G' (ih (m₁ ⊙ᵣ b') m).obj) :
    (αᵣ m₁ b' K').inv ≫ m₁ ⊴ᵣ s' ≫ pairingCoassoc ih ch m₁ (m ⊙ᵣ b) m₂ H' L' =
      pairingCoassoc ih ch (m₁ ⊙ᵣ b') m m₂ G' K' ≫ β' ⊵ₗ m₂ := by
  have e₁ := pairingEv_ihomBalancing ih b b' m₁ m H' G' β' hβ
  have e₂ := pairingCoev_sigma ch b b' m₂ m K' L' s' hs
  have hp := pentagon_right H' (m ⊙ᵣ b) b' K'
  unfold pairingCoassoc
  simp only [Category.assoc]
  rw [MonoidalRightAction.action_exchange_assoc,
    middleAssocIso_hom_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, e₂,
    MonoidalLeftAction.action_exchange,
    ← middleAssocIso_hom_left_assoc]
  conv_rhs => rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e₁]
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hp, Iso.inv_hom_id_assoc,
    middleAssocIso_hom_middle_assoc]

/-- The comparison takes the left lineator of the internal co-Hom to the middle associator:
for a morphism `lam : ⟨m₂ ⊙ᵣ b', m⟩ ⟶ b ⊗ ⟨m₂, m⟩` with the stated effect on coevaluations,
a mate `l'` of `lam` carries the comparison for `m₂ ⊙ᵣ b'` to the comparison for `m₂` acted
on by `b'`, up to the associator of the right action and the middle associator. -/
theorem pairingCoassoc_leftLineator (b b' : B) [ExactPairing b' b] (m₁ m m₂ : M) (H' : A)
    (K' L' : B) [ExactPairing H' (ih m₁ m).obj] [ExactPairing K' (ch m₂ m).obj]
    [ExactPairing L' (ch (m₂ ⊙ᵣ b') m).obj]
    (lam : (ch (m₂ ⊙ᵣ b') m).obj ⟶ b ⊗ (ch m₂ m).obj)
    (hlam : (ch (m₂ ⊙ᵣ b') m).coev ≫ (m₂ ⊙ᵣ b') ⊴ᵣ lam =
      (ch m₂ m).coev ≫ actionRightCoev b b' m₂ (ch m₂ m).obj)
    (l' : K' ⊗ b' ⟶ L')
    (hl : (ch (m₂ ⊙ᵣ b') m).obj ◁ l' ≫ ε_ L' (ch (m₂ ⊙ᵣ b') m).obj =
      lam ▷ (K' ⊗ b') ≫ ε_ (K' ⊗ b') (b ⊗ (ch m₂ m).obj)) :
    (αᵣ m₁ K' b').inv ≫ m₁ ⊴ᵣ l' ≫ pairingCoassoc ih ch m₁ m (m₂ ⊙ᵣ b') H' L' =
      pairingCoassoc ih ch m₁ m m₂ H' K' ⊵ᵣ b' ≫ (middleAssocIso H' m₂ b').hom := by
  have e₂ := pairingCoev_leftLineator ch b b' m₂ m K' L' lam hlam l' hl
  have hp := pentagon_right H' m K' b'
  unfold pairingCoassoc
  rw [MonoidalRightAction.action_exchange_assoc,
    middleAssocIso_hom_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, e₂]
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hp, Iso.inv_hom_id_assoc,
    middleAssocIso_hom_middle]

/-- The comparison for `m₁`, acted on by `a'`, in terms of the transposed evaluation of
`Hom(m₁, m)` acted on by `a'` and the transposed coevaluation acted on by `a' ⊗ H'`. -/
private theorem actionHomRight_pairingCoassoc (a' : A) (m₁ m m₂ : M) (H' : A) (K' : B)
    [ExactPairing H' (ih m₁ m).obj] [ExactPairing K' (ch m₂ m).obj] :
    (middleAssocIso a' m₁ K').inv ≫ (a' ⊴ₗ pairingEv ih m₁ m H' ≫ (αₗ a' H' m).inv) ⊵ᵣ K' ≫
        (middleAssocIso (a' ⊗ H') m K').hom ≫ (a' ⊗ H') ⊴ₗ pairingCoev ch m₂ m K' =
      a' ⊴ₗ pairingCoassoc ih ch m₁ m m₂ H' K' ≫ (αₗ a' H' m₂).inv := by
  have hp : (middleAssocIso a' (H' ⊙ₗ m) K').inv ≫ (αₗ a' H' m).inv ⊵ᵣ K' ≫
      (middleAssocIso (a' ⊗ H') m K').hom =
        a' ⊴ₗ (middleAssocIso H' m K').hom ≫ (αₗ a' H' (m ⊙ᵣ K')).inv := by
    rw [Iso.inv_comp_eq, ← cancel_mono (αₗ a' H' (m ⊙ᵣ K')).hom, Category.assoc,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← pentagon_left,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  unfold pairingCoassoc
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← BimoduleCategory.actionHomRight_middleAssocIso_inv_assoc, reassoc_of% hp,
    MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, Category.assoc]

/-- The comparison and the right lineator of the internal Hom: for an inverse `ρ` of the
right lineator `Hom(m₁, m) ⊗ a ⟶ Hom(a' ⊙ₗ m₁, m)`, a mate `ρ'` of `ρ` carries the comparison
for `m₁` acted on by `a'` to the comparison for `a' ⊙ₗ m₁`, up to the middle associator and
the associator of the left action. -/
theorem pairingCoassoc_ihomRightLineator (a a' : A) [ExactPairing a' a] (m₁ m m₂ : M)
    (H' G' : A) (K' : B) [ExactPairing H' (ih m₁ m).obj]
    [ExactPairing G' (ih (a' ⊙ₗ m₁) m).obj] [ExactPairing K' (ch m₂ m).obj]
    (ρ : (ih (a' ⊙ₗ m₁) m).obj ⟶ (ih m₁ m).obj ⊗ a)
    (hρ : ρ ≫ ihomRightLineator ih a a' m₁ m = 𝟙 _) (ρ' : a' ⊗ H' ⟶ G')
    (hρ' : (ih (a' ⊙ₗ m₁) m).obj ◁ ρ' ≫ ε_ G' (ih (a' ⊙ₗ m₁) m).obj =
      ρ ▷ (a' ⊗ H') ≫ ε_ (a' ⊗ H') ((ih m₁ m).obj ⊗ a)) :
    (middleAssocIso a' m₁ K').inv ≫ pairingCoassoc ih ch (a' ⊙ₗ m₁) m m₂ G' K' =
      a' ⊴ₗ pairingCoassoc ih ch m₁ m m₂ H' K' ≫ (αₗ a' H' m₂).inv ≫ ρ' ⊵ₗ m₂ := by
  have e₁ := pairingEv_ihomRightLineator ih a a' m₁ m H' G' ρ hρ ρ' hρ'
  rw [← reassoc_of% actionHomRight_pairingCoassoc ih ch a' m₁ m m₂ H' K']
  unfold pairingCoassoc
  rw [e₁, MonoidalLeftAction.action_exchange,
    ← middleAssocIso_hom_left_assoc]
  conv_rhs => rw [← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc]

/-- The transposed coevaluation of `⟨m₂, m⟩` is the comparison `m ⊙ᵣ K' ⟶ H' ⊙ₗ m₂` for the
internal Hom `Hom(m, m)`, followed by a mate `u'` of the unit `𝟙 ⟶ Hom(m, m)` of the internal
Hom and the unit constraint of the action. -/
theorem pairingCoassoc_unit (m m₂ : M) (H' : A) (K' : B) [ExactPairing H' (ih m m).obj]
    [ExactPairing K' (ch m₂ m).obj] (u' : H' ⟶ 𝟙_ A)
    (hu : 𝟙_ A ◁ u' ≫ ε_ (𝟙_ A) (𝟙_ A) = (ih m m).unit ▷ H' ≫ ε_ H' (ih m m).obj) :
    pairingCoassoc ih ch m m m₂ H' K' ≫ u' ⊵ₗ m₂ ≫ (λₗ m₂).hom = pairingCoev ch m₂ m K' := by
  have e₁ := pairingEv_unit ih m H' u' hu
  unfold pairingCoassoc
  simp only [Category.assoc]
  rw [MonoidalLeftAction.action_exchange_assoc,
    ← middleAssocIso_hom_left_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, e₁,
    ← MonoidalLeftAction.actionUnitIso_hom_naturality, reassoc_of% triangle_left (C := A) m K',
    ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
    MonoidalRightAction.id_actionHomLeft, Category.id_comp]

end Bimodule

end TensorCat
