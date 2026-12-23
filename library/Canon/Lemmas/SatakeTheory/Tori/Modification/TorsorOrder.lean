import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.SatakeTheory.Tori.Modification.LineOrder

/-!
# The order of a modification of torsors of the multiplicative group at a rational point

Two torsors of the multiplicative group on a curve with one restriction off a rational point have
sections on the disc around the point.  Off the point they differ by a function, which is a unit on
the disc times a power of a local equation, and the exponent is the difference of the degrees.

## Main results

* `SatakeTheory.Tori.exists_coordinate_eq_pow`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Autoduality
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands ClassicalLanglands.ClassifyingStack

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- The values of a multiple of a section of the line at the restriction of a section of the
torsor. -/
theorem lineValue_comp_smul {Y T T' : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor (multiplicativeGroup k) Y} {f : T ⟶ Y} {p : T ⟶ P.tot} (hp : p ≫ P.proj = f)
    (i : T' ⟶ T) {V : Y.left.Opens} (h : ⊤ ≤ f.left ⁻¹ᵁ V) (r : Γ(Y.left, V))
    (l : Γ(P.characterLine, V)) (h' : ⊤ ≤ ((i ≫ p) ≫ P.proj).left ⁻¹ᵁ V) :
    lineValue (i ≫ p) h' (r • l) =
      i.left.appTop (f.left.appLE V ⊤ h r * lineValue p (by rwa [hp]) l) := by
  subst hp
  refine (lineValue_comp i p h (le_refl ⊤) (r • l)).trans ?_
  rw [lineValue_smul, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

variable [IsAlgClosed k] {X S U T T' : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [IsReduced S.left] [Subsingleton S.left] (z : S ⟶ X)
  {j : U ⟶ X ⊗ S} [IsOpenImmersion j.left]
  (hj : Set.range j.left.base = (Set.range (lift z (𝟙 S)).left.base)ᶜ)
  {P Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}
  {N : SchemeTorsor (multiplicativeGroup k) U} (m : MapOver j N P) (m' : MapOver j N Q) {d d' : ℤ}
  (dP : HasFibreDegree P.characterLine d) (dQ : HasFibreDegree Q.characterLine d')
  {f : T ⟶ X ⊗ S} {p : T ⟶ P.tot} (hp : p ≫ P.proj = f) {q : T ⟶ Q.tot} (hq : q ≫ Q.proj = f)
  (i : T' ⟶ T) {n : T' ⟶ N.tot} (hn : n ≫ m.hom = i ≫ p) {g : T' ⟶ multiplicativeGroup k}
  (hg : (lift n g ≫ N.act) ≫ m'.hom = i ≫ q)

include hj dP dQ hp hq hn hg

/-- **Sections on the disc of two torsors differ off the point by a power of a local equation**,
and the exponent is the difference of the degrees. -/
theorem exists_coordinate_eq_pow (t : S.left)
    (hf : ∀ V : (X ⊗ S).left.Opens, (lift z (𝟙 S)).left t ∈ V → ⊤ ≤ f.left ⁻¹ᵁ V) :
    ∃ (V : (X ⊗ S).left.affineOpens) (hV : ⊤ ≤ f.left ⁻¹ᵁ V.1)
      (r : Γ(idealModule (lift z (𝟙 S)).left, V.1)) (α β : Γ(T.left, ⊤)) (a c : ℕ),
        IsGenerator (idealModule (lift z (𝟙 S)).left) r ∧ IsUnit α ∧ IsUnit β ∧ d + c = d' + a ∧
        i.left.appTop (f.left.appLE V.1 ⊤ hV (idealFun (lift z (𝟙 S)).left r) ^ a * α) =
          i.left.appTop (f.left.appLE V.1 ⊤ hV (idealFun (lift z (𝟙 S)).left r) ^ c * β) *
            MultiplicativePoint.coordinate g := by
  obtain ⟨V, l, s, r, a, c, hV, hl, hs, hr, h, hd⟩ := exists_pow_smul_eq_pow_smul z hj
    (isInvertible_characterLine P) (isInvertible_characterLine Q)
    (isGenerator_bundleComparison m) (isGenerator_bundleComparison m') t dP dQ
  replace hV := hf V.1 hV
  refine ⟨V, hV, r, lineValue p (by rwa [hp]) l, lineValue q (by rwa [hq]) s, a, c, hr,
    isUnit_lineValue P hl _ _, isUnit_lineValue Q hs _ _, hd, ?_⟩
  have h₁ : ⊤ ≤ (n ≫ N.proj).left ⁻¹ᵁ j.left ⁻¹ᵁ V.1 := by
    rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, ← comp_mapOver_proj, hn, Category.assoc, hp]
    exact fun x _ => hV trivial
  have h₂ : ⊤ ≤ ((lift n g ≫ N.act) ≫ N.proj).left ⁻¹ᵁ j.left ⁻¹ᵁ V.1 := by
    rwa [act_comp_proj_left]
  have h₃ : ⊤ ≤ ((i ≫ p) ≫ P.proj).left ⁻¹ᵁ V.1 := fun x _ => by
    rw [Category.assoc, hp]
    exact hV trivial
  have h₄ : ⊤ ≤ ((i ≫ q) ≫ Q.proj).left ⁻¹ᵁ V.1 := fun x _ => by
    rw [Category.assoc, hq]
    exact hV trivial
  rw [← map_pow, ← map_pow, ← lineValue_comp_smul hp i (hV) _ l h₃,
    ← lineValue_comp_smul hq i (hV) _ s h₄]
  refine (lineValue_congr hn.symm h₃ _).trans ((lineValue_comp_mapOver m n h₁ _ _).trans ?_)
  refine (congrArg (lineValue n h₁) h).trans ((lineValue_act n g h₁ h₂ _).symm.trans ?_)
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (lineValue_comp_mapOver m' _ h₂ (hg ▸ h₄) _).symm.trans (lineValue_congr hg _ _)
  · exact ConcreteCategory.congr_hom (T'.left.presheaf.map_id _) _

end SatakeTheory.Tori

end
