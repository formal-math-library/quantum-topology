import Canon.Lemmas.Supergeometry.Line.LabelTwist
import Canon.Supergeometry.EuclideanLine.Twist.Fermionic

/-!
# Products of the twists of sets of labels

The tensor product of the twists of two sets of labels is the twist of the set of pairs.

## Main results

* `Supermanifold.FermionicPowers.isProduct_labelTwist`
-/

open TopologicalSpace Set
open scoped Manifold

noncomputable section

namespace Supermanifold

open ModuleSheaf LineBordism FiniteCovering

variable {F G : Type} [Finite F] [Finite G]

/-- The map of labellings given by a map of labels. -/
def LineBordism.mapLabels {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)
    (a : F → G) : FiniteCovering.Map (.id S) (B.labels F) (B.labels G) where
  app _ l := ⟨a ∘ l.1, l.2.comp a⟩
  isSection h _ hσ := ((B.labels F).isSection_restrict h hσ).comp a

/-- The product of functions on the labellings by elements of two sets. -/
def LineBordism.pairLabels {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) :
    Bilinear ((B.labels F).sheaf (functionsSheaf S)) ((B.labels G).sheaf (functionsSheaf S))
      ((B.labels (F × G)).sheaf (functionsSheaf S)) :=
  mul (B.mapLabels Prod.fst) (B.mapLabels Prod.snd)

/-- The tensor product of the twists of two sets of labels is the twist of the pairs. -/
theorem FermionicPowers.isProduct_labelTwist : IsProduct (labelTwist F 𝓘(ℝ, PUnit.{1}) PUnit.{1})
    (labelTwist G _ _) (labelTwist (F × G) _ _) := by
  refine ⟨fun B => B.pairLabels, fun B => isTensor_mul fun s => ⟨fun l l' h => ?_, fun l => ?_⟩,
    fun {S' _ f} _ _ _ _ _ B φ U x y => φ.ext_pullLabels φ.isFibrewise fun V hV σ W hW hU => ?_,
    fun {S} _ _ _ _ _ _ g U x₂ y₂ x₁ y₁ p q hp hq => ext_value fun V hV σ => ?_,
    fun {S} A => ext_value fun V _ σ => one_mul (M := S.functions V) _,
    fun {S} _ _ _ _ _ _ _ _ _ w U x y x' y' p q hp hq => ext_value fun V hV σ => ?_⟩
  · exact Subtype.ext (funext fun x => Prod.ext
      (congrFun (congrArg Subtype.val (congrArg Prod.fst h)) x)
      (congrFun (congrArg Subtype.val (congrArg Prod.snd h)) x))
  · exact ⟨⟨fun x => (l.1.1 x, l.2.1 x), l.1.2.prodMk l.2.2⟩, rfl⟩
  · refine (φ.value_pullLabels φ.isFibrewise hV σ hW _ hU).trans (Eq.symm ?_)
    exact (congrArg₂ (mulBilinear S' |>.app W · ·)
      (φ.value_pullLabels φ.isFibrewise hV ((B.mapLabels Prod.fst).push σ) hW x hU)
      (φ.value_pullLabels φ.isFibrewise hV ((B.mapLabels Prod.snd).push σ) hW y hU)).trans
        (map_mul ((S'.restrict hW).toAlgHom.comp (f.pullback V).toAlgHom) _ _).symm
  · rw [mul_comm p]
    refine Eq.trans ?_ (map_zsmul (value hV σ) _ _).symm
    exact (S.functions V).mul_mul_mul_comm_of_parity (hq.value hV _) (hp.value hV _)
  · rw [mul_comm p]
    refine Eq.trans ?_ (map_zsmul (value hV σ) _ _).symm
    exact (S.functions V).mul_mul_mul_comm_of_parity (hq.value hV _) (hp.value hV _)

end Supermanifold

end
