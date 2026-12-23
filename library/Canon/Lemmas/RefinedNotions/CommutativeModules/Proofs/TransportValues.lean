import Canon.Lemmas.AdditionalLemmas.GlobalSections.RegularModuleMaps
import Canon.Lemmas.InfinityCat.Proofs.BaseChangeValues

/-!
# Values of a map of modules at semi-inert maps

A map of modules over `⟨1⟩` is a map on the nerve of the semi-inert maps out of `⟨1⟩` at two
positions.  Its values at the positions are the modules, and its values between them the components.

## Main results

* `InfinityCat.commutativeModulesOver.moduleMap_edge_eq`: the actions on the end of the map.
* `InfinityCat.commutativeModulesOver.moduleComponent_edge_eq`: the map of underlying objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.SemiInertOver InfinityCat.MarkedPointed InfinityCat.commutativeModules AdditionalLemmas

noncomputable section

namespace InfinityCat

/-- The values of a face or degeneracy are those of the map on the nerve of semi-inert maps. -/
theorem CommutativeModuleSimplex.value_map_eq_toNerve {C : SSet.{u}} {q : C ⟶ NFin.{u}} {n m : ℕ}
    {σ : ComposableArrows FinPtd.{u} n} (x : CommutativeModuleSimplex q ⦋n⦌)
    (h : x.chain = SSet.yonedaEquiv.symm σ) (τ : ⦋m⦌ ⟶ ⦋n⦌)
    (z : ComposableArrows (SemiInertOver σ) m)
    (hz : ∀ i, (z.obj i).obj.left = τ.toOrderHom i) {s : semiInertArrows.{u}.obj (op ⦋m⦌)}
    (hs : (nerveMap (toArrows σ)).app (op ⦋m⦌) z = s)
    (h' : (toFinPointed q).app _ ((commutativeModules q).map τ.op x) =
      semiInertArrows.source.app _ s) :
    value ((commutativeModules q).map τ.op x) s h' = (x.toNerve h).app (op ⦋m⦌) z := by
  refine congrArg (x.map.app (op ⦋m⦌)) (Subtype.ext (Prod.ext ?_ hs.symm))
  exact SSet.stdSimplex.ext _ _ fun i ↦ (hz i).symm

namespace commutativeModulesOver

/-- The step between the two positions at the identity. -/
def positionStep : (atPosition 0).obj oneArrow.{u} ⟶ (atPosition 1).obj oneArrow :=
  ObjectProperty.homMk { left := homOfLE (Fin.zero_le _), right := 𝟙 _, w := rfl }

variable {C : SymmetricMonoidalInfinityCategory.{u}} {M N : (allModules C : SSet.{u}) _⦋0⦌}
  (ε : Edge M N)
  (hε : CommutativeModuleSimplex.chain ε.edge.1 = SSet.yonedaEquiv.symm (pointChain.{u} 1))

/-- The actions on the end of a map of modules are values of the map. -/
theorem moduleMap_edge_eq {b b' : SemiInertFrom.{u} 1} (g : b ⟶ b') :
    ((LocalizationExistence.pairEdge (nerve.edgeMk g) (Edge.id N)).map (moduleValues C)).edge =
      (CommutativeModuleSimplex.toNerve ε.edge.1 hε).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((atPosition 1).map g)) := by
  have hN : (commutativeModules C.proj).σ 0 N.1 = (commutativeModules C.proj).map
      (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋1⦌).op ε.edge.1 :=
    (congrArg ((commutativeModules C.proj).σ 0) (congrArg Subtype.val ε.tgt_eq).symm).trans
      (Functor.map_comp_apply (commutativeModules C.proj) (SimplexCategory.δ 0).op
        (SimplexCategory.σ 0).op ε.edge.1).symm
  refine (value_congr (q := C.proj) hN rfl ?_).trans
    (CommutativeModuleSimplex.value_map_eq_toNerve _ hε _ _ (fun i ↦ ?_) ?_ _)
  · fin_cases i <;> rfl
  · exact ComposableArrows.arrowEquiv.injective rfl

/-- The component of a map of modules at the identity is a value of the map. -/
theorem moduleComponent_edge_eq :
    ((LocalizationExistence.pairEdge (Edge.id (nerveEquiv.symm oneArrow.{u})) ε).map
      (moduleValues C)).edge = (CommutativeModuleSimplex.toNerve ε.edge.1 hε).app (op ⦋1⦌)
        (ComposableArrows.mk₁ positionStep) := by
  have hN : ε.edge.1 = (commutativeModules C.proj).map (𝟙 (⦋1⦌ : SimplexCategory)).op ε.edge.1 :=
    (Functor.map_id_apply (commutativeModules C.proj) _ _).symm
  refine (value_congr (q := C.proj) hN rfl ?_).trans
    (CommutativeModuleSimplex.value_map_eq_toNerve _ hε _ _ (fun i ↦ ?_) ?_ _)
  · fin_cases i <;> rfl
  · exact ComposableArrows.arrowEquiv.injective rfl

/-- The values of the module at the end. -/
theorem moduleValues_end (b : SemiInertFrom.{u} 1) :
    (moduleValues C).app (op ⦋0⦌) (nerveEquiv.symm b, N) =
      (CommutativeModuleSimplex.toNerve ε.edge.1 hε).app (op ⦋0⦌)
        (nerveEquiv.symm ((atPosition 1).obj b)) := by
  refine (value_congr (q := C.proj) (congrArg Subtype.val ε.tgt_eq).symm rfl ?_).trans
    (CommutativeModuleSimplex.value_map_eq_toNerve _ hε (SimplexCategory.δ 0) _ (fun i ↦ ?_) ?_ _)
  · fin_cases i
    rfl
  · exact ComposableArrows.ext₀ rfl

/-- The values of the module at the start. -/
theorem moduleValues_start (b : SemiInertFrom.{u} 1) :
    (moduleValues C).app (op ⦋0⦌) (nerveEquiv.symm b, M) =
      (CommutativeModuleSimplex.toNerve ε.edge.1 hε).app (op ⦋0⦌)
        (nerveEquiv.symm ((atPosition 0).obj b)) := by
  refine (value_congr (q := C.proj) (congrArg Subtype.val ε.src_eq).symm rfl ?_).trans
    (CommutativeModuleSimplex.value_map_eq_toNerve _ hε (SimplexCategory.δ 1) _ (fun i ↦ ?_) ?_ _)
  · fin_cases i
    rfl
  · exact ComposableArrows.ext₀ rfl

end commutativeModulesOver

end InfinityCat
