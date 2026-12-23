import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CirclePairing
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedBoxes

/-!
# Parts of boxes

A box of a diagram of spaces restricts to a part of its vertices in each direction.

## Main definitions

* `CobordismSingularities.boxPart v x`: the part of the box `x` over the vertices in the images of
  `v`.

## Main results

* `CobordismSingularities.areAttached_iff_of_surjective`: boxes of equal indices.
* `CobordismSingularities.part_loopedFaces_univ`: the boundary of a cube.
-/

open CategoryTheory Opposite HigherCat
open CobordismLow.Local
open CobordismLow.Slices (elementMap corepMap_elementMap)

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y S S' : Diagram N} {J : Type}
  {r : S ⟶ S'} {A : Set (Fin N)} {c c' c'' : Fin N → SimplexCategory}

/-- The part of a box over some of the vertices. -/
abbrev boxPart (v : ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1))
    (x : (X.obj (Index.mk 1 c)).obj (op (.mk 0))) : (X.obj (Index.mk 1 c')).obj (op (.mk 0)) :=
  (X.map (faceHom v (.refl (Fin 1)))).app _ x

/-- Parts are natural. -/
theorem app_boxPart (φ : X ⟶ Y) {v : ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1)}
    (x : (X.obj (Index.mk 1 c)).obj (op (.mk 0))) :
    (φ.app _).app _ (boxPart v x) = boxPart v ((φ.app _).app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) _) x

/-- The map of a part of a box. -/
theorem faceMap_elementMap (v : ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1))
    (x : (X.obj (Index.mk 1 c)).obj (op (.mk 0))) :
    faceMap v (.refl (Fin 1)) ≫ elementMap x = elementMap (boxPart v x) :=
  corepMap_elementMap _ _

/-- Parts of parts. -/
theorem boxPart_boxPart (v : ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1))
    (v' : ∀ i, Fin ((c'' i).len + 1) ↪o Fin ((c' i).len + 1))
    (x : (X.obj (Index.mk 1 c)).obj (op (.mk 0))) :
    boxPart v' (boxPart v x) = boxPart (fun i => (v' i).trans (v i)) x := by
  have h : faceHom v (.refl (Fin 1)) ≫ faceHom v' (.refl (Fin 1)) =
      faceHom (fun i => (v' i).trans (v i)) (.refl (Fin 1)) := by
    rw [faceHom_refl v (fun i => .mk (v i).toOrderHom) fun _ _ => rfl,
      faceHom_refl v' (fun i => .mk (v' i).toOrderHom) fun _ _ => rfl, vertexIndex_comp]
    exact (faceHom_refl _ _ fun _ _ => rfl).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((X.map_comp _ _).symm.trans
    (congrArg X.map h)) (op (.mk 0))) x

/-- **Boxes of equal indices** are attached together. -/
theorem areAttached_iff_of_surjective {v : ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1)}
    (hv : ∀ i, Function.Surjective (v i)) {x : J → (S'.obj (Index.mk 1 c)).obj (op (.mk 0))} :
    AreAttached C r (part (loopedFaces A c')).ι (fun j => elementMap (boxPart v (x j))) ↔
      AreAttached C r (part (loopedFaces A c)).ι fun j => elementMap (x j) := by
  obtain rfl : c' = c := funext fun i => SimplexCategory.ext (by
    simpa using Fintype.card_congr (Equiv.ofBijective (v i) ⟨(v i).injective, hv i⟩))
  obtain rfl : v = fun i => RelEmbedding.refl _ := funext fun i =>
    OrderEmbedding.range_inj.1 ((hv i).range_eq.trans Set.range_id.symm)
  have h : faceHom (fun i => RelEmbedding.refl _) (.refl (Fin 1)) = 𝟙 (Index.mk 1 c') :=
    faceHom_refl _ (𝟙 c') fun _ _ => rfl
  have h' := fun x : (S'.obj (Index.mk 1 c')).obj (op (.mk 0)) => ConcreteCategory.congr_hom
    (NatTrans.congr_app ((congrArg S'.map h).trans (S'.map_id _)) (op (.mk 0))) x
  exact (congrArg (AreAttached C r _) (funext fun j => congrArg elementMap (h' (x j)))).to_iff

/-- The faces of a cube with only one vertex in some direction are its boundary. -/
theorem part_loopedFaces_univ :
    part (loopedFaces (N := N) Set.univ fun _ => .mk 1) = part (boundary 1 fun _ => .mk 1) := by
  refine congrArg part (SetLike.ext fun G => ⟨fun h h' => ?_, fun h h₀ => ?_⟩)
  · subst h'
    obtain ⟨i, -, hi⟩ := h (Finset.mem_univ 0)
    exact absurd hi (by simp [topFace])
  · by_contra! h'
    refine h (Prod.ext (funext fun i => ?_) ?_)
    · exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (h' i trivial))
    · exact Finset.eq_univ_of_forall fun i => Fin.fin_one_eq_zero i ▸ h₀

end CobordismSingularities

end
