import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimRestriction
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Prism
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Pullback
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableEquivalence

/-!
# Cube functors supported on a facet

If the functor on the `(n + 1)`-cube is empty where the first coordinate is `1`, its realisations
are those of its restriction to the facet where that coordinate is `0`.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set

/-- Fixing the first coordinate is strictly monotone. -/
theorem CubeVertex.strictMono_cons {n : ℕ} (b : Bool) :
    StrictMono (fun v : CubeVertex n => (Fin.cons b v : CubeVertex (n + 1))) :=
  Monotone.strictMono_of_injective (fun _ _ h => Fin.cons_le_cons.2 ⟨le_rfl, h⟩)
    fun _ _ h => Fin.cons_right_injective (α := fun _ => Bool) b h

namespace BurnsideCubeFunctor

/-- The restriction of a cube functor to the facet where the first coordinate is `b`. -/
abbrev facet {n : ℕ} (F : BurnsideCubeFunctor (n + 1)) (b : Bool) : BurnsideCubeFunctor n :=
  F.pullback (fun v => Fin.cons b v) (CubeVertex.strictMono_cons b)

end BurnsideCubeFunctor

namespace CubePlus

variable {n : ℕ}

/-- The enlarged cube as the lower facet of the next one, with the added object kept. -/
def lowerEmbedding : CubePlus n ↪o CubePlus (n + 1) :=
  OrderEmbedding.ofMapLEIff (Option.map fun v => (Fin.cons false v : CubeVertex (n + 1)))
    fun a b => by
      have hbot : ∀ v : CubeVertex n, (Fin.cons false v : CubeVertex (n + 1)) = ⊥ ↔ v = ⊥ :=
        fun v => ⟨fun h => funext fun i => by simpa using congrFun h i.succ,
          fun h => funext (Fin.cases rfl fun i => by simp [h])⟩
      rcases a with - | v <;> rcases b with - | w
      · exact iff_of_true le_rfl le_rfl
      · constructor <;> rintro (⟨x, y, hx, -⟩ | ⟨-, h⟩)
        · cases hx
        · exact .inr ⟨rfl, fun x hx => by cases hx; exact mt (hbot w).2 (h _ rfl)⟩
        · cases hx
        · exact .inr ⟨rfl, fun x hx => by cases hx; exact mt (hbot w).1 (h _ rfl)⟩
      · constructor <;> rintro (⟨x, y, -, hy, -⟩ | ⟨hx, -⟩)
        · cases hy
        · cases hx
        · cases hy
        · cases hx
      · exact lower_le_lower.trans vertex_le_vertex.symm

/-- The lower facet with the added object is a lower set. -/
theorem isLowerSet_range_lowerEmbedding : IsLowerSet (range (lowerEmbedding (n := n))) := by
  rintro _ e he ⟨y, rfl⟩
  rcases exists_upper_or_lower e with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
  · rcases y with - | w
    swap
    · exact absurd he not_upper_le_lower
    · rcases he with ⟨x, z, -, hz, -⟩ | ⟨hx, -⟩
      · cases hz
      · cases hx
  · exact ⟨vertex v, rfl⟩
  · exact ⟨star, rfl⟩

end CubePlus

/-- The restriction of a refinement to a facet. -/
abbrev SpatialRefinement.facet {n k : ℕ} {F : BurnsideCubeFunctor (n + 1)}
    (r : SpatialRefinement F k) (b : Bool) : SpatialRefinement (F.facet b) k :=
  r.pullback (fun v => Fin.cons b v) (CubeVertex.strictMono_cons b)

/-- A wedge of no spheres is a point. -/
theorem SphereWedge.eq_base_of_isEmpty {k : ℕ} {X : Type} [IsEmpty X] (p : SphereWedge k X) :
    p = SphereWedge.base := by
  induction p using Quot.ind with
  | mk q =>
    rcases q with ⟨x, -⟩ | -
    · exact isEmptyElim x
    · rfl

namespace SpatialRefinement

variable {n k : ℕ} {F : BurnsideCubeFunctor (n + 1)}

/-- The box maps of equal chains are equal. -/
theorem boxMap_boxes_congr {G : BurnsideCubeFunctor n} (r : SpatialRefinement G k)
    {u w : CubeVertex n} {m : ℕ} {c c' : Fin m → CubeVertex n} (h : c = c')
    (hc : IsChainBetween u c w) (hc' : IsChainBetween u c' w) (t : Fin m → I)
    (p : SphereWedge k (G.obj u)) :
    SphereWedge.boxMap G.tgt (r.boxes hc t) p = SphereWedge.boxMap G.tgt (r.boxes hc' t) p := by
  subst h
  rfl

/-- A functor with nothing where the first coordinate is `1` has the realisation of its other
facet. -/
theorem areBasedHomotopyEquivalent_facet_false (r : SpatialRefinement F k)
    (hF : ∀ v, IsEmpty (F.obj (Fin.cons true v))) :
    AreBasedHomotopyEquivalent (Realization.basePoint r)
      (Realization.basePoint (r.facet false)) := by
  let r₀ := r.facet false
  let ψ : ∀ x, r₀.diagram.space x ≃ₜ r.diagram.space (CubePlus.lowerEmbedding x)
    | some v => @Homeomorph.refl _ (r₀.diagram.topologicalSpace (some v))
    | none => @Homeomorph.refl _ (r₀.diagram.topologicalSpace none)
  refine (HomotopyCoherentDiagram.exists_homeomorph_restriction (D := r₀.diagram)
    (E := r.diagram) CubePlus.lowerEmbedding ψ CubePlus.isLowerSet_range_lowerEmbedding
    (by rintro (- | v) <;> rfl) ?_ ?_).elim
    fun h hb => (AreBasedHomotopyEquivalent.of_homeomorph h hb).symm
  · rintro (- | u) (- | w) m c hc t p hc'
    · exact absurd hc.1 CubePlus.not_lt_star
    · exact absurd hc.1 CubePlus.not_lt_star
    · rfl
    · refine r.boxMap_boxes_congr (funext fun i => ?_) _ _ t p
      exact Option.some.inj ((congrArg (Option.map _) (CubePlus.vertex_toVertex _)).trans
        (CubePlus.vertex_toVertex _).symm)
  · intro x hx y
    rcases CubePlus.exists_upper_or_lower x with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
    · have : IsEmpty (F.obj (Fin.cons true v)) := hF v
      exact SphereWedge.eq_base_of_isEmpty y
    · exact absurd ⟨CubePlus.vertex v, rfl⟩ hx
    · rfl

end SpatialRefinement

end Canon.LinkHomology

end
