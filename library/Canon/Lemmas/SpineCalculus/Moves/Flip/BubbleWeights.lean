/-
A bubble at an outer side of a bistellar flip, in weights.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Patches
import Canon.Lemmas.SpineCalculus.Moves.Flip.PillowWeights

/-!
# A bubble beside a patch, in weights

Pushing a tetrahedron of a patch onto the outside of a tent, or putting a new tetrahedron into
the tent, reads in the five weights as `pushWeights` and `tentWeights` at the missed name and the
name opposite the face. A patch of a 2–3 move whose near tetrahedron is not at the face of a
bubble is a patch after the bubble, and the two sides of the face have places after the flip.

## Main definitions

* `SpineCalculus.Flip.Patch.bubbled`: the patch after a bubble beside it.

## Main results

* `SpineCalculus.Flip.weight_lift`, `SpineCalculus.Flip.weight_tent`: the bubble maps in weights.
* `SpineCalculus.Flip.Patch.exists_faceImage`: the face of the bubble after the flip.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus

namespace Flip

variable (p : Fin 5) (π : Perm (Fin 4)) (o : Fin 4)

/-- The least other coordinate is the least other weight. -/
theorem thirdMin_weight (x : stdSimplex ℝ (Fin 4)) :
    thirdMin p (name p π o) (weight p π x) = Bubble.offMin o (x : Fin 4 → ℝ) := by
  refine eq_of_forall_le_iff fun r => ?_
  rw [le_thirdMin_iff, Bubble.le_offMin_iff]
  constructor
  · intro h i hi
    simpa [weight_name] using h (name p π i) (name_ne p π i) ((name_injective p π).ne hi)
  · intro h v hv hvo
    rw [← name_place π hv, weight_name]
    exact h _ fun e => hvo (by rw [← e, name_place π hv])

/-- Moving along the direction of a tent is a slide of the weights. -/
theorem weight_shift (x y : stdSimplex ℝ (Fin 4)) (c : ℝ)
    (h : (y : Fin 4 → ℝ) = Bubble.shift o c (x : Fin 4 → ℝ)) :
    weight p π y = slide p (name p π o) c (weight p π x) := by
  funext v
  obtain rfl | hv := eq_or_ne v p
  · rw [weight_self, slide_kept (name_ne _ _ _).symm, weight_self]
  · obtain ⟨i, rfl⟩ : ∃ i, name p π i = v := ⟨_, name_place π hv⟩
    rw [weight_name, h]
    obtain rfl | hi := eq_or_ne i o
    · rw [Bubble.shift_self, slide_self, weight_name]
    · rw [Bubble.shift_of_ne hi, slide_of_ne hv ((name_injective p π).ne hi), weight_name]

/-- Pushing in weights. -/
theorem weight_lift (x : stdSimplex ℝ (Fin 4)) :
    weight p π ⟨Bubble.lift o x.1, Bubble.lift_mem x.2 o⟩ =
      pushWeights p (name p π o) (weight p π x) := by
  rw [pushWeights, thirdMin_weight]
  exact weight_shift p π o x _ _ rfl

/-- The tent in weights. -/
theorem weight_tent (x : stdSimplex ℝ (Fin 4)) :
    weight p π ⟨Bubble.tent o x.1, Bubble.tent_mem x.2 o⟩ =
      tentWeights p (name p π o) (weight p π x) := by
  rw [tentWeights, thirdMin_weight, weight_name]
  exact weight_shift p π o x _ _ rfl

/-- Renamed by the map of vertices the weights are exchanged. -/
theorem weight_permute_corr (q : Fin 5) (ρ : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    weight q ρ (renamePoint (corr p q π ρ) x) = weight p π x ∘ Equiv.swap p q := by
  funext v
  obtain rfl | hv := eq_or_ne v q
  · rw [weight_self, Function.comp_apply, Equiv.swap_apply_right, weight_self]
  · obtain ⟨i, rfl⟩ : ∃ i, name q ρ i = v := ⟨_, name_place ρ hv⟩
    obtain ⟨j, rfl⟩ := (corr p q π ρ).surjective i
    rw [weight_name, renamePoint_apply_apply, Function.comp_apply, name_corr, Equiv.swap_apply_self,
      weight_name]

/-- Nothing is pushed off the tetrahedra at the two names. -/
theorem pushWeights_eq_self {a n i : Fin 5} {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i) (hia : i ≠ a)
    (hin : i ≠ n) (h : w i = 0) : pushWeights a n w = w := by
  rw [pushWeights, thirdMin_eq_zero hw hia hin h, mul_zero, slide_zero]

namespace Patch

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (X : Patch T poles) {f : T.Face}

/-- A side between the two tetrahedra is none of the face of the bubble. -/
theorem inner_ne_side (h : ∀ b, bubbleBase f b ≠ X.tet nearPole) {p q : ↥poles} (hne : p ≠ q)
    (b : Bool) : (X.tet p, place p (X.order p) q) ≠ T.side (f, b) := by
  intro he
  obtain rfl | rfl := eq_nearPole_or_farPole p
  · exact h b (congrArg Prod.fst he).symm
  obtain rfl | rfl := eq_nearPole_or_farPole q
  · have hg := (X.glue _ _ hne).1
    have hn : T.neighbourSide (T.side (f, b)).1 (T.side (f, b)).2 = T.side (f, !b) := by
      cases b
      exacts [T.neighbourSide_side_false f, T.neighbourSide_side_true f]
    rw [← he] at hn
    exact h (!b) (congrArg Prod.fst (hg.symm.trans hn)).symm
  · exact hne rfl

/-- A side of the face is no inner one. -/
theorem not_isInner_side (h : ∀ b, bubbleBase f b ≠ X.tet nearPole) (b : Bool) :
    ¬ X.IsInner (T.side (f, b)) := fun ⟨_, _, hne, he⟩ => X.inner_ne_side h hne b he.symm

/-- A side of the face in the patch is named outside the poles. -/
theorem name_apex_notMem (h : ∀ b, bubbleBase f b ≠ X.tet nearPole) {b : Bool} {p : ↥poles}
    (hp : bubbleBase f b = X.tet p) : name p (X.order p) (bubbleApex f b) ∉ poles := fun hm =>
  X.inner_ne_side h (p := p) (q := ⟨_, hm⟩)
    (fun e => name_ne _ _ _ (congrArg Subtype.val e).symm) b
    (Prod.ext hp.symm (place_name _ _ _))

variable [T2Space M] (hT : T.IsQuasiRegular) (f)

/-- The patch after a bubble at a face away from its near tetrahedron. -/
@[reducible]
def bubbled (h : ∀ b, bubbleBase f b ≠ X.tet nearPole) : Patch (bubbleTri hT f) poles where
  tet p := .inl (X.tet p)
  tet_injective := Sum.inl_injective.comp X.tet_injective
  order := X.order
  glue p q hne := by
    obtain ⟨h1, h2⟩ := bubbleTri_glue_inl hT f (X.inner_ne_side h hne)
    obtain ⟨g1, g2⟩ := X.glue p q hne
    exact ⟨h1.trans (by rw [g1]), h2.trans g2⟩

variable {f} (ord : ↥polesᶜ → Perm (Fin 4))

/-- The two sides of the face of the bubble take the places of the two sides of a face after the
flip. -/
theorem exists_faceImage (h : ∀ b, bubbleBase f b ≠ X.tet nearPole) (hI : ∀ t a, ¬ T.ideal t a)
    (hP : poles.Nonempty) (hQ : polesᶜ.Nonempty) :
    ∃ (g : (X.flipped ord hI hP hQ).Face) (e : Bool ≃ Bool) (φ : Bool → Perm (Fin 4)),
      ∀ b, X.Corresp ord (T.side (f, b)) ((X.flipped ord hI hP hQ).side (g, e b)) (φ b) := by
  obtain ⟨y, φ, h₀⟩ := exists_corresp (ord := ord) (X.not_isInner_side h false)
  obtain ⟨y', ψ, h₁⟩ := exists_corresp (ord := ord) h₀.not_isInner_neighbour
  have hn := (X.glue_flipped ord hI hP hQ (.outer h₀ h₁)).1
  obtain ⟨g, c, hg⟩ := (X.flipped ord hI hP hQ).exists_side_eq y
  rw [← hg] at hn h₀
  rw [T.neighbourSide_side_false] at h₁
  cases c
  · rw [neighbourSide_side_false] at hn
    exact ⟨g, Equiv.refl _, fun b => if b then ψ else φ, fun b => by
      cases b
      exacts [h₀, hn ▸ h₁]⟩
  · rw [neighbourSide_side_true] at hn
    exact ⟨g, Equiv.swap false true, fun b => if b then ψ else φ, fun b => by
      cases b
      exacts [h₀, hn ▸ h₁]⟩

end Patch

end Flip

end SpineCalculus

end
