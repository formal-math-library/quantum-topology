import Canon.Lemmas.Checks.PlanarAlgebra.TangleClasses
import Canon.Lemmas.PlanarAlgebra.HalfTurn
import Canon.Lemmas.PlanarAlgebra.Sphere.FirstString
import Canon.Lemmas.PlanarAlgebra.Sphere.Carried
import Canon.Lemmas.PlanarAlgebra.Sphere.Turned

/-!
# The two closures of a tangle are isotopic on the sphere

A tangle with one string has two closures, around the right and around the left. They are networks
in the plane that an isotopy of the sphere carries onto each other: the closing string passes
through the point at infinity.

## Main results

* `PlanarAlgebraB.exists_isCarried_closures`: the two closures are isotopic on the sphere.
-/

universe u

open Checks.LabelledTangle FurtherNotions FurtherNotions.PlanarIsotopy PlanarAlgebra
open scoped Manifold

namespace Checks.LabelledTangle

variable {ι : Type} {L : ℕ → Type u} {f : ι → Sigma L} {s : Bool} {N : LabelledPlanarTangle L}

/-- The discs that are cut out of a drawing carry labels. -/
theorem exists_isCutOut_labels {n : ℕ} {T : ShadedPlanar.Picture (colour f) (s, 0)} {v : ι → ℂ}
    {ρ : ι → ℝ} {S : Set ℂ} (h : IsRoundDrawing T v ρ S) (e : ι ≃ Fin n) :
    ∃ (N : LabelledPlanarTangle L) (e' : ι ≃ Fin N.diagram.n),
      IsCutOut T e' v ρ S N.toPlanarTangle ∧ labels N ∘ e' = f := by
  obtain ⟨R, hR⟩ := h.exists_isCutOut e
  obtain rfl : R.diagram.n = n := hR.card_eq
  have hf : ∀ i, ∃ x : L (R.diagram.colour (Fin.succ i)), (⟨_, x⟩ : Sigma L) = f (e.symm i) :=
    fun i => by
      have h1 : R.diagram.colour i.succ = (f (e.symm i)).1 := congrArg Prod.snd
        ((hR.ofPlanarTangle rfl fun _ => rfl).colour_eq (i := e.symm i) (j := i.succ) (by simp))
      rw [h1]
      exact ⟨(f (e.symm i)).2, rfl⟩
  choose g hg using hf
  exact ⟨⟨R, g⟩, e, hR, funext fun i => (hg (e i)).trans (congrArg f (e.symm_apply_apply i))⟩

/-- A labelled tangle is the tangle of a list of slices if it is the tangle of a picture of this
list with the same labels. -/
theorem IsDrawing.isTangleOf {m b : ℕ} {w : List (PlanarAlgebraB.Slice L)}
    {T : ShadedPlanar.Picture (colour f) (s, m)} (hd : IsDrawing f b w T) {e : ι ≃ Fin N.diagram.n}
    (hT : (ShadedTangle.ofPlanarTangle N.toPlanarTangle).IsTangleOf T e) (hf : labels N ∘ e = f) :
    IsTangleOf s m b w N := by
  have h1 : f ∘ e.symm = labels N := by
    rw [← hf, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have h2 : ∃ T' : ShadedPlanar.Picture (colour (f ∘ e.symm)) (s, m),
      IsDrawing (f ∘ e.symm) b w T' ∧ (ShadedTangle.ofPlanarTangle N.toPlanarTangle).IsTangleOf T'
        (e.symm.trans e) := ⟨T.relabel e.symm, isDrawing_relabel hd _, isTangleOf_relabel hT _⟩
  rwa [h1, Equiv.symm_trans_self] at h2

end Checks.LabelledTangle

namespace PlanarAlgebraB

variable {L : ℕ → Type u} {s : Bool}

/-- **A closed picture with strands led around** is the picture of a network on the sphere that is
isotopic to the network of the given picture. -/
theorem exists_isCarried_turnBy {n : ℕ} {f : Fin n → Sigma L}
    {T : ShadedPlanar.Picture (colour f) (s, 0)} {u₁ u₂ : List (ShadedPlanar.Slice (Fin n))}
    {a j : ℕ} (hu : T.word = u₁ ++ u₂) (ha : Runs (colour f) 0 u₁ a) (hj : j ≤ a) :
    ∃ (N N' : LabelledPlanarTangle L) (e : Fin n ≃ Fin N.diagram.n)
      (σ : Fin N.diagram.n ≃ Fin N'.diagram.n) (F : Published2.AmbientIsotopy (𝓡 2) TwoSphere)
      (T' : ShadedPlanar.Picture (colour f) (ShadedPlanar.shade s j, 0)),
      N.IsCarried N' (F.stage 1) σ ∧ labels N ∘ e = f ∧
        (ShadedTangle.ofPlanarTangle N.toPlanarTangle).IsTangleOf T e ∧
          (ShadedTangle.ofPlanarTangle N'.toPlanarTangle).IsTangleOf T' (e.trans σ) ∧
            IsoIn (colour f) 0 0 (turnBy j u₁ ++ turnBy j u₂) T'.word := by
  obtain ⟨v, ρ, S, p, T', v', ρ', S', g, h, h', h5, hg, h3, h1, h2, h4⟩ :=
    exists_isIsotopyEnd_turnBy hu ha hj
  obtain ⟨F, rfl⟩ := hg.exists_stage_eq
  obtain ⟨N, e, hN, hf⟩ := exists_isCutOut_labels h (.refl _)
  obtain ⟨N', e', hN', hf'⟩ := exists_isCutOut_labels h' (.refl _)
  refine ⟨N, N', e, e.symm.trans e', F, T', hN.isCarried hN' rfl rfl (fun _ => rfl)
    (g := (F.stage 1).toHomeomorph) h1 h2 h3 h4 fun i => congrFun (hf.trans hf'.symm) i, hf,
    ⟨v, ρ, S, _, hN.ofPlanarTangle rfl fun _ => rfl, .refl _⟩, ?_, h5⟩
  rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  exact ⟨v', ρ', S', _, hN'.ofPlanarTangle rfl fun _ => rfl, .refl _⟩

/-- The list of slices that is read off from the picture of a list is the same labelled tangle. -/
theorem ofWord_undraw {ι : Type} {f : ι → Sigma L} {w : List (Slice L)}
    {T : ShadedPlanar.Picture (colour f) (s, 0)} (hT : IsDrawing f 0 w T) (hw : Valid s 0 w 0) :
    TangleB.ofWord (undraw f 0 0 T.word) (valid_undraw T.valid) = .ofWord w hw := by
  obtain ⟨x, rfl, hx⟩ := hT
  have h : RedB (undraw f 0 0 T.word) (label f x) := hx ▸ redB_undraw_draw hw
  exact (h s 0 0 (valid_undraw T.valid)).ofWord_eq _ _

/-- **The two closures of a tangle with one string are isotopic on the sphere.** They are drawings
of lists of slices, which are networks in the plane, and an isotopy of the sphere carries one of
these networks onto the other one. -/
theorem exists_isCarried_closures (T : TangleB L s 1 1) :
    ∃ (N N' : LabelledPlanarTangle L) (σ : Fin N.diagram.n ≃ Fin N'.diagram.n)
      (F : Published2.AmbientIsotopy (𝓡 2) TwoSphere) (w w' : List (Slice L))
      (hw : Valid s 0 w 0) (hw' : Valid (!s) 0 w' 0), N.IsCarried N' (F.stage 1) σ ∧
        IsTangleOf s 0 0 w N ∧ IsTangleOf (!s) 0 0 w' N' ∧
          T.closeRight = .ofWord w hw ∧ T.closeLeft = .ofWord w' hw' := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quot.exists_rep T
  have hp : Valid s (1 + 1) (x ++ [Slice.cup 0]) 0 := (hx.add_right 1).append ⟨le_rfl, rfl⟩
  have hw : Valid s 0 (Slice.cap 0 :: (x ++ [Slice.cup 0])) 0 := ⟨le_rfl, hp⟩
  -- the picture of the first closure, cut below its last slice
  obtain ⟨n, f, P, hd⟩ := exists_isDrawing (m := 0) rfl hw
  obtain ⟨y, h1, hP⟩ := id hd
  obtain ⟨g, y, rfl, hg, hy⟩ := List.map_eq_cons_iff.1 h1
  obtain rfl : g = .max 0 := by cases g <;> cases hg; rfl
  change label f y = _ at hy
  have hu : P.word = up (colour f) y ++ [.max 0] := by
    rw [hP, draw, up_cons]
    rfl
  have hr : Runs (colour f) 0 (up _ y) 2 :=
    (valid_iff.1 (valid_up (hy ▸ hp : Valid s 2 (label f y) 0) 0)).1
  obtain ⟨N, N', e, σ, F, T', hF, hf, hT, hT', hiso⟩ := exists_isCarried_turnBy hu hr one_le_two
  have hs : ShadedPlanar.shade s 1 = !s := by simp [ShadedPlanar.shade]
  generalize ShadedPlanar.shade s 1 = s' at hs T'
  subst hs
  -- the list of slices of the second network
  obtain ⟨w', P', hw', hd', h2⟩ := exists_isDrawing_of_picture (a := 0) (b := 0) rfl T' (.refl _)
  rw [← isotopic_iff_tangleClass_eq] at h2
  have hf' : labels N' ∘ (e.trans σ) = f := by
    rw [← hf]
    exact funext fun i => (hF.2.2 (e i)).2.2.symm
  refine ⟨N, N', σ, F, _, w', hw, hw', hF, hd.isTangleOf hT hf,
    hd'.isTangleOf (isTangleOf_of_isotopic hT' h2) hf', rfl, ?_⟩
  obtain ⟨T₁, hT₁, hi⟩ := exists_picture_of_isoIn (T := T') hiso
  have h3 := isotopicB_undraw (a := 0) (b := 0) rfl (.trans _ _ _ hi h2)
  rw [undraw, hT₁, down_append, label_append, label_down_turnBy, label_down_turnBy] at h3
  have h4 := hy ▸ redB_down_up (f := f) y s 2 0 (valid_down (valid_up (hy ▸ hp) 0) 0)
  have hc : Valid s 0 (label f (down (colour f) [.max 0])) 2 := ⟨le_rfl, rfl⟩
  have h5 := ((h4.add_one.shift_one.append_right (v := [Slice.cup 0]) (m := 0)
    ⟨le_rfl, rfl⟩).append_left (u := [Slice.cap 0]) (n := 2) ⟨Nat.zero_le _, rfl⟩).append_left
      hc.ledAround
  exact (((redB_ledAround_cap hx _ _ _ (hc.ledAround.append hp.ledAround)).symm.trans
    (h5.symm.trans h3)).ofWord_eq _ _).trans (ofWord_undraw hd' hw')

end PlanarAlgebraB
