/-
Tree values read for other signs away from the erased sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineValue
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelTrans
import Canon.Lemmas.StringNet.EdgeMoveChoices

/-!
# Tree values and signs

The evaluation on a tree sphere does not see the orientation of its edges.  So the tree value of
functionals of a band only sees the signs of the listed sides and of the sides after them, along
which the erased vertices bundle their strands.

## Main results

* `evalTree_extendedReorient`: **the evaluation for another orientation.**
* `IsBandTreeValue.congr_sign`: **other signs off the erased sides.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : F → D} {Y : F → Option (Center C)} {f₀ : F} {T : TreeShape}

/-- **The evaluation for another orientation.** -/
theorem evalTree_extendedReorient (o p : Orientation M) (h : IsTreeSphere M base Y f₀ T)
    (y : extendedSpace k C M o base Y) :
    evalTree k p h (extendedReorient k M o p base Y y) = evalTree k o h y := by
  suffices key : evalTree k p h ∘ₗ (extendedReorient k M o p base Y).toLinearMap =
      evalTree k o h from LinearMap.congr_fun key y
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedReorient_mk, evalTree_mk]
  unfold evalGraph
  rw [Category.assoc, listMap_wordValue]
  have hpair : ∀ i l, ((reverseLegIso M o p X i).hom ⊗ₘ (reverseLegIso M o p X l).hom) ≫
      pairTo p (reverseColour M o p X) i l = pairTo o X i l := fun i l => by
    by_cases hil : i = M.flip l
    · subst hil
      rw [pairTo_flip, pairTo_flip]
      exact reverseLegIso_tensor_comp_legPairing M o p X l
    · simp [pairTo, hil]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg₂ (fun v e => wordValue h v e) ?_ ?_))
  · funext i
    unfold leafMate
    rw [Category.assoc, listMap_sideTo, ← Category.assoc]
    exact (comp_mateThrough (yd := (discSource (Y (M.face (M.flip i))))ᘁ) ..).trans
      (congrArg (fun e => mateThrough (yd := (discSource (Y (M.face (M.flip i))))ᘁ) e _)
        (hpair _ _))
  · funext i l
    exact hpair i l

variable [IsAlgClosed k] [IsFusion k C] {Rm κ : Type t} [Finite Rm] [Fintype κ]
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}

open Classical in
/-- **Other signs off the erased sides.** -/
theorem IsBandTreeValue.congr_sign {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}
    {sgn sgn' : Rm → Bool} {l : List Rm} {T : TreeShape}
    {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
    {B : Center C} {f : 𝟙_ C ⟶ B.1} (hf : IsBandTreeValue k r w S pair b₀ sgn l T Φ B f)
    (hpair : ∀ b, pair b ≠ b → sgn' (pair b) = !sgn' b)
    (hl : ∀ a ∈ l, sgn' a = sgn a ∧ sgn' (S.next a) = sgn (S.next a)) :
    IsBandTreeValue k r w S pair b₀ sgn' l T Φ B f := by
  obtain ⟨D, V, E, F, i, M, o, base, Y, Γ, j, disc, h, p, hp, x, hx, D', V', E', F', i', M', o',
    base', Z', ι, L, f₀, hT, e, P, rfl⟩ := hf
  obtain ⟨q, hq⟩ := h.exists_orientation hpair
  have hneg : ∀ b, sgn' b = sgn b → q.1 (j b) = p.1 (j b) := fun b e => by
    have h₁ := q.2 (j b)
    have h₂ := p.2 (j b)
    rw [hq] at h₁
    rw [hp] at h₂
    exact Bool.not_inj (h₁.symm.trans (e.trans h₂))
  obtain ⟨q', L', P', hL'⟩ := P.exists_reorient (p := q) fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    refine ⟨hneg a (hl a ha).1, ?_⟩
    rw [h.rot_rim, hq, hp]
    exact (hl a ha).2
  refine ⟨D, V, E, F, i, M, o, base, Y, Γ, j, disc, h, q, hq, x, hx, D', V', E', F', i', M', q',
    base', Z', ι, L', f₀, hT, e, P', congrArg (· ≫ eqToHom _) ?_⟩
  rw [← extendedReorient_trans o p q base.1 _ x.1, ← hL', evalTree_extendedReorient]

end ShortProofs.TuraevViroExtended

end
