import Canon.Lemmas.MainEquivalence.Kernels.CommonPart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Direct images of crystals on a closed part of two prestacks

Let a prestack cover a closed part of `W` and a closed part of `P`, with the same maps as in both,
and let `W` and `P` map to `B` compatibly.  A family of crystals supported on the part of `W` is one
supported on the part of `P`, and both have the same universal arrows to pullback from `B`: the same
direct images.

## Main results

* `SatakeTheory.MainEquivalence.exists_universal_covered`: families of crystals.
* `SatakeTheory.MainEquivalence.exists_action_covered`: a crystal on which an algebra acts.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {E W P B : ClassicalPrestack k}
  {w : E.toBasedCategory ⥤ᵇ W.toBasedCategory} {q : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
  (hw : ∀ a b : E.obj, IsReduced (E.p.obj b) →
    Function.Bijective (w.map : (a ⟶ b) → (w.obj a ⟶ w.obj b)))
  (hq : ∀ a b : E.obj, IsReduced (E.p.obj b) →
    Function.Bijective (q.map : (a ⟶ b) → (q.obj a ⟶ q.obj b)))
  {S O : Set W.obj} (hS : CutOut W S O) (hwS : CoversLocus w S)
  {S' O' : Set P.obj} (hS' : CutOut P S' O') (hqS : CoversLocus q S')
  {π : W.toBasedCategory ⥤ᵇ B.toBasedCategory} {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory}

include hw hq hS hwS hS' hqS

/-- **Direct images of supported crystals**: a family of crystals on `W` supported on a closed part
which is also one of `P` comes from a family on `P`, and its universal arrows to pullback from `B`
come from universal arrows there. -/
theorem exists_universal_covered (e : hoPullback π ⋙ hoPullback w ≅ hoPullback p ⋙ hoPullback q)
    {D : Type*} [Category* D] {M : D ⥤ HoCrystals W}
    (hM : ∀ F, (M.obj F).as.as ∈ zeroCrystals W O) {N : D ⥤ HoCrystals B}
    (η : M ⟶ N ⋙ hoPullback π) (hη : ∀ F, (hoPullback π).IsUniversalArrowTo (η.app F)) :
    ∃ (G : D ⥤ HoCrystals P) (j : G ⋙ hoPullback q ≅ M ⋙ hoPullback w)
      (ε : G ⟶ N ⋙ hoPullback p), (∀ F, (G.obj F).as.as ∈ zeroCrystals P O') ∧
        (∀ F, (hoPullback p).IsUniversalArrowTo (ε.app F)) ∧
        ∀ F, (hoPullback q).map (ε.app F) =
          j.hom.app F ≫ (hoPullback w).map (η.app F) ≫ e.hom.app (N.obj F) := by
  let Z : ObjectProperty (HoCrystals P) := fun G => G.as.as ∈ zeroCrystals P O'
  have hZ (G) (hG : Z G) (X) : Function.Bijective ((hoPullback q).map : (G ⟶ X) → _) :=
    hqS.bijective_hoPullback_map (N := X) hq hS' hG
  have hM' (F) (X) : Function.Bijective ((hoPullback w).map : (M.obj F ⟶ X) → _) :=
    hwS.bijective_hoPullback_map (N := X) hw hS (hM F)
  obtain ⟨G, hG, ⟨j⟩⟩ := exists_commonPart (M := M) (u := hoPullback w) hZ fun F =>
    hqS.exists_hoPullback_iso hq hS' ((hoPullback w).obj (M.obj F))
  obtain ⟨ε, hε, hε'⟩ := exists_universal_commonPart e (fun F => hZ _ (hG F)) hM' j η hη
  exact ⟨G, j, ε, hG, hε, hε'⟩

/-- **Direct images of a supported crystal on which an algebra acts**: the algebra acts on the
crystal on `P`, compatibly with the universal arrow. -/
theorem exists_action_covered (e : w.comp π = q.comp p) {A : Type*} [Semiring A] [Algebra k A]
    {M : StableHomotopy (isStableCategory_qcoh W.deRham)} (α : A →ₐ[k] End M)
    (hM : M.as.as ∈ zeroCrystals W O) {N : StableHomotopy (isStableCategory_qcoh B.deRham)}
    (β : A →ₐ[k] End N) {η : M ⟶ (hoPull (deRhamMap π)).obj N}
    (hη : (hoPull (deRhamMap π)).IsUniversalArrowTo η)
    (hαβ : ∀ r, (α r : M ⟶ M) ≫ η = η ≫ (hoPull (deRhamMap π)).map (β r : N ⟶ N)) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh P.deRham)) (γ : A →ₐ[k] End G)
      (ε : G ⟶ (hoPull (deRhamMap p)).obj N)
      (j : (hoPull (deRhamMap q)).obj G ≅ (hoPull (deRhamMap w)).obj M),
      G.as.as ∈ zeroCrystals P O' ∧ (hoPull (deRhamMap p)).IsUniversalArrowTo ε ∧
        (∀ r, (γ r : G ⟶ G) ≫ ε = ε ≫ (hoPull (deRhamMap p)).map (β r : N ⟶ N)) ∧
        ∀ r, (hoPull _).map (γ r : G ⟶ G) ≫ j.hom = j.hom ≫ (hoPull _).map (α r : M ⟶ M) := by
  obtain ⟨e'⟩ : Nonempty (hoPull (deRhamMap π) ⋙ hoPull (deRhamMap w) ≅
      hoPull (deRhamMap p) ⋙ hoPull (deRhamMap q)) := ⟨eqToIso
    ((hoPullback_comp w π).trans ((congrArg hoPullback e).trans (hoPullback_comp q p).symm))⟩
  let M' : Discrete PUnit.{1} ⥤ HoCrystals W := (Functor.const _).obj (M : HoCrystals W)
  let N' : Discrete PUnit.{1} ⥤ HoCrystals B := (Functor.const _).obj (N : HoCrystals B)
  let η' : M' ⟶ N' ⋙ hoPullback π := Discrete.natTrans fun _ => η
  obtain ⟨G, j, ε, hG, hε, h⟩ := exists_universal_covered hw hq hS hwS hS' hqS e' (M := M')
    (fun _ => hM) (N := N') η' fun _ => hη
  let G' : StableHomotopy (isStableCategory_qcoh P.deRham) := G.obj ⟨⟨⟩⟩
  let ε' : G' ⟶ (hoPull (deRhamMap p)).obj N := ε.app ⟨⟨⟩⟩
  let j' : (hoPull (deRhamMap q)).obj G' ≅ (hoPull (deRhamMap w)).obj M := j.app ⟨⟨⟩⟩
  have h₀ : (hoPull (deRhamMap q)).map ε' =
      j'.hom ≫ (hoPull (deRhamMap w)).map η ≫ e'.hom.app N := h ⟨⟨⟩⟩
  obtain ⟨γ, h₁, h₂⟩ := exists_algHom_commonPart
    (B := StableHomotopy (isStableCategory_qcoh B.deRham)) (u := hoPull (deRhamMap w))
    (q := hoPull (deRhamMap q)) (G := G') (M := M)
    (fun Y => hqS.bijective_hoPullback_map (N := Y) hq hS' (hG _)) j' α
  exact ⟨G', γ, ε', j', hG _, hε _, fun r => h₂ e' h₀ (hαβ r), h₁⟩

end SatakeTheory.MainEquivalence

end
