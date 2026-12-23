import Canon.Other.Proofs.FiniteType.Clasper.AkEquivalence
import Canon.Other.Proofs.FiniteType.SurfaceStringLink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.AkComposite
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Assembly
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Event
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.Base
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SideMove
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Images
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Trees
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Transfer
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Model
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Nilpotent

/-!
# The group of string links in a surface up to A_k-equivalence

The statement of `Canon.FiniteType.SurfaceStringLink.Statements` is proved: the classes form a
finitely generated nilpotent group under composition.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- String links in a compact connected oriented surface compose, and up to `A_k`-equivalence
they form a finitely generated nilpotent group under composition.
Route: the source prints no proof and refers to its Theorem 5.4. Departure: clasper calculus is
replaced by box moves. String links are, up to isotopy, images of tangles in a slab off fixed
lines, and two sides of the slab realise composition on the two sides (`exists_slabModel`);
composition respects `A_k`-equivalence (`SurfaceStringLink.isAkEquivalent_of_isComposite`).
Tangles congruent modulo box moves of weight `2 * k` have `A_k`-equivalent images
(`SlabMap.isAkEquivalent_of_isCongruent_two_mul`), any two tangles are congruent modulo weight
one (`SlabTangle.isCongruent_one`), moves with the same finitely many possible data agree up to
heavier moves (`SlabTangle.IsDataMove.isCongruent`), and a move acts up to heavier ones as
composition with one string link (`SlabMap.Realises.exists_composite`); so the weights give
finitely generated central levels (`SurfaceStringLink.exists_group_of_slabMap`). -/
theorem surfaceStringLink_akClasses_fg_nilpotent_proved {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)) {n : ℕ} (x : Fin n → S)
    (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x) {k : ℕ} (hk : 1 ≤ k) :
    (∀ γ γ' : SurfaceStringLink I x, ∃ γ'', γ.IsComposite γ' γ'') ∧
      ∃ _ : Group (Quot fun γ γ' : SurfaceStringLink I x =>
          γ.toProperLink.IsAkEquivalent o k γ'.toProperLink),
        (∀ γ γ' γ'' : SurfaceStringLink I x, γ.IsComposite γ' γ'' →
          (Quot.mk _ γ * Quot.mk _ γ' : Quot fun g g' : SurfaceStringLink I x =>
              g.toProperLink.IsAkEquivalent o k g'.toProperLink) = Quot.mk _ γ'') ∧
        Group.IsNilpotent (Quot fun g g' : SurfaceStringLink I x =>
          g.toProperLink.IsAkEquivalent o k g'.toProperLink) ∧
        Group.FG (Quot fun g g' : SurfaceStringLink I x =>
          g.toProperLink.IsAkEquivalent o k g'.toProperLink) := by
  refine ⟨SurfaceStringLink.exists_isComposite hx hxi, ?_⟩
  obtain ⟨h, F, hsurj, top, bot, ht, hb⟩ := exists_slabModel o x hx hxi
  exact SurfaceStringLink.exists_group_of_slabMap hx hxi F
    (SurfaceStringLink.isAkEquivalent_of_isComposite hx hxi)
    F.exists_isImage hsurj
    (fun w hw γ γ' L L' hL hL' hc => F.isAkEquivalent_of_isCongruent_two_mul hk hw hc hL hL')
    (fun w _ _ hm => hm.symm) SlabTangle.isCongruent_one
    (fun N d γ γ' δ δ' hi hγ hδ => hγ.isCongruent hδ hi)
    (fun _ _ _ _ hm δ => hm.transfer δ)
    (fun N d => ht.exists_composite F.exists_isImage N d)
    fun N d => hb.exists_composite F.exists_isImage N d

end Canon
