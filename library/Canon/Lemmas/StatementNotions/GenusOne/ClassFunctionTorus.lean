/-
Class functions of a reductive group are determined by their values on a maximal torus.
-/
import Canon.Lemmas.Comodule.Tannaka.FixedWeights
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Weights.Module
import Canon.Lemmas.SatakeCategory.DualGroup.ClassFunctions

/-!
# Class functions on a torus

Lemmas only: a class function of a group with a triangular frame vanishes if it vanishes on the
torus.  The irreducible representations have distinct highest weights.

## Main results

* `StatementNotions.GenusOne.eq_zero_of_mem_classFunctions`
-/

noncomputable section

open CategoryTheory RootPairing HopfAlgebra SatakeCategory FurtherTheory.GinzburgKazhdan

universe u v w

namespace StatementNotions.GenusOne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} (F : TriangularFrame φ b)
  [CharZero k] [Module.Free ℤ X] [IsAlgClosed k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Fintype ι] [P.IsReduced]

include F

/-- **A class function that vanishes on the torus is zero.** -/
theorem eq_zero_of_mem_classFunctions (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M) {f : H}
    (hf : f ∈ classFunctions k H) (h0 : φ f = 0) : f = 0 := by
  let D := {l : X // ∃ M : FDComod k H, Simple M ∧ ∃ v : M, v ≠ 0 ∧ (F.weightRep M).IsSingular l v}
  let W : D → FDComod k H := fun l => l.2.choose
  have hW (l : D) : Simple (W l) := l.2.choose_spec.1
  have hv (l : D) : ∃ v : W l, v ≠ 0 ∧ (F.weightRep (W l)).IsSingular l.1 v := l.2.choose_spec.2
  let r : X → X → Prop := fun x y => y - x ∈ b.flip.corootCone
  have : IsPartialOrder X r :=
    { refl := fun x => by simp [r]
      trans := fun x y z h h' => by
        simpa only [r, sub_add_sub_cancel] using add_mem h' h
      antisymm := fun x y h h' => by
        obtain ⟨ρ, hρ, -⟩ := exists_height (b := b)
        by_contra hne
        have h1 := hρ _ h (sub_ne_zero.2 (Ne.symm hne))
        have h2 := hρ _ h' (sub_ne_zero.2 hne)
        rw [map_sub, LinearMap.sub_apply] at h1 h2
        omega }
  have hle (l : D) (χ : X) (h : FDComod.weightSpace φ (W l) χ ≠ ⊥) : r χ l.1 := by
    obtain ⟨v, hv0, hv⟩ := hv l
    exact sub_mem_corootCone_of_wt_ne_bot (TriangularFrame.simple_iff_isSimple.1 (hW l)) hv hv0 h
  have htop (l : D) : FDComod.weightSpace φ (W l) l.1 ≠ ⊥ := by
    obtain ⟨v, hv0, hv⟩ := hv l
    exact (Submodule.ne_bot_iff _).2 ⟨v, hv.mem, hv0⟩
  have : IsReduced H := isReduced_of_charZero (k := k)
  refine SatakeCategory.eq_zero_of_mem_classFunctions W φ (fun i j ⟨e⟩ => ?_) (fun Z hZ => ?_) hss
    (linearIndependent_map_character φ W Subtype.val Subtype.val_injective r htop hle) hf h0
  · exact Subtype.ext (antisymm_of r (hle j i (FDComod.weightSpace_ne_bot_of_iso φ e (htop i)))
      (hle i j (FDComod.weightSpace_ne_bot_of_iso φ e.symm (htop j))))
  · have := (TriangularFrame.simple_iff_isSimple (F := F).1 hZ).nontrivial
    obtain ⟨l, v, hs, -, hs0⟩ := Base.WeightRep.exists_singular (F.weightRep Z).isStable_top
      top_ne_bot
    let j : D := ⟨l, Z, hZ, v, hs0, hs⟩
    obtain ⟨x, hx0, hx⟩ := hv j
    exact ⟨j, TriangularFrame.nonempty_iso_of_isSingular hs hs0 hx hx0⟩

end StatementNotions.GenusOne

end
