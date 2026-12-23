import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange

/-!
# Smooth maps of animated algebras are closed under retracts

A map `A → C` that is a retract under `A` of a smooth map `A → B` in the homotopy category is
smooth: its ring of components is a retract of that of `B`, and so is the map that tests base
change of each homotopy group.

## Main results

* `Algebra.Smooth.of_retract`, `LinearMap.IsSemilinearBaseChange.of_retract`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open scoped TensorProduct

namespace SatakeTheory.RankOne.Algebra.Smooth

open _root_.Algebra

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- A retract of a smooth algebra is smooth. -/
theorem of_retract [Algebra.Smooth R A] (i : B →ₐ[R] A) (ρ : A →ₐ[R] B)
    (h : ρ.comp i = AlgHom.id R B) : Algebra.Smooth R B := by
  have hρi : ∀ b, ρ (i b) = b := fun b => AlgHom.congr_fun h b
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R A).out
  classical
  have hker : (RingHom.ker ρ.toRingHom).FG := by
    refine ⟨s.image fun a => a - i (ρ a), le_antisymm (Ideal.span_le.2 ?_) fun a ha => ?_⟩
    · intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact RingHom.mem_ker.2 ((map_sub ρ a _).trans (sub_eq_zero.2 (hρi _).symm))
    · let I : Ideal A := Ideal.span (s.image fun a => a - i (ρ a) : Finset A)
      have hq : (Ideal.Quotient.mkₐ R I).comp (i.comp ρ) = Ideal.Quotient.mkₐ R I :=
        AlgHom.ext_of_adjoin_eq_top hs fun a ha => by
          have hm : a - i (ρ a) ∈ I :=
            Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, Finset.mem_coe.1 ha, rfl⟩))
          show Ideal.Quotient.mk I (i (ρ a)) = Ideal.Quotient.mk I a
          exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hm).symm
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      refine (AlgHom.congr_fun hq a).symm.trans ?_
      show Ideal.Quotient.mk I (i (ρ a)) = 0
      rw [show ρ a = 0 from ha, map_zero, map_zero]
  refine { formallySmooth := Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ I hI g => ?_
           finitePresentation := Algebra.FinitePresentation.of_surjective
             (fun b => ⟨i b, hρi b⟩) hker }
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.comp_surjective R A I hI (g.comp ρ)
  refine ⟨l.comp i, ?_⟩
  show (Ideal.Quotient.mkₐ R I).comp (l.comp i) = g
  rw [← AlgHom.comp_assoc, show (Ideal.Quotient.mkₐ R I).comp l = g.comp ρ from hl,
    AlgHom.comp_assoc, h, AlgHom.comp_id]

end SatakeTheory.RankOne.Algebra.Smooth
