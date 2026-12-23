import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.EmptyDiagram
import Canon.Other.Proofs.LinkHomology.Khovanov.TwoKnot
import Mathlib.Algebra.Group.Hom.Instances

/-!
# The invariant of 2-knots from functoriality up to sign

The empty diagram has one Khovanov generator, in bidegree `(0, 0)`, so its homology is infinite
cyclic and each of its endomorphisms is multiplication by an integer. If the maps of closed
surfaces exist and are determined up to sign, the absolute value of this integer is an invariant.
-/

noncomputable section

open scoped DirectSum

namespace Canon.LinkHomology

/-- An endomorphism of a group isomorphic to the integers is multiplication by one integer. -/
lemma existsUnique_zsmul_id {A : Type*} [AddCommMonoid A] [Module ℤ A] (e : A ≃+ ℤ)
    (f : A →+ A) : ∃! m : ℤ, f = m • AddMonoidHom.id A := by
  have hsmul : ∀ (m : ℤ) (x : A), e (m • x) = m * e x := fun m x => by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_smul, one_smul, map_add, ih, add_mul, one_mul]
    | pred n ih =>
      have h : e ((-(n : ℤ) - 1) • x) + e x = e ((-(n : ℤ)) • x) := by
        rw [← map_add]
        congr 1
        nth_rw 2 [← one_smul ℤ x]
        rw [← add_smul, sub_add_cancel]
      rw [ih] at h
      linarith
  refine ⟨e (f (e.symm 1)), AddMonoidHom.ext fun x => e.injective ?_, fun m hm => ?_⟩
  · have h := map_zsmul ((e.toAddMonoidHom.comp f).comp e.symm.toAddMonoidHom) (e x) 1
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, hsmul]
    simpa [mul_comm] using h
  · simp [hm, hsmul]

/-- The numerical invariant of 2-knots follows from the maps of closed surfaces once each surface
has one and any two of one surface agree up to sign. -/
theorem exists_natAbs_invariant_of_maps
    (hex : ∀ S : LinkCobordism (Link.unlink 0) (Link.unlink 0),
      ∃ (J : S.Representation) (f : _), J.IsEmptyLinkMap ℤ f)
    (hsign : ∀ (S : LinkCobordism (Link.unlink 0) (Link.unlink 0)) (J J' : S.Representation)
      (f f' : _), J.IsEmptyLinkMap ℤ f → J'.IsEmptyLinkMap ℤ f' → f = f' ∨ f = (-1 : ℤ) • f') :
    Nonempty ((⨁ p : ℤ × ℤ, khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2) ≃+ ℤ) ∧
      ∃ N : LinkCobordism (Link.unlink 0) (Link.unlink 0) → ℕ,
        (∀ (S : LinkCobordism (Link.unlink 0) (Link.unlink 0)) (J : S.Representation) (f : _),
          J.IsEmptyLinkMap ℤ f →
            (∃! m : ℤ, f = m • AddMonoidHom.id _) ∧
              ∀ m : ℤ, f = m • AddMonoidHom.id _ → m.natAbs = N S) ∧
          ∀ S T, S.IsIsotopicRelBoundary T → N S = N T := by
  obtain ⟨e⟩ := totalKhovanovHomology_empty
  choose J₀ f₀ hf₀ using hex
  choose m hm hu using fun S => existsUnique_zsmul_id e (f₀ S)
  have key : ∀ S T, S.IsIsotopicRelBoundary T → ∀ (J : T.Representation) (f : _),
      J.IsEmptyLinkMap ℤ f → ∀ n : ℤ, f = n • AddMonoidHom.id _ → n.natAbs = (m S).natAbs := by
    intro S T hT J f hf n hn
    have hf' : LinkCobordism.Representation.IsEmptyLinkMap ℤ
        ({ J with isotopic := hT.trans J.isotopic } : S.Representation) f := hf
    rcases hsign S _ _ f (f₀ S) hf' (hf₀ S) with h | h
    · rw [hu S n (h.symm.trans hn)]
    · rw [← hu S (-n) (AddMonoidHom.ext fun x => ?_), Int.natAbs_neg]
      have hx := DFunLike.congr_fun h x
      rw [hn] at hx
      simpa [smul_smul] using (congrArg (fun y => (-1 : ℤ) • y) hx).symm
  refine ⟨⟨e⟩, fun S => (m S).natAbs, fun S J f hf =>
    ⟨existsUnique_zsmul_id e f, key S S (.refl S) J f hf⟩, fun S T hT => ?_⟩
  exact (key S T hT (J₀ T) (f₀ T) (hf₀ T) (m T) (hm T)).symm

end Canon.LinkHomology

end
