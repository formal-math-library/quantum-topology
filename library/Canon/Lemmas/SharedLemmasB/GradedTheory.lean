/-
The functor on decorated cobordisms and its graded version.
-/
import Canon.CGP.GradedStateSpace
import Canon.CGP.UniversalPairing
import Canon.Lemmas.CGP.InShiftUnion
import Canon.Lemmas.CGP.Keychain.DegreePairing
import Canon.Lemmas.CGP.Keychain.Nontrivial

/-!
# The functor on decorated cobordisms and its graded version

The vector space `V(S)` of a decorated surface occurs as the value `tqftSpace S` of the functor
`tqftFunctor r`, and the graded vector space `CGP.GradedStateSpace S` has the spaces `V(S ⊔ Ŝ_{-m})`
as its parts.  So the parts of the graded vector space, and the maps between them that a decorated
cobordism induces, are values of the functor.  The functor itself is not monoidal, whatever
isomorphisms `V(S) ⊗ V(T) ≅ V(S ⊔ T)` one chooses: they would be natural with respect to the
cylinders over `S` and `T` with the classes of constants, which act trivially on `V(S)` and on
`V(T)` but not always on `V(S ⊔ T)`.

The graded vector spaces are taken over the copy of `ℂ` in the universe of the spaces `V(S)`, since
Mathlib has tensor products of modules in the universe of the ring only.

## Main statements

* `SharedLemmasB.GradedTheory.gradedStateSpace_eq`: the parts of the graded vector space.
* `SharedLemmasB.GradedTheory.isGradedStateMap_iff`: the maps between them.
* `SharedLemmasB.GradedTheory.not_isMonoidalCobordismFunctor`: the functor `V` is not monoidal.
-/

open scoped Manifold ContDiff
open CategoryTheory CGP MonoidalCategory

noncomputable section

namespace SharedLemmasB.GradedTheory

variable {r : ℕ} [NeZero r]

/-- Complex vector spaces as vector spaces over the copy of `ℂ` in the next universe. -/
abbrev overULift : ModuleCat.{1} ℂ ⥤ ModuleCat.{1} (ULift.{1} ℂ) :=
  ModuleCat.restrictScalars (ULift.ringEquiv (R := ℂ)).toRingHom

/-- The part of the degree `m` of the graded vector space of `S` is the value of the functor `V` at
`S ⊔ Ŝ_{-m}`. -/
theorem gradedStateSpace_eq (S : DecoratedSurface r) (m : ℤ) :
    GradedStateSpace S m = overULift.obj (tqftSpace (S.sum (sphere r (-m)))) :=
  rfl

/-- The map of graded vector spaces that a decorated cobordism `M` induces is, in the degree `m`,
the map that the functor `V` takes at the disjoint union of `M` and an identity cylinder of
`Ŝ_{-m}`. -/
theorem isGradedStateMap_iff {S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
    (f : GradedStateSpace S ⟶ GradedStateSpace S') :
    IsGradedStateMap M f ↔ ∀ (m : ℤ) (I : DecoratedCobordism (sphere r (-m)) (sphere r (-m)))
      (X : DecoratedCobordism (S.sum (sphere r (-m))) (S'.sum (sphere r (-m)))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞) →
        M.IsDisjointUnion I X → f m = overULift.map ((tqftFunctor r).1 _ _ X) := by
  constructor
  · intro h m I X hI hX
    obtain ⟨g, hg, hfg⟩ := (h m).2 I X hI hX
    rw [hg.eq_tqftMap] at hfg
    exact ModuleCat.hom_ext (LinearMap.ext hfg)
  · intro h m
    obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r (-m))
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion M I
    exact ⟨⟨I, X, hI, hX⟩, fun I X hI hX => ⟨tqftMap X, isStateMap_tqftMap X, fun x =>
      congrArg (fun g => g.hom x) (h m I X hI hX)⟩⟩

/-- An identity cylinder with the class of a function on the components acts through the map of
that function. -/
private theorem exists_isStateMap_inShift (S : DecoratedSurface r) :
    ∃ I : DecoratedCobordism S S,
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
        ∀ φ, tqftMap (I.inShift (-φ)) = StateSpace.degreeMap S φ := by
  obtain ⟨I, hI, hglue⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right S
  have h : ∀ φ, IsStateMap (I.inShift (-φ)) (StateSpace.degreeMap S φ) := fun φ E _ W X hX =>
    (StateSpace.degreeMap_of φ W).trans
      (((I.isGluing_degreeShift_iff φ).1 (hglue E (W.degreeShift φ))).isDiffeomorphic hX).mk_eq_mk
  exact ⟨I, hI, fun φ => (h φ).eq_tqftMap.symm⟩

/-- **The functor `V` is not monoidal.**  At an odd level `r ≥ 3` there are no isomorphisms that
make the functor `V` on decorated cobordisms monoidal. -/
theorem not_isMonoidalCobordismFunctor (hr : Odd r) (h2 : 2 ≤ r) :
    ¬ ∃ (μ : ∀ S T : DecoratedSurface r,
        overULift.obj (tqftSpace S) ⊗ overULift.obj (tqftSpace T) ≅
          overULift.obj (tqftSpace (S.sum T)))
      (ε : 𝟙_ (ModuleCat.{1} (ULift.{1} ℂ)) ≅
        overULift.obj (tqftSpace (DecoratedSurface.empty r))),
      IsMonoidalCobordismFunctor (fun S => overULift.obj (tqftSpace S))
        (fun M => overULift.map ((tqftFunctor r).1 _ _ M)) μ ε := by
  rintro ⟨μ, ε, h⟩
  have hconst : ∀ (S : DecoratedSurface r) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      StateSpace.degreeMap S (fun _ => a) = LinearMap.id := fun S a =>
    StateSpace.linearMap_ext fun W => by
      have := W.1.2
      exact (StateSpace.degreeMap_of (fun _ => a) W.2).trans
        (congrArg StateSpace.of (W.2.degreeShift_const a))
  have hid : ∀ (S T : DecoratedSurface r) (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      StateSpace.degreeMap (S.sum T) (Fin.append (fun _ => a) fun _ => b) = LinearMap.id := by
    intro S T a b
    obtain ⟨I, hI, hI'⟩ := exists_isStateMap_inShift S
    obtain ⟨J, hJ, hJ'⟩ := exists_isStateMap_inShift T
    obtain ⟨K, hK, hK'⟩ := exists_isStateMap_inShift (S.sum T)
    have hX := (hI.isDisjointUnion_refl hJ hK).inShift_append (-fun _ => a) (-fun _ => b)
    have e : Fin.append (-fun _ : Fin S.numComponentsB => a) (-fun _ : Fin T.numComponentsB => b) =
        -Fin.append (fun _ => a) fun _ => b := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    have h1 := h.μ_natural _ _ _ (e ▸ hX)
    have hmap : ∀ {A : DecoratedSurface r} {M : DecoratedCobordism A A},
        tqftMap M = LinearMap.id ↔ overULift.map ((tqftFunctor r).1 _ _ M) = 𝟙 _ := by
      intro A M
      refine ⟨fun hM => ?_, fun hM => LinearMap.ext fun x => congrArg (fun g => g.hom x) hM⟩
      exact ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun hM x)
    rw [hmap.1 ((hI' _).trans (hconst S a)), hmap.1 ((hJ' _).trans (hconst T b)),
      id_tensorHom_id, Category.id_comp] at h1
    exact (hK' _).symm.trans (hmap.2 ((cancel_epi (μ S T).hom).1
      (h1.symm.trans (Category.comp_id _).symm)))
  obtain ⟨w, f, c, hc, -, hw⟩ := Keychain.exists_linearMap_degreeShift hr h2 one_ne_zero
  have h3 : ∀ x : ℂ, (∀ n : ℤ, x ≠ n) →
      f w = c * Complex.exp (-(2 * x) * (Real.pi * Complex.I)) := by
    intro x hx
    have h4 := hw x 0 (by simpa using hx)
    rw [show StateSpace.degreeMap _ (Keychain.twoValues hr (-1) x 0) = LinearMap.id from
      hid _ _ _ _] at h4
    refine h4.trans (congrArg (fun z => c * Complex.exp z) ?_)
    have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    push_cast
    field_simp
    ring
  have h5 := (h3 (1 / 2) Keychain.half_ne_intCast).symm.trans (h3 (1 / 4) fun n hn =>
    Keychain.half_ne_intCast (2 * n) (by push_cast; linear_combination 2 * hn))
  have h6 : Complex.exp (-(2 * (1 / 2)) * (Real.pi * Complex.I)) = -1 := by
    rw [show -(2 * (1 / 2)) * (Real.pi * Complex.I) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h7 : Complex.exp (-(2 * (1 / 4)) * (Real.pi * Complex.I)) ^ 2 = -1 := by
    rw [← Complex.exp_nat_mul, ← h6]
    congr 1
    push_cast
    ring
  rw [← mul_left_cancel₀ hc h5, h6] at h7
  norm_num at h7

end SharedLemmasB.GradedTheory
