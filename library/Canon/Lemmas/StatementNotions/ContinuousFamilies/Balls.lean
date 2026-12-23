/-
Continuous families of piecewise-linear homeomorphisms of a ball.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Basic
import Canon.Lemmas.StatementNotions.PLHomeoGroup.AlexanderTrick

/-!
# Continuous families of homeomorphisms of a ball

By Alexander's trick the piecewise-linear homeomorphisms of a ball that fix the boundary form a
contractible space, and so do their piecewise-linear families.  So it makes no difference for the
homology whether a family of homeomorphisms has to be piecewise linear in its parameter.

## Main results

* `PLBlob.quasiIso_homeoChainsInclusion_of_isBall`: for a ball `X`, the inclusion of the complex
  `homeoChains K X X 1` in the complex of all singular chains on the space of homeomorphisms is a
  quasi-isomorphism.
-/

open AlgebraicTopology CategoryTheory Function Limits
open SimplicialObject.Augmented

universe w

noncomputable section

namespace PLBlob

variable {k : ℕ} {X : Manifold (k + 1)}

namespace AlexanderTrick

variable {m n : ℕ}

/-- If the members of a family are piecewise linear, then so are those of its cone. -/
theorem isPL_cone {f : stdSimplex ℝ (Fin (n + 1)) → cube m → cube m} (hf : ∀ t, IsPL (f t))
    (hfix : ∀ t x, (∃ i, x.1 i = 0 ∨ x.1 i = 1) → f t x = x) (s) : IsPL (cone f s) := by
  obtain ⟨u, t, rfl⟩ := exists_join s
  have h : cone f (join u t) = cone (fun _ => f t) (join u t) :=
    funext fun y => Subtype.ext ((cone_join f u t y).trans (cone_join (fun _ => f t) u t y).symm)
  exact h ▸ (isPLFamily_cone (hf t).isPLFamily fun _ => hfix t).isPL _

open continuousHomeoSimplices in
/-- The **contraction** of the continuous families of homeomorphisms of a ball that fix the
boundary. -/
def continuousHomeoContraction (e : X.Homeo (cubeManifold (k + 1))) :
    (augmented (continuousHomeoSimplices X X 1)).ExtraDegeneracy :=
  contraction (ev := fun σ t => e ∘ eval σ t ∘ e.symm)
    (fun _ σ τ h => continuousHomeoSimplices.ext (funext fun t => funext fun x => by
      simpa using congrFun₂ h t (e x)))
    (fun _ _ _ => rfl)
    (c := fun σ => mk (ballCone e (eval σ))
      (e.symm.isPL.continuous.comp ((continuous_cone (f := fun t => e ∘ eval σ t ∘ e.symm)
        (e.isPL.continuous.comp ((continuous_uncurry_eval σ).comp
          (continuous_id.prodMap e.symm.isPL.continuous))) (apply_eq_self e (eval_incl σ))).comp
            (continuous_id.prodMap e.isPL.continuous)))
      (fun s => e.symm.isPL.comp ((isPL_cone (fun t => e.isPL.comp ((isPL_eval σ t).comp
        e.symm.isPL)) (apply_eq_self e (eval_incl σ)) s).comp e.isPL))
      (bijective_ballCone e (bijective_eval σ)) (ballCone_incl e (eval_incl σ)))
    (fun _ => funext fun _ => funext fun y =>
      (e.apply_symm_apply _).trans (congrArg _ (e.apply_symm_apply y)))
    (mk (fun _ => id) continuous_snd (fun _ => isPL_id) (fun _ => bijective_id) fun _ _ => rfl)
    (funext fun _ => funext e.apply_symm_apply)

end AlexanderTrick

/-- A map of augmented simplicial objects with extra degeneracies that is an isomorphism of the
augmentations induces a quasi-isomorphism. -/
theorem quasiIso_map_of_extraDegeneracy {C : Type*} [Category* C] [Abelian C]
    {A B : SimplicialObject.Augmented C} (f : A ⟶ B) [IsIso (point.map f)]
    (a : A.ExtraDegeneracy) (b : B.ExtraDegeneracy) :
    QuasiIso ((alternatingFaceMapComplex C).map (drop.map f)) := by
  have : QuasiIso (AlternatingFaceMapComplex.ε.app A) := a.homotopyEquiv.quasiIso_hom
  have : QuasiIso (AlternatingFaceMapComplex.ε.app B) := b.homotopyEquiv.quasiIso_hom
  have : IsIso ((point ⋙ ChainComplex.single₀ C).map f) :=
    inferInstanceAs (IsIso ((ChainComplex.single₀ C).map (point.map f)))
  have h : QuasiIso ((drop ⋙ alternatingFaceMapComplex C).map f ≫
      AlternatingFaceMapComplex.ε.app B) :=
    AlternatingFaceMapComplex.ε.naturality f ▸ quasiIso_comp _ _
  exact quasiIso_of_comp_right (hφφ' := h)

/-- For a ball `X`, the inclusion of the chains on the piecewise-linear families of homeomorphisms
that fix the boundary in **all singular chains** on the space of these homeomorphisms is a
quasi-isomorphism. -/
theorem quasiIso_homeoChainsInclusion_of_isBall (K : Type w) [CommRing K] (hX : X.IsBall) :
    QuasiIso (homeoChainsInclusion K X) := by
  obtain ⟨e⟩ := hX
  let F := uliftFunctor.{w, 0} ⋙ sigmaConst.obj (ModuleCat.of K K)
  let i : AlexanderTrick.augmented (homeoSimplices X X 1) ⟶
      AlexanderTrick.augmented (continuousHomeoSimplices X X 1) :=
    { left := ((SimplicialObject.whiskering _ _).obj (forget MonCat)).map (homeoMonoidInclusion X)
      right := 𝟙 _ }
  let i' := ((whiskering _ _).obj F).map i
  have : IsIso (point.map i') := inferInstanceAs (IsIso (F.map (𝟙 _)))
  exact quasiIso_map_of_extraDegeneracy i' ((AlexanderTrick.homeoContraction e).map F)
    ((AlexanderTrick.continuousHomeoContraction e).map F)

end PLBlob

end
