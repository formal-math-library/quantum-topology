/-
The classes of the ends of a cable space with two holes.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.Pants
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Homology

/-!
# The classes of a pattern of two holes

In a cable space with two holes all three parallels are the fibre, up to one sign, and the
meridian of the outer end is the sum of those of the holes.

## Main results

* `SeibergWitten.TorsionSide.TorusTubes.exists_endMatching_pants_classes`: the relations.
-/

open scoped Manifold ContDiff
open Set SingularHomology Manifold3.EightResolution

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The two classes of one turn of the circle agree. -/
theorem circleGenerator_eq :
    Manifold3.EightResolution.circleGenerator = integralH1.circleGenerator :=
  (LinearEquiv.symm_apply_eq circleH1Equiv).2
    integralH1.circleHomologyOneEquiv_circleGenerator.symm

/-- A turn on a torus carried along a matching, when the change of coordinates turns a power of
it into one of the other piece. -/
theorem EndMatching.zsmul_homologyEquiv_classMap {E M : TorusManifold} (F : EndMatching E M)
    (e : Fin M.numEnds) (γ δ : C(Circle, Torus)) (d : ℤ)
    (h : ∀ w, F.torusMap e (δ w) = γ (w ^ d)) :
    d • F.homologyEquiv (E.classMap (integralH1.map (E.torus (F.ends e))
        (integralH1.map γ integralH1.circleGenerator))) =
      M.classMap (integralH1.map (M.torus e) (integralH1.map δ integralH1.circleGenerator)) := by
  have hc : (⟨F.torusMap e, (F.torusMap e).continuous⟩ : C(Torus, Torus)).comp δ =
      γ.comp (Circle.zpowMap d) := ContinuousMap.ext h
  rw [← F.map_comp_torus e, integralH1.map_comp_apply (F.map.comp (E.torus (F.ends e))),
    ← integralH1.map_comp_apply (⟨F.torusMap e, (F.torusMap e).continuous⟩ : C(Torus, Torus)),
    hc, integralH1.map_comp_apply γ, integralH1.map_zpowMap_circleGenerator, map_zsmul,
    map_zsmul, map_zsmul, integralH1.map_comp_apply]
  rfl

namespace TorusTubes

variable {A : TorusManifold} {n : ℕ} (T : TorusTubes A n) (i : Fin n) (ρ : EndProfile)

/-- **The classes of the ends of a two-holed cable space.** -/
theorem exists_endMatching_pants_classes :
    ∃ (F : EndMatching (T.cableSpace i ρ PlanePattern.pants) Pants.piece) (σ : ℤˣ),
      (∃ ε : Bool, F.torusMap = pantsTorusMap ε) ∧
      (∀ x, (T.cableSpace i ρ PlanePattern.pants).classMap
          (integralH1.map ((T.cableSpace i ρ PlanePattern.pants).torus x)
            (integralH1.map torusAxisFst integralH1.circleGenerator)) =
        (σ : ℤ) • F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ∧
      (T.cableSpace i ρ PlanePattern.pants).classMap
          (integralH1.map ((T.cableSpace i ρ PlanePattern.pants).torus
              (T.outerEnd i ρ PlanePattern.pants))
            (integralH1.map torusAxisSnd integralH1.circleGenerator)) =
        (T.cableSpace i ρ PlanePattern.pants).classMap
            (integralH1.map ((T.cableSpace i ρ PlanePattern.pants).torus
                (finSumFinEquiv (Sum.inl 0)))
              (integralH1.map torusAxisSnd integralH1.circleGenerator)) +
          (T.cableSpace i ρ PlanePattern.pants).classMap
            (integralH1.map ((T.cableSpace i ρ PlanePattern.pants).torus
                (finSumFinEquiv (Sum.inl 1)))
              (integralH1.map torusAxisSnd integralH1.circleGenerator)) := by
  obtain ⟨ε, F, hends, hmap⟩ := T.exists_endMatching_pants i ρ
  let σ : ℤˣ := bif ε then -1 else 1
  refine ⟨F, σ, ⟨ε, hmap⟩, ?_, ?_⟩
  all_goals
    have hinv : ∀ z : Circle, (bif ε then z⁻¹ else z) = z ^ (σ : ℤ) := fun z => by
      cases ε <;> simp [σ]
    have hT : ∀ x, F.torusMap (Pants.endIndex x) =
        Sum.elim (fun _ => torusFlip ε) ![torusFlip ε, torusFlipSwap ε] x := fun x => by
      rw [hmap, pantsTorusMap, Pants.endIndex.symm_apply_apply]
    have he₁ : F.ends (Pants.endIndex (Sum.inl 0)) = finSumFinEquiv (Sum.inl (1 : Fin 2)) := by
      rw [hends, pantsEnds, Equiv.trans_apply, Pants.endIndex.symm_apply_apply]
      rfl
    have he₀ : F.ends (Pants.endIndex (Sum.inr 0)) = finSumFinEquiv (Sum.inl (0 : Fin 2)) := by
      rw [hends, pantsEnds, Equiv.trans_apply, Pants.endIndex.symm_apply_apply]
      rfl
    have he : F.ends (Pants.endIndex (Sum.inr 1)) = T.outerEnd i ρ PlanePattern.pants := by
      rw [hends, pantsEnds, Equiv.trans_apply, Pants.endIndex.symm_apply_apply]
      rfl
  · intro x
    obtain ⟨e, rfl⟩ := F.ends.surjective x
    obtain ⟨y, rfl⟩ := Pants.endIndex.surjective e
    refine F.homologyEquiv.injective ?_
    rw [map_zsmul, F.homologyEquiv.apply_symm_apply]
    have key : ∀ (δ : C(Circle, Torus)),
        (∀ w, F.torusMap (Pants.endIndex y) (δ w) = torusAxisFst (w ^ (σ : ℤ))) →
        Pants.piece.classMap (integralH1.map (Pants.piece.torus (Pants.endIndex y))
            (integralH1.map δ integralH1.circleGenerator)) =
          Pants.homologyEquiv.symm (0, 0, 1) →
        F.homologyEquiv ((T.cableSpace i ρ PlanePattern.pants).classMap
            (integralH1.map ((T.cableSpace i ρ PlanePattern.pants).torus
              (F.ends (Pants.endIndex y)))
            (integralH1.map torusAxisFst integralH1.circleGenerator))) =
          (σ : ℤ) • Pants.homologyEquiv.symm (0, 0, 1) := fun δ hδ hclass => by
      rw [← hclass, ← F.zsmul_homologyEquiv_classMap _ _ δ _ hδ, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul]
    rcases y with y | y
    · obtain rfl : y = 0 := Subsingleton.elim _ _
      refine key torusAxisFst (fun w => ?_)
        (circleGenerator_eq ▸ Pants.classMap_tubeEnd_torusAxisFst)
      rw [hT]
      exact Prod.ext (hinv w) rfl
    obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    · refine key torusAxisFst (fun w => ?_)
        (circleGenerator_eq ▸ Pants.classMap_zeroEnd_torusAxisFst)
      rw [hT]
      exact Prod.ext (hinv w) rfl
    · refine key torusAxisSnd (fun w => ?_)
        (circleGenerator_eq ▸ Pants.classMap_farEnd_torusAxisSnd)
      rw [hT]
      exact Prod.ext (hinv w) rfl
  · have hone : (bif ε then (1 : Circle)⁻¹ else 1) = 1 := by cases ε <;> simp
    have h₀ := F.zsmul_homologyEquiv_classMap (Pants.endIndex (Sum.inr 0)) torusAxisSnd
      torusAxisSnd 1 fun w => by rw [hT, zpow_one]; exact Prod.ext hone rfl
    have h₁ := F.zsmul_homologyEquiv_classMap (Pants.endIndex (Sum.inl 0)) torusAxisSnd
      torusAxisSnd 1 fun w => by rw [hT, zpow_one]; exact Prod.ext hone rfl
    have h := F.zsmul_homologyEquiv_classMap (Pants.endIndex (Sum.inr 1)) torusAxisSnd
      torusAxisFst 1 fun w => by rw [hT, zpow_one]; exact Prod.ext hone rfl
    rw [one_smul, he₀, ← circleGenerator_eq, Pants.classMap_zeroEnd_torusAxisSnd] at h₀
    rw [one_smul, he₁, ← circleGenerator_eq, Pants.classMap_tubeEnd_torusAxisSnd] at h₁
    rw [one_smul, he, ← circleGenerator_eq, Pants.classMap_farEnd_torusAxisFst] at h
    refine F.homologyEquiv.injective ?_
    rw [← circleGenerator_eq, map_add, h, h₀, h₁, ← map_add]
    rfl

end TorusTubes

end SeibergWitten.TorsionSide

end
