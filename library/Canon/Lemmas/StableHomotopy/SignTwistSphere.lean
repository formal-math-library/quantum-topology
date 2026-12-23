import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.Lemmas.StableHomotopy.HalfLoop
import Canon.Lemmas.StableHomotopy.LoopSuspension
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# The twists of the sphere spectrum by `γ` and by `δ` differ

The generator of `ℤ/2` moves the loop that runs around in the first half of the time and then
rests to one loop in `S^γ` and to another in `S^δ`, so the two `ℤ/2`-spectra are not equal.
-/

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace GSpectrum

/-- The twists of the sphere spectrum with the trivial action by `γ` and by `δ` act differently on
some loop. -/
theorem exists_gammaTwist_act_ne_deltaTwist :
    ∃ p : Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
        (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0),
      (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).act 0 (-1) p ≠
        (deltaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).act 0 (-1) p := by
  let e : SequentialSpectrum.sphereSpectrum.{0}.space 0 :=
    SequentialSpectrum.SmashSphere.mk (fun _ => 0) ⟨true⟩
  have he : e ≠ SequentialSpectrum.sphereSpectrum.{0}.base 0 := fun h => by
    rcases SequentialSpectrum.SmashSphere.mk_eq_base_iff.1 h with ⟨i, -⟩ | h
    · exact i.elim0
    · exact Bool.noConfusion (congrArg ULift.down h)
  have h8 : ((1 / 8 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h4 : ((1 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨SequentialSpectrum.halfLoop SequentialSpectrum.sphereSpectrum.{0} 0 e,
    fun h => ?_⟩
  have key := congrArg (fun q : Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
    (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) => q ⟨1 / 8, h8⟩) h
  have l : ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).suspension.act 0 (-1)
      (SequentialSpectrum.halfLoop SequentialSpectrum.sphereSpectrum.{0} 0 e
        (signReflection (-1) ⟨1 / 8, h8⟩)) =
      SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 :=
    (congrArg (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).suspension.act 0 (-1))
      (SequentialSpectrum.halfLoop_apply_of_lt _ 0 e _ (by
        show (1 / 2 : ℝ) < 1 - 1 / 8
        norm_num))).trans
      (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).suspension.act_base 0 (-1))
  have r : ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).smashSign.act 0 (-1)
      (SequentialSpectrum.halfLoop SequentialSpectrum.sphereSpectrum.{0} 0 e
        ⟨1 / 8, h8⟩) =
      SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0
        (e, unitInterval.symm ⟨1 / 4, h4⟩) :=
    congrArg (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).smashSign.act 0 (-1))
      (SequentialSpectrum.halfLoop_apply_of_le _ 0 e ⟨1 / 8, h8⟩ ⟨1 / 4, h4⟩
        (by norm_num) (by norm_num))
  exact SequentialSpectrum.suspensionMk_ne_base he
    (fun h0 => absurd (congrArg Subtype.val h0) (by
      show ¬ ((1 : ℝ) - 1 / 4 = 0)
      norm_num))
    (fun h1 => absurd (congrArg Subtype.val h1) (by
      show ¬ ((1 : ℝ) - 1 / 4 = 1)
      norm_num))
    (r.symm.trans (key.symm.trans l))

/-- The twists of the sphere spectrum with the trivial action by `γ` and by `δ` are different
`ℤ/2`-spectra. -/
theorem deltaTwist_sphereSpectrum_ne_gammaTwist :
    ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).deltaTwist ≠
      ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).gammaTwist := fun h2 => by
  obtain ⟨p, hp⟩ := exists_gammaTwist_act_ne_deltaTwist
  have h3 : ∀ {s : SequentialSpectrum.{0}} {a₁ a₂ : ∀ n, ℤˣ → s.space n → s.space n}
      {b₁ c₁ d₁ e₁ f₁ b₂ c₂ d₂ e₂ f₂},
      (⟨s, a₁, b₁, c₁, d₁, e₁, f₁⟩ : GSpectrum.{0} ℤˣ) = ⟨s, a₂, b₂, c₂, d₂, e₂, f₂⟩ →
        a₁ = a₂ := fun e => by cases e; rfl
  exact hp (congrFun (congrFun (congrFun (h3 h2) 0) (-1)) p).symm

/-- The generator of `ℤ/2` does not act trivially on the twist of the sphere spectrum by `γ`. -/
theorem exists_gammaTwist_act_ne :
    ∃ p : (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).space 0,
      (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).act 0 (-1) p ≠ p := by
  let e : SequentialSpectrum.sphereSpectrum.{0}.space 0 :=
    SequentialSpectrum.SmashSphere.mk (fun _ => 0) ⟨true⟩
  have he : e ≠ SequentialSpectrum.sphereSpectrum.{0}.base 0 := fun h => by
    rcases SequentialSpectrum.SmashSphere.mk_eq_base_iff.1 h with ⟨i, -⟩ | h
    · exact i.elim0
    · exact Bool.noConfusion (congrArg ULift.down h)
  have hne : SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 e ≠
      Path.symm (SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 e) :=
    fun h => by
      have h4 : ((1 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have key := congrArg (fun p : Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
        (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) => p ⟨1 / 4, h4⟩) h
      have hne : ¬ SequentialSpectrum.sphereSpectrum.{0}.IsCollapsed I {0, 1} 0
          (e, (⟨1 / 4, h4⟩ : I)) := by
        rintro (h' | h' | h')
        · exact he h'
        · exact absurd (congrArg Subtype.val h') (by norm_num)
        · exact absurd (congrArg Subtype.val (Set.mem_singleton_iff.1 h')) (by norm_num)
      have h2 := SequentialSpectrum.smashSpace_mk_injective_of_not_isCollapsed _ I {0, 1} 0 hne key
      have h3 : ((1 / 4 : ℝ)) = 1 - 1 / 4 := congrArg (fun q : _ × I => (q.2 : ℝ)) h2
      norm_num at h3
  exact ⟨SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 e,
    fun h => hne h.symm⟩

end GSpectrum
