import Canon.Lemmas.StableMappingClass.RationalLoop.DegreeOne
import Canon.Lemmas.StableMappingClass.RationalLoop.WeightOne

/-!
# The linear parts of the models

For `n ≥ 1` the linear part of the identity of the model of degree `n` is zero outside degree `n`
and has rank at most one there.

## Main results

* `StableMappingClass.RationalLoop.rankLE_linearPart_cocycleMod`: the bound.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

/-- The underlying space of the rational cochains is contractible onto zero. -/
theorem homotopic_const_cochainMod (n : ℕ) :
    Homotopic (SSet.const (linearMonoid (cochainMod n)).one) (𝟙 (underlying (cochainMod n))) :=
  homotopic_const_cochainSpace ℚ n

/-- The rational cochains have one component. -/
theorem isConnected_cochainMod (n : ℕ) : (linearMonoid (cochainMod n)).IsConnected :=
  zeroClass_eq_of_homotopic_const (homotopic_const_cochainMod n)

/-- The models of positive degree have one component. -/
theorem isConnected_cocycleMod (n : ℕ) : (linearMonoid (cocycleMod (n + 1))).IsConnected := by
  intro v
  let p := underlyingMap (coboundaryProj n)
  have key : ∀ u, mapH p 0 (zeroClass (simplexElt u)) = zeroClass (simplexElt (p.app _ u)) :=
    fun u => by rw [mapH, homolMap_zeroClass, map_simplexElt]
  obtain ⟨u, hu⟩ := (modelSES n).proj_surjective 0 v
  obtain rfl : p.app _ u = v := hu
  refine (key u).symm.trans ((congrArg (mapH p 0) (isConnected_cochainMod n u)).trans
    ((key _).trans ?_))
  exact congrArg zeroClass (congrArg simplexElt (map_zero ((coboundaryProj n).app _).hom))

/-- The linear part vanishes in degree zero. -/
theorem HMonoid.linearPart_zero {L X : SSet.{0}} (A : HMonoid X) (f : L ⟶ X) :
    A.linearPart f 0 = 0 := by
  simp [HMonoid.linearPart, seqCoeff, nodeBasis, Polynomial.coeff_one]

/-- The linear part of a model of positive degree: none outside its degree, at most a line
there. -/
theorem rankLE_linearPart_cocycleMod : ∀ n d : ℕ,
    RankLE ((linearMonoid (cocycleMod (n + 1))).linearPart (𝟙 _) d) (if d = n + 1 then 1 else 0)
  | n, 0 => by
    rw [HMonoid.linearPart_zero]
    exact rankLE_zero.mono (Nat.zero_le _)
  | 0, 1 => by
    rw [if_pos rfl]
    obtain ⟨u, hu⟩ := exists_span_homol_degreeOne
    refine (Submodule.rank_mono (t := ℚ ∙ u) fun x _ => ?_).trans ?_
    · obtain ⟨r, rfl⟩ := hu x
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self u)
    · exact (rank_span_le _).trans (by simp)
  | 0, j + 2 => by
    rw [if_neg (by omega)]
    rw [show (linearMonoid (cocycleMod 1)).linearPart (𝟙 _) (j + 2) = 0 from
      LinearMap.ext fun x => homol_degreeOne_eq_zero j _]
    exact rankLE_zero
  | n + 1, j + 1 => by
    refine (rankLE_linearPart_quo (S := modelSES (n + 1)) (isConnected_cochainMod (n + 1))
      (fun i x => homol_eq_zero_of_homotopic_const (homotopic_const_cochainMod (n + 1)) i x)
      (isConnected_cocycleMod n) (isConnected_cocycleMod (n + 1))
      (rankLE_linearPart_cocycleMod n j)).mono ?_
    split_ifs <;> omega

end StableMappingClass.RationalLoop
