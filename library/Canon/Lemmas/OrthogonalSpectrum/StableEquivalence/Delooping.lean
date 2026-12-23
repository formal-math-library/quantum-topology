import Canon.Lemmas.ComplementaryLemmas.SymmetricProducts.CubeSign
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.ShiftedLoop
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.SphereCube
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.StableClass

/-!
# The homotopy groups of the shifted loop spectrum

The map `X → RX` to the shifted loop spectrum is, on the sets `π_d(Xₙ)`, the stabilisation to
`π_{d+1}(Xₙ₊₁) ≅ π_d((RX)ₙ)`.

## Main results

* `OrthogonalSpectrum.deloop`: the bijection `π_d((RX)ₙ) → π_{d+1}(Xₙ₊₁)`.
* `OrthogonalSpectrum.deloop_levelMap`, `OrthogonalSpectrum.deloop_stabMap`: it turns the map
  `X → RX` into the stabilisation, and commutes with stabilisations.
-/

open CategoryTheory OnePoint FurtherTheory FurtherTheory.StableConjugation DeltaGeneratedQuillen
open ComplementaryLemmas.OrthogonalSmash ComplementaryLemmas.SymmetricProducts FurtherNotions.StableSign
open scoped unitInterval Topology.Homotopy Matrix

noncomputable section

namespace OrthogonalSpectrum

variable {X Y : OrthogonalSpectrum.{0}} {d n : ℕ}

/-- The action of an orthogonal matrix on `π_d(Xₙ)`. -/
def actClass (C : Matrix.orthogonalGroup (Fin n) ℝ) (x : LevelClass X d n) : LevelClass X d n :=
  piMap ⟨X.act n C, (X.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩
    (X.act_base n C) d x

theorem actClass_mul (C D : Matrix.orthogonalGroup (Fin n) ℝ) (x : LevelClass X d n) :
    actClass (C * D) x = actClass C (actClass D x) := by
  induction x using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => X.act_mul _ _ _ _)

theorem actClass_one (x : LevelClass X d n) : actClass 1 x = x := by
  induction x using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => X.act_one _ _)

theorem bijective_actClass (C : Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.Bijective (actClass C : LevelClass X d n → _) :=
  Function.bijective_iff_has_inverse.2 ⟨actClass C⁻¹,
    fun x => by rw [← actClass_mul, inv_mul_cancel, actClass_one],
    fun x => by rw [← actClass_mul, mul_inv_cancel, actClass_one]⟩

/-- The exchange of the first coordinate with the others, `(s, z) ↦ (z, s)`. -/
abbrev frontToLast (n : ℕ) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  exchange 0 1 n (by omega)

/-- The bijection `π_d((RX)ₙ) → π_{d+1}(Xₙ₊₁)`. -/
def deloop (x : LevelClass (loopSpectrum X) d n) : LevelClass X (d + 1) (n + 1) :=
  actClass (frontToLast n) (evalSphere 0 x)

theorem bijective_deloop : Function.Bijective (deloop : LevelClass (loopSpectrum X) d n → _) :=
  (bijective_actClass _).comp (bijective_evalSphere 0)

theorem cubeToSphere_zero (t : Fin 1 → I) :
    cubeToSphere 0 t = SymmetricSpectrum.circleCoord.1 (t 0) := by
  generalize h : cubeToSphere 0 t = x
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨i, hi⟩ := (cubeToSphere_eq_infty_iff 0 t).1 h
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rcases hi with hi | hi <;> rw [hi]
    exacts [SymmetricSpectrum.circleCoord.2.1.symm, SymmetricSpectrum.circleCoord.2.2.symm]
  | coe a =>
    refine Eq.trans (congrArg _ (funext fun j => ?_)) ((cubeToSphere_eq_coe_iff 0 t a).1 h 0).symm
    exact congrArg a (Subsingleton.elim (α := Fin 1) j 0)

/-- The map `X → RX` is the stabilisation. -/
theorem deloop_levelMap (x : LevelClass X d n) :
    deloop (levelMap (toLoopSpectrum X) x) = stabMap x := by
  induction x using Quotient.inductionOn with
  | h p =>
    refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => ?_)
    change X.act _ _ (X.act _ _ (X.σ n 1 (n + 1) rfl (p (Fin.init t)) (cubeToSphere 0 _))) =
      X.σ n 1 (n + 1) rfl (p (Fin.init t)) _
    rw [← X.act_mul, exchange_zero_mul_exchange_zero rfl (Nat.add_comm 1 n), X.act_one,
      cubeToSphere_zero]
    rfl

/-- The reversal of the last coordinate of a stabilised loop is a reflection of the level. -/
theorem symmAt_stabilize (p : GenLoop (Fin d) (X.X n) (X.base n))
    (D : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hD : D.1 = Matrix.diagonal (Function.update 1 (Fin.last n) (-1))) (t : Fin (d + 1) → I) :
    GenLoop.symmAt (Fin.last d) (stabilize X p) t = X.act (n + 1) D (stabilize X p t) := by
  have hN : ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
  have e : D = blockSum rfl 1 (-1 : Matrix.orthogonalGroup (Fin 1) ℝ) := orthogonal_ext fun w => by
    obtain ⟨u, v, rfl⟩ := exists_join rfl w
    rw [blockSum_join, hD, OneMemClass.coe_one, Matrix.one_mulVec, hN, Matrix.neg_mulVec,
      Matrix.one_mulVec]
    funext i
    rw [Matrix.mulVec_diagonal, join_apply, join_apply]
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [(Fin.castSucc_lt_last i).ne]
  have h : GenLoop.symmAt (Fin.last d) (stabilize X p) t =
      stabilize X p fun j => if j = Fin.last d then σ (t (Fin.last d)) else t j := rfl
  have h' : Fin.init (fun j => if j = Fin.last d then σ (t (Fin.last d)) else t j) = Fin.init t :=
    funext fun k => if_neg (Fin.castSucc_lt_last k).ne
  rw [h, stabilize_apply, stabilize_apply, h', if_pos rfl, circleCoord_symm,
    ← X.σ_equivariant n 1 (n + 1) rfl 1 (-1) D (congrArg Subtype.val e), X.act_one]
  refine congrArg (X.σ n 1 (n + 1) rfl _) (congrArg (OnePoint.map · _) (funext fun v => ?_))
  rw [hN, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- The bijections `π_d((RX)ₙ) → π_{d+1}(Xₙ₊₁)` commute with stabilisations. -/
theorem deloop_stabMap (x : LevelClass (loopSpectrum X) d n) :
    deloop (stabMap x) = stabMap (deloop x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    let F := stabilize X (GenLoop.evalAlong (sphereCube 0) p)
    let F' := GenLoop.evalAlong (sphereCube 0) (stabilize (loopSpectrum X) p)
    have hij : (Fin.last d).castSucc ≠ Fin.last (d + 1) := (Fin.castSucc_lt_last _).ne
    have h₁ : loopClass F' = loopClass (GenLoop.symmAt (Fin.last (d + 1)) F) :=
      mk_comp_swap hij F F' fun t => by
        change X.σ (n + 1) 1 (n + 2) _ ((p _).1 (cubeToSphere 0 _)) _ =
          X.σ (n + 1) 1 (n + 2) _ ((p _).1 (cubeToSphere 0 _)) _
        rw [cubeToSphere_zero, cubeToSphere_zero]
        have hc (i : Fin d) : Equiv.swap (Fin.last d).castSucc (Fin.last (d + 1))
            i.castSucc.castSucc = i.castSucc.castSucc :=
          Equiv.swap_apply_of_ne_of_ne
            ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne)
            (Fin.castSucc_lt_last _).ne
        exact congrArg₂ (X.σ (n + 1) 1 (n + 2) rfl)
          (congrArg₂ (fun a b => (p a).1 (SymmetricSpectrum.circleCoord.1 b))
            (funext fun i => congrArg t (hc i).symm) (congrArg t (Equiv.swap_apply_left _ _).symm))
          (congrArg (fun b => SymmetricSpectrum.circleCoord.1 (t b))
            (Equiv.swap_apply_right _ _).symm)
    have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := Fin.last_pos.ne
    obtain ⟨γ, h₀, hγ⟩ := exists_path_swap hne
    have h₂ : frontToLast (n + 1) * γ 0 = extend rfl (frontToLast n) := by
      refine orthogonal_ext fun w => ?_
      have hn : n + 1 + 1 = n + 2 := rfl
      obtain ⟨u, b, rfl⟩ := exists_join hn w
      obtain ⟨a, u, rfl⟩ := exists_join (Nat.add_comm 1 n) u
      have e : (γ 0).1 *ᵥ join hn (join (Nat.add_comm 1 n) a u) b =
          join (Nat.add_comm 1 (n + 1)) b (join rfl u a) := by
        rw [h₀, Matrix.permMatrix_mulVec]
        funext i
        simp only [Function.comp_apply, join_apply, Equiv.swap_apply_def]
        grind
      rw [mul_mulVec, e, exchange_zero_join _ rfl, extend, blockSum_join, exchange_zero_join _ rfl,
        OneMemClass.coe_one, Matrix.one_mulVec]
    refine (congrArg (actClass (frontToLast (n + 1))) h₁).trans (Eq.symm ?_)
    refine mk_eq_mk_of_target X F _ _ ⟨fun t => frontToLast (n + 1) * γ t,
      continuous_const.mul γ.continuous⟩ (fun t => ?_) fun t => ?_
    · exact (σ_act rfl (frontToLast n) _ _).trans (congrArg (X.act _ · _) h₂.symm)
    · exact (congrArg (X.act _ _) (symmAt_stabilize _ _ hγ t)).trans (X.act_mul _ _ _ _).symm

end OrthogonalSpectrum
