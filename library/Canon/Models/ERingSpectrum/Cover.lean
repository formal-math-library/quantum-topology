import Canon.Models.ERingSpectrum.Claims

noncomputable section

universe u

namespace ERingSpectrum

open CategoryTheory Opposite TopPair

section CoverPi0

theorem joined_ops {C : Operad.{u}} (h : C.IsEInfinity) {n : ℕ} (c c' : C.ops n) : Joined c c' := by
  obtain ⟨g, ⟨F⟩, -⟩ := h.2 n
  have J : ∀ d : C.ops n, Joined (g PUnit.unit) d := fun d =>
    ⟨{ toFun := fun t => F (t, d)
       continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
       source' := F.apply_zero d
       target' := F.apply_one d }⟩
  exact (J c).symm.trans (J c')

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

theorem mk_addAct_zero (m : ℕ) (hm : m = 0) (c : P.add.ops m) (y : Fin m → A.carrier) :
    ZerothHomotopy.mk (A.addAct.act c y) = ZerothHomotopy.mk A.zero := by
  subst hm
  rw [Subsingleton.elim c default, Subsingleton.elim y Fin.elim0]
  rfl

theorem mk_mulAct_zero (m : ℕ) (hm : m = 0) (c : P.mul.ops m) (y : Fin m → A.carrier) :
    ZerothHomotopy.mk (A.mulAct.act c y) = ZerothHomotopy.mk A.one := by
  subst hm
  rw [Subsingleton.elim c default, Subsingleton.elim y Fin.elim0]
  rfl

theorem mk_mulAct_one (m : ℕ) (hm : m = 1) (c : P.mul.ops m) (x : A.carrier) :
    ZerothHomotopy.mk (A.mulAct.act c fun _ => x) = ZerothHomotopy.mk x := by
  subst hm
  obtain ⟨γ⟩ := joined_ops P.isEInfinity_mul c P.mul.one
  refine Quotient.sound (s := pathSetoid A.carrier) ⟨?_⟩
  refine
    { toFun := fun t => A.mulAct.act (γ t) fun _ => x
      continuous_toFun := (A.mulAct.continuous_act 1).comp
        (γ.continuous.prodMk continuous_const)
      source' := by simp only [Path.source]
      target' := by simp only [Path.target]; exact A.mulAct.act_one _ }

theorem mk_addAct_zero_zero (c : P.add.ops 2) :
    ZerothHomotopy.mk (A.addAct.act c ![A.zero, A.zero]) = ZerothHomotopy.mk A.zero := by
  have h := A.addAct.act_comp (fun _ : Fin 2 => 0) c (fun _ => (default : P.add.ops 0))
    fun _ => A.zero
  have e : A.addAct.act c ![A.zero, A.zero] =
      A.addAct.act (P.add.comp (fun _ : Fin 2 => 0) c fun _ => (default : P.add.ops 0))
        fun _ => A.zero := by
    rw [h]
    congr 1
    funext i
    fin_cases i <;> exact congrArg (A.addAct.act (default : P.add.ops 0)) (Subsingleton.elim _ _)
  rw [e]
  exact mk_addAct_zero A _ (by simp) _ _

def unitOps : (i : Fin 2) → P.mul.ops i.val :=
  Fin.cases (motive := fun i : Fin 2 => P.mul.ops i.val) (default : P.mul.ops 0) fun j =>
    Fin.cases (motive := fun j : Fin 1 => P.mul.ops j.succ.val) P.mul.one (fun k => k.elim0) j

theorem mk_mulAct_one_left (c : P.mul.ops 2) (x : A.carrier) :
    ZerothHomotopy.mk (A.mulAct.act c ![A.one, x]) = ZerothHomotopy.mk x := by
  have h := A.mulAct.act_comp (fun i : Fin 2 => i.val) c unitOps fun _ => x
  have e : A.mulAct.act c ![A.one, x] =
      A.mulAct.act (P.mul.comp (fun i : Fin 2 => i.val) c unitOps) fun _ => x := by
    rw [h]
    congr 1
    funext i
    fin_cases i
    · exact congrArg (A.mulAct.act (default : P.mul.ops 0)) (Subsingleton.elim _ _)
    · exact (A.mulAct.act_one fun _ => x).symm
  rw [e]
  exact mk_mulAct_one A _ (by simp) _ x

variable {E : MultiplicativeCohomologyTheory.{u}}

end CoverPi0

section CoverInverts

variable {P : Operad.EInfinityPair.{u}} {E F : MultiplicativeCohomologyTheory.{u}}

def coverId {Q : Operad.EInfinityPair.{u}} (X : EInfinityRingSpace Q) :
    EInfinityRingSpace.Hom X X where
  toContinuousMap := ContinuousMap.id _
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

end CoverInverts

end ERingSpectrum
