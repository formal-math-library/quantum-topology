/-
The eigenvectors of a family of regular semisimple elements along a connection.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylReflections
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Bracket
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.DominantSystem
import Canon.Lemmas.RootDatum.BaseFromDominance
import Canon.Lemmas.StatementNotions.Transporter.Multiplier
import Mathlib.Algebra.Lie.Killing

/-!
# Eigenvectors along a connection

Let `m` be a polynomial family of elements of a semisimple Lie algebra, over the time and the Lie
algebra of a torus, whose value at a general point `(s, x)` is conjugate to `x`, and whose
derivative by the time is `⁅a, m⁆`.  Each root has a polynomial family `v` of eigenvectors of `m`
with `v' = ⁅a, v⁆ + l v`.  The functions `l` are the values of the roots at a polynomial family of
elements of the Lie algebra of the torus.

## Main definitions

* `StatementNotions.characterFunction k X`: the differentials of the characters as functions.

## Main results

* `StatementNotions.exists_multipliers`: the eigenvectors and the functions `l`.
* `StatementNotions.exists_eigenvectors`: these functions are the values of the roots.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module RootPairing TensorProduct WithConv

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

variable (k X) in
/-- The differential of a character as a function of the time and the vectors of the Lie algebra of
the torus. -/
def characterFunction : X →+ FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) :=
  (FunctionRing.linear k _ ∘ₗ (LinearMap.snd k k _).dualMap).toAddMonoidHom.comp
    (differentialHom k X)

omit [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] in
/-- Its values. -/
@[simp]
theorem evalAt_characterFunction (χ : X) (p : k × PointDerivation k (AddMonoidAlgebra k X)) :
    evalAt p (characterFunction k X χ) = characterDifferential χ p.2 := rfl

omit [IsAlgClosed k] in
/-- Distinct characters have distinct differentials at general points. -/
theorem exists_forall_injective [Module.Finite ℤ X] {κ : Type*} [Finite κ] {χ : κ → X}
    (hχ : Function.Injective χ) :
    ∃ D : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)), D ≠ 0 ∧
      ∀ p, evalAt p D ≠ 0 →
        Function.Injective fun j ↦ characterDifferential (k := k) (χ j) p.2 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨∏ i ∈ Finset.univ.offDiag, characterFunction k X (χ i.1 - χ i.2),
    Finset.prod_ne_zero_iff.2 fun i hi h ↦ ?_, fun p hp i j hij ↦ by_contra fun hne ↦ hp ?_⟩
  · obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) (hχ.ne (Finset.mem_offDiag.1 hi).2.2)
    have h1 := congrArg (evalAt (0, torusVector k X l)) h
    exact hl (by simpa [sub_eq_zero] using h1)
  · rw [map_prod]
    exact Finset.prod_eq_zero (i := (i, j)) (by simp [hne]) (by simpa [sub_eq_zero] using hij)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- At a point of the Lie algebra of the torus where the roots take distinct values other than zero,
the root vectors span the eigenspaces. -/
theorem ker_ad_map_sub {x : PointDerivation k (AddMonoidAlgebra k X)}
    (hx : Function.Injective fun o : Option ι ↦ characterDifferential (k := k) (o.elim 0 R.root) x)
    (i : ι) : LinearMap.ker (ad k (PointDerivation k H) (PointDerivation.map φ x) -
      characterDifferential (R.root i) x • 1) = k ∙ F.rootVec i := by
  have := Fintype.ofFinite ι
  refine le_antisymm (fun y hy ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum y
    let β (i : ι) : k := characterDifferential (R.root i) x
    have hl : ⁅PointDerivation.map φ x, torusLie φ l⁆ = 0 := by
      obtain ⟨l', rfl⟩ := exists_torusVector_eq x
      rw [map_torusVector, lie_torusLie_torusLie]
    have h := F.eq_zero_of_torusLie_add_sum_eq_zero (l := -β i • l)
      (c := fun j ↦ c j * (β j - β i)) (by
        rw [← torusLieHom_apply, map_smul, torusLieHom_apply]
        refine Eq.trans ?_ hy
        rw [LinearMap.sub_apply, ad_apply, lie_add, hl, lie_sum]
        simp only [lie_smul, F.lie_map_rootVec, mul_sub, sub_smul, mul_smul, Finset.sum_sub_distrib,
          smul_comm (c _) (β i), ← Finset.smul_sum]
        simp only [LinearMap.smul_apply, Module.End.one_apply, β]
        module)
    rw [← torusLieHom_apply, map_smul, torusLieHom_apply] at h
    have hβ0 : -β i ≠ 0 := neg_ne_zero.2 fun h ↦
      Option.some_ne_none i (hx (h.trans
        (LinearMap.congr_fun (map_zero (differentialHom k X)) x).symm))
    rw [(smul_eq_zero.1 h.1).resolve_left hβ0, zero_add]
    refine sum_mem fun j _ ↦ ?_
    rcases mul_eq_zero.1 (congrFun h.2 j) with h1 | h1
    · rw [h1, zero_smul]
      exact zero_mem _
    · rw [Option.some_injective _ (hx (sub_eq_zero.1 h1) : some j = some i)]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, ad_apply, F.lie_map_rootVec]
    exact sub_self _

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The eigenspaces of a conjugate element are the conjugates of the eigenspaces. -/
theorem ker_ad_adjoint_sub (g : WithConv (H →ₐ[k] k)) {y u : PointDerivation k H} {c : k}
    (h : LinearMap.ker (ad k (PointDerivation k H) y - c • 1) = k ∙ u) :
    LinearMap.ker (ad k (PointDerivation k H) (lieAdjointRepresentation k H g y) - c • 1) =
      k ∙ lieAdjointRepresentation k H g u := by
  have hg := (lieAdjointRepresentation k H).apply_bijective g
  ext z
  obtain ⟨z, rfl⟩ := hg.2 z
  have h1 : (ad k (PointDerivation k H) (lieAdjointRepresentation k H g y) - c • 1)
      (lieAdjointRepresentation k H g z) =
        lieAdjointRepresentation k H g ((ad k (PointDerivation k H) y - c • 1) z) := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, ad_apply, ad_apply]
    exact congrArg₂ (· - ·) (PointDerivation.adjoint_bracket g.ofConv y z).symm
      (map_smul (lieAdjointRepresentation k H g) c z).symm
  rw [LinearMap.mem_ker, h1, map_eq_zero_iff _ hg.1, ← LinearMap.mem_ker, h,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun a ↦ by rw [← map_smul, hg.1.eq_iff]

omit [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] in
include F in
/-- The roots of a semisimple group separate the points of the Lie algebra of the torus. -/
theorem eq_of_forall_root [IsKilling k (PointDerivation k H)]
    {x y : PointDerivation k (AddMonoidAlgebra k X)}
    (h : ∀ i, characterDifferential (R.root i) x = characterDifferential (R.root i) y) : x = y := by
  have := Fintype.ofFinite ι
  have hc : PointDerivation.map φ (x - y) ∈ LieAlgebra.center k (PointDerivation k H) := by
    refine (LieModule.mem_maxTrivSubmodule k _ _ _).2 fun z ↦ ?_
    obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum z
    obtain ⟨l', hl'⟩ := exists_torusVector_eq (x - y)
    rw [← lie_skew, lie_add, lie_sum, ← hl', map_torusVector, lie_torusLie_torusLie, zero_add,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [lie_smul, F.lie_torus, ← characterDifferential_torusVector, hl', map_sub, h, sub_self,
      zero_smul, smul_zero]
  rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot, map_sub, sub_eq_zero] at hc
  exact map_injective_of_surjective F.surjective hc

omit [IsAlgClosed k] [Module.Free ℤ X] [Finite ι] in
variable (k) in
/-- The vectors of the Lie algebra of the torus dual to the simple roots. -/
theorem exists_dual_root (b : R.Base) :
    ∃ t : b.support → PointDerivation k (AddMonoidAlgebra k X), ∀ j : b.support,
      characterDifferential (R.root j) (t j) = 1 ∧
        ∀ i : b.support, i ≠ j → characterDifferential (R.root i) (t j) = 0 := by
  have hli : LinearIndependent ℤ fun j : b.support ↦ R.root' j :=
    b.linearIndepOn_root.linearIndependent.map' R.toLinearMap
      (LinearMap.ker_eq_bot.2 R.toPerfPair.injective)
  choose ω hω hω0 using RootDatum.exists_pos_orthogonal _ hli
  let u (j : b.support) := torusVector k X
    ((Int.castAddHom k).comp (R.flip.toLinearMap (ω j)).toAddMonoidHom)
  have h (i j : b.support) : characterDifferential (R.root i) (u j) = (R.root' i (ω j) : k) :=
    characterDifferential_torusVector _ _
  refine ⟨fun j ↦ (R.root' j (ω j) : k)⁻¹ • u j, fun j ↦ ⟨?_, fun i hij ↦ ?_⟩⟩
  · rw [map_smul, h]
    exact inv_mul_cancel₀ (Int.cast_ne_zero.2 (hω j).ne')
  · rw [map_smul, h, hω0 j i hij, Int.cast_zero, smul_zero]

variable [Module.Finite ℤ X]
  {m a : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k] PointDerivation k H}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The eigenspaces of a family that is conjugate to the elements of the Lie algebra of the torus
are the lines of the conjugate root vectors, at general points. -/
theorem exists_ker_ad_sub (hreg : ∀ s x, (∀ i, characterDifferential (R.root i) x ≠ 0) →
      ∃ g, valueAt (s, x) m = lieAdjointRepresentation k H g (PointDerivation.map φ x)) :
    ∃ D : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)), D ≠ 0 ∧
      ∀ p, evalAt p D ≠ 0 → ∃ g, ∀ i, LinearMap.ker (ad k (PointDerivation k H) (valueAt p m) -
        evalAt p (characterFunction k X (R.root i)) • 1) =
          k ∙ lieAdjointRepresentation k H g (F.rootVec i) := by
  have hχ : Function.Injective fun o : Option ι ↦ o.elim 0 R.root := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (R.ne_zero j)
    · exact absurd h (R.ne_zero i)
    · rw [R.root.injective h]
  obtain ⟨D, hD, hDx⟩ := exists_forall_injective (k := k) hχ
  refine ⟨D, hD, fun p hp ↦ ?_⟩
  obtain ⟨g, hg⟩ := hreg p.1 p.2 fun i h ↦ Option.some_ne_none i (hDx p hp (h.trans
    (LinearMap.congr_fun (map_zero (differentialHom k X)) p.2).symm))
  refine ⟨g, fun i ↦ ?_⟩
  rw [show valueAt p m = _ from hg]
  exact ker_ad_adjoint_sub g (ker_ad_map_sub F (hDx p hp) i)

include F in
/-- **The eigenvectors and their multipliers.**  The multipliers are additive for sums of roots, and
the Weyl group permutes them. -/
theorem exists_multipliers (hm : derive _ (timeDerivation k _) m = ⁅a, m⁆)
    (hreg : ∀ s x, (∀ i, characterDifferential (R.root i) x ≠ 0) →
      ∃ g, valueAt (s, x) m = lieAdjointRepresentation k H g (PointDerivation.map φ x))
    (hmW : ∀ w ∈ torusWeylGroup φ, ∀ s x, valueAt (s, w x) m = valueAt (s, x) m)
    (haW : ∀ w ∈ torusWeylGroup φ, ∀ s x, valueAt (s, w x) a = valueAt (s, x) a) :
    ∃ (v : ι → FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k]
        PointDerivation k H)
      (l : ι → FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X))),
      (∀ i, (∃ x, valueAt (0, x) (v i) ≠ 0) ∧
        ⁅m, v i⁆ = characterFunction k X (R.root i) • v i ∧
        derive _ (timeDerivation k _) (v i) = ⁅a, v i⁆ + l i • v i) ∧
      (∀ i j n, R.root n = R.root i + R.root j → l n = l i + l j) ∧
      (∀ i, l (R.reflectionPerm i i) = -l i) ∧
      ∀ w ∈ torusWeylGroup φ, ∀ i j, characterDifferential (R.root i) ∘ₗ w.toLinearMap =
          characterDifferential (k := k) (R.root j) →
        ∀ s x, evalAt (s, w x) (l i) = evalAt (s, x) (l j) := by
  obtain ⟨D, hD, hker⟩ := exists_ker_ad_sub F hreg
  have hc (χ : X) : timeDerivation k _ (characterFunction k X χ) = 0 :=
    (FunctionRing.derivative_linear _ _).trans (by simp)
  choose v l hv0 hmv hl key using fun i ↦ exists_eigenvector hm (hc (R.root i)) hD fun p hp ↦
    (hker p hp).elim fun g hg ↦ ⟨_, (map_ne_zero_iff _
      ((lieAdjointRepresentation k H).apply_bijective g).1).2 (F.rootVec_ne_zero i), hg i⟩
  have hv1 (i) : v i ≠ 0 := fun h ↦ (hv0 i).elim fun x hx ↦ hx (by rw [h, map_zero])
  -- at a general point the eigenvectors are multiples of conjugates of the root vectors
  obtain ⟨p, hpD, hp⟩ := exists_forall_valueAt_ne_zero hv1 hD
  obtain ⟨g, hg⟩ := hker p hpD
  have hcoef (i) : ∃ c : k, c ≠ 0 ∧
      valueAt p (v i) = c • lieAdjointRepresentation k H g (F.rootVec i) := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((hg i).le (LinearMap.mem_ker.2 (by
      rw [LinearMap.sub_apply, ad_apply, ← valueAt_lie, hmv, valueAt_smul]
      exact sub_self _) : valueAt p (v i) ∈ _))
    exact ⟨c, fun h ↦ hp i (by rw [← hc, h, zero_smul]), hc.symm⟩
  choose c hc0 hc using hcoef
  have hbr {w w' : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k] _}
      {x y} {d d' : k} (hw : valueAt p w = d • lieAdjointRepresentation k H g x)
      (hw' : valueAt p w' = d' • lieAdjointRepresentation k H g y) :
      valueAt p ⁅w, w'⁆ = (d * d') • lieAdjointRepresentation k H g ⁅x, y⁆ := by
    rw [valueAt_lie, hw, hw', smul_lie, lie_smul, mul_smul]
    exact congrArg _ (congrArg _ (PointDerivation.adjoint_bracket g.ofConv x y).symm)
  have hne {w : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k] _}
      {x} {d : k} (hw : valueAt p w = d • lieAdjointRepresentation k H g x) (hd : d ≠ 0)
      (hx : x ≠ 0) : w ≠ 0 := fun h ↦ by
    rw [h, map_zero, eq_comm, smul_eq_zero, map_eq_zero_iff _
      ((lieAdjointRepresentation k H).apply_bijective g).1] at hw
    exact hw.elim hd hx
  refine ⟨v, l, fun i ↦ ⟨hv0 i, hmv i, hl i⟩, fun i j n h ↦ ?_, fun i ↦ ?_,
    fun σ hσ i j hij s x ↦ ?_⟩
  · refine (key n _ _ (hne (hbr (hc i) (hc j)) (mul_ne_zero (hc0 i) (hc0 j))
      (F.lie_rootVec_ne_zero h.symm)) ?_ (derive_lie_eq (hl i) (hl j))).symm
    rw [h, map_add]
    exact lie_lie_eq_smul (hmv i) (hmv j)
  · have hi : ⁅F.rootVec i, ⁅F.rootVec (R.reflectionPerm i i), F.rootVec i⁆⁆ ≠ 0 := by
      rw [← lie_skew (F.rootVec (R.reflectionPerm i i)), F.lie_neg, lie_neg, lie_skew,
        F.lie_corootMap_self]
      exact smul_ne_zero two_ne_zero (F.rootVec_ne_zero i)
    have h := key i _ _ (hne (hbr (hc i) (hbr (hc _) (hc i)))
      (mul_ne_zero (hc0 i) (mul_ne_zero (hc0 _) (hc0 i))) hi)
      ((lie_lie_eq_smul (hmv i) (lie_lie_eq_smul (hmv _) (hmv i))).trans (by
        rw [R.root_reflectionPerm, R.reflection_apply_self, map_neg, neg_add_cancel, add_zero]))
      (derive_lie_eq (hl i) (derive_lie_eq (hl _) (hl i)))
    linear_combination h
  · let l' : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) :=
      ⟨_, (isPolynomialMap_linear (LinearMap.prodMap LinearMap.id σ.toLinearMap)).comp_mem (l i).2⟩
    obtain ⟨w, hw0, hmw, hlw⟩ := exists_translate σ (hmW σ hσ) (haW σ hσ) (hv1 i) (hmv i) (hl i)
      (c' := characterFunction k X (R.root j)) (l' := l')
      (fun s x ↦ (LinearMap.congr_fun hij x).symm) fun s x ↦ rfl
    exact congrArg (evalAt (s, x)) (key j _ _ hw0 hmw hlw)

variable [IsKilling k (PointDerivation k H)] (b : R.Base)

include F b in
/-- **The eigenvectors along a connection.**  Their multipliers are the values of the roots at a
polynomial family of elements of the Lie algebra of the torus, which commutes with the Weyl
group. -/
theorem exists_eigenvectors (hm : derive _ (timeDerivation k _) m = ⁅a, m⁆)
    (hreg : ∀ s x, (∀ i, characterDifferential (R.root i) x ≠ 0) →
      ∃ g, valueAt (s, x) m = lieAdjointRepresentation k H g (PointDerivation.map φ x))
    (hmW : ∀ w ∈ torusWeylGroup φ, ∀ s x, valueAt (s, w x) m = valueAt (s, x) m)
    (haW : ∀ w ∈ torusWeylGroup φ, ∀ s x, valueAt (s, w x) a = valueAt (s, x) a) :
    ∃ (v : ι → FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k]
        PointDerivation k H)
      (l : k × PointDerivation k (AddMonoidAlgebra k X) → PointDerivation k (AddMonoidAlgebra k X)),
      IsPolynomialMap k l ∧ (∀ w ∈ torusWeylGroup φ, ∀ s x, l (s, w x) = w (l (s, x))) ∧
      ∀ i, (∃ x, valueAt (0, x) (v i) ≠ 0) ∧
        (∀ s x, ⁅valueAt (s, x) m, valueAt (s, x) (v i)⁆ =
          characterDifferential (R.root i) x • valueAt (s, x) (v i)) ∧
        ∀ s x, valueAt (s, x) (derive _ (timeDerivation k _) (v i)) =
          ⁅valueAt (s, x) a, valueAt (s, x) (v i)⁆ +
            characterDifferential (R.root i) (l (s, x)) • valueAt (s, x) (v i) := by
  obtain ⟨v, l, hv, hadd, hneg, hW⟩ := exists_multipliers F hm hreg hmW haW
  obtain ⟨t, ht⟩ := exists_dual_root k b
  let L := ∑ j : b.support, l j ⊗ₜ[k] t j
  have hL (i p) : characterDifferential (R.root i) (valueAt p L) = evalAt p (l i) := by
    have hL1 (i) (hi : i ∈ b.support) :
        characterDifferential (R.root i) (valueAt p L) = evalAt p (l i) := by
      simp only [L, map_sum, valueAt_tmul, map_smul]
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ ?_) (by simp)]
      · exact (congrArg _ (ht ⟨i, hi⟩).1).trans (mul_one _)
      · exact (congrArg _ ((ht j).2 ⟨i, hi⟩ hj.symm)).trans (mul_zero _)
    refine b.induction_add i (p := fun i ↦ characterDifferential (R.root i) (valueAt p L) =
      evalAt p (l i)) (fun i hi ↦ ?_) hL1 fun i j n hn hi hj ↦ ?_
    · rw [hneg, map_neg, ← hi, R.root_reflectionPerm, R.reflection_apply_self]
      exact LinearMap.congr_fun (map_neg (differentialHom k X) _) _
    · rw [hadd i j n hn, map_add, ← hi, ← hL1 j hj, hn]
      exact LinearMap.congr_fun (map_add (differentialHom k X) _ _) _
  refine ⟨v, fun p ↦ valueAt p L, isPolynomialMap_valueAt L, fun σ hσ s x ↦ ?_, fun i ↦
    ⟨(hv i).1, fun s x ↦ ?_, fun s x ↦ ?_⟩⟩
  · refine eq_of_forall_root F fun i ↦ ?_
    obtain ⟨j, hj⟩ := F.exists_root_comp_eq hσ i
    exact (hL i _).trans ((hW σ hσ i j hj s x).trans ((hL j _).symm.trans
      (LinearMap.congr_fun hj _).symm))
  · rw [← valueAt_lie, (hv i).2.1, valueAt_smul]
    rfl
  · rw [(hv i).2.2, map_add, valueAt_lie, valueAt_smul, ← hL]

end StatementNotions
