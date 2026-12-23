import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Lemmas.Supergeometry.Line.FermionExists
import Canon.Lemmas.Supergeometry.Line.PointTarget
import Canon.Lemmas.Supergeometry.Line.PointTime

/-!
# Free fermions and the constant twist

## Main definitions

* `Supermanifold.freeFermionsZero`: the constant twist is the twist of degree zero.

## Main results

* `Supermanifold.FreeFermions.insert_nil_ne_zero`: the vacuum of an identity bordism is not zero.
* `Supermanifold.FreeFermions.glue_insert_self_pointObject`: the squares of insertions at the point
  zero of the line.
* `Supermanifold.isEmpty_freeFermions_constantTwist`: the constant twist has no free fermions of a
  degree other than zero.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

namespace Supermanifold

open LineFamily LineBordism LineBordism.Over MovingFrame

variable {S : Supermanifold.{0}} {n : ℤ} {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}

/-- The vacuum is not zero in the Fock space if only the harmonic spinor zero vanishes at the
boundary. -/
theorem LineBordism.product_nil_ne_zero {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {k : ℕ}
    {U : Opens S.space} {s : U} (h : ∀ f : B.fibreSpinors k s.1,
      (∀ i a, a.1.point.1 ∈ frontier B.core → f.1 (i, a) = 0) → f = 0) :
    product ([] : List (B.MovingFrame k U)) s ≠ 0 := by
  intro h₀
  have hs : Submodule.span ℝ {x : ExteriorAlgebra ℝ (Dual ℝ (B.fibreSpinors k s.1)) |
      ∃ f : B.fibreSpinors k s.1, (∀ i a, a.1.point.1 ∈ frontier B.core → f.1 (i, a) = 0) ∧
        ∃ z, CliffordAlgebra.contractLeft (Dual.eval ℝ _ f) z = x} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨f, hf, z, rfl⟩
    rw [h f hf, map_zero, map_zero, LinearMap.zero_apply]
  have h₁ := (Submodule.Quotient.mk_eq_zero _).1 h₀
  rw [hs, Submodule.mem_bot] at h₁
  exact one_ne_zero h₁

/-- The vacuum of an identity bordism is not zero. -/
theorem FreeFermions.insert_nil_ne_zero (F : FreeFermions n T) (A : LineObject.ToPoint S)
    {U : Opens S.space} {s : S.space} (hs : s ∈ U) : F.insert (U := U) (refl A) [] ≠ 0 := by
  intro h
  have hb := exists_basis_near A.1.refl n hs
  obtain ⟨N, hN, ι, _, L, hsN, hb⟩ := hb
  have he := F.isBasis_of_wedge (refl A) hb
  have h₁ : (T.obj (refl A)).restrict (le_top : N ≤ ⊤) (T.one A) = 0 := by
    rw [← F.insert_nil A N, ← List.map_nil (f := MovingFrame.restrict hN), ← F.restrict_insert, h,
      map_zero]
  have h₂ (x : (T.obj (refl A)).sections N) : x = 0 :=
    (T.glue_one (.reflLeft (refl A)) rfl N x).symm.trans ((congrArg _ h₁).trans (map_zero _))
  have hb := hb ⟨s, hsN⟩
  obtain ⟨b, -⟩ := hb
  have : Nontrivial (A.1.refl.FockSpace n.natAbs s) :=
    ⟨_, _, product_nil_ne_zero (U := N) (s := ⟨s, hsN⟩) fun f hf => Subtype.ext (funext fun a =>
      hf a.1 a.2 (mem_frontier_core_iff.2 (.inr (surjective_outgoing_refl A.1 _))))⟩
  have := (b.map (A.1.refl.fockEquiv n s)).index_nonempty
  have h₃ := congrFun (he.eq_of_sum_eq le_rfl (a := 1) (b := 0) ((h₂ _).trans (h₂ _).symm))
    (Classical.arbitrary ι)
  have h₄ := congrArg (S.evalAt ⟨s, hsN⟩) h₃
  exact one_ne_zero ((map_one _).symm.trans (h₄.trans (map_zero _)))

/-- At the point zero of the line insertions have the square `∓ 1`. -/
theorem FreeFermions.glue_insert_self_pointObject (F : FreeFermions n T)
    (p : (refl pointObject.overPoint).MovingFrame n.natAbs ⊤) :
    (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤ (F.insert _ [p]) (F.insert _ [p]) =
      -n.sign • F.insert _ [] :=
  (F.glue_insert_self pointObject.overPoint (.reflRight _) rfl p 1 fun s =>
    eventually_isSquare_pointObject (p.2.1 s).2.1.2 _).trans (by simp)

/-- The constant twist has no free fermions of a degree other than zero. -/
theorem isEmpty_freeFermions_constantTwist (hn : n ≠ 0) :
    IsEmpty (FreeFermions n (constantTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1})) := ⟨fun F => by
  have hp := LineObject.exists_frames isPoint_superDomain pointObject
    (⟨0, Int.natAbs_pos.2 hn⟩ : Fin n.natAbs)
  obtain ⟨p, hp⟩ := hp
  let x : (superDomain 0 0 ⊤).functions ⊤ := F.insert (refl pointObject.overPoint) [p default]
  have h : ((superDomain 0 0 ⊤).functions ⊤).parity x = (-1 : ℤ) ^ 1 • x :=
    F.hasDegree_insert (refl pointObject.overPoint) [p default]
  have : Subsingleton (superDomain 0 0 ⊤).space :=
    isPoint_superDomain.2.2.elim fun _ => inferInstance
  let s : (⊤ : Opens (superDomain 0 0 ⊤).space) := ⟨isPoint_superDomain.2.2.some.default, trivial⟩
  have h₀ : x = 0 := by
    obtain ⟨r, hr⟩ := exists_eq_algebraMap (S := superDomain 0 0 ⊤) rfl x
    rw [hr, AlgEquiv.commutes, pow_one, neg_one_smul, ← map_neg] at h
    have h := congrArg ((superDomain 0 0 ⊤).evalAt s) h
    rw [AlgHom.commutes, AlgHom.commutes] at h
    have h : r = -r := h
    rw [hr, self_eq_neg.1 h, map_zero]
  have h₁ := F.glue_insert_self_pointObject (p default)
  have h₂ : n.sign • F.insert (U := ⊤) (refl pointObject.overPoint) [] = 0 := by
    rw [← neg_eq_zero, ← neg_smul, ← h₁]
    exact (congrArg _ h₀).trans (map_zero _)
  refine F.insert_nil_ne_zero pointObject.overPoint s.2 ?_
  rcases hn.lt_or_gt with h | h
  · rwa [Int.sign_eq_neg_one_of_neg h, neg_one_smul, neg_eq_zero] at h₂
  · rwa [Int.sign_eq_one_of_pos h, one_smul] at h₂⟩

section Zero

variable {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {U : Opens S.space}

instance : IsEmpty (B.MovingFrame (Int.natAbs 0) U) :=
  ⟨fun p => p.1.elim0⟩

theorem LineBordism.product_ne_zero (L : List (B.MovingFrame (Int.natAbs 0) U)) (s : U) :
    product L s ≠ 0 :=
  Subsingleton.elim [] L ▸ product_nil_ne_zero fun _ _ => Subtype.ext (funext fun a => a.1.elim0)

/-- The constant twist is the twist of degree zero. -/
def freeFermionsZero : FreeFermions 0 (constantTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}) where
  insert {S _ _} _ U _ := (1 : S.functions U)
  restrict_insert {S _ _} _ _ _ h _ := map_one (S.restrict h).toAlgHom
  sum_insert {S _ _} B U ι _ c L h := by
    refine (functionsSheaf S).ext_near fun s hs => ⟨U, le_rfl, hs, congrArg _ ?_⟩
    have h := h ⟨s, hs⟩
    obtain rfl : (fun _ => []) = L := Subsingleton.elim _ _
    have h₀ := (smul_eq_zero.1 ((Finset.sum_smul ..).trans h)).resolve_right (product_ne_zero _ _)
    exact (Finset.sum_smul ..).symm.trans ((congrArg (· • (1 : S.functions U)) h₀).trans
      (zero_smul ℝ _))
  isBasis_insert {S _ _} B U ι _ L h V hV := by
    let := functionsTopology S V
    by_cases hU : ∃ s, s ∈ U
    · obtain ⟨s, hs⟩ := hU
      obtain ⟨b, hb⟩ := h ⟨s, hs⟩
      have : Nontrivial (B.FockSpace (Int.natAbs 0) s) := ⟨_, _, product_ne_zero [] ⟨s, hs⟩⟩
      have := b.index_nonempty
      have : Subsingleton ι := ⟨fun i j => b.injective ((hb i).trans
        ((congrArg (product · _) (Subsingleton.elim _ _)).trans (hb j).symm))⟩
      have := uniqueOfSubsingleton (Classical.arbitrary ι)
      refine (congrArg IsHomeomorph (funext fun a => ?_)).mp
        (Homeomorph.funUnique ι (S.functions V)).isHomeomorph
      refine Eq.trans ?_ (Fintype.sum_unique _).symm
      exact ((congrArg (a default * ·) (map_one (S.restrict hV).toAlgHom)).trans (mul_one _)).symm
    · have h₀ (x y : S.functions V) : x = y :=
        (functionsSheaf S).ext_near fun s hs => (hU ⟨s, hV hs⟩).elim
      exact isHomeomorph_iff_exists_inverse.2 ⟨continuous_of_const fun _ _ => h₀ _ _, 0,
        fun _ => funext fun _ => h₀ _ _, fun _ => h₀ _ _, continuous_zero⟩
  map_insert {S' _ f _ _ _ _ _ _} _ U _ h _ _ _ :=
    (congrArg _ (map_one (f.pullback U).toAlgHom)).trans (map_one (S'.restrict h).toAlgHom)
  union_insert {S _ _ _ _ _ _ _ _ _} _ U _ _ _ _ _ _ := mul_one (1 : S.functions U)
  glue_insert {S _ _ _ _ _ _} _ U _ _ _ _ _ _ _ := mul_one (1 : S.functions U)
  glue_insert_self _ _ _ _ p := p.1.elim0
  isPower := (FermionicPowers.ofFlat flatFermion).exists_twist_zero_eq
    FermionicPowers.isConstant_constantTwist

end Zero

end Supermanifold

end
