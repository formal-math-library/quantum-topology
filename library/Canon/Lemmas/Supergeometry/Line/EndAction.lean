import Canon.Lemmas.Supergeometry.Fock.Universal
import Canon.Lemmas.Supergeometry.Line.FermionPointAlgebra

/-!
# The action of the ends of a bordism on the free fermions

## Main results

* `Supermanifold.FreeFermions.exists_fockEquiv`: over a point the sections of the twist are the Fock
  space of a bordism.
* `Supermanifold.FreeFermions.map_act`: the insertions in the two objects act on it as the ends.
-/

open TopologicalSpace Set Module FurtherTheory
open scoped Manifold

noncomputable section

/-- Linear maps that agree on families of vectors agree on their linear combinations. -/
theorem LinearMap.map_sum_smul {I U V W : Type*} [Fintype I] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {f : U →ₗ[ℝ] W} {g : V →ₗ[ℝ] W}
    {u : I → U} {v : I → V} (c : I → ℝ) (h : ∀ i, f (u i) = g (v i)) :
    f (∑ i, c i • u i) = g (∑ i, c i • v i) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]

namespace Supermanifold

open LineFamily LineBordism LineBordism.Over

variable {S : Supermanifold.{0}}

namespace LineBordism.MovingFrame

variable {Y Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {n : ℤ} {U : Opens S.space}

section

variable {q : B.MovingFrame n.natAbs U} {s : U} {e : ((B.pieces s.1).copies n).pieces.End}
  (he : ((B.pieces s.1).copies n).pieces.piece e = q.piece s) {K : List (B.MovingFrame n.natAbs U)}
  (hK : LinearIndependent ℝ fun i => ((q :: K).get i).coeff s)

include he hK

/-- An end multiplies products of other components with its component. -/
theorem act_wedge :
    ((B.pieces s.1).copies n).pieces.isEnds.act (.of e) (wedge K s) = wedge (q :: K) s := by
  have h := (List.pairwise_cons.1 (linearIndependent_coeff_iff.1 hK).1).1
  refine congrArg (Fock.Pieces.toSpace _) (?_ : Fock.op
    (((B.pieces s.1).copies n).pieces.isEnds.pair (.of e)) (Fock.wedge (fun p => p.piece s) K) =
      Fock.wedge (fun p => p.piece s) (q :: K))
  rw [Fock.IsEnds.pair_of, Fock.op_apply, he, Fock.wedge_cons, Fock.contract_wedge, sub_zero]
  exact fun p hp => mul_eq_zero_of_right _ (Fock.Chain.coeff_of_ne (h p hp).1 (h p hp).2)

theorem act_wedge_cons : ((B.pieces s.1).copies n).pieces.isEnds.act (.of e) (wedge (q :: K) s) =
    -((B.pieces s.1).copies n).pieces.sign e • wedge K s := by
  have h := (List.forall_mem_cons.1 (linearIndependent_coeff_iff.1 hK).2).1
  rw [← act_wedge he hK, Fock.IsEnds.act_self, Fock.IsEnds.pair_of, LinearMap.smul_apply, he,
    Fock.Chain.coeff_of_self h, smul_eq_mul, mul_one]

end

theorem parity_wedge (L : List (B.MovingFrame n.natAbs U)) (s : U) :
    Fock.Space.parity _ (wedge L s) = (-1 : ℝ) ^ L.length • wedge L s := by
  have h := CliffordAlgebra.involute_prod_map_ι (L.map fun p => Fock.Chain.of (p.piece s))
    (Q := (0 : QuadraticForm ℝ (Fock.Chain (B.Pieces n s.1))))
  rw [List.map_map, List.length_map] at h
  exact congrArg (Fock.Pieces.toSpace _) h

/-- A linear map on the Fock space that acts on products of frames like an end is the action of this
end. -/
theorem eq_map_act [Subsingleton S.space] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {q : B.MovingFrame n.natAbs ⊤} {s : (⊤ : Opens S.space)} (hq : q.piece s ≠ -q.piece s)
    {e : ((B.pieces s.1).copies n).pieces.End}
    (he : ((B.pieces s.1).copies n).pieces.piece e = q.piece s) {D Φ : B.Fock n s.1 →ₗ[ℝ] V}
    (h : ∀ K : List (B.MovingFrame n.natAbs ⊤),
      (∀ t, LinearIndependent ℝ fun i => ((q :: K).get i).coeff t) →
        D (wedge K s) = Φ (wedge (q :: K) s) ∧
          D (wedge (q :: K) s) = -((B.pieces s.1).copies n).pieces.sign e • Φ (wedge K s))
    (z : B.Fock n s.1) : D z = Φ (((B.pieces s.1).copies n).pieces.isEnds.act (.of e) z) := by
  have h' := exists_basis_append q s.2 hq
  obtain ⟨N, hN, ι, hι, K, M, hs, hM, hK, hb⟩ := h'
  obtain rfl : N = ⊤ := top_unique fun t _ => Subsingleton.elim s.1 t ▸ hs
  obtain ⟨b, hb⟩ := hb s
  let a := ((B.pieces s.1).copies n).pieces.isEnds.act (.of e)
  refine LinearMap.congr_fun (b.ext fun i => ?_ : D = Φ ∘ₗ a) z
  have hK' t : LinearIndependent ℝ fun j => ((q :: K i).get j).coeff t :=
    linearIndependent_perm (List.perm_append_singleton q (K i)) (hK i t)
  have h₁ : D (wedge (q :: K i) s) = Φ (a (wedge (q :: K i) s)) :=
    (h _ hK').2.trans ((map_smul Φ _ _).symm.trans (congrArg Φ (act_wedge_cons he (hK' s)).symm))
  rw [hb]
  rcases hM i with e' | e'
  · rw [e', List.append_nil]
    exact (h _ hK').1.trans (congrArg Φ (act_wedge he (hK' s)).symm)
  · have e' : M i = [q] := e'
    rw [e', wedge_append_singleton]
    exact (map_smul D _ _).trans ((congrArg _ h₁).trans (map_smul (Φ ∘ₗ a) _ _).symm)

/-- The point of the spin double cover of the core of an object to which a frame belongs. -/
def toPoint (p : Y.refl.MovingFrame n.natAbs U) (s : U) : ((Y.points s.1).copies n).Point :=
  ⟨p.1, spinMap (isIsometricGerm_ofSubset (Y := Y.toLineFamily) (core_refl Y).subset) s.1
    (p.component s)⟩

theorem sign_toPoint {p : Y.refl.MovingFrame n.natAbs U} {s : U} {y : Y.core.space}
    (h : (p.2.1 s).point.1 = Y.incl y) : ((Y.points s.1).copies n).sign (p.toPoint s) =
      n.sign * Y.direction ⟨Y.incl y, y, rfl⟩ := by
  refine congrArg (fun y => (n.sign : ℝ) * ((Y.direction y : ℤ) : ℝ)) (Subtype.ext ?_)
  exact (congrArg Subtype.val (p.2.1 s).point_toSpin).trans h

theorem target_toPoint {p : Y₁.refl.MovingFrame n.natAbs U} {q : B.MovingFrame n.natAbs U}
    (h : IsImage (.id S) (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)) p q) (s : U) :
    ((B.pieces s.1).copies n).target (p.toPoint s) = q.piece s := by
  have h₁ := isIsometricGerm_ofSubset (Y := Y₁.toLineFamily) (core_refl Y₁).subset
  have h₂ : IsIsometricGerm (.id S) _ _ (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)) :=
    B.isIsometric_outgoing.comp h₁
  refine Eq.trans (congrArg (Sigma.mk p.1) ?_) (h.map_piece h₂ s s.2)
  exact spinMap_spinMap (g := .id S) B.isIsometric_outgoing h₁ s.1 (p.component s)

theorem source_toPoint {p : Y₀.refl.MovingFrame n.natAbs U} {q : B.MovingFrame n.natAbs U}
    (h : IsImage (.id S) (B.incoming.comp (.ofSubset (core_refl Y₀).subset)) p q) (s : U) :
    ((B.pieces s.1).copies n).source (p.toPoint s) = q.piece s := by
  have h₁ := isIsometricGerm_ofSubset (Y := Y₀.toLineFamily) (core_refl Y₀).subset
  have h₂ : IsIsometricGerm (.id S) _ _ (B.incoming.comp (.ofSubset (core_refl Y₀).subset)) :=
    B.isIsometric_incoming.comp h₁
  refine Eq.trans (congrArg (Sigma.mk p.1) ?_) (h.map_piece h₂ s s.2)
  exact spinMap_spinMap (g := .id S) B.isIsometric_incoming h₁ s.1 (p.component s)

end LineBordism.MovingFrame

namespace FreeFermions

open MovingFrame

variable {n : ℤ} {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions n T)
  {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁) {s : (⊤ : Opens S.space)}

/-- Over a point the sections of the twist are the Fock space. -/
theorem exists_fockEquiv (hS : S.IsPoint) (s : (⊤ : Opens S.space)) :
    ∃ Φ : B.Fock n s.1 ≃ₗ[ℝ] (T.obj B).sections ⊤, ∀ L, Φ (wedge L s) = F.insert B L := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have h := exists_basis_near B.1 n s.2
  obtain ⟨N, hN, ι, hι, L, hs, hb⟩ := h
  obtain rfl : N = ⊤ := top_unique fun t _ => Subsingleton.elim s.1 t ▸ hs
  have he := (F.isBasis_of_wedge B hb).bijective_real hS
  obtain ⟨b, hb⟩ := hb s
  refine ⟨b.equivFun.trans (.ofBijective _ he), fun L' => ?_⟩
  refine (F.insert_eq_sum B (c := b.equivFun (wedge L' s)) fun t => ?_).symm
  obtain rfl := Subsingleton.elim s t
  simp only [← hb, b.sum_equivFun]

variable [Subsingleton S.space] {Φ : B.Fock n s.1 →ₗ[ℝ] (T.obj B).sections ⊤}
  (hΦ : ∀ L, Φ (wedge L s) = F.insert B L)

include hΦ

/-- The insertions in the frames of the outgoing object act as the points of its core. -/
theorem glue_outgoing {p : (refl A₁).MovingFrame n.natAbs ⊤} {y : A₁.1.core.space}
    (hp : ∀ s, (p.2.1 s).point.1 = A₁.1.incl y) (z : B.Fock n s.1) :
    (T.glue (.reflRight B)).app ⊤ (F.insert _ [p]) (Φ z) =
      Φ (((B.pieces s.1).copies n).actTarget (p.toPoint s) z) := by
  have h := exists_outgoing B p s
  obtain ⟨N, hN, q, hs, hq, hq'⟩ := h
  obtain rfl : N = ⊤ := top_unique fun t _ => Subsingleton.elim s.1 t ▸ hs
  refine eq_map_act (D := (T.glue (.reflRight B)).app ⊤ (F.insert _ [p]) ∘ₗ Φ)
    (e := .inr (p.toPoint s)) (hq' s) (target_toPoint hq s) (fun K hK => ⟨?_, ?_⟩) z
  · exact (congrArg _ (hΦ K)).trans ((F.glue_insert_left B (.cons hq .nil) K hK).trans (hΦ _).symm)
  · have h₁ := F.glue_insert_left B (.cons hq .nil) K hK
    have h₂ := F.glue_glue_self_left B (F.glue_insert_self_point hp) (F.insert B K)
    refine (congrArg _ ((hΦ _).trans h₁.symm)).trans (h₂.trans ?_)
    rw [hΦ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_neg, Int.cast_mul, ← sign_toPoint (hp s)]
    rfl

/-- The same for the incoming object, up to the grading. -/
theorem glue_incoming {p : (refl A₀).MovingFrame n.natAbs ⊤} {y : A₀.1.core.space}
    (hp : ∀ s, (p.2.1 s).point.1 = A₀.1.incl y) (z : B.Fock n s.1) :
    (T.glue (.reflLeft B)).app ⊤ (Φ (Fock.Space.parity _ z)) (F.insert _ [p]) =
      Φ (((B.pieces s.1).copies n).actSource (p.toPoint s) z) := by
  have h := exists_incoming B p s
  obtain ⟨N, hN, q, hs, hq, hq'⟩ := h
  obtain rfl : N = ⊤ := top_unique fun t _ => Subsingleton.elim s.1 t ▸ hs
  let G := ((T.glue (.reflLeft B)).app ⊤).flip (F.insert _ [p])
  have hG L : G (Φ (Fock.Space.parity _ (wedge L s))) = (-1 : ℝ) ^ L.length • G (F.insert B L) := by
    rw [parity_wedge, map_smul, map_smul, hΦ]
  have hσ (k : ℕ) : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← pow_add, Even.neg_one_pow ⟨k, rfl⟩]
  refine eq_map_act (D := G ∘ₗ Φ ∘ₗ Fock.Space.parity _) (e := .inl (p.toPoint s)) (hq' s)
    (source_toPoint hq s) (fun K hK => ?_) z
  have h₁ : (-1 : ℝ) ^ K.length • G (F.insert B K) = F.insert B (q :: K) := by
    have h := (F.glue_insert_right B K (.cons hq .nil) fun t => linearIndependent_perm
      (List.perm_append_singleton q K).symm (hK t)).trans (F.insert_append B K q)
    refine (congrArg _ h).trans ?_
    rw [smul_smul, hσ, one_smul]
  have h₂ : G (G (F.insert B K)) = _ :=
    F.glue_glue_self_right B (F.glue_insert_self_point hp) (F.insert B K)
  refine ⟨(hG K).trans (h₁.trans (hΦ _).symm), (hG _).trans ?_⟩
  rw [← h₁, map_smul, h₂, hΦ, smul_smul, List.length_cons, pow_succ', mul_assoc, hσ, mul_one,
    ← Int.cast_smul_eq_zsmul ℝ, Int.cast_neg, Int.cast_mul, ← sign_toPoint (hp s), smul_smul,
    neg_mul_neg, one_mul]
  exact congrArg (· • F.insert B K) (neg_neg _).symm

/-- The ends act on the Fock space as the insertions in the two objects act on the sections. -/
theorem map_act [Fintype A₀.1.core.space] [Fintype A₁.1.core.space]
    {p₀ : A₀.1.core.space → (refl A₀).MovingFrame n.natAbs ⊤}
    (h₀ : ∀ y s, ((p₀ y).2.1 s).point.1 = A₀.1.incl y)
    {p₁ : A₁.1.core.space → (refl A₁).MovingFrame n.natAbs ⊤}
    (h₁ : ∀ y s, ((p₁ y).2.1 s).point.1 = A₁.1.incl y) (c₀ : A₀.1.core.space → ℝ)
    (c₁ : A₁.1.core.space → ℝ) (z : B.Fock n s.1) :
    Φ (((B.pieces s.1).copies n).pieces.isEnds.act (∑ y, c₁ y • .of (.inr ((p₁ y).toPoint s)) +
      ∑ y, c₀ y • .of (.inl ((p₀ y).toPoint s))) z) =
        (T.glue (.reflRight B)).app ⊤ (∑ y, c₁ y • F.insert _ [p₁ y]) (Φ z) +
          (T.glue (.reflLeft B)).app ⊤ (Φ (Fock.Space.parity _ z))
            (∑ y, c₀ y • F.insert _ [p₀ y]) := by
  let A := Φ ∘ₗ LinearMap.applyₗ z ∘ₗ ((B.pieces s.1).copies n).pieces.isEnds.action
  refine (map_add A _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact LinearMap.map_sum_smul (f := A) (g := ((T.glue (.reflRight B)).app ⊤).flip (Φ z)) _
      fun y => (F.glue_outgoing B hΦ (h₁ y) z).symm
  · exact LinearMap.map_sum_smul (f := A) (g := (T.glue (.reflLeft B)).app ⊤
      (Φ (Fock.Space.parity _ z))) _ fun y => (F.glue_incoming B hΦ (h₀ y) z).symm

end FreeFermions

end Supermanifold

end
