/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean
  Copyright (c) 2021 Joël Riou. Authors: Joël Riou, Adam Topaz, Johan Commelin
-/
/-
Semi-simplicial groups, coefficient systems over them and their totalised chains.
-/
import Canon.Lemmas.StableMappingClass.Closing.Chains
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coefficient systems over a semi-simplicial group

For groups `G p` with faces, a coefficient system is a complex with an action of each `G p` and
equivariant maps along the faces.  Its total complex `TotChains` puts the chains of `G p` in
level `p`, with the alternating sum of the faces.  It is functorial, turns levelwise
quasi-isomorphisms into quasi-isomorphisms and commutes with cones.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

/-- Groups with faces satisfying the semi-simplicial identity. -/
structure SemiGroup where
  /-- The groups. -/
  G : ℕ → Type
  /-- Their group structures. -/
  [grp : ∀ p, Group (G p)]
  /-- The faces. -/
  face : ∀ p, Fin (p + 2) → (G (p + 1) →* G p)
  face_face : ∀ p (i j : Fin (p + 2)), i ≤ j →
    (face p i).comp (face (p + 1) j.succ) = (face p j).comp (face (p + 1) i.castSucc)

instance instSemiGroupGroup (S : SemiGroup) (p : ℕ) : Group (S.G p) := S.grp p

/-- A coefficient system over a semi-simplicial group. -/
structure CoeffSys (S : SemiGroup) where
  /-- The complexes. -/
  K : ∀ p, GCx (S.G p)
  /-- The maps along the faces. -/
  map : ∀ p i, GHom (S.face p i) (K (p + 1)) (K p)
  map_map : ∀ p (i j : Fin (p + 2)), i ≤ j → ∀ x,
    (map p i).hom.f ((map (p + 1) j.succ).hom.f x) =
      (map p j).hom.f ((map (p + 1) i.castSucc).hom.f x)

/-- An alternating sum of faces composed with the next one vanishes. -/
theorem alternating_faces_sq {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p : ℕ} (F : Fin (p + 2) → B →+ C) (F' : Fin (p + 3) → A →+ B)
    (h : ∀ i j : Fin (p + 2), i ≤ j → ∀ x, F i (F' j.succ x) = F j (F' i.castSucc x)) (x : A) :
    (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      F i (∑ j : Fin (p + 3), ((-1 : ℤ) ^ (j : ℕ)) • F' j x)) = 0 := by
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  let P := Fin (p + 2) × Fin (p + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),
      ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' he
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd he,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst he)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    simp only [S, Finset.mem_filter_univ] at hij
    simp only [φ, Fin.val_succ, Fin.val_castLT]
    rw [h (j.castLT (lt_of_le_of_lt hij i.is_lt)) i (by simpa [Fin.le_def] using hij),
      Fin.castSucc_castLT, ← neg_smul]
    congr 1
    rw [show (j : ℕ) + ((i : ℕ) + 1) = (i : ℕ) + j + 1 by omega, pow_succ]
    simp

/-- The value of a map of chains on a generator. -/
theorem chains_gen {G H : Type} [Group G] [Group H] {f : G →* H} {A : GCx G} {B : GCx H}
    (F : GHom f A B) (j : ℕ) (g : Fin j → G) (a : A.X) :
    F.chains.f ((chainsLadder A).inc j (single g a)) =
      (chainsLadder B).inc j (single (f ∘ g) (F.hom.f a)) := by
  rw [GHom.chains, Ladder.Hom.tot_inc]
  simp

/-- Additive maps on chains agree when they agree on generators. -/
theorem chains_ext {G : Type} [Group G] {A : GCx G} {N : Type} [AddCommGroup N]
    (F F' : (Chains A).carrier →+ N)
    (h : ∀ j g a,
        F ((chainsLadder A).inc j (single g a)) = F' ((chainsLadder A).inc j (single g a)))
    (x : Chains A) : F x = F' x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of j v =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g a => exact h j g a

namespace CoeffSys

variable {S : SemiGroup}

/-- The alternating sum of the maps of chains along the faces. -/
def bdryFaces (K : CoeffSys S) (p : ℕ) : Cx.Hom (Chains (K.K (p + 1))) (Chains (K.K p)) where
  f := ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • (K.map p i).chains.f
  comm x := by
    simp only [AddMonoidHom.coe_finsetSum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((-1 : ℤ) ^ (i : ℕ)) • (K.map p i).chains.f _ = _
    rw [(K.map p i).chains.comm, ← map_zsmul]
    rfl

/-- The value of the alternating sum. -/
theorem bdryFaces_apply (K : CoeffSys S) (p : ℕ) (x : Chains (K.K (p + 1))) :
    (K.bdryFaces p).f x = ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • (K.map p i).chains.f x := by
  simp only [bdryFaces, AddMonoidHom.coe_finsetSum, Finset.sum_apply]
  rfl

/-- The levels of the total complex of chains. -/
@[reducible]
def ladder (K : CoeffSys S) : Ladder where
  V p := Chains (K.K p)
  φ p := K.bdryFaces p
  φ_φ p x := by
    rw [bdryFaces_apply, bdryFaces_apply]
    refine alternating_faces_sq (fun i => (K.map p i).chains.f)
      (fun j => (K.map (p + 1) j).chains.f) (fun i j hij x => ?_) x
    rw [← chains_comp, ← chains_comp]
    exact chains_congr (S.face_face p i j hij) _ _ (K.map_map p i j hij) x

/-- The total complex of chains with coefficients in a system. -/
abbrev TotChains (K : CoeffSys S) : Cx := K.ladder.tot

/-- A map of coefficient systems. -/
structure Hom (K L : CoeffSys S) where
  /-- The maps level by level. -/
  app : ∀ p, GHom (MonoidHom.id (S.G p)) (K.K p) (L.K p)
  natural : ∀ p i x,
    (app p).hom.f ((K.map p i).hom.f x) = (L.map p i).hom.f ((app (p + 1)).hom.f x)

/-- The map of levels of a map of systems. -/
@[reducible]
def Hom.ladder {K L : CoeffSys S} (F : Hom K L) : Ladder.Hom K.ladder L.ladder where
  f p := (F.app p).chains
  comm p x := by
    change (F.app p).chains.f ((K.bdryFaces p).f x) = (L.bdryFaces p).f ((F.app (p + 1)).chains.f x)
    rw [bdryFaces_apply, bdryFaces_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← chains_comp, ← chains_comp]
    exact congrArg _ (chains_congr (by ext; rfl) _ _ (F.natural p i) x)

/-- The map of total complexes of a map of systems. -/
abbrev Hom.totChains {K L : CoeffSys S} (F : Hom K L) : Cx.Hom K.TotChains L.TotChains :=
  F.ladder.tot

/-- A levelwise quasi-isomorphism of systems is one on total complexes. -/
theorem Hom.totChains_qis {K L : CoeffSys S} (F : Hom K L) (h : ∀ p, Cx.Qis (F.app p).hom) :
    Cx.Qis F.totChains :=
  F.ladder.tot_qis fun p => (F.app p).chains_qis (h p)

/-- The cone of a map of systems. -/
@[reducible]
def cone {K L : CoeffSys S} (F : Hom K L) : CoeffSys S where
  K p := GCx.cone (F.app p)
  map p i :=
    { hom :=
        { f := (K.map p i).hom.f.prodMap (L.map p i).hom.f
          comm := fun x => Prod.ext (by
              change (K.map p i).hom.f (-(K.K (p + 1)).X.d x.1) =
                -(K.K p).X.d ((K.map p i).hom.f x.1)
              rw [map_neg, (K.map p i).hom.comm]) (by
              change (L.map p i).hom.f ((F.app (p + 1)).hom.f x.1 + (L.K (p + 1)).X.d x.2) =
                (F.app p).hom.f ((K.map p i).hom.f x.1) + (L.K p).X.d ((L.map p i).hom.f x.2)
              rw [map_add, F.natural, (L.map p i).hom.comm]) }
      equivariant := fun g x => Prod.ext ((K.map p i).equivariant g x.1)
        ((L.map p i).equivariant g x.2) }
  map_map p i j hij x := Prod.ext (K.map_map p i j hij x.1) (L.map_map p i j hij x.2)

/-- The value of the maps of chains along the faces of a cone, seen in the cone of chains. -/
theorem cone_map_chains {K L : CoeffSys S} (F : Hom K L) (p : ℕ) (i : Fin (p + 2))
    (x : Chains ((cone F).K (p + 1))) :
    (chainsConeHom (F.app p)).f (((cone F).map p i).chains.f x) =
      ((K.map p i).chains.f ((chainsConeHom (F.app (p + 1))).f x).1,
        (L.map p i).chains.f ((chainsConeHom (F.app (p + 1))).f x).2) := by
  refine chains_ext ((chainsConeHom (F.app p)).f.comp ((cone F).map p i).chains.f)
    (((K.map p i).chains.f.comp
        ((AddMonoidHom.fst _ _).comp (chainsConeHom (F.app (p + 1))).f)).prod
      ((L.map p i).chains.f.comp
        ((AddMonoidHom.snd _ _).comp (chainsConeHom (F.app (p + 1))).f)))
    (fun j g v => ?_) x
  obtain ⟨a, b⟩ := v
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply]
  rw [chains_gen]
  erw [chainsConeHom_inc, chainsConeHom_inc]
  refine Prod.ext ?_ ?_
  · change _ = (K.map p i).chains.f ((-1 : ℤ) ^ j • (chainsLadder (K.K (p + 1))).inc j (single g a))
    rw [map_zsmul, chains_gen]
    rfl
  · change _ = (L.map p i).chains.f ((chainsLadder (L.K (p + 1))).inc j (single g b))
    rw [chains_gen]
    rfl

/-- If the total complex of the cone is acyclic, the map is a quasi-isomorphism. -/
theorem Hom.qis_of_cone_acyclic {K L : CoeffSys S} (F : Hom K L)
    (h : (cone F).TotChains.Acyclic) : Cx.Qis F.totChains := by
  let e : Ladder.Hom (cone F).ladder (Ladder.coneLadder F.ladder) :=
    { f := fun p => chainsConeHom (F.app p)
      comm := fun p x => by
        change (chainsConeHom (F.app p)).f (((cone F).bdryFaces p).f x) =
          ((K.bdryFaces p).f ((chainsConeHom (F.app (p + 1))).f x).1,
            (L.bdryFaces p).f ((chainsConeHom (F.app (p + 1))).f x).2)
        rw [bdryFaces_apply, bdryFaces_apply, bdryFaces_apply, map_sum]
        refine Prod.ext ?_ ?_
        · refine (Prod.fst_sum ..).trans (Finset.sum_congr rfl fun i _ => ?_)
          rw [map_zsmul, cone_map_chains]
          rfl
        · refine (Prod.snd_sum ..).trans (Finset.sum_congr rfl fun i _ => ?_)
          rw [map_zsmul, cone_map_chains]
          rfl }
  exact (Ladder.tot_cone_acyclic_iff F.ladder).1
    ((e.tot_qis fun p => chainsConeHom_qis (F.app p)).acyclic_right h)

end CoeffSys

end StableMappingClass.Closing
