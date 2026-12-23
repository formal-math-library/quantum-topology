/-
Curves glued with a loop on one side of a separating node.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Presented

/-!
# Curves glued with a loop on one side of a separating node

Gluing two points of one side and then the sides is the gluing of the two curves along two
joins.

## Main definitions

* `StableMappingClass.Recon.loopSideJoins`, `StableMappingClass.Recon.loopSideLeg`: the pattern.

## Main results

* `isGluingPattern_loopSide`, `ncard_loopSideJoins`: it is a pattern with two joins.
* `IsGluingHomeomorph.apply_labelGlue_glueNonsep`: the value on curves glued along the pattern.
-/

open Function Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n z g₁ g₂ n₁ n₂ : ℕ}

/-- The two joins: the loop and the separating node, the points of the side of the loop permuted
by `σ`. -/
def loopSideJoins (n₂ : ℕ) (σ : Equiv.Perm (Fin (n₁ + 1 + 2))) :
    Set (Sym2 (Σ b : Bool, Fin (cond b (n₂ + 1) (n₁ + 1 + 2)))) :=
  {s(⟨false, σ.symm (Fin.last (n₁ + 1)).castSucc⟩, ⟨false, σ.symm (Fin.last (n₁ + 2))⟩),
    s(⟨false, σ.symm (Fin.last n₁).castSucc.castSucc⟩, ⟨true, Fin.last n₂⟩)}

/-- The labels kept by the curves glued. -/
def loopSideLeg (σ : Equiv.Perm (Fin (n₁ + 1 + 2))) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (j : Fin n) :
    Σ b : Bool, Fin (cond b (n₂ + 1) (n₁ + 1 + 2)) :=
  Sum.elim (fun a => ⟨false, σ.symm a.castSucc.castSucc.castSucc⟩)
    (fun a => ⟨true, a.castSucc⟩) (l.symm j)

/-- There are two joins. -/
theorem ncard_loopSideJoins (σ : Equiv.Perm (Fin (n₁ + 1 + 2))) :
    (loopSideJoins n₂ σ).ncard = 2 :=
  ncard_pair fun h => by
    rcases Sym2.eq_iff.1 h with ⟨-, h'⟩ | ⟨h', -⟩ <;>
      exact Bool.noConfusion (congrArg Sigma.fst h')

/-- **The loop and the separating node are a gluing pattern.** -/
theorem isGluingPattern_loopSide (h₁ : z + 1 = g₁) (hg : g₁ + g₂ = g)
    (σ : Equiv.Perm (Fin (n₁ + 1 + 2))) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    IsGluingPattern (fun b => cond b g₂ z) (fun b => cond b (n₂ + 1) (n₁ + 1 + 2)) g n
      (loopSideJoins n₂ σ) (loopSideLeg σ l) where
  nonempty := ⟨false⟩
  injective_leg i j h := by
    refine l.symm.injective ?_
    simp only [loopSideLeg] at h
    rcases hi : l.symm i with a | a <;> rcases hj : l.symm j with b | b <;>
      simp_all
  not_isDiag := by
    rintro _ (rfl | rfl) <;> simp [Fin.ext_iff]
  disjoint := by
    rintro _ (rfl | rfl) _ (rfl | rfl) p hp hp' <;> try rfl
    all_goals
      rcases Sym2.mem_iff.1 hp with rfl | rfl <;> simp [Fin.ext_iff] at hp'
  leg_notMem j := by
    rintro _ (rfl | rfl) <;> simp only [loopSideLeg] <;>
      rcases l.symm j with a | a <;> simp [Fin.ext_iff] <;> omega
  covers := by
    rintro ⟨_ | _, a⟩
    · obtain ⟨a, rfl⟩ := σ.symm.surjective a
      induction a using Fin.lastCases with
      | last => exact .inr ⟨_, .inl rfl, by simp⟩
      | cast a =>
        induction a using Fin.lastCases with
        | last => exact .inr ⟨_, .inl rfl, by simp⟩
        | cast a =>
          induction a using Fin.lastCases with
          | last => exact .inr ⟨_, .inr rfl, by simp⟩
          | cast a => exact .inl ⟨l (.inl a), by simp [loopSideLeg]⟩
    · induction a using Fin.lastCases with
      | last => exact .inr ⟨_, .inr rfl, by simp⟩
      | cast a => exact .inl ⟨l (.inr a), by simp [loopSideLeg]⟩
  connected := by
    intro v w
    suffices h : Relation.EqvGen (fun a b => ∃ z ∈ loopSideJoins n₂ σ, ∃ p ∈ z, ∃ q ∈ z,
        p.1 = a ∧ q.1 = b) false true by
      cases v <;> cases w
      exacts [.refl _, h, .symm _ _ h, .refl _]
    exact .rel _ _ ⟨_, .inr rfl, _, Sym2.mem_mk_left _ _, _, Sym2.mem_mk_right _ _, rfl, rfl⟩
  genus_eq := by
    rw [ncard_loopSideJoins]
    simp
    omega

namespace IsGluingHomeomorph

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e)
include he

omit he in
/-- The curves glued, presented in the gluing. -/
theorem isPresentedIn_piece {ι : Type} {gs ns : ι → ℕ} {C : StableNodalCurve g n}
    {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {i : ∀ v, (Cs v).carrier → C.carrier} {v : ι}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v) ∧ IsOpenEmbedding (i v)) :
    IsPresentedIn M e ((e _ _).symm (.mk (Cs v))) (Sym2.map (i v) '' (Cs v).nodePairs)
      (fun a => i v ((Cs v).mark a)) (range (i v)) :=
  ⟨Cs v, (e _ _).apply_symm_apply _, i v, hi.1, hi.2, rfl, rfl, fun _ => rfl⟩

/-- **The value on curves glued along the pattern.** -/
theorem apply_labelGlue_glueNonsep (h₁ : z + 1 = g₁) (hg : g₁ + g₂ = g)
    (σ : Equiv.Perm (Fin (n₁ + 1 + 2))) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (Cs : ∀ b : Bool, StableNodalCurve (cond b g₂ z) (cond b (n₂ + 1) (n₁ + 1 + 2)))
    (C : StableNodalCurve g n) (hC : C.IsGluing Cs (loopSideJoins n₂ σ) (loopSideLeg σ l)) :
    e g n (labelGlue M hg l (M.glueNonsep (n := n₁ + 1) h₁ (M.relabel (g := z) σ
      ((e z (n₁ + 1 + 2)).symm (.mk (Cs false)))), (e g₂ (n₂ + 1)).symm (.mk (Cs true)))) =
      .mk C := by
  obtain ⟨-, i, hi, hb, hn, hm⟩ := hC
  have hd : Disjoint (range (i false)) (range (i true)) := disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb'⟩ =>
    Bool.noConfusion
      (congrArg Sigma.fst (hb.1 (a₁ := ⟨false, a⟩) (a₂ := ⟨true, b⟩) (ha.trans hb'.symm)))
  have hU : range (i false) ∪ range (i true) = univ := eq_univ_of_forall fun x => by
    obtain ⟨⟨_ | _, a⟩, rfl⟩ := hb.2 x
    exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]
  have hC : IsPresentedIn M e ((e g n).symm (.mk C)) C.nodePairs C.mark univ :=
    ⟨C, (e g n).apply_symm_apply _, id, mdifferentiable_id, IsOpenEmbedding.id, range_id,
      by simp, fun _ => rfl⟩
  have hA : IsPresentedIn M e ((e z (n₁ + 1 + 2)).symm (.mk (Cs false)))
      (Sym2.map (i false) '' (Cs false).nodePairs) (fun a => i false ((Cs false).mark a))
      (range (i false)) := isPresentedIn_piece (hi false)
  have hB : IsPresentedIn M e ((e g₂ (n₂ + 1)).symm (.mk (Cs true)))
      (Sym2.map (i true) '' (Cs true).nodePairs) (fun a => i true ((Cs true).mark a))
      (range (i true)) := isPresentedIn_piece (hi true)
  rw [← (e g n).apply_symm_apply (StableNodalCurve.Moduli.mk C)]
  refine congrArg _ (((he.presentedIn_labelGlue (he.presentedIn_glueNonsep (he.presentedIn_relabel
    hA σ) h₁) hB hd hg l).congr
      ?_ (fun j => ?_) hU).eq hC)
  · rw [hn, loopSideJoins, image_pair, Sym2.map_mk, Sym2.map_mk,
      show (⋃ b, Sym2.map (i b) '' (Cs b).nodePairs) = Sym2.map (i false) '' (Cs false).nodePairs ∪
        Sym2.map (i true) '' (Cs true).nodePairs from ext fun s => by
          simp [Bool.exists_bool]]
    simp only [union_singleton, union_insert, insert_union]
    exact insert_comm _ _ _
  · rw [hm, loopSideLeg]
    rcases l.symm j with a | a <;> rfl

end IsGluingHomeomorph

end StableMappingClass.Recon
