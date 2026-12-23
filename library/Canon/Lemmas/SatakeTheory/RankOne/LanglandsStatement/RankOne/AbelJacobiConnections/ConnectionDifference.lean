import Canon.Lemmas.ClassicalLanglands.Connection.UnitConnection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.FormsFamily

/-!
# The difference of two connections along a factor

Two connections along `X` on an invertible module on `X × T` differ by exactly one form along
`X`.

## Main results

* `ClassicalLanglands.exists_isFormAlong_act_eq`: the difference.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X T : Over (Spec (CommRingCat.of k))}
  {N : (X ⊗ T).left.Modules}

/-- A function killing every section of an invertible module over the smaller opens is zero. -/
theorem eq_zero_of_forall_smul_eq_zero {Z : Scheme.{u}} {M : Z.Modules} (hM : M.IsInvertible)
    {W : Z.Opens} {a : Γ(Z, W)}
    (h : ∀ (W' : Z.Opens) (l : W' ≤ W) (s : Γ(M, W')),
      Z.presheaf.map (homOfLE l).op a • s = 0) : a = 0 := by
  choose U hxU e he using fun x => hM.exists_isGenerator (X := Z) x
  refine Z.sheaf.eq_of_locally_eq' (fun x => W ⊓ U x) W (fun x => homOfLE inf_le_left)
    (fun x hx => Opens.mem_iSup.2 ⟨x, hx, hxU x⟩) a 0 fun x => ?_
  change Z.presheaf.map (homOfLE (inf_le_left : W ⊓ U x ≤ W)).op a =
    Z.presheaf.map (homOfLE (inf_le_left : W ⊓ U x ≤ W)).op 0
  rw [map_zero]
  exact (he x _ inf_le_right).1 ((h _ inf_le_left _).trans (zero_smul _ _).symm)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Along each vector field two connections differ by a function. -/
theorem exists_act_eq_add_smul (hN : N.IsInvertible)
    (C C' : ConnectionAlong (fst X T) (snd X T) N) {U : X.left.Opens} {W : (X ⊗ T).left.Opens}
    (h : W ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) :
    ∃ a : Γ((X ⊗ T).left, W), ∀ (W' : (X ⊗ T).left.Opens) (l : W' ≤ W) (s : Γ(N, W')),
      C'.act (l.trans h) P s =
        C.act (l.trans h) P s + (X ⊗ T).left.presheaf.map (homOfLE l).op a • s := by
  obtain ⟨C₀, -, huniv⟩ := exists_connectionAlong_unit X T
  have hsmul : ∀ (W' : (X ⊗ T).left.Opens) (l : W' ≤ W) (r : Γ((X ⊗ T).left, W'))
      (s : Γ(N, W')), C'.act (l.trans h) P (r • s) - C.act (l.trans h) P (r • s) =
        r • (C'.act (l.trans h) P s - C.act (l.trans h) P s) := fun W' l r s =>
    (congrArg₂ (· - ·) (huniv C' U W' (l.trans h) P r s) (huniv C U W' (l.trans h) P r s)).trans
      ((add_sub_add_left_eq_sub _ _ _).trans (smul_sub r _ _).symm)
  obtain ⟨a, ha⟩ := exists_scalar (M := N) (P := W)
    (fun z hz => by
      obtain ⟨V, hzV, e, he⟩ := hN.exists_isGenerator (X := (X ⊗ T).left) z
      exact ⟨W ⊓ V, N.res inf_le_right e, And.intro hz hzV, inf_le_left,
        fun W' hW' => by simpa only [res_res] using he W' (hW'.trans inf_le_right)⟩)
    (fun W' l =>
      { toFun := fun s => C'.act (l.trans h) P s - C.act (l.trans h) P s
        map_add' := fun s s' =>
          (congrArg₂ (· - ·) (map_add (C'.act (l.trans h) P) s s')
            (map_add (C.act (l.trans h) P) s s')).trans (add_sub_add_comm _ _ _ _)
        map_smul' := hsmul W' l })
    (fun {V V'} l i s => (map_sub (N.presheaf.map (homOfLE i).op).hom _ _).trans
      (congrArg₂ (· - ·) (C'.act_map (l.trans h) i P s) (C.act_map (l.trans h) i P s)))
  exact ⟨a, fun W' l s => eq_add_of_sub_eq' (ha W' l s)⟩

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- **Two connections along a factor differ by a form.** -/
theorem exists_isFormAlong_act_eq (hN : N.IsInvertible)
    (C C' : ConnectionAlong (fst X T) (snd X T) N) :
    ∃ ω : ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens},
        W ≤ (fst X T).left ⁻¹ᵁ U → vectorFields X U →+ Γ((X ⊗ T).left, W),
      IsFormAlong ω ∧ ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens}
        (h : W ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) (s : Γ(N, W)),
        C'.act h P s = C.act h P s + ω h P • s := by
  choose a ha using fun {U : X.left.Opens} {W : (X ⊗ T).left.Opens}
    (h : W ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) => exists_act_eq_add_smul hN C C' h P
  have huniq : ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U)
      (P : vectorFields X U) (c : Γ((X ⊗ T).left, W)),
      (∀ (W' : (X ⊗ T).left.Opens) (l : W' ≤ W) (s : Γ(N, W')),
        C'.act (l.trans h) P s =
          C.act (l.trans h) P s + (X ⊗ T).left.presheaf.map (homOfLE l).op c • s) →
      c = a h P := fun h P c hc => sub_eq_zero.1 (eq_zero_of_forall_smul_eq_zero hN fun W' l s => by
    rw [map_sub, sub_smul, sub_eq_zero]
    exact add_left_cancel ((hc W' l s).symm.trans (ha h P W' l s)))
  have hadd : ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U)
      (P Q : vectorFields X U), a h (P + Q) = a h P + a h Q := fun h P Q =>
    (huniq h (P + Q) _ fun W' l s =>
      ((DFunLike.congr_fun (map_add (C'.act (l.trans h)) P Q) s).trans
        (congrArg₂ (· + ·) (ha h P W' l s) (ha h Q W' l s))).trans
          ((add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·)
            (DFunLike.congr_fun (map_add (C.act (l.trans h)) P Q) s).symm
            ((add_smul _ _ s).symm.trans (congrArg (· • s) (map_add _ _ _).symm))))).symm
  refine ⟨fun h => AddMonoidHom.mk' (a h) (hadd h), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro U W W' h l P
    refine huniq (l.trans h) P _ fun W'' l' s => ?_
    refine (ha h P W'' (l'.trans l) s).trans
      (congrArg (C.act ((l'.trans l).trans h) P s + ·) (congrArg (· • s) ?_))
    exact (restrictSections_restrictSections (X ⊗ T) l l' _).symm
  · intro U U' W hU h P
    refine (huniq h _ _ fun W' l s => ?_).symm
    rw [C'.act_restrict, C.act_restrict]
    exact ha (h.trans fun _ hz => hU hz) P W' l s
  · intro U W h c P
    refine (huniq h _ _ fun W' l s => ?_).symm
    refine (C'.act_smul (l.trans h) c P s).trans ?_
    refine (congrArg (pullSection (fst X T) (l.trans h) c • ·) (ha h P W' l s)).trans ?_
    refine (smul_add _ _ _).trans (congrArg₂ (· + ·) (C.act_smul (l.trans h) c P s).symm ?_)
    refine (smul_smul _ _ s).trans (congrArg (· • s) ?_)
    exact ((_root_.map_mul _ _ _).trans
      (congrArg (· * (X ⊗ T).left.presheaf.map (homOfLE l).op (a h P))
        (InvariantFrame.map_pullSection (fst X T) h l c))).symm
  · intro U W h P s
    have e := ha h P W le_rfl s
    rwa [show (X ⊗ T).left.presheaf.map (homOfLE (le_refl W)).op (a h P) = a h P from
      restrictSections_self (X ⊗ T) _ _] at e

end SatakeTheory.RankOne.ClassicalLanglands

end
