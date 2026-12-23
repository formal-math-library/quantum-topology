import Canon.Lemmas.FurtherTheory.SplitEdgeSite.Words
import Canon.StringNet.SplitEdgeSite
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spins at vertices of valence two

At a vertex of valence two of the graph of the Levin–Wen model, the two labels of a spin are dual to
each other, and they determine the spin. So a spin is given by the label of one leg.

## Main results

* `Supplements.LevinWen.existsUnique_spin`: a spin is given by the label of any of the two legs.
-/

universe v u t

namespace Supplements.LevinWen

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [RightRigidCategory C]

/-- The classes of simple objects of isomorphic signed representatives are equal. -/
theorem eq_of_signed_iso {b : Bool} {c c' : SimpleClass C}
    (h : Nonempty (signed b c.out ≅ signed b c'.out)) : c = c' := by
  obtain ⟨e⟩ := h
  obtain ⟨e₁⟩ := FurtherTheory.nonempty_signed_out_iso ℂ b true c
  obtain ⟨e₂⟩ := FurtherTheory.nonempty_signed_out_iso ℂ b true c'
  have h : (if b = true then c else SimpleClass.dual ℂ c) =
      if b = true then c' else SimpleClass.dual ℂ c' := by
    rw [← SimpleClass.mk_out (if b = true then c else SimpleClass.dual ℂ c),
      ← SimpleClass.mk_out (if b = true then c' else SimpleClass.dual ℂ c')]
    exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e₁.symm ≪≫ e ≪≫ e₂⟩
  cases b
  · simpa [SimpleClass.dual_dual] using congrArg (SimpleClass.dual ℂ) h
  · exact h

/-- Exactly one signed simple object has the unit in its product with a given simple object, and
this once. -/
theorem existsUnique_signed (X : C) [Simple X] (b : Bool) : ∃ c : SimpleClass C,
    Module.finrank ℂ (𝟙_ C ⟶ X ⊗ signed b c.out) = 1 ∧
      ∀ c' : SimpleClass C, 0 < Module.finrank ℂ (𝟙_ C ⟶ X ⊗ signed b c'.out) → c' = c := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasKernels ℂ C
  obtain ⟨Z, ⟨p⟩⟩ := IsMultitensor.exists_rightDual ℂ X
  have := IsMultitensor.simple_of_exactPairing ℂ X Z
  obtain ⟨e⟩ := FurtherTheory.nonempty_signed_out_iso ℂ true b (SimpleClass.mk Z)
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso Z
  refine ⟨_, (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso X (e.symm ≪≫ e'))).finrank_eq.trans
    (finrank_unit_hom_tensor_dual ℂ X Z), fun c' hc' => ?_⟩
  have := FurtherTheory.simple_signed_out ℂ b c'
  rw [← (Semisimple.tensorLeftHomLinearEquiv (k := ℂ) (𝟙_ C) X Z _).finrank_eq,
    (Linear.homCongr ℂ (ρ_ Z) (Iso.refl _)).finrank_eq] at hc'
  have := Module.nontrivial_of_finrank_pos hc'
  obtain ⟨f, hf⟩ := exists_ne (0 : Z ⟶ signed b c'.out)
  have := isIso_of_hom_simple hf
  exact eq_of_signed_iso ⟨(asIso f).symm ≪≫ e'.symm ≪≫ e⟩

variable {D V E F : Type t} [Finite D] (Γ : CombinatorialMapB D V E F) (o : Orientation Γ.dual)
  (first : {a : V → D // ∀ v, Γ.vert (a v) = v})

omit [Linear ℂ C] [IsFusion ℂ C] in
/-- At a vertex of valence two the word is the product of two signed labels. -/
theorem exists_vertexWord_eq {v : V} (hv : Nat.card {h : D // Γ.vert h = v} = 2) :
    ∃ h, h ≠ ⟨first.1 v, first.2 v⟩ ∧ (∀ h', h' = ⟨first.1 v, first.2 v⟩ ∨ h' = h) ∧ ∃ b b' : Bool,
      ∀ x : {h : D // Γ.vert h = v} → SimpleClass C, vertexWord C Γ o first v x =
        signed b (x ⟨first.1 v, first.2 v⟩).out ⊗ (signed b' (x h).out ⊗ 𝟙_ C) := by
  classical
  have hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v := fun v =>
    (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)
  have hmem (d : D) : d ∈ walk Γ.dual (Γ.flip (first.1 v)) ↔ Γ.vert (Γ.flip d) = v :=
    mem_walk_base_iff Γ.dual hbase v d
  have hlen : (walk Γ.dual (Γ.flip (first.1 v))).length = 2 := by
    rw [← hv, ← List.toFinset_card_of_nodup (nodup_walk Γ.dual _), ← Set.ncard_coe_finset,
      ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Γ.flip.subtypeEquiv fun d => by
      rw [Finset.mem_coe, List.mem_toFinset, hmem])
  obtain ⟨d, hd⟩ : ∃ d, walk Γ.dual (Γ.flip (first.1 v)) = [Γ.flip (first.1 v), d] := by
    unfold walk at hlen ⊢
    rw [List.length_iterate] at hlen
    exact ⟨_, congrArg _ hlen⟩
  have hnd : Γ.flip (first.1 v) ≠ d := by simpa [hd] using nodup_walk Γ.dual (Γ.flip (first.1 v))
  have hd' : Γ.vert (Γ.flip d) = v := (hmem d).1 (by simp [hd])
  refine ⟨⟨Γ.flip d, hd'⟩, fun h => hnd ?_, fun h' => ?_, o.1 (Γ.flip (first.1 v)), o.1 d,
    fun x => ?_⟩
  · exact (congrArg (fun h => Γ.flip h.1) h).symm.trans (Γ.flip_flip d)
  · have h := (hmem (Γ.flip h'.1)).2 ((congrArg Γ.vert (Γ.flip_flip _)).trans h'.2)
    rw [hd, List.mem_pair] at h
    exact h.imp (fun h => Subtype.ext (Γ.flip.injective h))
      fun h => Subtype.ext ((Γ.flip_flip h'.1).symm.trans (congrArg Γ.flip h))
  · unfold vertexWord
    rw [hd]
    refine congrArg₂ (fun X Y => X ⊗ (Y ⊗ 𝟙_ C)) ?_ (dif_pos hd')
    have h : Γ.vert (Γ.flip (Γ.flip (first.1 v))) = v := by rw [Γ.flip_flip, first.2 v]
    exact (dif_pos h).trans (congrArg (fun h => signed _ (x h).out) (Subtype.ext (Γ.flip_flip _)))

/-- At a vertex of valence two there is one spin with a given label of the first leg. -/
theorem existsUnique_spin_first {v : V} (hv : Nat.card {h : D // Γ.vert h = v} = 2)
    (l : SimpleClass C) : ∃! i : SplitEdgeSite C Γ o first false (Sum.inr v),
      i.1 ⟨first.1 v, first.2 v⟩ = l := by
  classical
  obtain ⟨h, hne, hall, b, b', hw⟩ := exists_vertexWord_eq (C := C) Γ o first hv
  have := FurtherTheory.simple_signed_out ℂ b l
  obtain ⟨c, hc, huniq⟩ := existsUnique_signed (signed b l.out) b'
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hfin (x : {h : D // Γ.vert h = v} → SimpleClass C) (hx : x ⟨first.1 v, first.2 v⟩ = l) :
      Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x) =
        Module.finrank ℂ (𝟙_ C ⟶ signed b l.out ⊗ signed b' (x h).out) := by
    rw [hw, hx]
    exact (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso _ (ρ_ _))).finrank_eq
  let x : {h : D // Γ.vert h = v} → SimpleClass C := Function.update (fun _ => c) ⟨_, first.2 v⟩ l
  have hx : x ⟨first.1 v, first.2 v⟩ = l := Function.update_self ..
  have hx' : x h = c := Function.update_of_ne hne ..
  have hx1 : Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x) = 1 := by rw [hfin x hx, hx', hc]
  refine ⟨⟨x, Fin.cast hx1.symm 0⟩, hx, fun i hi => ?_⟩
  have hix : i.1 = x := by
    funext h'
    obtain rfl | rfl := hall h'
    · exact hi.trans hx.symm
    · exact (huniq _ (i.2.pos.trans_eq (hfin _ hi))).trans hx'.symm
  refine Sigma.ext hix ((Fin.heq_ext_iff (congrArg (fun x => Module.finrank ℂ
    (𝟙_ C ⟶ vertexWord C Γ o first v x)) hix)).2 ?_)
  exact Nat.lt_one_iff.1 (i.2.2.trans_eq ((congrArg (fun x => Module.finrank ℂ
    (𝟙_ C ⟶ vertexWord C Γ o first v x)) hix).trans hx1))

/-- **A spin at a vertex of valence two is given by the label of any of its two legs.** -/
theorem existsUnique_spin {v : V} (hv : Nat.card {h : D // Γ.vert h = v} = 2)
    (h : {h : D // Γ.vert h = v}) (l : SimpleClass C) :
    ∃! i : SplitEdgeSite C Γ o first false (Sum.inr v), i.1 h = l := by
  classical
  have hbase (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) :
      Γ.dual.face (Γ.flip (first.1 v)) = v :=
    (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)
  obtain ⟨first', rfl⟩ : ∃ first' : {a : V → D // ∀ v, Γ.vert (a v) = v},
      ⟨first'.1 v, first'.2 v⟩ = h :=
    ⟨⟨Function.update first.1 v h.1, fun w => by
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self, h.2]
      · rw [Function.update_of_ne hw, first.2]⟩, Subtype.ext (Function.update_self v h.1 first.1)⟩
  let e : SplitEdgeSite C Γ o first false (Sum.inr v) ≃
      SplitEdgeSite C Γ o first' false (Sum.inr v) :=
    Equiv.sigmaCongrRight fun x => finCongr (FurtherTheory.finrank_unit_hom_listObj_walk ℂ Γ.dual _
      (fun d => by
        split_ifs
        · exact FurtherTheory.simple_signed_out ℂ _ _
        · exact IsFusion.simple_unit ℂ C) ((hbase first).trans (hbase first').symm))
  exact (e.bijective.existsUnique_iff (p := fun i => i.1 ⟨first'.1 v, first'.2 v⟩ = l)).1
    (existsUnique_spin_first Γ o first' hv l)

end Supplements.LevinWen
