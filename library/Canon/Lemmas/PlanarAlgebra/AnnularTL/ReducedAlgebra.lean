/-
The affine Temperley–Lieb algebra modulo the diagrams with a returning curve.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Canon.PlanarAlgebra.AnnularTL.Affine
import Canon.PlanarAlgebra.AnnularTL.CellModule

/-!
# The reduced algebra of the annulus

The diagrams of the annulus in which a curve returns to the circle where it starts span a
two-sided ideal of the affine Temperley–Lieb algebra.  The quotient has the rotations as a basis
(Przytycki and Sikora, *Skein algebras of surfaces*, Lemma 15 and Remark 16).

## Main results

* `AnnularTL.AffineTL.exists_basis_rotation`: the ideal and the basis of the quotient.
* `AnnularTL.AffineTL.rotation_notMem_adjoin`: such diagrams do not generate the algebra.
-/

namespace AnnularTL.AffineTL

variable {n : ℕ}

/-- Different numbers of points give different rotations. -/
theorem rotation_injective [NeZero n] : Function.Injective (Diagram.rotation n) := by
  intro a b h
  have h1 := congrArg (fun D : Diagram n n => D.arc (Sum.inl (0, 0))) h
  simp only [Diagram.rotation_arc_inl, Sum.inr.injEq] at h1
  have h2 := congrArg Point.pos h1
  rw [Point.pos_shift, Point.pos_shift] at h2
  exact add_left_cancel h2

/-- All curves of a rotation join the two circles. -/
theorem throughCount_rotation (c : ℤ) : (Diagram.rotation n c).throughCount = n :=
  (Diagram.throughCount_eq_iff _).2 fun _ => rfl

/-- All curves of a composite join the two circles only if those of both factors do. -/
theorem throughCount_comp_eq [NeZero n] {a b : Diagram n n}
    (h : (a.comp b).throughCount = n) : a.throughCount = n ∧ b.throughCount = n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hb := CellModule.throughCount_of_comp a b h
  obtain ⟨d, rfl⟩ := b.exists_eq_rotation hn hb
  obtain ⟨c, hc⟩ := Diagram.exists_eq_rotation _ hn h
  have ha : a = Diagram.rotation n (c + -d) := by
    rw [← (Diagram.rotation_comp_rotation (-d) c).1, ← hc, Diagram.comp_assoc,
      (Diagram.rotation_comp_rotation (-d) d).1, add_neg_cancel, Diagram.rotation_zero,
      Diagram.comp_id]
  exact ⟨ha ▸ throughCount_rotation _, hb⟩

/-- **The reduced algebra of the annulus.**  For `n ≠ 0` the diagrams in which a curve returns to
its circle span a two-sided ideal of the affine Temperley–Lieb algebra, the rotations by all the
integers are a basis of the quotient, and they multiply by adding. -/
theorem exists_basis_rotation (δ : ℂ) (n : ℕ) [NeZero n] :
    ∃ I : Submodule ℂ (AffineTL δ n),
      I = Submodule.span ℂ (basisDiagram δ '' {D : Diagram n n | D.throughCount ≠ n}) ∧
      (∀ x ∈ I, ∀ y, y * x ∈ I ∧ x * y ∈ I) ∧
      (∃ b : Module.Basis ℤ ℂ (AffineTL δ n ⧸ I),
        ∀ t, b t = I.mkQ (basisDiagram δ (Diagram.rotation n t))) ∧
      ∀ s t, basisDiagram δ (Diagram.rotation n s) * basisDiagram δ (Diagram.rotation n t) =
        basisDiagram δ (Diagram.rotation n (s + t)) := by
  set I := Submodule.span ℂ (basisDiagram δ '' {D : Diagram n n | D.throughCount ≠ n})
  have hmem : ∀ D : Diagram n n, D.throughCount ≠ n → ∀ r : ℂ, r • basisDiagram δ D ∈ I :=
    fun D hD r => I.smul_mem r (Submodule.subset_span ⟨D, hD, rfl⟩)
  refine ⟨I, rfl, fun x hx y => ?_, ?_, fun s t => ?_⟩
  · induction hx using Submodule.span_induction with
    | zero => simp
    | add x x' _ _ hx hx' =>
      exact ⟨mul_add y x x' ▸ add_mem hx.1 hx'.1, add_mul x x' y ▸ add_mem hx.2 hx'.2⟩
    | smul r x _ hx =>
      exact ⟨mul_smul_comm r y x ▸ I.smul_mem r hx.1, smul_mul_assoc r x y ▸ I.smul_mem r hx.2⟩
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      induction y using AffineTL.induction with
      | h0 => simp
      | hadd y y' hy hy' =>
        exact ⟨add_mul y y' _ ▸ add_mem hy.1 hy'.1, mul_add _ y y' ▸ add_mem hy.2 hy'.2⟩
      | hbasis r a =>
        rw [smul_mul_assoc, mul_smul_comm, basisDiagram_mul, basisDiagram_mul]
        exact ⟨I.smul_mem r (hmem _ (fun h => hD (throughCount_comp_eq h).2) _),
          I.smul_mem r (hmem _ (fun h => hD (throughCount_comp_eq h).1) _)⟩
  · let L : AffineTL δ n →ₗ[ℂ] ℤ →₀ ℂ :=
      (Finsupp.lcomapDomain (Diagram.rotation n) rotation_injective : (Diagram n n →₀ ℂ) →ₗ[ℂ] _)
    have hL : ∀ t, L (basisDiagram δ (Diagram.rotation n t)) = Finsupp.single t 1 := fun t =>
      Finsupp.comapDomain_single _ t 1 rotation_injective.injOn
    have hker : I = LinearMap.ker L := by
      refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
      · rintro _ ⟨D, hD, rfl⟩
        refine Finsupp.ext fun t => ?_
        show (Finsupp.single D (1 : ℂ)) (Diagram.rotation n t) = 0
        exact Finsupp.single_eq_of_ne fun h => hD (h ▸ throughCount_rotation t)
      · have h0 : ∀ t, (show Diagram n n →₀ ℂ from x) (Diagram.rotation n t) = 0 := fun t =>
          DFunLike.congr_fun (LinearMap.mem_ker.1 hx) t
        rw [show x = _ from (Finsupp.sum_single (show Diagram n n →₀ ℂ from x)).symm]
        refine I.sum_mem fun D hD => ?_
        rw [show Finsupp.single D _ = _ from (Finsupp.smul_single_one D _).symm]
        refine hmem D (fun h => Finsupp.mem_support_iff.1 hD ?_) _
        obtain ⟨t, rfl⟩ := D.exists_eq_rotation (Nat.pos_of_ne_zero (NeZero.ne n)) h
        exact h0 t
    have hsurj : Function.Surjective L := fun f =>
      ⟨Finsupp.mapDomain (Diagram.rotation n) f,
        Finsupp.comapDomain_mapDomain _ rotation_injective f⟩
    refine ⟨.ofRepr ((Submodule.quotEquivOfEq I _ hker).trans (L.quotKerEquivOfSurjective hsurj)),
      fun t => ?_⟩
    rw [Module.Basis.coe_ofRepr, LinearEquiv.symm_apply_eq]
    exact (hL t).symm
  · rw [basisDiagram_mul, (Diagram.rotation_comp_rotation t s).1,
      (Diagram.rotation_comp_rotation t s).2, pow_zero, one_smul]

/-- The diagrams in which a curve returns to its circle do not generate the algebra: the rotation by
one point is not a combination of the unit and of their products. -/
theorem rotation_notMem_adjoin (δ : ℂ) (n : ℕ) [NeZero n] :
    basisDiagram δ (Diagram.rotation n 1) ∉
      Algebra.adjoin ℂ (basisDiagram δ '' {D : Diagram n n | D.throughCount ≠ n}) := by
  obtain ⟨I, hI, hmul, ⟨b, hb⟩, -⟩ := exists_basis_rotation δ n
  intro h
  obtain ⟨r, hr⟩ : ∃ r : ℂ, basisDiagram δ (Diagram.rotation n 1) - r • 1 ∈ I := by
    generalize basisDiagram δ (Diagram.rotation n 1) = x at h
    induction h using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, by simpa [hI] using Submodule.subset_span hx⟩
    | algebraMap r => exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      exact ⟨r + s, by simpa [add_smul, add_sub_add_comm] using add_mem hr hs⟩
    | mul x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      refine ⟨r * s, ?_⟩
      have := add_mem (hmul _ hr y).2 (I.smul_mem r hs)
      rwa [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul, sub_add_sub_cancel] at this
  have h1 : b 1 = r • b 0 := by
    rw [hb, hb, Diagram.rotation_zero, ← one_eq, ← map_smul, ← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero I).2 hr
  have h2 := DFunLike.congr_fun (congrArg b.repr h1) 1
  simp at h2

end AnnularTL.AffineTL
