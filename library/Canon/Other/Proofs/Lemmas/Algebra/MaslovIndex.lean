import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureReduction

/-!
# Laws of the Maslov index

The Maslov index is totally antisymmetric, satisfies the cocycle law on four Lagrangians of a
symplectic space and is unchanged by symplectic maps.
-/

noncomputable section

open Module LinearMap

namespace Canon

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V}

omit [FiniteDimensional ℝ V] in
@[simp] theorem maslovForm_apply {A B C : Submodule ℝ V} (p : maslovSpace A B C) :
    maslovForm ω A B C p = ω p.1.2 p.1.1 := rfl

omit [FiniteDimensional ℝ V] in
/-- Two vectors of one Lagrangian pair to zero. -/
theorem IsLagrangian.apply_eq_zero {L : Submodule ℝ V} (h : IsLagrangian ω L) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) : ω x y = 0 := by
  rw [IsLagrangian] at h
  exact (h.symm ▸ hy : y ∈ ω.orthogonal L) x hx

/-- The Maslov index changes sign when the first two subspaces are exchanged. -/
theorem maslovIndex_swap (hω : ω.IsAlt) (A B C : Submodule ℝ V) :
    maslovIndex ω B A C = -maslovIndex ω A B C := by
  let f : maslovSpace B A C →ₗ[ℝ] maslovSpace A B C :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), ⟨p.2.1.2, p.2.1.1⟩, by
        simpa [add_comm] using p.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun q =>
    ⟨⟨(q.1.2, q.1.1), ⟨q.2.1.2, q.2.1.1⟩, by simpa [add_comm] using q.2.2⟩, rfl⟩
  have h : maslovForm ω B A C = (-maslovForm ω A B C).comp f :=
    QuadraticMap.ext fun p => by simpa [f] using (hω.neg_eq p.1.1 p.1.2).symm
  rw [maslovIndex, maslovIndex, h, QuadraticForm.sigPos_comp_of_surjective _ _ hf,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hf, sigPos_neg, sigNeg_neg]
  ring

/-- The Maslov index is unchanged by a cyclic permutation. -/
theorem maslovIndex_rotate (hω : ω.IsAlt) (A B C : Submodule ℝ V) :
    maslovIndex ω B C A = maslovIndex ω A B C := by
  let f : maslovSpace A B C →ₗ[ℝ] maslovSpace B C A :=
    { toFun := fun p => ⟨(p.1.2, -(p.1.1 + p.1.2)), ⟨p.2.1.2, C.neg_mem p.2.2⟩, by
        simpa using p.2.1.1⟩
      map_add' := fun p q => by ext <;> simp <;> abel
      map_smul' := fun r p => by ext <;> simp }
  have hf : Function.Surjective f := fun q => by
    refine ⟨⟨(-(q.1.1 + q.1.2), q.1.1), ⟨A.neg_mem q.2.2, q.2.1.1⟩, ?_⟩, ?_⟩
    · simpa using q.2.1.2
    · ext <;> simp [f]
  have h : maslovForm ω A B C = (maslovForm ω B C A).comp f :=
    QuadraticMap.ext fun p => by simpa [f, hω _] using (hω.neg_eq p.1.1 p.1.2).symm
  rw [maslovIndex, maslovIndex, h, QuadraticForm.sigPos_comp_of_surjective _ _ hf,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hf]

/-- The Maslov index vanishes when two of the subspaces coincide. -/
theorem maslovIndex_self (hω : ω.IsAlt) (A C : Submodule ℝ V) : maslovIndex ω A A C = 0 := by
  have := maslovIndex_swap hω A A C
  omega

/-- Triples `(a, b, c)` of the first three subspaces with sum in the fourth. -/
private def quadSpace (A B C D : Submodule ℝ V) : Submodule ℝ (V × V × V) :=
  A.prod (B.prod C) ⊓
    D.comap (fst ℝ V (V × V) + (fst ℝ V V + snd ℝ V V) ∘ₗ snd ℝ V (V × V))

omit [FiniteDimensional ℝ V] in
private theorem mem_quadSpace {A B C D : Submodule ℝ V} {p : V × V × V} :
    p ∈ quadSpace A B C D ↔ (p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ C) ∧ p.1 + (p.2.1 + p.2.2) ∈ D :=
  Iff.rfl

private def quadForm (ω : LinearMap.BilinForm ℝ V) (A B C D : Submodule ℝ V) :
    QuadraticForm ℝ (quadSpace A B C D) :=
  (LinearMap.BilinMap.toQuadraticMap
    (ω.compl₁₂ (fst ℝ V V ∘ₗ snd ℝ V (V × V)) (fst ℝ V (V × V)) +
      ω.compl₁₂ (snd ℝ V V ∘ₗ snd ℝ V (V × V))
        (fst ℝ V (V × V) + fst ℝ V V ∘ₗ snd ℝ V (V × V)))).restrict (quadSpace A B C D)

omit [FiniteDimensional ℝ V] in
private theorem quadForm_apply {A B C D : Submodule ℝ V} (p : quadSpace A B C D) :
    quadForm ω A B C D p = ω p.1.2.1 p.1.1 + ω p.1.2.2 (p.1.1 + p.1.2.1) := rfl

/-- The form on four Lagrangians has the signature of the two triangles cut by the diagonal. -/
private theorem quad_eq_add (hω : ω.IsAlt) (hn : ω.Nondegenerate) {A B C D : Submodule ℝ V}
    (hA : IsLagrangian ω A) (hC : IsLagrangian ω C) :
    (sigPos (quadForm ω A B C D) : ℤ) - sigNeg (quadForm ω A B C D) =
      maslovIndex ω A B C + maslovIndex ω A C D := by
  let I : Submodule ℝ (quadSpace A B C D) :=
    (LinearMap.ker (fst ℝ V V ∘ₗ snd ℝ V (V × V)) ⊓
      LinearMap.ker (fst ℝ V (V × V) + snd ℝ V V ∘ₗ snd ℝ V (V × V))).comap (Submodule.subtype _)
  let S : Submodule ℝ (quadSpace A B C D) :=
    (A ⊔ C).comap (fst ℝ V V ∘ₗ snd ℝ V (V × V) ∘ₗ Submodule.subtype _)
  have memI : ∀ w : quadSpace A B C D, w ∈ I ↔ w.1.2.1 = 0 ∧ w.1.1 + w.1.2.2 = 0 :=
    fun w => Iff.rfl
  have hI : ∀ w ∈ I, quadForm ω A B C D w = 0 := fun w hw => by
    obtain ⟨h1, h2⟩ := (memI w).1 hw
    rw [quadForm_apply, h1, eq_neg_of_add_eq_zero_right h2]
    simp [hω _]
  have hpolar : ∀ v w : quadSpace A B C D, w ∈ I →
      QuadraticMap.polar (quadForm ω A B C D) v w = 2 * ω v.1.2.1 w.1.1 := fun v w hw => by
    obtain ⟨h1, h2⟩ := (memI w).1 hw
    have e := eq_neg_of_add_eq_zero_right h2
    have hwC : w.1.1 ∈ C := by
      simpa [e] using C.neg_mem ((mem_quadSpace.1 w.2).1.2.2)
    have z1 := hC.apply_eq_zero (mem_quadSpace.1 v.2).1.2.2 hwC
    have z2 := hA.apply_eq_zero (mem_quadSpace.1 w.2).1.1 (mem_quadSpace.1 v.2).1.1
    have z3 := hω.neg_eq w.1.1 v.1.2.1
    simp only [QuadraticMap.polar, quadForm_apply, Submodule.coe_add, Prod.fst_add, Prod.snd_add,
      h1, e, map_add, map_zero, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.zero_apply, add_zero, hω _]
    linarith
  have horth : ω.orthogonal (A ⊓ C) = A ⊔ C := by
    have e : ω.orthogonal (A ⊔ C) = A ⊓ C := by
      ext x
      conv_rhs => rw [← hA, ← hC]
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
      refine ⟨fun h => ⟨fun a ha => h a (Submodule.mem_sup_left ha),
        fun c hc => h c (Submodule.mem_sup_right hc)⟩, fun h y hy => ?_⟩
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
      simp [h.1 a ha, h.2 c hc]
    rw [← e, LinearMap.BilinForm.orthogonal_orthogonal hn hω.isRefl]
  have hS : ∀ v, v ∈ S ↔ ∀ w ∈ I, QuadraticMap.polar (quadForm ω A B C D) v w = 0 := fun v => by
    change v.1.2.1 ∈ A ⊔ C ↔ _
    rw [← horth, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h w hw
      obtain ⟨h1, h2⟩ := (memI w).1 hw
      have hwC : w.1.1 ∈ C := by
        simpa [eq_neg_of_add_eq_zero_right h2] using C.neg_mem ((mem_quadSpace.1 w.2).1.2.2)
      rw [hpolar v w hw, ← hω.neg_eq, h _ ⟨(mem_quadSpace.1 w.2).1.1, hwC⟩]
      simp
    · intro h x hx
      have hw : (⟨(x, 0, -x), mem_quadSpace.2
          ⟨⟨hx.1, B.zero_mem, C.neg_mem hx.2⟩, by simp⟩⟩ : quadSpace A B C D) ∈ I :=
        (memI _).2 ⟨rfl, add_neg_cancel x⟩
      have h' := h _ hw
      rw [hpolar v _ hw] at h'
      rw [← hω.neg_eq]
      simp only [neg_eq_zero]
      linarith
  let f : (maslovSpace A B C × maslovSpace A C D) →ₗ[ℝ] S :=
    { toFun := fun p => ⟨⟨(p.1.1.1 + p.2.1.1, p.1.1.2, p.2.1.2 - (p.1.1.1 + p.1.1.2)),
          mem_quadSpace.2 ⟨⟨A.add_mem p.1.2.1.1 p.2.2.1.1, p.1.2.1.2,
            C.sub_mem p.2.2.1.2 p.1.2.2⟩, by
              convert p.2.2.2 using 1; simp; abel_nf⟩⟩, by
          change p.1.1.2 ∈ A ⊔ C
          have := Submodule.add_mem_sup (A.neg_mem p.1.2.1.1) p.1.2.2
          simpa using this⟩
      map_add' := fun p q => by ext <;> simp <;> abel
      map_smul' := fun r p => by ext <;> simp [smul_sub] }
  have hf : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (show v.1.2.1 ∈ A ⊔ C from hv)
    obtain ⟨⟨ha, hb, hc⟩, hd⟩ := mem_quadSpace.1 v.2
    refine ⟨(⟨(-x, v.1.2.1), ⟨A.neg_mem hx, hb⟩, ?_⟩,
      ⟨(v.1.1 + x, v.1.2.2 + y), ⟨A.add_mem ha hx, C.add_mem hc hy⟩, ?_⟩), ?_⟩
    · change -x + v.1.2.1 ∈ C
      simpa [← hxy] using hy
    · change v.1.1 + x + (v.1.2.2 + y) ∈ D
      convert hd using 1
      rw [← hxy]; abel
    · ext <;> simp [f, ← hxy]
  have hpull : ((quadForm ω A B C D).restrict S).comp f =
      (maslovForm ω A B C).prod (maslovForm ω A C D) := QuadraticMap.ext fun p => by
    obtain ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩, ⟨⟨a', c⟩, ⟨ha', hc⟩, hac⟩⟩ := p
    have z1 : ω c (a + b) = 0 := hC.apply_eq_zero hc hab
    have z2 : ω a a' = 0 := hA.apply_eq_zero ha ha'
    have z3 := hω.neg_eq b a
    simp only [map_add] at z1
    simp only [QuadraticMap.comp_apply, QuadraticMap.restrict_apply, QuadraticMap.prod_apply,
      quadForm_apply, maslovForm_apply, f, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, hω _]
    linarith
  obtain ⟨hp, hn'⟩ := QuadraticForm.sigPos_prod_and_sigNeg_prod
    (maslovForm ω A B C) (maslovForm ω A C D)
  have cp := QuadraticForm.sigPos_comp_of_surjective (V := maslovSpace A B C × maslovSpace A C D)
    (W := S) ((quadForm ω A B C D).restrict S) f
  have cn := QuadraticForm.sigNeg_comp_of_surjective (V := maslovSpace A B C × maslovSpace A C D)
    (W := S) ((quadForm ω A B C D).restrict S) f
  specialize cp hf
  specialize cn hf
  rw [hpull] at cp cn
  rw [cp] at hp
  rw [cn] at hn'
  rw [← QuadraticForm.sigPos_sub_sigNeg_restrict _ I S hI hS, hp, hn', maslovIndex, maslovIndex]
  push_cast
  ring

/-- The cocycle law of the Maslov index on four Lagrangians of a symplectic space. -/
theorem maslovIndex_cocycle (hω : ω.IsAlt) (hn : ω.Nondegenerate) {A B C D : Submodule ℝ V}
    (hA : IsLagrangian ω A) (hB : IsLagrangian ω B) (hC : IsLagrangian ω C)
    (hD : IsLagrangian ω D) :
    maslovIndex ω A B C + maslovIndex ω A C D =
      maslovIndex ω A B D + maslovIndex ω B C D := by
  let f : quadSpace A B C D →ₗ[ℝ] quadSpace B C D A :=
    { toFun := fun p => ⟨(p.1.2.1, p.1.2.2, -(p.1.1 + (p.1.2.1 + p.1.2.2))),
        mem_quadSpace.2 ⟨⟨p.2.1.2.1, p.2.1.2.2, D.neg_mem p.2.2⟩, by
          convert A.neg_mem p.2.1.1 using 1; simp; abel⟩⟩
      map_add' := fun p q => by ext <;> simp <;> abel
      map_smul' := fun r p => by ext <;> simp }
  have hf : Function.Surjective f := fun q =>
    ⟨⟨(-(q.1.1 + (q.1.2.1 + q.1.2.2)), q.1.1, q.1.2.1),
      mem_quadSpace.2 ⟨⟨A.neg_mem q.2.2, q.2.1.1, q.2.1.2.1⟩, by
        convert D.neg_mem q.2.1.2.2 using 1; simp⟩⟩, by ext <;> simp [f]⟩
  have h : quadForm ω A B C D = (quadForm ω B C D A).comp f := QuadraticMap.ext fun p => by
    have e1 := hω.neg_eq p.1.1 p.1.2.1
    have e2 := hω.neg_eq p.1.1 p.1.2.2
    have e3 := hω.neg_eq p.1.2.1 p.1.2.2
    simp only [QuadraticMap.comp_apply, quadForm_apply, f, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hω _]
    linarith
  have hs := quad_eq_add (B := B) (D := D) hω hn hA hC
  rw [h, QuadraticForm.sigPos_comp_of_surjective _ _ hf,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hf, quad_eq_add hω hn hB hD] at hs
  rw [← maslovIndex_rotate hω A B D] at *
  linarith

/-- A linear isometry keeps the Maslov index. -/
theorem maslovIndex_map {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {ω' : LinearMap.BilinForm ℝ W} (e : V ≃ₗ[ℝ] W) (he : ∀ x y, ω' (e x) (e y) = ω x y)
    (A B C : Submodule ℝ V) :
    maslovIndex ω' (A.map e.toLinearMap) (B.map e.toLinearMap) (C.map e.toLinearMap) =
      maslovIndex ω A B C := by
  let f : maslovSpace A B C →ₗ[ℝ]
      maslovSpace (A.map e.toLinearMap) (B.map e.toLinearMap) (C.map e.toLinearMap) :=
    { toFun := fun p => ⟨(e p.1.1, e p.1.2),
        ⟨Submodule.mem_map_of_mem p.2.1.1, Submodule.mem_map_of_mem p.2.1.2⟩,
        ⟨p.1.1 + p.1.2, p.2.2, by simp⟩⟩
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun r p => by ext <;> simp }
  have hf : Function.Surjective f := by
    rintro ⟨⟨u, w⟩, ⟨⟨a, ha, hau⟩, ⟨b, hb, hbw⟩⟩, c, hc, h⟩
    dsimp only at hau hbw h
    subst hau hbw
    refine ⟨⟨(a, b), ⟨ha, hb⟩, ?_⟩, rfl⟩
    have hcab : c = a + b := e.injective (by simpa using h)
    simpa [hcab] using hc
  have h : maslovForm ω A B C = (maslovForm ω' _ _ _).comp f :=
    QuadraticMap.ext fun p => by simpa [f] using (he p.1.2 p.1.1).symm
  rw [maslovIndex, maslovIndex, h, QuadraticForm.sigPos_comp_of_surjective _ _ hf,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hf]

end Canon
