import Canon.Other.Proofs.Lemmas.Algebra.LagrangianRelation
import Canon.Other.Proofs.Lemmas.Algebra.MaslovSum

/-!
# The Maslov index on the parts of a splitting

A self-adjoint idempotent `P` splits a space with a form into the orthogonal ranges of `P` and
`partRest P`. On subspaces that `P` preserves the Maslov index is the sum of those on the two parts,
and the associativity identity of a Lagrangian relation that commutes with splittings of its two
sides holds on each part.
-/

noncomputable section

open LinearMap

namespace Canon

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A self-adjoint idempotent. -/
structure IsPart (ω : LinearMap.BilinForm ℝ V) (P : V →ₗ[ℝ] V) : Prop where
  idem : ∀ v, P (P v) = P v
  adjoint : ∀ u v, ω (P u) v = ω u (P v)

/-- The rest of an element beside its part. -/
def partRest (P : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  LinearMap.id - P

@[simp] theorem partRest_apply (P : V →ₗ[ℝ] V) (v : V) : partRest P v = v - P v :=
  rfl

/-- The classes whose part lies in `L` and whose rest lies in `L'`. -/
def mixSubspace (P : V →ₗ[ℝ] V) (L L' : Submodule ℝ V) : Submodule ℝ V :=
  L.comap P ⊓ L'.comap (partRest P)

namespace IsPart

variable {ω : LinearMap.BilinForm ℝ V} {P : V →ₗ[ℝ] V} (hP : IsPart ω P)
include hP

theorem mem_range {v : V} : v ∈ range P ↔ P v = v :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ hP.idem u, fun h ↦ ⟨v, h⟩⟩

theorem compl : IsPart ω (partRest P) where
  idem v := by simp [hP.idem]
  adjoint u v := by simp [hP.adjoint]

/-- The form is the sum of its values on the two parts. -/
theorem apply_eq_add (u v : V) :
    ω u v = ω (P u) (P v) + ω ((partRest P) u) ((partRest P) v) := by
  have h : ω (P u) (P v) = ω (P u) v := by rw [hP.adjoint, hP.idem, ← hP.adjoint]
  simp [h, hP.adjoint u v, map_sub]

theorem apply_mem_mix {L L' : Submodule ℝ V} {v : V} (h : v ∈ mixSubspace P L L') :
    P v ∈ mixSubspace P L L' := by
  refine ⟨?_, ?_⟩
  · simpa [hP.idem] using h.1
  · simp [hP.idem]

/-- A subspace mixed from two Lagrangians is Lagrangian. -/
theorem isLagrangian_mix {L L' : Submodule ℝ V} (hL : IsLagrangian ω L)
    (hL' : IsLagrangian ω L') (hi : ∀ v ∈ L, P v ∈ L) (hi' : ∀ v ∈ L', P v ∈ L') :
    IsLagrangian ω (mixSubspace P L L') := by
  refine Submodule.ext fun v ↦ ⟨fun hv ↦ ⟨hL.le fun l hl ↦ ?_, hL'.le fun l hl ↦ ?_⟩,
    fun hv u hu ↦ ?_⟩
  · show ω l (P v) = 0
    rw [← hP.adjoint]
    exact hv (P l) ⟨by simpa [hP.idem] using hi l hl, by simp [hP.idem]⟩
  · show ω l ((partRest P) v) = 0
    rw [← hP.compl.adjoint]
    exact hv _ ⟨by simp [hP.idem], by simpa [hP.idem] using L'.sub_mem hl (hi' l hl)⟩
  · show ω u v = 0
    rw [hP.apply_eq_add, hL.apply_eq_zero hu.1 hv.1, hL'.apply_eq_zero hu.2 hv.2, add_zero]

theorem mix_inf_range (L L' : Submodule ℝ V) :
    mixSubspace P L L' ⊓ range P = L ⊓ range P := by
  ext v
  refine and_congr_left fun h ↦ ?_
  simp [mixSubspace, hP.mem_range.1 h]

theorem mix_inf_range_compl (L L' : Submodule ℝ V) :
    mixSubspace P L L' ⊓ range (partRest P) = L' ⊓ range (partRest P) := by
  ext v
  refine and_congr_left fun h ↦ ?_
  have h' : P v = 0 := by simpa using hP.compl.mem_range.1 h
  simp [mixSubspace, h']

/-- The index is additive over the two parts. -/
theorem maslovIndex_eq_add [FiniteDimensional ℝ V] {A B C : Submodule ℝ V}
    (hA : ∀ v ∈ A, P v ∈ A) (hB : ∀ v ∈ B, P v ∈ B) (hC : ∀ v ∈ C, P v ∈ C) :
    maslovIndex ω A B C = maslovIndex ω (A ⊓ range P) (B ⊓ range P) (C ⊓ range P) +
      maslovIndex ω (A ⊓ range (partRest P)) (B ⊓ range (partRest P))
        (C ⊓ range (partRest P)) := by
  have key : ∀ {Q : V →ₗ[ℝ] V}, (∀ v ∈ A, Q v ∈ A) → (∀ v ∈ B, Q v ∈ B) → (∀ v ∈ C, Q v ∈ C) →
      ∀ x : maslovSpace A B C, (Q x.1.1, Q x.1.2) ∈
        maslovSpace (A ⊓ range Q) (B ⊓ range Q) (C ⊓ range Q) := fun {Q} a b c x ↦ by
    obtain ⟨⟨xA, xB⟩, xC⟩ := x.2
    refine ⟨⟨⟨a _ xA, x.1.1, rfl⟩, ⟨b _ xB, x.1.2, rfl⟩⟩, ?_⟩
    show Q x.1.1 + Q x.1.2 ∈ C ⊓ range Q
    rw [← map_add]
    exact ⟨c _ xC, _, rfl⟩
  let f : maslovSpace A B C →ₗ[ℝ]
      maslovSpace (A ⊓ range P) (B ⊓ range P) (C ⊓ range P) ×
        maslovSpace (A ⊓ range (partRest P)) (B ⊓ range (partRest P))
          (C ⊓ range (partRest P)) :=
    { toFun := fun x ↦ (⟨(P x.1.1, P x.1.2), key hA hB hC x⟩,
        ⟨((partRest P) x.1.1, (partRest P) x.1.2),
          key (fun v h ↦ A.sub_mem h (hA v h)) (fun v h ↦ B.sub_mem h (hB v h))
            (fun v h ↦ C.sub_mem h (hC v h)) x⟩)
      map_add' := fun x y ↦ by ext <;> simp <;> abel
      map_smul' := fun r x ↦ by ext <;> simp [smul_sub] }
  have hf : Function.Surjective f := by
    rintro ⟨⟨⟨a, b⟩, ha, hc⟩, ⟨⟨a', b'⟩, ha', hc'⟩⟩
    obtain ⟨⟨haA, haP⟩, hbB, hbP⟩ := ha
    obtain ⟨⟨haA', haP'⟩, hbB', hbP'⟩ := ha'
    have z : ∀ {v}, v ∈ range (partRest P) → P v = 0 := fun {v} h ↦ by
      simpa using hP.compl.mem_range.1 h
    refine ⟨⟨(a + a', b + b'), ⟨A.add_mem haA haA', B.add_mem hbB hbB'⟩, ?_⟩, ?_⟩
    · show a + a' + (b + b') ∈ C
      rw [add_add_add_comm]
      exact C.add_mem hc.1 hc'.1
    · refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (Prod.ext ?_ ?_)) <;>
        simp [f, hP.mem_range.1 haP, hP.mem_range.1 hbP, z haP', z hbP']
  have h : maslovForm ω A B C =
      ((maslovForm ω (A ⊓ range P) (B ⊓ range P) (C ⊓ range P)).prod
        (maslovForm ω (A ⊓ range (partRest P)) (B ⊓ range (partRest P))
          (C ⊓ range (partRest P)))).comp f :=
    QuadraticMap.ext fun x ↦ by simpa [f] using hP.apply_eq_add x.1.2 x.1.1
  obtain ⟨h₁, h₂⟩ := QuadraticForm.sigPos_prod_and_sigNeg_prod
    (maslovForm ω (A ⊓ range P) (B ⊓ range P) (C ⊓ range P))
    (maslovForm ω (A ⊓ range (partRest P)) (B ⊓ range (partRest P))
      (C ⊓ range (partRest P)))
  rw [maslovIndex, maslovIndex, maslovIndex, h, QuadraticForm.sigPos_comp_of_surjective _ _ hf,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hf, h₁, h₂]
  push_cast
  ring

variable {ω' : LinearMap.BilinForm ℝ W} {P' : W →ₗ[ℝ] W} (hP' : IsPart ω' P')
  {N : Submodule ℝ (V × W)} (hN : ∀ p ∈ N, (P p.1, P' p.2) ∈ N)

omit hP in
include hN in
theorem relationImage_invariant {L : Submodule ℝ V} (hL : ∀ v ∈ L, P v ∈ L) {w : W}
    (h : w ∈ relationImage N L) : P' w ∈ relationImage N L := by
  obtain ⟨v, hv, hvw⟩ := mem_relationImage.1 h
  exact mem_relationImage.2 ⟨P v, hL v hv, hN _ hvw⟩

omit hP in
include hN in
theorem relationPreimage_invariant {L : Submodule ℝ W} (hL : ∀ v ∈ L, P' v ∈ L) {v : V}
    (h : v ∈ relationPreimage N L) : P v ∈ relationPreimage N L := by
  obtain ⟨w, hw, hvw⟩ := mem_relationPreimage.1 h
  exact mem_relationPreimage.2 ⟨P' w, hL w hw, hN _ hvw⟩

include hP' hN in
/-- On the part of the target the image depends only on the part of the source. -/
theorem relationImage_mix_inf {L L' : Submodule ℝ V} (hL : ∀ v ∈ L, P v ∈ L) :
    relationImage N (mixSubspace P L L') ⊓ range P' = relationImage N L ⊓ range P' := by
  ext w
  refine and_congr_left fun h ↦ ?_
  simp only [SetLike.mem_coe, mem_relationImage]
  constructor <;> rintro ⟨v, hv, hvw⟩ <;> refine ⟨P v, ?_, hP'.mem_range.1 h ▸ hN _ hvw⟩
  · exact hv.1
  · exact ⟨by simpa [hP.idem] using hL v hv, by simp [hP.idem]⟩

include hP' hN in
/-- On the part of the source the preimage depends only on the part of the target. -/
theorem relationPreimage_mix_inf {L L' : Submodule ℝ W} (hL : ∀ v ∈ L, P' v ∈ L) :
    relationPreimage N (mixSubspace P' L L') ⊓ range P = relationPreimage N L ⊓ range P := by
  ext v
  refine and_congr_left fun h ↦ ?_
  simp only [SetLike.mem_coe, mem_relationPreimage]
  constructor <;> rintro ⟨w, hw, hvw⟩ <;> refine ⟨P' w, ?_, hP.mem_range.1 h ▸ hN _ hvw⟩
  · exact hw.1
  · exact ⟨by simpa [hP'.idem] using hL w hw, by simp [hP'.idem]⟩

include hP' hN in
/-- The associativity identity of a Lagrangian relation, on one part. -/
theorem maslovIndex_relation_assoc [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hω : ω.IsAlt) (hω' : ω'.IsAlt) (hn : ω.Nondegenerate) (hn' : ω'.Nondegenerate)
    (hL : IsLagrangian (relationForm ω ω') N) {a b : Submodule ℝ V} {e f : Submodule ℝ W}
    (ha : IsLagrangian ω a) (hb : IsLagrangian ω b) (he : IsLagrangian ω' e)
    (hf : IsLagrangian ω' f) (ia : ∀ v ∈ a, P v ∈ a) (ib : ∀ v ∈ b, P v ∈ b)
    (ie : ∀ v ∈ e, P' v ∈ e) (jf : ∀ v ∈ f, P' v ∈ f) :
    maslovIndex ω (a ⊓ range P) (b ⊓ range P) (relationPreimage N e ⊓ range P) +
        maslovIndex ω' (relationImage N a ⊓ range P') (e ⊓ range P') (f ⊓ range P') =
      maslovIndex ω' (relationImage N b ⊓ range P') (e ⊓ range P') (f ⊓ range P') +
        maslovIndex ω (a ⊓ range P) (b ⊓ range P) (relationPreimage N f ⊓ range P) := by
  have h := Canon.maslovIndex_relation_assoc hω hω' hn hn' hL ha
    (hP.isLagrangian_mix hb ha ib ia) he (hP'.isLagrangian_mix hf he jf ie)
  have ib' : ∀ v ∈ mixSubspace P b a, P v ∈ mixSubspace P b a := fun _ ↦ hP.apply_mem_mix
  have jf' : ∀ v ∈ mixSubspace P' f e, P' v ∈ mixSubspace P' f e := fun _ ↦ hP'.apply_mem_mix
  rw [hP.maslovIndex_eq_add ia ib' fun _ ↦ relationPreimage_invariant hN ie,
    hP'.maslovIndex_eq_add (fun _ ↦ relationImage_invariant hN ia) ie jf',
    hP'.maslovIndex_eq_add (fun _ ↦ relationImage_invariant hN ib') ie jf',
    hP.maslovIndex_eq_add ia ib' fun _ ↦ relationPreimage_invariant hN jf',
    hP.mix_inf_range, hP.mix_inf_range_compl, hP'.mix_inf_range, hP'.mix_inf_range_compl,
    hP.relationImage_mix_inf hP' hN ib, hP.relationPreimage_mix_inf hP' hN jf,
    maslovIndex_self hω, maslovIndex_self hω, maslovIndex_self_right hω',
    maslovIndex_self_right hω'] at h
  linarith

end IsPart

end Canon

end
