/-
The torus acts on the finite-dimensional small quantum group.
-/
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.StatementNotions.SmallHopf.WeightIdempotent

/-!
# The torus on the small quantum group

A character `c` of the weight lattice multiplies the vectors of weight `x` in every object of
`Rep_q(G)` by `c x`.  Conjugation with these maps is an endomorphism of the small quantum group.

## Main result

* `StatementNotions.SmallHopf.exists_torusHom`: the endomorphism.
-/

open QuantumGroup

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (c : Multiplicative Λ →* ℂˣ)

/-- Maps that shift the weights commute with the torus up to a factor. -/
private theorem smul_mul_degreeScale (V : LusztigRep G ℂ q) {f : Module.End ℂ V.V} (a : Λ)
    (hf : ∀ x, ∀ v ∈ V.weight x, f v ∈ V.weight (x + a)) :
    ((c (.ofAdd a) : ℂ) • f) * V.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) =
      V.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) * f := by
  refine V.linearMap_ext fun x v hv ↦ ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, V.degreeScale_of_mem _ hv,
    V.degreeScale_of_mem _ (hf x v hv), LinearMap.smul_apply, map_smul, smul_smul, ofAdd_add,
    map_mul, Units.val_mul, mul_comm]

private theorem exists_conj (h : SmallHopf G q) : ∃ h' : SmallHopf G q,
    ∀ V : FreeLusztigRep G ℂ q, rep V h' * V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) =
      V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) * rep V h := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.Quotient.mk_surjective h
  simp only [rep_mk]
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · refine ⟨(c (.ofAdd (1 • G.root i)) : ℂ) • E G q i, fun V ↦ ?_⟩
      rw [map_smul]
      exact smul_mul_degreeScale c V.obj _ (V.obj.E_mem i 1)
    · refine ⟨(c (.ofAdd (-(1 • G.root i))) : ℂ) • F G q i, fun V ↦ ?_⟩
      rw [map_smul]
      exact smul_mul_degreeScale c V.obj _ fun x v hv ↦ sub_eq_add_neg x _ ▸ V.obj.F_mem i 1 x v hv
    · refine ⟨(c (.ofAdd 0) : ℂ) • K G q μ, fun V ↦ ?_⟩
      rw [map_smul]
      exact smul_mul_degreeScale c V.obj _ fun x v hv ↦ by
        rw [add_zero, rep_K_apply V μ hv]
        exact (V.obj.weight x).smul_mem _ hv
  | algebraMap r =>
    exact ⟨algebraMap ℂ _ r, fun V ↦ by
      rw [AlgHom.commutes, AlgHom.commutes]
      exact Algebra.commutes r _⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', fun V ↦ by rw [map_add, add_mul, ha', hb', map_add, mul_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' * b', fun V ↦ by
      rw [map_mul, mul_assoc, hb', ← mul_assoc, ha', map_mul, mul_assoc]⟩

private theorem ext_conj {a b : SmallHopf G q} (h : ∀ V : FreeLusztigRep G ℂ q,
    rep V a * V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) =
      rep V b * V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ))) : a = b :=
  ext_weight fun V x v hv ↦ by
    have h1 : rep V a (V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) v) =
      rep V b (V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) v) := LinearMap.congr_fun (h V) v
    rw [V.obj.degreeScale_of_mem _ hv, map_smul, map_smul] at h1
    exact smul_right_injective _ (c (.ofAdd x)).ne_zero h1

/-- **Conjugation by an element of the torus.** -/
theorem exists_torusHom : ∃ φ : SmallHopf G q →ₐ[ℂ] SmallHopf G q,
    ∀ (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
      rep V (φ h) * V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) =
        V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) * rep V h := by
  choose φ hφ using exists_conj (G := G) (q := q) c
  let ψ : SmallHopf G q →ₗ[ℂ] SmallHopf G q :=
    { toFun := φ
      map_add' := fun a b ↦ ext_conj c fun V ↦ by
        rw [map_add, add_mul, hφ, hφ, hφ, map_add, mul_add]
      map_smul' := fun r a ↦ ext_conj c fun V ↦ by
        rw [map_smul, smul_mul_assoc, hφ, hφ, map_smul, mul_smul_comm, RingHom.id_apply] }
  refine ⟨.ofLinearMap ψ (ext_conj c fun V ↦ (hφ 1 V).trans ?_)
    fun a b ↦ ext_conj c fun V ↦ (hφ (a * b) V).trans ?_, fun V a ↦ hφ a V⟩
  · rw [map_one, mul_one, one_mul]
  · change _ = rep V (φ a * φ b) * _
    rw [map_mul, map_mul, mul_assoc, hφ, ← mul_assoc, ← hφ, mul_assoc]

end StatementNotions.SmallHopf
