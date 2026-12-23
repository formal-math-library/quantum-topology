import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.Products

/-!
# Smooth points over an extension of the ground field

Let `L` be a separable extension of the ground field and `F` an extension of `L`. A point of an
algebraic quotient stack with values in an algebra `A` over `L` is smooth, if its image in `F ⊗ A`
is smooth. For the lifts over `F ⊗ B` along an ideal of `B` with square zero have their values in a
subalgebra with a retraction to `B`.

## Main results

* `WebsterWilliamson.QuotientStack.mapPoint_injective`: the points with values in an algebra are
  points with values in every larger algebra.
* `WebsterWilliamson.QuotientStack.IsSmooth.of_includeRight`
-/

open CategoryTheory TensorProduct

noncomputable section

/-- Let `B'` be an algebra over `B` with a linear retraction, and let `I` be an ideal of `B` with
square zero. On the elements of `B'` which come from `B` modulo `I` the retraction is a map of
algebras. -/
theorem Ideal.exists_retraction_of_linearMap {B B' : Type*} [CommRing B] [CommRing B']
    [Algebra B B'] {I : Ideal B} (hI : I ^ 2 = ⊥) (ρ : B' →ₗ[B] B) (hρ : ρ 1 = 1) :
    ∃ (C : Subalgebra B B') (r : C →ₐ[B] B), ∀ (b : B) (c : B'),
      c - algebraMap B B' b ∈ I.map (algebraMap B B') → ∃ h : c ∈ C, r ⟨c, h⟩ - b ∈ I := by
  have hJ : I.map (algebraMap B B') ^ 2 = ⊥ := by rw [← Ideal.map_pow, hI, Ideal.map_bot]
  have h₁ {x : B'} (hx : x ∈ I.map (algebraMap B B')) : ρ x ∈ I := by
    have h := Submodule.smul_top_le_comap_smul_top I ρ
    rw [Ideal.smul_top_eq_map, smul_eq_mul, Ideal.mul_top] at h
    exact h hx
  have h₂ (b : B) : ρ (algebraMap B B' b) = b := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hρ, smul_eq_mul, mul_one]
  let C : Subalgebra B B' :=
    (⊥ : Subalgebra B (B' ⧸ I.map (algebraMap B B'))).comap (Ideal.Quotient.mkₐ B _)
  have hC (c : B') : c ∈ C ↔ ∃ b, c - algebraMap B B' b ∈ I.map (algebraMap B B') := by
    refine Algebra.mem_bot.trans (exists_congr fun b ↦ ?_)
    rw [eq_comm]
    exact Ideal.Quotient.eq
  refine ⟨C, AlgHom.ofLinearMap (ρ ∘ₗ C.val.toLinearMap) hρ ?_, fun b c h ↦
    ⟨(hC c).2 ⟨b, h⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨a, ha⟩ := (hC x).1 hx
    obtain ⟨b, hb⟩ := (hC y).1 hy
    have h₃ := Ideal.mul_mem_mul ha hb
    have h₄ := Ideal.mul_mem_mul (h₁ ha) (h₁ hb)
    rw [← sq, hJ, Ideal.mem_bot] at h₃
    rw [← sq, hI, Ideal.mem_bot, map_sub, map_sub, h₂, h₂] at h₄
    change ρ (x * y) = ρ x * ρ y
    have h₅ : x * y = a • y + b • x - (a * b) • 1 := by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
      linear_combination h₃
    rw [h₅, map_sub, map_add, map_smul, map_smul, map_smul, hρ]
    simp only [smul_eq_mul]
    linear_combination -h₄
  · have := h₁ h
    rwa [map_sub, h₂] at this

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic]

/-- A point of an algebraic quotient stack is determined by its image in a larger algebra. -/
theorem mapPoint_injective {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {f : A →ₐ[k] B} (hf : Function.Injective f) : Function.Injective (mapPoint (S := S) f) := by
  intro x y h
  obtain ⟨E, φ, hφ, h₁, h₂⟩ := exists_equalizer (A := .of k A) x y
  obtain ⟨g, hg⟩ := h₂ (.of k B) (CommAlgCat.ofHom f) h
  have hφ' : Function.Injective φ.hom := .of_comp (f := g.hom) (by
    rw [← AlgHom.coe_comp, ← CommAlgCat.hom_comp, hg]
    exact hf)
  let e := AlgEquiv.ofBijective φ.hom ⟨hφ', hφ⟩
  have he (z : S.Points A) : mapPoint e.symm.toAlgHom (mapPoint φ.hom z) = z := by
    rw [← mapPoint_comp]
    exact (congrArg (mapPoint · z) (AlgHom.ext e.symm_apply_apply)).trans (mapPoint_id z)
  rw [← he x, ← he y, h₁]

/-- A point with values in an algebra over a separable extension `L` of the ground field is smooth,
if its image in the tensor product with an extension of `L` is smooth. -/
theorem IsSmooth.of_includeRight {L F A : Type} [Field L] [Field F] [CommRing A] [Algebra k L]
    [Algebra k F] [Algebra k A] [Algebra L F] [Algebra L A] [IsScalarTower k L F]
    [IsScalarTower k L A] [Algebra.IsSeparable k L] {x : S.Points A}
    (hx : IsSmooth (QuotientStack.mapPoint ((Algebra.TensorProduct.includeRight :
      A →ₐ[L] F ⊗[L] A).restrictScalars k) x)) : IsSmooth x := by
  intro B _ _ I hI y f g h
  have : Algebra.FormallyEtale k L := .of_isSeparable k L
  obtain ⟨v, hv⟩ := Algebra.FormallySmooth.comp_surjective k L I hI
    (f.comp (IsScalarTower.toAlgHom k L A))
  let : Algebra L B := v.toRingHom.toAlgebra
  have : IsScalarTower k L B := .of_algebraMap_eq' v.comp_algebraMap.symm
  let J : Ideal (B ⊗[L] F) := I.map (algebraMap B (B ⊗[L] F))
  let ι : B →ₐ[k] B ⊗[L] F := IsScalarTower.toAlgHom k B (B ⊗[L] F)
  let q : B ⧸ I →ₐ[k] (B ⊗[L] F) ⧸ J := Ideal.quotientMapₐ J ι Ideal.le_comap_map
  let π := Ideal.Quotient.mkₐ k I
  let π' := Ideal.Quotient.mkₐ k J
  have hq : q.comp π = π'.comp ι := rfl
  obtain ⟨t, ht⟩ := (Algebra.linearMap L F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap L F).injective)
  obtain ⟨C, r, hr⟩ := Ideal.exists_retraction_of_linearMap (B' := B ⊗[L] F) hI
    ((TensorProduct.AlgebraTensorModule.rid L B B).toLinearMap ∘ₗ t.baseChange B) (by
      have : t 1 = 1 := by simpa using congr($ht 1)
      simp [Algebra.TensorProduct.one_def, this])
  have key {H : Type} [CommRing H] [Algebra k H] (ψ : H →ₐ[k] B ⊗[L] F) (χ : H →ₐ[k] B ⧸ I)
      (e : π'.comp ψ = q.comp χ) : ∃ ψ₁ : H →ₐ[k] C, (C.val.restrictScalars k).comp ψ₁ = ψ ∧
        (π.comp (r.restrictScalars k)).comp ψ₁ = χ := by
    have hψ (u : H) : ∃ h : ψ u ∈ C, π (r ⟨ψ u, h⟩) = χ u := by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (χ u)
      obtain ⟨h₁, h₂⟩ := hr b (ψ u) (Ideal.Quotient.eq.1 (congr($e u).trans (congrArg q hb.symm)))
      exact ⟨h₁, (Ideal.Quotient.eq.2 h₂).trans hb⟩
    exact ⟨ψ.codRestrict (C.restrictScalars k) fun u ↦ (hψ u).1, rfl,
      AlgHom.ext fun u ↦ (hψ u).2⟩
  let f₀ : A →ₐ[L] (B ⊗[L] F) ⧸ J :=
    ⟨(q.comp f).toRingHom, fun l ↦ congrArg q congr($hv l).symm⟩
  let i : F →ₐ[L] (B ⊗[L] F) ⧸ J :=
    (Ideal.Quotient.mkₐ L J).comp Algebra.TensorProduct.includeRight
  let f₁ : F ⊗[L] A →ₐ[k] (B ⊗[L] F) ⧸ J :=
    (Algebra.TensorProduct.productMap i f₀).restrictScalars k
  have hf₁ : f₁.comp ((Algebra.TensorProduct.includeRight : A →ₐ[L] F ⊗[L] A).restrictScalars k) =
      q.comp f :=
    AlgHom.ext fun a ↦ Algebra.TensorProduct.productMap_right_apply i f₀ a
  obtain ⟨φ, γ, h₁, h₂, h₃⟩ := hx (B ⊗[L] F) J (by rw [← Ideal.map_pow, hI, Ideal.map_bot])
    (QuotientStack.mapPoint ι y) f₁ (mapGroup q g) (by
      rw [← mapPoint_comp, hf₁, mapPoint_comp, ← mapPoint_smul, h, ← mapPoint_comp, hq,
        mapPoint_comp])
  obtain ⟨f₂, hf₂, hf₂'⟩ := key (φ.comp
    ((Algebra.TensorProduct.includeRight : A →ₐ[L] F ⊗[L] A).restrictScalars k)) f (by
      rw [← AlgHom.comp_assoc, h₁, hf₁])
  obtain ⟨g₂, hg₂, hg₂'⟩ : ∃ g₂ : S.Group C, mapGroup (C.val.restrictScalars k) g₂ = γ ∧
      mapGroup (π.comp (r.restrictScalars k)) g₂ = g := by
    obtain ⟨H, -, ⟨hH⟩⟩ := exists_corepresentableBy_group S
    have hmap {X Y : CommAlgCat.{0} k} (u : H ⟶ X) (w : X ⟶ Y) :
        mapGroup (S := S) w.hom (hH.homEquiv u) = hH.homEquiv (u ≫ w) := (hH.homEquiv_comp w u).symm
    obtain ⟨ψ, rfl⟩ := hH.homEquiv.surjective γ
    obtain ⟨χ, rfl⟩ := hH.homEquiv.surjective g
    obtain ⟨ψ₁, h₄, h₅⟩ := key ψ.hom χ.hom (congrArg (·.hom) (hH.homEquiv.injective
      ((hmap ψ (CommAlgCat.ofHom π')).symm.trans (h₂.trans (hmap χ (CommAlgCat.ofHom q))))))
    refine ⟨hH.homEquiv (CommAlgCat.ofHom ψ₁), ?_, ?_⟩
    · exact (hmap (CommAlgCat.ofHom ψ₁) (CommAlgCat.ofHom (C.val.restrictScalars k))).trans
        (congrArg hH.homEquiv (CommAlgCat.hom_ext h₄))
    · exact (hmap (CommAlgCat.ofHom ψ₁) (CommAlgCat.ofHom (π.comp (r.restrictScalars k)))).trans
        (congrArg hH.homEquiv (CommAlgCat.hom_ext h₅))
  refine ⟨(r.restrictScalars k).comp f₂, mapGroup (r.restrictScalars k) g₂, ?_, ?_, ?_⟩
  · rw [← AlgHom.comp_assoc, hf₂']
  · rw [← hg₂', mapGroup_comp]
  · have h₄ : g₂ • QuotientStack.mapPoint f₂ x =
        QuotientStack.mapPoint (IsScalarTower.toAlgHom k B C) y := by
      refine mapPoint_injective (f := C.val.restrictScalars k) Subtype.val_injective ?_
      rw [mapPoint_smul, hg₂, ← mapPoint_comp, hf₂, ← mapPoint_comp, mapPoint_comp, h₃]
      rfl
    rw [mapPoint_comp, ← mapPoint_smul, h₄, ← mapPoint_comp]
    refine Eq.trans (congrArg (QuotientStack.mapPoint · y) ?_) (mapPoint_id y)
    exact AlgHom.ext r.commutes

end WebsterWilliamson.QuotientStack
