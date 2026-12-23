import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctionsMap

/-!
# Regular functions after changes of parameters

A function on a punctured disc is regular on the disc as soon as it is so after an injective change
of parameters. The same holds for functions on torsors.

## Main results

* `MainEquivalence.mem_range_of_puncturedHom_mem_range`: functions on discs.
* `MainEquivalence.mem_range_of_map_mem_range`: functions on torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry BeilinsonDrinfeldGrassmannian
  ClassicalLanglands HopfAlgebra TensorProduct

namespace MainEquivalence

section Torsors

variable {k H S K S' K' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing S]
  [Algebra k S] [CommRing K] [Algebra k K] [CommRing S'] [Algebra k S'] [CommRing K'] [Algebra k K']
  {i : S →ₐ[k] K} {i' : S' →ₐ[k] K'} {α : S →ₐ[k] S'} {β : K →ₐ[k] K'} {N : AffineTorsor k H S}
  {F : AffineTorsor k H K} {N' : AffineTorsor k H S'} {F' : AffineTorsor k H K'}

/-- **Regularity of functions on torsors is seen after a change of the base**, if it is so for
functions on the base. -/
theorem mem_range_of_map_mem_range (hβ : β.comp i = i'.comp α)
    (h : ∀ x, β x ∈ i'.range → x ∈ i.range) {φ : AffineTorsor.Hom i N F}
    {φ' : AffineTorsor.Hom i' N' F'} {a : AffineTorsor.Hom α N N'} {b : AffineTorsor.Hom β F F'}
    (hab : b.toAlgHom.comp φ.toAlgHom = φ'.toAlgHom.comp a.toAlgHom) {c : F.A}
    (hc : b.toAlgHom c ∈ φ'.toAlgHom.range) : c ∈ φ.toAlgHom.range := by
  have := N.isTorsor.faithfullyFlat
  let _ : Algebra S K := i.toAlgebra
  let _ : Algebra S S' := α.toAlgebra
  let _ : Algebra S' K' := i'.toAlgebra
  let _ : Algebra S K' := (i'.comp α).toAlgebra
  have : IsScalarTower S S' K' := .of_algebraMap_eq fun _ ↦ rfl
  let β₁ : K →ₗ[S] K' :=
    { β with
      map_smul' := fun s x ↦ by
        change β (i s * x) = i' (α s) * β x
        rw [map_mul]
        exact congrArg (· * _) (DFunLike.congr_fun hβ s) }
  let i₁ : S →ₗ[S] K := Algebra.linearMap S K
  let i₁' : S' →ₗ[S] K' := (IsScalarTower.toAlgHom S S' K').toLinearMap
  obtain ⟨e, he⟩ := φ.exists_equiv_tmul
  obtain ⟨e', he'⟩ := (φ'.comp a (χ := i'.comp α) fun _ ↦ rfl).exists_equiv_tmul
  obtain ⟨e₁, he₁⟩ := a.exists_equiv_tmul
  -- the functions on the torsors
  have h₁ (z : K ⊗[S] N.A) : b.toAlgHom (e z) = e' (β₁.rTensor N.A z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x n =>
      refine (congrArg b.toAlgHom (he x n)).trans ((map_mul _ _ _).trans (Eq.trans ?_
        (he' (β x) n).symm))
      exact congrArg₂ (· * ·) (b.map_algebraMap x) (DFunLike.congr_fun hab n)
  have h₂ (z : S' ⊗[S] N.A) : φ'.toAlgHom (e₁ z) = e' (i₁'.rTensor N.A z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x n =>
      refine (congrArg φ'.toAlgHom (he₁ x n)).trans ((map_mul _ _ _).trans (Eq.trans ?_
        (he' (i' x) n).symm))
      exact congrArg (· * _) (φ'.map_algebraMap x)
  obtain ⟨n, hn⟩ := hc
  obtain ⟨w, rfl⟩ := e₁.surjective n
  obtain ⟨z, rfl⟩ := e.surjective c
  have h₃ : i₁'.rTensor N.A w = β₁.rTensor N.A z :=
    e'.injective ((h₂ w).symm.trans (hn.trans (h₁ z)))
  -- the quotients by the regular functions
  let q := (LinearMap.range i₁).mkQ
  let q' := (LinearMap.range i₁').mkQ
  let γ := (LinearMap.range i₁).mapQ (LinearMap.range i₁') β₁ (by
    rintro _ ⟨s, rfl⟩
    exact ⟨α s, (DFunLike.congr_fun hβ s).symm⟩)
  have hγ : Function.Injective γ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨s, hs⟩ := h x ⟨s, hs⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨s, hs⟩
  have h₄ : q.rTensor N.A z = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := N.A) γ hγ ?_
    rw [map_zero, ← LinearMap.rTensor_comp_apply, show γ ∘ₗ q = q' ∘ₗ β₁ from rfl,
      LinearMap.rTensor_comp_apply, ← h₃, ← LinearMap.rTensor_comp_apply, LinearMap.range_mkQ_comp,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  obtain ⟨y, rfl⟩ := (rTensor_exact N.A (LinearMap.exact_map_mkQ_range i₁)
    (Submodule.mkQ_surjective _) z).1 h₄
  clear h₁ h₃ hn h₄
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using add_mem hx hy
  | tmul s n =>
    refine ⟨algebraMap S N.A s * n, (map_mul φ.toAlgHom _ _).trans (Eq.trans ?_ (he (i s) n).symm)⟩
    exact congrArg (· * _) (φ.map_algebraMap s)

end Torsors

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {A B : Type u} [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] {g : A →ₐ[k] B} {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {z : I → ((Spec (.of B)).asOver (Spec (.of k)) ⟶ X)}

/-- **Regularity of functions on a disc is seen after injective changes of parameters.** -/
theorem mem_range_of_puncturedHom_mem_range (hg : Function.Injective g)
    (hz : ∀ i, z i = algHomEquivSpec g ≫ y i) {c : puncturedRing y}
    (hc : puncturedHom hz c ∈ (algebraMap (discRing z) (puncturedRing z)).range) :
    c ∈ (algebraMap (discRing y) (puncturedRing y)).range := by
  obtain ⟨𝔞, h⟩ := (isBandIdeal_discKer y).exists_ideal_mem_range_iff c
  let _ : Algebra A B := g.toRingHom.toAlgebra
  let _ : Algebra (discRing y) (discRing z) := (discHom hz).toRingHom.toAlgebra
  have h₁ := (h B _ _ (discKer z 0) (puncturedHom hz).toRingHom (isBandIdeal_discKer z)
    (map_discKer_discHom hz) (fun s ↦ puncturedHom_algebraMap hz s) fun e ↦ by
      obtain ⟨θ, hθ, hθe⟩ := exists_quotient_change_discHom hz e
      refine ⟨θ, hθ.1, fun s ↦ (hθe 1 s).trans (congrArg _ ?_)⟩
      rw [map_one, one_mul]
      rfl).1 hc
  refine (h A (discRing y) (puncturedRing y) (discKer y 0) (RingHom.id _) (isBandIdeal_discKer y)
    (Ideal.map_id _) (fun _ ↦ rfl) fun e ↦ ?_).2 ?_
  · exact ⟨(TensorProduct.lid A _).toAddMonoidHom, (TensorProduct.lid A _).injective, fun s ↦
      TensorProduct.lid_tmul .. |>.trans (one_smul _ _)⟩
  · intro a ha
    rw [hg ((h₁ ha).trans (map_zero g).symm)]
    exact zero_mem _

end MainEquivalence
