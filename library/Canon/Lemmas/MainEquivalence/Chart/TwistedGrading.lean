import Canon.Lemmas.MainEquivalence.Chart.TwistedFamily
import Canon.Lemmas.MainEquivalence.Chart.VerticalWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Dictionary.NormalWeights

/-!
# Gradings of twisted families

Let the multiplicative group act on a family of torsors, and let the family be twisted by an
automorphism over the overlap whose leading term is a vertical derivation of positive weight. If the
action extends to the twisted family, up to terms of positive weight, then this leading term is the
difference of vertical derivations over the two charts. So the coefficients of a product of
exponentials vanish if the derivations are independent in cohomology.

## Main definitions

* `SatakeTheory.CoarseFunctor.extensions`: derivations that extend one along a map of torsors.

## Main results

* `SatakeTheory.CoarseFunctor.mem_sup_of_twist`
* `SatakeTheory.CoarseFunctor.eq_zero_of_twist`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Extensions

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- The vertical derivations of the target of a map of torsors that extend one of the source. -/
def extensions (i : AffineTorsor.Hom ψ P P') : Submodule k (Module.End k P') where
  carrier := {ε | ε ∈ verticalDerivations P' ∧
    ∃ δ ∈ verticalDerivations P, ∀ a, ε (i.toAlgHom a) = i.toAlgHom (δ a)}
  add_mem' := by
    rintro ε ε' ⟨h, δ, hδ, hr⟩ ⟨h', δ', hδ', hr'⟩
    exact ⟨add_mem h h', δ + δ', add_mem hδ hδ', fun a ↦ by simp [hr, hr']⟩
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c ε ⟨h, δ, hδ, hr⟩
    exact ⟨Submodule.smul_mem _ c h, c • δ, Submodule.smul_mem _ c hδ, fun a ↦ by simp [hr]⟩

variable {i : AffineTorsor.Hom ψ P P'} {e δ : Module.End k P'}

theorem commutator_mem_extensions (he : e ∈ extensions i) (hδ : δ ∈ extensions i) :
    e.commutator δ ∈ extensions i := by
  obtain ⟨he, e', he', hr⟩ := he
  obtain ⟨hδ, δ', hδ', hr'⟩ := hδ
  exact ⟨commutator_mem_verticalDerivations he hδ, Module.End.commutator e' δ',
    commutator_mem_verticalDerivations he' hδ', fun a ↦ by
      simp only [Module.End.commutator_apply, hr, hr', map_sub]⟩

/-- Extensions along a map of torsors and along the map followed by an automorphism are
conjugate. -/
theorem exists_mem_extensions_comp (θ : AffineTorsor.Hom (AlgHom.id k B') P' P')
    (hδ : δ ∈ extensions i) : ∃ ε ∈ extensions (θ.comp i fun _ ↦ rfl),
      ε * θ.toAlgHom.toLinearMap = θ.toAlgHom.toLinearMap * δ := by
  obtain ⟨hδ, δ', hδ', hr⟩ := hδ
  obtain ⟨ε, hε, hr'⟩ := IsTorsorDerivation.exists_extend (d := 0) (d' := 0)
    (i := AffineTorsor.Hom.id P') (i' := AffineTorsor.Hom.id P') (fun _ ↦ rfl) (fun _ ↦ rfl) θ
    (fun _ ↦ rfl) hδ
  exact ⟨ε, ⟨hε, δ', hδ', fun a ↦ (hr' _).trans (congrArg θ.toAlgHom (hr a))⟩, LinearMap.ext hr'⟩

end Extensions

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}

variable {e₀ : Module.End k T.P₀} {e₁ : Module.End k T.P₁} {e : Module.End k T.P}

theorem IsFamilyGrading.mem_extensions₀ (he : IsFamilyGrading T e₀ e₁ e) : e ∈ extensions T.ι₀ :=
  ⟨he.isGrading.mem, e₀, he.isGrading₀.mem, he.map_ι₀⟩

theorem IsFamilyGrading.mem_extensions₁ (he : IsFamilyGrading T e₀ e₁ e) : e ∈ extensions T.ι₁ :=
  ⟨he.isGrading.mem, e₁, he.isGrading₁.mem, he.map_ι₁⟩

variable [CharZero k] [Algebra.FiniteType k H] {x : Module.End k T.P}

/-- **The leading term of a twist to which an action extends** is a coboundary: let the family be
twisted by an automorphism over the overlap that is the sum of one and a vertical derivation `D` of
weight `r`, up to terms of higher weight. If a vertical derivation of the twisted family is that of
the action up to terms of positive weight, then `D` is a coboundary. -/
theorem mem_sup_of_twist (he : IsFamilyGrading T e₀ e₁ e)
    {θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P} {r : ℤ} (hr : 1 ≤ r)
    {D : Module.End k T.P} (hD : D ∈ weightDerivations T.P e r)
    (hθ : θ.toAlgHom.toLinearMap - 1 - D ∈ e.raising (r + 1)) (hx₀ : x ∈ extensions T.ι₀)
    (hx₁ : x ∈ extensions (T.twist θ).ι₁) (hxe : x - e ∈ e.raising 1) :
    D ∈ extensions T.ι₀ ⊔ extensions T.ι₁ := by
  obtain ⟨hx, δ, hδ, hr₁⟩ := hx₁
  replace hx : x ∈ verticalDerivations T.P := hx
  replace hδ : δ ∈ verticalDerivations T.P₁ := hδ
  obtain ⟨y, hy, hr₂⟩ := IsTorsorDerivation.exists_extend (d := 0) (d' := 0)
    (i := AffineTorsor.Hom.id T.P₁) (i' := AffineTorsor.Hom.id T.P)
    (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₁ (fun _ ↦ by simp) hδ
  replace hy : y ∈ verticalDerivations T.P := hy
  have hxy : x * θ.toAlgHom.toLinearMap = θ.toAlgHom.toLinearMap * y := LinearMap.ext fun a ↦ by
    show x (θ.toAlgHom a) = θ.toAlgHom (y a)
    induction a using T.ι₁.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul b a =>
      have h₂ : x (θ.toAlgHom (T.ι₁.toAlgHom a)) = θ.toAlgHom (T.ι₁.toAlgHom (δ a)) := hr₁ a
      have h₃ : θ.toAlgHom (algebraMap _ T.P b) = algebraMap _ T.P b := θ.map_algebraMap b
      rw [map_mul, h₃, hx.leibniz, hx.apply_algebraMap, h₂, hy.leibniz, hy.apply_algebraMap, hr₂]
      simp [h₃]
      rfl
  have hv := he.isGrading.verticalDerivations_le
  obtain ⟨s, hs⟩ := Module.End.exists_mem_eigenspaceGE (hv hy)
  have h₁ := Module.End.sub_sub_smul_mem_raising hr (mem_raising_of_mem_weightDerivations hD)
    (LinearMap.ext hD.2) hθ hxe hxy ⟨s, Module.End.mem_raising_of_mem_eigenspaceGE hs⟩
  have h₂ := Module.End.mem_of_add_mem (e := e.commutator) (W := extensions T.ι₀ ⊔ extensions T.ι₁)
    (fun v hv ↦ ?_) (v := (r : k) • D) (r := r) (Submodule.smul_mem _ _
      (Module.End.mem_eigenspace_iff.2 (LinearMap.ext hD.2)))
    (Module.End.mem_eigenspaceGE_of_mem_raising he.isGrading.iSup_eigenspace
      (hv (sub_mem (sub_mem hy hx) (Submodule.smul_mem _ _ hD.1))) h₁) ?_
  · exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 (by omega))).1 h₂
  · obtain ⟨v₀, h₀, v₁, h₁, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (commutator_mem_extensions he.mem_extensions₀ h₀))
      (Submodule.mem_sup_right (commutator_mem_extensions he.mem_extensions₁ h₁))
  · rw [add_sub_cancel]
    exact sub_mem (Submodule.mem_sup_right ⟨hy, δ, hδ, hr₂⟩) (Submodule.mem_sup_left hx₀)

/-- **A twist by exponentials to which an action extends is trivial**: let the family be twisted by
a product of exponentials of multiples of vertical derivations `η i` of positive weights that are
independent modulo coboundaries. If a vertical derivation of the twisted family is that of the
action up to terms of positive weight, then the coefficients are zero. -/
theorem eq_zero_of_twist (he : IsFamilyGrading T e₀ e₁ e) {n : ℕ}
    {η : Fin n → nilpotentDerivations T.P} {w : Fin n → ℤ}
    (hη : ∀ i, (η i).1 ∈ weightDerivations T.P e (w i)) {a : Fin n → R}
    (ha : ∀ i, a i ≠ 0 → 0 < w i)
    (hind : ∀ b : Fin n → R, ∑ i, paramHom T.P (b i) • (η i).1 ∈
      extensions T.ι₀ ⊔ extensions T.ι₁ → b = 0)
    (hx₀ : x ∈ extensions T.ι₀)
    (hx₁ : x ∈ extensions (T.twist (paramWord (List.ofFn fun i ↦ (a i, η i)))).ι₁)
    (hxe : x - e ∈ e.raising 1) : a = 0 := by
  classical
  by_contra h
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨i, hi, hmin⟩ :=
    (Finset.univ.filter fun i ↦ a i ≠ 0).exists_min_image w ⟨j, by simpa using hj⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
  have h₁ := expWord_sub_mem_raising (e := e) he.isGrading.mem (r := w i) (ha i hi)
    (L := (List.ofFn fun i ↦ (a i, η i)).map fun p ↦ (p.1 ⊗ₜ[k] (1 : C.A), p.2)) fun p hp ↦ by
      simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply] at hp
      obtain ⟨l, rfl⟩ := hp
      by_cases hl : a l = 0
      · exact .inl (by simp [hl])
      · exact .inr ⟨w l, hmin l hl, hη l⟩
  have h₂ : (((List.ofFn fun i ↦ (a i, η i)).map fun p ↦ (p.1 ⊗ₜ[k] (1 : C.A), p.2)).map fun p ↦
      algebraMap _ T.P p.1 • p.2.1).sum = ∑ i, paramHom T.P (a i) • (η i).1 := by
    rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h₂] at h₁
  have hw (b : R) (l : Fin n) : paramHom T.P b • (η l).1 ∈ weightDerivations T.P e (w l) :=
    smul_mem_weightDerivations he.isGrading.mem _ (hη l)
  let b : Fin n → R := fun l ↦ if w l = w i then a l else 0
  have h₃ : ∑ l, paramHom T.P (a l) • (η l).1 - ∑ l, paramHom T.P (b l) • (η l).1 ∈
      e.raising (w i + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun l _ ↦ ?_
    by_cases hl : w l = w i
    · simp [b, hl]
    · by_cases hl' : a l = 0
      · simp [b, hl']
      · simp only [b, hl, if_false, map_zero, zero_smul, sub_zero]
        exact Module.End.raising_anti (by have := hmin l hl'; omega)
          (mem_raising_of_mem_weightDerivations (hw _ l))
  have h₄ := hind b (mem_sup_of_twist he (ha i hi) (sum_mem fun l _ ↦ ?_) (by
    have := add_mem h₁.2 h₃
    rwa [sub_add_sub_cancel] at this) hx₀ hx₁ hxe)
  · exact hi (by simpa [b] using congrFun h₄ i)
  · by_cases hl : w l = w i
    · exact hl ▸ hw _ l
    · simp [b, hl]

end SatakeTheory.CoarseFunctor
