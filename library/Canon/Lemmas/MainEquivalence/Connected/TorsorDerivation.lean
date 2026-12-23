/-
Extension of derivations along maps of torsors and of families of torsors.
-/
import Canon.Lemmas.MainEquivalence.Connected.LiftDifference
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Lifting

/-!
# Derivations extend along maps of torsors

A map of torsors makes the target a base change of the source. So an equivariant derivation along
the map extends to the target over every extension of the derivation of the base, and derivations
of the target are determined by their values on the source and on the base.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.eq_of_leibniz`: uniqueness.
* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_extend_hom`: existence.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsLiftDifference.extend`: lifts of a derivation of the
  parameters of a family extend to lifts of a derivation of the field of a member.
-/

noncomputable section

open HopfAlgebra TensorProduct TrivSqZeroExt
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor (paramDerivation paramDerivation_map)

universe u

section Torsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- A derivation of the functions on the target of a map of torsors is determined by its values on
the base and on the source. -/
theorem HopfAlgebra.AffineTorsor.Hom.eq_of_leibniz (g : AffineTorsor.Hom ψ P P') {C : Type*}
    [CommRing C] [Algebra k C] {φ : P' → C} {δ δ' : P' →ₗ[k] C}
    (h : ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a)
    (h' : ∀ a b, δ' (a * b) = φ a * δ' b + φ b * δ' a)
    (hg : ∀ a, δ (g.toAlgHom a) = δ' (g.toAlgHom a))
    (hb : ∀ b, δ (algebraMap B' P' b) = δ' (algebraMap B' P' b)) (x : P') : δ x = δ' x := by
  induction x using g.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul b a => rw [h, h', hg, hb]

/-- A derivation along a map of algebras as a map to the dual numbers. -/
theorem exists_dualNumber_of_leibniz {A C : Type*} [CommRing A] [Algebra k A] [CommRing C]
    [Algebra k C] {φ : A →ₐ[k] C} {δ : A →ₗ[k] C} (h : ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a) :
    ∃ u : A →ₐ[k] DualNumber C, ∀ a, u a = inl (φ a) + inr (δ a) := by
  have h₁ := h 1 1
  simp only [mul_one, map_one, one_mul, left_eq_add] at h₁
  exact ⟨.ofLinearMap ((inlAlgHom k C C).toLinearMap ∘ₗ φ.toLinearMap +
    (inrHom C C).restrictScalars k ∘ₗ δ) (by ext <;> simp [h₁])
    fun a b ↦ by ext <;> simp [h, mul_comm], fun _ ↦ rfl⟩

namespace SatakeTheory.CoarseFunctor.IsTorsorDerivation

variable {g : AffineTorsor.Hom ψ P P'} {d : B →ₗ[k] B'} {δ : P →ₗ[k] P'}

/-- **A derivation along a map of torsors extends to the target.** -/
theorem exists_extend_hom (h : IsTorsorDerivation g d δ) {ψ' : B' →ₐ[k] B'}
    (g' : AffineTorsor.Hom ψ' P' P') (hg' : ∀ a, g'.toAlgHom a = a) {d' : Derivation k B' B'}
    (hd : ∀ b, d' (ψ b) = d b) :
    ∃ δ' : P' →ₗ[k] P', IsTorsorDerivation g' d' δ' ∧ ∀ a, δ' (g.toAlgHom a) = δ a := by
  let ι : B' →ₐ[k] P' := IsScalarTower.toAlgHom k B' P'
  obtain ⟨u, hu⟩ := exists_dualNumber_of_leibniz h.leibniz
  obtain ⟨v, hv⟩ := exists_dualNumber_of_leibniz (φ := ι)
    (δ := ι.toLinearMap ∘ₗ (d' : B' →ₗ[k] B')) fun a b ↦ by simp
  obtain ⟨G, ⟨hGg, hGb⟩, -⟩ := g.existsUnique_algHom u v fun b ↦ by
    rw [hu, hv, g.map_algebraMap, h.apply_algebraMap, ← hd]
    rfl
  have hg (a) : G (g.toAlgHom a) = inl (g.toAlgHom a) + inr (δ a) :=
    (DFunLike.congr_fun hGg a).trans (hu a)
  have hb (b) : G (algebraMap B' P' b) = inl (algebraMap B' P' b) + inr (algebraMap B' P' (d' b)) :=
    (DFunLike.congr_fun hGb b).trans (hv b)
  have hfst (x) : (G x).fst = x :=
    DFunLike.congr_fun (f := (fstHom k P' P').comp G) (g := AlgHom.id k P')
      (g.algHom_ext (fun a ↦ by simp [hg]) fun b ↦ (congrArg fst (hb b)).trans (by simp)) x
  let δ' : P' →ₗ[k] P' := (sndHom P' P').restrictScalars k ∘ₗ G.toLinearMap
  have hl (a b) : δ' (a * b) = a * δ' b + b * δ' a := by simp [δ', hfst, mul_comm]
  have hδg (a) : δ' (g.toAlgHom a) = δ a := by simp [δ', hg]
  have hδb (b) : δ' (algebraMap B' P' b) = algebraMap B' P' (d' b) :=
    (congrArg snd (hb b)).trans (by rw [snd_add, snd_inl, snd_inr, zero_add])
  refine ⟨δ', ⟨fun a b ↦ by rw [hg', hg', hl], LinearMap.ext fun x ↦ ?_, hδb⟩, hδg⟩
  refine g.eq_of_leibniz (φ := P'.coaction.coact) (δ := δ'.rTensor H ∘ₗ P'.coaction.coact)
    (δ' := P'.coaction.coact ∘ₗ δ') (fun a b ↦ ?_) (fun a b ↦ ?_) (fun a ↦ ?_) (fun b ↦ ?_) x
  · rw [LinearMap.comp_apply, P'.isAlgebraCoaction.coact_mul]
    exact (paramDerivation (.mk' δ' hl) H).leibniz _ _
  · simp only [LinearMap.comp_apply, P'.isAlgebraCoaction.coact_mul, hl, map_add]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hδg, ← h.isEquivariant.apply]
    refine (congrArg (δ'.rTensor H) (g.isEquivariant.apply a).symm).trans ?_
    rw [← LinearMap.rTensor_comp_apply]
    exact congrArg (fun l : P →ₗ[k] P' ↦ l.rTensor H (P.coaction.coact a)) (LinearMap.ext hδg)
  · have hb' (b) : P'.coaction.coact (algebraMap B' P' b) = algebraMap B' P' b ⊗ₜ 1 :=
      RightComodule.mem_invariants.1 (P'.isTorsor.isInvariantOver b)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hδb, hb', hb', LinearMap.rTensor_tmul, hδb]

end SatakeTheory.CoarseFunctor.IsTorsorDerivation

end Torsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [Field K] [Algebra k K] {f : R →ₐ[k] K}
  {T₀ : TwoChartTorsor H C R} {T : TwoChartTorsor H C K}

/-- **Lifts extend to lifts of a derivation of the field.** -/
theorem IsLiftDifference.extend {h : Hom f T₀ T} {δ : R →ₗ[k] K} {κ : T.P.vertical}
    (hκ : IsLiftDifference h δ κ) (D : Derivation k K K) (hD : ∀ a, D (f a) = δ a) :
    IsLiftDifference (Hom.id T) D κ := by
  obtain ⟨-, d₀, d₁, d, h₀, h₁, h₂, hι₀, hι₁⟩ := hκ
  have hDf (A : Type u) [CommRing A] [Algebra k A] (b : R ⊗[k] A) : paramDerivation D A
      (Algebra.TensorProduct.map f (AlgHom.id k A) b) = δ.rTensor A b := by
    induction b with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a b => simp [hD]
  obtain ⟨e₀, he₀, h₀'⟩ := h₀.exists_extend_hom (Hom.id T).hom₀ (fun _ ↦ rfl) (hDf _)
  obtain ⟨e₁, he₁, h₁'⟩ := h₁.exists_extend_hom (Hom.id T).hom₁ (fun _ ↦ rfl) (hDf _)
  obtain ⟨e, he, h₂'⟩ := h₂.exists_extend_hom (Hom.id T).homOverlap (fun _ ↦ rfl) (hDf _)
  have hm₀ (a) : h.map (T₀.ι₀.toAlgHom a) = T.ι₀.toAlgHom (h.map₀ a) := DFunLike.congr_fun h.comm₀ a
  have hm₁ (a) : h.map (T₀.ι₁.toAlgHom a) = T.ι₁.toAlgHom (h.map₁ a) := DFunLike.congr_fun h.comm₁ a
  refine ⟨D.leibniz, e₀, e₁, e, he₀, he₁, he, ?_, ?_⟩
  · refine h.hom₀.eq_of_leibniz (φ := T.ι₀.toAlgHom) (δ := e ∘ₗ T.ι₀.toAlgHom.toLinearMap)
      (δ' := T.ι₀.toAlgHom.toLinearMap ∘ₗ e₀) (fun a b ↦ ?_) (fun a b ↦ ?_) (fun a ↦ ?_) fun b ↦ ?_
    · exact (congrArg e (map_mul T.ι₀.toAlgHom a b)).trans (he.leibniz _ _)
    · refine (congrArg T.ι₀.toAlgHom (he₀.leibniz a b)).trans ?_
      rw [map_add, map_mul, map_mul]
      rfl
    · refine (congrArg e (hm₀ a).symm).trans ((h₂' _).trans ((hι₀ a).trans ?_))
      exact congrArg T.ι₀.toAlgHom (h₀' a).symm
    · refine (congrArg e (T.ι₀.map_algebraMap b)).trans ((he.apply_algebraMap _).trans ?_)
      refine Eq.trans ?_ (congrArg T.ι₀.toAlgHom (he₀.apply_algebraMap b)).symm
      exact (congrArg _ (paramDerivation_map D C.i₀ b)).trans (T.ι₀.map_algebraMap _).symm
  · refine h.hom₁.eq_of_leibniz (φ := T.ι₁.toAlgHom)
      (δ := (e + (κ.1 : T.P →ₗ[K ⊗[k] C.A] T.P).restrictScalars k) ∘ₗ T.ι₁.toAlgHom.toLinearMap)
      (δ' := T.ι₁.toAlgHom.toLinearMap ∘ₗ e₁) (fun a b ↦ ?_) (fun a b ↦ ?_) (fun a ↦ ?_) fun b ↦ ?_
    · refine (congrArg (e + (κ.1 : T.P →ₗ[K ⊗[k] C.A] T.P).restrictScalars k)
        (map_mul T.ι₁.toAlgHom a b)).trans ?_
      refine (congrArg₂ (· + ·) (he.leibniz _ _) (κ.1.leibniz _ _)).trans ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, mul_add]
      exact add_add_add_comm _ _ _ _
    · refine (congrArg T.ι₁.toAlgHom (he₁.leibniz a b)).trans ?_
      rw [map_add, map_mul, map_mul]
      rfl
    · refine Eq.trans ?_ ((hι₁ a).trans (congrArg T.ι₁.toAlgHom (h₁' a).symm))
      exact congrArg (· + κ.1 (T.ι₁.toAlgHom (h.map₁ a))) ((congrArg e (hm₁ a).symm).trans (h₂' _))
    · refine (congrArg (e + (κ.1 : T.P →ₗ[K ⊗[k] C.A] T.P).restrictScalars k)
        (T.ι₁.map_algebraMap b)).trans ?_
      refine (congrArg₂ (· + ·) (he.apply_algebraMap _) (κ.1.map_algebraMap _)).trans ?_
      refine (add_zero _).trans (Eq.trans ?_ (congrArg T.ι₁.toAlgHom
        (he₁.apply_algebraMap b)).symm)
      exact (congrArg _ (paramDerivation_map D C.i₁ b)).trans (T.ι₁.map_algebraMap _).symm

end ClassicalLanglands.BunG.TwoChartTorsor
