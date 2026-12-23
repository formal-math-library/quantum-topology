import Canon.Lemmas.MainEquivalence.Chart.Exponential

/-!
# Families twisted by exponentials

The restriction of a family of torsors from the second chart to the overlap may be followed by an
automorphism. For a product of exponentials of `x i • η i`, where the `x i` are parameters that
vanish at a point and the `η i` locally nilpotent vertical derivations, this does not change the
torsor at the point and adds the `η i` to the image of the Kodaira–Spencer map there.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.twist`: the twisted family.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.ofTwist`: its restriction to the point.

## Main results

* `SatakeTheory.CoarseFunctor.isSubmersiveAt_ofTwist`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {ψ : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'}

/-- The family with the restriction from the second chart followed by an automorphism over the
overlap. -/
def twist (T : TwoChartTorsor H C R)
    (θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P) : TwoChartTorsor H C R :=
  { T with ι₁ := θ.comp T.ι₁ fun _ ↦ rfl }

/-- A map of families that does not see the automorphism is a map out of the twisted family. -/
def Hom.ofTwist {T : TwoChartTorsor H C R} (q : Hom ψ T T')
    {θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P}
    (h : ∀ a, q.map (θ.toAlgHom a) = q.map a) : Hom ψ (T.twist θ) T' :=
  { q with comm₁ := AlgHom.ext fun a ↦ (h _).trans (DFunLike.congr_fun q.comm₁ a) }

end ClassicalLanglands.BunG.TwoChartTorsor

namespace SatakeTheory.CoarseFunctor

variable {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- Chart lifts of a twisted family. -/
theorem ExtendChartLifts.exists_twist {D : Derivation k R R} {e₀ e₁ : Module.End k T.P}
    (h : ExtendChartLifts T D e₀ e₁)
    (θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P) :
    ∃ e₁', ExtendChartLifts (T.twist θ) D e₀ e₁' ∧ ∀ a, e₁' (θ.toAlgHom a) = θ.toAlgHom (e₁ a) := by
  obtain ⟨e₁', h', hr⟩ := IsTorsorDerivation.exists_extend (d := paramDerivation D C.A)
    (i' := (TwoChartTorsor.Hom.id T).homOverlap) (fun _ ↦ rfl) (fun _ ↦ rfl) θ
    (d' := paramDerivation D C.A) (fun _ ↦ rfl) h.isDerivation₁
  obtain ⟨d₁, hd₁, hs⟩ := h.exists₁
  refine ⟨e₁', ⟨h.isDerivation₀, h', h.exists₀, ⟨d₁, hd₁, fun a ↦ ?_⟩⟩, hr⟩
  exact (hr _).trans (congrArg θ.toAlgHom (hs a))

variable [CharZero k]

/-- The word with parameters as coefficients. -/
def paramWord (L : List (R × nilpotentDerivations T.P)) :
    AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P :=
  expWord (L.map fun p ↦ (p.1 ⊗ₜ 1, p.2))

variable {ψ : R →ₐ[k] R'} {q : TwoChartTorsor.Hom ψ T T'} {L : List (R × nilpotentDerivations T.P)}

/-- Where the parameters vanish the word is the identity, and to first order it moves by the sum of
the derivations. -/
theorem map_paramWord (hL : ∀ p ∈ L, ψ p.1 = 0) {D : Derivation k R R} {e₀ e₁ : Module.End k T.P}
    (h : ExtendChartLifts T D e₀ e₁) (a : T.P) :
    q.map ((paramWord L).toAlgHom a) = q.map a ∧
      q.map (e₀ ((paramWord L).toAlgHom a)) = q.map (e₀ a) +
        (L.map fun p ↦ paramHom T'.P (ψ (D p.1)) * q.map (p.2.1 a)).sum := by
  have h₀ : IsTorsorDerivation (AffineTorsor.Hom.id T.P) ((D : R →ₗ[k] R).rTensor C.A) e₀ :=
    ⟨h.isDerivation₀.leibniz, h.isDerivation₀.isEquivariant, h.isDerivation₀.apply_algebraMap⟩
  have := apply_expWord (q := q.homOverlap) (L := L.map fun p ↦ (p.1 ⊗ₜ[k] (1 : C.A), p.2))
    (fun p hp ↦ by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      simp [hL p' hp']) h₀ a
  refine ⟨this.1, this.2.trans (congrArg (_ + ·) ?_)⟩
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, map_one]
  rfl

/-- **The Kodaira–Spencer map of a family twisted by exponentials**: if the values at a point of
that of the family and of the derivations span, the twisted family is submersive there. -/
theorem isSubmersiveAt_ofTwist (hL : ∀ p ∈ L, ψ p.1 = 0)
    (hq : ∀ η ∈ verticalDerivations T'.P, ∃ D e₀ e₁, ExtendChartLifts T D e₀ e₁ ∧
      ∀ a, q.map (e₀ a - e₁ a) +
        (L.map fun p ↦ paramHom T'.P (ψ (D p.1)) * q.map (p.2.1 a)).sum = η (q.map a)) :
    IsSubmersiveAt (q.ofTwist fun a ↦ (map_paramWord hL (.zero T) a).1) := by
  intro η hη
  obtain ⟨D, e₀, e₁, h, he⟩ := hq η hη
  obtain ⟨e₁', h', hr⟩ := h.exists_twist (paramWord L)
  refine ⟨D, e₀, e₁', h', fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := ((paramWord L).bijective fun _ ↦ rfl).2 a
  obtain ⟨h₁, h₂⟩ := map_paramWord (q := q) hL h b
  have h₃ : q.map (e₁' ((paramWord L).toAlgHom b)) = q.map (e₁ b) :=
    (congrArg q.map (hr b)).trans (map_paramWord hL h (e₁ b)).1
  refine (map_sub q.map (e₀ ((paramWord L).toAlgHom b)) (e₁' ((paramWord L).toAlgHom b))).trans ?_
  rw [h₂, h₃, ← sub_add_eq_add_sub, ← map_sub, he]
  exact congrArg η h₁.symm

end SatakeTheory.CoarseFunctor
