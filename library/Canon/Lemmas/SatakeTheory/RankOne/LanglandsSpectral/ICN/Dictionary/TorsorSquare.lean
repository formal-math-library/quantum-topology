import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.HK.Torsor.CompleteBase

/-!
# Torsors along a fibre product of bases

Maps into an affine torsor over a fibre product of algebras are the compatible pairs of maps into
its restrictions to the factors, as they are points of an affine scheme of isomorphisms.  For a
smooth group this scheme is smooth, so maps lift along thickenings of the base and a torsor over
one factor, sectioned over the fibre product, glues with every torsor over the other one that
agrees with it on the common quotient.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.exists_lift_of_smooth`
-/

noncomputable section

universe u

open TensorProduct RightComodule

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open _root_.HopfAlgebra _root_.HopfAlgebra.AffineTorsor

variable {k H B B₀ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B₀] [Algebra k B₀]

namespace Hom

variable {T U : AffineTorsor k H B} {T₀ : AffineTorsor k H B₀}

/-- **Maps of torsors lift along thickenings** of the base under a smooth group. -/
theorem exists_lift_of_smooth [Algebra.Smooth k H] {π : B →ₐ[k] B₀}
    (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π.toRingHom))
    (r : Hom π T T₀) (r' : Hom π U T₀) :
    ∃ a : Hom (AlgHom.id k B) U T, r.toAlgHom.comp a.toAlgHom = r'.toAlgHom := by
  obtain ⟨φ₀, hφ₀, -⟩ := existsUnique_point r r'
  let _ : Algebra B B₀ := π.toRingHom.toAlgebra
  have := LanglandsSpectral.smooth_isom T U
  let t₀ : isom T U →ₐ[B] B₀ :=
    { φ₀.toRingHom with commutes' := point_algebraMap r r' hφ₀ }
  let π' : B →ₐ[B] B₀ := Algebra.ofId B B₀
  have hker' : IsNilpotent (RingHom.ker π'.toRingHom) := hker
  let t : isom T U →ₐ[B] B := Algebra.FormallySmooth.liftOfSurjective t₀ π' hπ hker'
  have ht : ∀ b, π (t b) = φ₀ b := fun b =>
    DFunLike.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective t₀ π' hπ hker') b
  obtain ⟨a, ha⟩ := exists_hom_of_point (Hom.id T) (t.restrictScalars k) fun b => t.commutes b
  refine ⟨a, congrArg Hom.toAlgHom
    (eq_of_point_eq (h := r) (h' := r.comp a fun _ => rfl) (h'' := r') fun b => ?_)⟩
  rw [← point_comp ha r (g := r) (g' := r.comp a fun _ => rfl) rfl rfl b, ← hφ₀]
  exact congrArg _ (ht b)

end Hom

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

end
