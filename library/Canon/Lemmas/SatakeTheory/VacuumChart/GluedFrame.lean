import Canon.Lemmas.SatakeTheory.VacuumChart.Frames

/-!
# Families with a given transition
-/

noncomputable section

open TensorProduct WithConv RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor)
open HopfAlgebra.AffineTorsor (exists_hom_of_section)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (C : TwoChartCurve k) {R : Type u}
  [CommRing R] [Algebra k R]

/-- **Every point of the group on the overlap is the transition of a family.** -/
theorem exists_frame (γ : H →ₐ[k] R ⊗[k] C.A) :
    ∃ T : TwoChartTorsor H C R, Nonempty (T.Frame γ) := by
  let U := AffineTorsor.unit k H
  let T (B : Type u) [CommRing B] [Algebra k B] : AffineTorsor k H B :=
    U.baseChange (Algebra.ofId k B)
  let h (B : Type u) [CommRing B] [Algebra k B] : AffineTorsor.Hom (Algebra.ofId k B) U (T B) :=
    U.baseChangeHom (Algebra.ofId k B)
  have hs (B : Type u) [CommRing B] [Algebra k B] : ∃ s : (T B).A →ₐ[B] B, ∀ a : H,
      s ((h B).toAlgHom a) = algebraMap k B (Coalgebra.counit a) := by
    obtain ⟨s, hs, -⟩ := (h B).existsUnique_algHom
      ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k H)) (AlgHom.id k B)
        fun b ↦ by simp
    exact ⟨{ s with commutes' := DFunLike.congr_fun hs.2 }, DFunLike.congr_fun hs.1⟩
  choose s hs using hs
  have hι {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') :
      ∃ ι : AffineTorsor.Hom f (T B) (T B'), ∀ a, s B' (ι.toAlgHom a) = f (s B a) := by
    obtain ⟨ι, hι, -⟩ := (h B).existsUnique_extend (χ := f) (χ' := Algebra.ofId k B')
      (fun b ↦ (f.commutes b).symm) (h B')
    refine ⟨ι, DFunLike.congr_fun ((h B).algHom_ext
      (h := ((s B').restrictScalars k).comp ι.toAlgHom) (h' := f.comp ((s B).restrictScalars k))
        (fun a ↦ ?_) fun b ↦ ?_)⟩
    · exact (congrArg (s B') (DFunLike.congr_fun hι a)).trans ((hs B' a).trans
        ((f.commutes _).symm.trans (congrArg f (hs B a)).symm))
    · exact (congrArg (s B') (ι.map_algebraMap b)).trans
        (((s B').commutes _).trans (congrArg f ((s B).commutes b)).symm)
  let A := R ⊗[k] C.A
  let t : (T A).A →ₐ[A] A :=
    { (T A).isAlgebraCoaction.act ((s A).restrictScalars k) (toConv γ) with
      commutes' := fun b ↦ ((T A).isAlgebraCoaction.act_algebraMap (T A).isTorsor.isInvariantOver
        ((s A).restrictScalars k) (toConv γ) b).trans ((s A).commutes b) }
  obtain ⟨e, he⟩ := exists_hom_of_section (s A) t
  obtain ⟨ι₀, h₀⟩ := hι ((C.res₀ R).restrictScalars k)
  obtain ⟨ι₁, h₁⟩ := hι ((C.res₁ R).restrictScalars k)
  exact ⟨⟨T _, T _, T _, ι₀, e.comp ι₁ fun _ ↦ rfl⟩, ⟨⟨s _, s _, s _, t, h₀,
    fun a ↦ (he _).trans (h₁ a), fun _ ↦ rfl⟩⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor
