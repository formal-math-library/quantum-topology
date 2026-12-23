import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Level-preserving diffeomorphisms from families

A smooth family of bijections with bijective differentials between compact manifolds, boundary
and corners allowed, parametrised by a compact manifold, is a diffeomorphism of the products
which keeps the parameter.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H'' A] [IsManifold K ∞ A] [CompactSpace A]
  [T2Space A]

/-- A smooth family of bijections with bijective differentials, over a compact parameter space, is
a level-preserving diffeomorphism. -/
theorem exists_diffeomorph_levelPreserving {f : M × A → N} (hf : ContMDiff (I.prod K) J ∞ f)
    (hbij : ∀ a, Bijective fun x => f (x, a))
    (hd : ∀ a x, Bijective (mfderiv I J (fun y => f (y, a)) x)) :
    ∃ F : (M × A) ≃ₘ^∞⟮I.prod K, J.prod K⟯ (N × A), ∀ p, F p = (f p, p.2) := by
  set g : M × A → N × A := fun p => (f p, p.2)
  have hg : ContMDiff (I.prod K) (J.prod K) ∞ g := hf.prodMk contMDiff_snd
  have hb : Bijective g := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨x, a⟩ := p
      obtain ⟨y, b⟩ := q
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
      exact Prod.ext ((hbij a).1 h₁) rfl
    · obtain ⟨x, hx⟩ := (hbij q.2).2 q.1
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  have hdg : ∀ p, Bijective (mfderiv (I.prod K) (J.prod K) g p) := by
    intro p
    set L : E × E'' →L[ℝ] E' := mfderiv (I.prod K) J f p
    have h₁ : mfderiv (I.prod K) (J.prod K) g p = L.prod (ContinuousLinearMap.snd ℝ E E'') :=
      ((hf.mdifferentiable (by simp) p).hasMFDerivAt.prodMk (hasMFDerivAt_snd p)).mfderiv
    have hslice : mfderiv I J (fun y => f (y, p.2)) p.1 =
        L.comp (ContinuousLinearMap.inl ℝ E E'') :=
      ((hf.mdifferentiable (by simp) p).hasMFDerivAt.comp p.1
        ((hasMFDerivAt_id p.1).prodMk (hasMFDerivAt_const p.2 p.1))).mfderiv
    have hs := hd p.2 p.1
    rw [hslice] at hs
    have hl : ∀ u : E, ∀ v : E'', L (u, v) = L (u, 0) + L (0, v) := fun u v => by
      rw [← map_add]; simp
    rw [h₁]
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · obtain ⟨u, v⟩ := w
      obtain ⟨hw₁, hw₂⟩ := Prod.ext_iff.1 hw
      obtain rfl : v = 0 := hw₂
      exact Prod.ext ((injective_iff_map_eq_zero _).1 hs.1 u hw₁) rfl
    · obtain ⟨z, v⟩ := w
      have hs' : Surjective fun u : E => L (u, 0) := hs.2
      obtain ⟨u, hu⟩ := hs' (z - L (0, v))
      refine ⟨(u, v), Prod.ext ?_ rfl⟩
      change L (u, v) = z
      exact (hl u v).trans (by rw [show L (u, 0) = z - L (0, v) from hu, sub_add_cancel])
  let e := hg.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb)
  exact ⟨
    { toEquiv := Equiv.ofBijective g hb
      contMDiff_toFun := hg
      contMDiff_invFun := contMDiffOn_univ.1 (contMDiffOn_of_rightInvOn isOpen_univ isOpen_univ
        hg.contMDiffOn e.symm.continuous.continuousOn (mapsTo_univ _ _)
        (fun y _ => (Equiv.ofBijective g hb).apply_symm_apply y) fun y _ => hdg _) },
    fun _ => rfl⟩

end Canon
