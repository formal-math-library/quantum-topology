import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.SatakeTheory.VacuumChart.RegularReduction
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightComponents

/-!
# Families over the line of maps of families of torsors

A reduction of a family of torsors on a curve to a split torus, with larger degrees, is moved by a
cocharacter of the torus and extends over the time zero, where it preserves the degrees.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsMovedFamily`: maps of families moved by a cocharacter.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isMovedFamily`: **bounded maps of families extend over the time
  zero**.
* `SatakeTheory.CoarseFunctor.IsMovedFamily.exists_commutes`: the map at the time zero induces a map
  of the reductions to a maximal torus.
-/

noncomputable section

open TensorProduct RightComodule Coalgebra
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral (HomAlong FamilyAlong)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace LanglandsSpectral

variable {k H H' B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {π : H →ₐc[k] H'}
  {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {U : AffineTorsor k H' B} {T' : AffineTorsor k H B'}
  {U' : AffineTorsor k H' B'}

/-- A map along a map of groups whose kernel contains the kernel of a reduction is defined on the
reduction. -/
theorem HomAlong.exists_descend {r : HomAlong π (AlgHom.id k B) T U}
    (hr : Function.Surjective r.toAlgHom) (f : HomAlong π ψ T U')
    (h : RingHom.ker r.toAlgHom ≤ RingHom.ker f.toAlgHom) :
    ∃ u : AffineTorsor.Hom ψ U U', u.toAlgHom.comp r.toAlgHom = f.toAlgHom := by
  let g := AlgHom.liftOfSurjective r.toAlgHom hr f.toAlgHom h
  have hg (a) : g (r.toAlgHom a) = f.toAlgHom a := AlgHom.liftOfSurjective_apply _ hr _ h a
  refine ⟨⟨g, LinearMap.ext fun y ↦ ?_, fun b ↦ ?_⟩, AlgHom.ext hg⟩
  · obtain ⟨a, rfl⟩ := hr y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, r.coact_apply, hg, f.coact_apply]
    induction T.coaction.coact a with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a h => simp [hg]
  · rw [← f.map_algebraMap, ← hg, r.map_algebraMap]
    rfl

/-- Maps of torsors are determined after a reduction. -/
theorem HomAlong.hom_ext [Algebra.FiniteType k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (s : HomAlong π (AlgHom.id k B') T' U') {a a' : AffineTorsor.Hom ψ T T'}
    (h : s.toAlgHom.comp a.toAlgHom = s.toAlgHom.comp a'.toAlgHom) : a = a' :=
  (s.existsUnique_lift hμ (s.compHom a (χ := ψ) fun _ ↦ rfl)).unique rfl h.symm

namespace FamilyAlong

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {φ : R →ₐ[k] R'} {C : TwoChartCurve k} {T : TwoChartTorsor H C R} {U : TwoChartTorsor H' C R}
  {T' : TwoChartTorsor H C R'} {U' : TwoChartTorsor H' C R'}

/-- A map of families induces a map of their reductions if it preserves the kernels. -/
theorem exists_commutes (hπ : Function.Surjective π) (r : FamilyAlong π T U)
    (r' : FamilyAlong π T' U') (a : TwoChartTorsor.Hom φ T T')
    (h₀ : RingHom.ker r.hom₀.toAlgHom ≤ RingHom.ker (r'.hom₀.toAlgHom.comp a.map₀))
    (h₁ : RingHom.ker r.hom₁.toAlgHom ≤ RingHom.ker (r'.hom₁.toAlgHom.comp a.map₁))
    (h : RingHom.ker r.hom.toAlgHom ≤ RingHom.ker (r'.hom.toAlgHom.comp a.map)) :
    ∃ u : TwoChartTorsor.Hom φ U U', r.Commutes r' a u := by
  obtain ⟨u₀, e₀⟩ := HomAlong.exists_descend (r.hom₀.surjective hπ)
    (r'.hom₀.compHom a.hom₀ (χ := Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)) fun _ ↦ rfl) h₀
  obtain ⟨u₁, e₁⟩ := HomAlong.exists_descend (r.hom₁.surjective hπ)
    (r'.hom₁.compHom a.hom₁ (χ := Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)) fun _ ↦ rfl) h₁
  obtain ⟨u, e⟩ := HomAlong.exists_descend (r.hom.surjective hπ)
    (r'.hom.compHom a.homOverlap (χ := Algebra.TensorProduct.map φ (AlgHom.id k C.A)) fun _ ↦ rfl) h
  replace e₀ : u₀.toAlgHom.comp r.hom₀.toAlgHom = r'.hom₀.toAlgHom.comp a.map₀ := e₀
  replace e₁ : u₁.toAlgHom.comp r.hom₁.toAlgHom = r'.hom₁.toAlgHom.comp a.map₁ := e₁
  replace e : u.toAlgHom.comp r.hom.toAlgHom = r'.hom.toAlgHom.comp a.map := e
  refine ⟨⟨u₀.toAlgHom, u₁.toAlgHom, u.toAlgHom, u₀.map_algebraMap, u₁.map_algebraMap,
    u.map_algebraMap, u₀.isEquivariant, u₁.isEquivariant, u.isEquivariant, ?_, ?_⟩,
    ⟨e₀.symm, e₁.symm, e.symm⟩⟩
  · refine (AlgHom.cancel_right (r.hom₀.surjective hπ)).1 ?_
    rw [AlgHom.comp_assoc, ← r.comm₀, ← AlgHom.comp_assoc, e, AlgHom.comp_assoc, a.comm₀,
      ← AlgHom.comp_assoc, r'.comm₀, AlgHom.comp_assoc, AlgHom.comp_assoc, e₀]
  · refine (AlgHom.cancel_right (r.hom₁.surjective hπ)).1 ?_
    rw [AlgHom.comp_assoc, ← r.comm₁, ← AlgHom.comp_assoc, e, AlgHom.comp_assoc, a.comm₁,
      ← AlgHom.comp_assoc, r'.comm₁, AlgHom.comp_assoc, AlgHom.comp_assoc, e₁]

/-- A reduction after a map of families over one base. -/
def compHom {T₂ : TwoChartTorsor H C R} (r : FamilyAlong π T₂ U)
    (θ : TwoChartTorsor.Hom (AlgHom.id k R) T T₂) : FamilyAlong π T U where
  hom₀ := r.hom₀.compHom θ.hom₀ fun b ↦ by simp
  hom₁ := r.hom₁.compHom θ.hom₁ fun b ↦ by simp
  hom := r.hom.compHom θ.homOverlap fun b ↦ by simp
  comm₀ := (congrArg r.hom.toAlgHom.comp θ.comm₀).trans (congrArg (·.comp θ.map₀) r.comm₀)
  comm₁ := (congrArg r.hom.toAlgHom.comp θ.comm₁).trans (congrArg (·.comp θ.map₁) r.comm₁)

variable {R'' : Type u} [CommRing R''] [Algebra k R''] {ψ : R' →ₐ[k] R''}
  {T'' : TwoChartTorsor H C R''} {U'' : TwoChartTorsor H' C R''} {r : FamilyAlong π T U}
  {r' : FamilyAlong π T' U'} {r'' : FamilyAlong π T'' U''} {i : TwoChartTorsor.Hom φ T T'}
  {i' : TwoChartTorsor.Hom φ U U'} {ρ : TwoChartTorsor.Hom ψ T' T''}
  {ρ' : TwoChartTorsor.Hom ψ U' U''}

/-- Maps out of a base change commute with reductions if their composites do. -/
theorem Commutes.of_comp (h : r.Commutes r' i i')
    (hc : r.Commutes r'' (ρ.comp i) (ρ'.comp i')) : r'.Commutes r'' ρ ρ' := by
  refine ⟨algHom_ext_of_hom i.hom₀ (fun b ↦ ?_) ?_, algHom_ext_of_hom i.hom₁ (fun b ↦ ?_) ?_,
    algHom_ext_of_hom i.homOverlap (fun b ↦ ?_) ?_⟩
  · exact (congrArg r''.hom₀.toAlgHom (ρ.map_algebraMap₀ b)).trans
      ((r''.hom₀.map_algebraMap _).trans
        ((congrArg ρ'.map₀ (r'.hom₀.map_algebraMap b)).trans (ρ'.map_algebraMap₀ b)).symm)
  · exact hc.comp₀.trans (congrArg ρ'.map₀.comp h.comp₀).symm
  · exact (congrArg r''.hom₁.toAlgHom (ρ.map_algebraMap₁ b)).trans
      ((r''.hom₁.map_algebraMap _).trans
        ((congrArg ρ'.map₁ (r'.hom₁.map_algebraMap b)).trans (ρ'.map_algebraMap₁ b)).symm)
  · exact hc.comp₁.trans (congrArg ρ'.map₁.comp h.comp₁).symm
  · exact (congrArg r''.hom.toAlgHom (ρ.map_algebraMap b)).trans ((r''.hom.map_algebraMap _).trans
      ((congrArg ρ'.map (r'.hom.map_algebraMap b)).trans (ρ'.map_algebraMap b)).symm)
  · exact hc.comp.trans (congrArg ρ'.map.comp h.comp).symm

end FamilyAlong

end LanglandsSpectral

namespace SatakeTheory.CoarseFunctor

section Moved

variable {k H Λ B B' B'' D : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B'']
  {ψ : B →ₐ[k] B'} {ψ' : B' →ₐ[k] B''} {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {T : AffineTorsor k H B} {U V : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  {V' : AffineTorsor k (AddMonoidAlgebra k Λ) B'} {V'' : AffineTorsor k (AddMonoidAlgebra k Λ) B''}
  {r : HomAlong π (AlgHom.id k B) T U} {f : HomAlong π (AlgHom.id k B) T V} {l : Λ →+ ℤ} {t : B'}
  {j : V →ₐ[k] V'} {g : T →ₐ[k] V'}

/-- Maps of torsors of the torus move. -/
theorem IsMoved.comp (h : IsMoved r f l t j g) (q : AffineTorsor.Hom ψ' V' V'') :
    IsMoved r f l (ψ' t) (q.toAlgHom.comp j) (q.toAlgHom.comp g) := fun χ x hx ω ↦ by
  refine (q.isEquivariant.reynolds_apply _ (g x)).symm.trans ((congrArg q.toAlgHom
    (h χ x hx ω)).trans ?_)
  rw [Algebra.smul_def, map_mul, q.map_algebraMap, map_pow, ← Algebra.smul_def]
  rfl

variable [CommRing D] [Algebra k D] {ω : D →ₐ[k] B} {T₀ : AffineTorsor k H D}
  {U₀ V₀ : AffineTorsor k (AddMonoidAlgebra k Λ) D} {r₀ : HomAlong π (AlgHom.id k D) T₀ U₀}
  {f₀ : HomAlong π (AlgHom.id k D) T₀ V₀}

/-- Moved maps restrict. -/
theorem IsMoved.restrict (h : IsMoved r f l t j g) {a : AffineTorsor.Hom ω T₀ T}
    {u : AffineTorsor.Hom ω U₀ U} {v : AffineTorsor.Hom ω V₀ V}
    (hr : r.toAlgHom.comp a.toAlgHom = u.toAlgHom.comp r₀.toAlgHom)
    (hf : f.toAlgHom.comp a.toAlgHom = v.toAlgHom.comp f₀.toAlgHom) :
    IsMoved r₀ f₀ l t (j.comp v.toAlgHom) (g.comp a.toAlgHom) := fun χ x hx ω ↦ by
  refine (h χ _ (map_mem_weightFunctions r₀ hr hx) ω).trans (congrArg (_ • j ·) ?_)
  exact (congrArg (weightPart V.coaction ω) (DFunLike.congr_fun hf x)).trans
    (v.isEquivariant.reynolds_apply _ _).symm

end Moved

section Families

variable {k H Λ R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {C : TwoChartCurve k}
  {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : TwoChartTorsor H C R}
  {U V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R} {T' : TwoChartTorsor H C R'}
  {V' : TwoChartTorsor (AddMonoidAlgebra k Λ) C R'} {φ φ' : R →ₐ[k] R'}
  (r : FamilyAlong π T U) (f : FamilyAlong π T V) (s : FamilyAlong π T' V')

/-- The reduction of the map `a` of families is the map `f` moved by the cocharacter `l` at the time
`t`. -/
structure IsMovedFamily (l : Λ →+ ℤ) (t : R') (j : TwoChartTorsor.Hom φ V V')
    (a : TwoChartTorsor.Hom φ T T') : Prop where
  moved₀ : IsMoved r.hom₀ f.hom₀ l (t ⊗ₜ 1) j.map₀ (s.hom₀.toAlgHom.comp a.map₀)
  moved₁ : IsMoved r.hom₁ f.hom₁ l (t ⊗ₜ 1) j.map₁ (s.hom₁.toAlgHom.comp a.map₁)
  moved : IsMoved r.hom f.hom l (t ⊗ₜ 1) j.map (s.hom.toAlgHom.comp a.map)

variable {r f s} {l : Λ →+ ℤ} {t : R'} {j : TwoChartTorsor.Hom φ V V'}
  {j' : TwoChartTorsor.Hom φ' V V'} {a : TwoChartTorsor.Hom φ T T'}
  {a' : TwoChartTorsor.Hom φ' T T'} {μ : H →ₗ[k] k}

/-- The map of families after the motion is determined. -/
theorem IsMovedFamily.agrees [Algebra.FiniteType k H] (hμ : IsNormalizedIntegral μ)
    (h : IsMovedFamily r f s l t j a) (h' : IsMovedFamily r f s l t j' a') (hj : j.Agrees j') :
    a.Agrees a' := by
  obtain ⟨rfl, h₀, h₁, h₂⟩ := hj
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact congrArg AffineTorsor.Hom.toAlgHom (s.hom₀.hom_ext hμ (a := a.hom₀) (a' := a'.hom₀)
      (h.moved₀.unique (h₀ ▸ h'.moved₀)))
  · exact congrArg AffineTorsor.Hom.toAlgHom (s.hom₁.hom_ext hμ (a := a.hom₁) (a' := a'.hom₁)
      (h.moved₁.unique (h₁ ▸ h'.moved₁)))
  · exact congrArg AffineTorsor.Hom.toAlgHom (s.hom.hom_ext hμ (a := a.homOverlap)
      (a' := a'.homOverlap) (h.moved.unique (h₂ ▸ h'.moved)))

/-- **A bounded map of families extends to a family over the line.** -/
theorem exists_isMovedFamily [Algebra.FiniteType k H] (hμ : IsNormalizedIntegral μ)
    (hf : IsBounded r.hom l f.hom) (s : FamilyAlong π T' V') (t : R')
    (j : TwoChartTorsor.Hom φ V V') :
    ∃ a : TwoChartTorsor.Hom φ T T', IsMovedFamily r f s l t j a := by
  obtain ⟨g₀, h₀⟩ := (isBounded_hom₀ hf).exists_deformation hμ j.hom₀ (t ⊗ₜ 1)
  obtain ⟨g₁, h₁⟩ := (isBounded_hom₁ hf).exists_deformation hμ j.hom₁ (t ⊗ₜ 1)
  obtain ⟨g, h⟩ := hf.exists_deformation hμ j.homOverlap (t ⊗ₜ 1)
  obtain ⟨a₀, e₀, -⟩ := s.hom₀.existsUnique_lift hμ g₀
  obtain ⟨a₁, e₁, -⟩ := s.hom₁.existsUnique_lift hμ g₁
  obtain ⟨a, e, -⟩ := s.hom.existsUnique_lift hμ g
  refine ⟨⟨a₀.toAlgHom, a₁.toAlgHom, a.toAlgHom, a₀.map_algebraMap, a₁.map_algebraMap,
    a.map_algebraMap, a₀.isEquivariant, a₁.isEquivariant, a.isEquivariant, ?_, ?_⟩,
    ⟨e₀ ▸ h₀, e₁ ▸ h₁, e ▸ h⟩⟩
  · let χ := (Algebra.TensorProduct.map φ (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k)
    refine congrArg AffineTorsor.Hom.toAlgHom (s.hom.hom_ext hμ
      (a := a.comp T.ι₀ (χ := χ) fun _ ↦ rfl)
      (a' := T'.ι₀.comp a₀ (χ := χ) fun b ↦ TwoChartTorsor.map_res C.i₀ φ b) ?_)
    have e' : g.toAlgHom.comp T.ι₀.toAlgHom = V'.ι₀.toAlgHom.comp g₀.toAlgHom := by
      refine (h.restrict r.comm₀ f.comm₀).unique ?_
      have h' := h₀.comp V'.ι₀
      rw [show V'.ι₀.toAlgHom.comp j.hom₀.toAlgHom = _ from j.comm₀.symm,
        show (C.res₀ R').restrictScalars k (t ⊗ₜ 1) = t ⊗ₜ 1 by simp] at h'
      exact h'
    show s.hom.toAlgHom.comp (a.toAlgHom.comp T.ι₀.toAlgHom) =
      s.hom.toAlgHom.comp (T'.ι₀.toAlgHom.comp a₀.toAlgHom)
    rw [← AlgHom.comp_assoc, e, e', ← AlgHom.comp_assoc, s.comm₀, AlgHom.comp_assoc, e₀]
  · let χ := (Algebra.TensorProduct.map φ (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k)
    refine congrArg AffineTorsor.Hom.toAlgHom (s.hom.hom_ext hμ
      (a := a.comp T.ι₁ (χ := χ) fun _ ↦ rfl)
      (a' := T'.ι₁.comp a₁ (χ := χ) fun b ↦ TwoChartTorsor.map_res C.i₁ φ b) ?_)
    have e' : g.toAlgHom.comp T.ι₁.toAlgHom = V'.ι₁.toAlgHom.comp g₁.toAlgHom := by
      refine (h.restrict r.comm₁ f.comm₁).unique ?_
      have h' := h₁.comp V'.ι₁
      rw [show V'.ι₁.toAlgHom.comp j.hom₁.toAlgHom = _ from j.comm₁.symm,
        show (C.res₁ R').restrictScalars k (t ⊗ₜ 1) = t ⊗ₜ 1 by simp] at h'
      exact h'
    show s.hom.toAlgHom.comp (a.toAlgHom.comp T.ι₁.toAlgHom) =
      s.hom.toAlgHom.comp (T'.ι₁.toAlgHom.comp a₁.toAlgHom)
    rw [← AlgHom.comp_assoc, e, e', ← AlgHom.comp_assoc, s.comm₁, AlgHom.comp_assoc, e₁]

variable {R'' : Type u} [CommRing R''] [Algebra k R''] {ψ : R' →ₐ[k] R''}
  {T'' : TwoChartTorsor H C R''} {V'' : TwoChartTorsor (AddMonoidAlgebra k Λ) C R''}
  {s' : FamilyAlong π T'' V''} {ρ : TwoChartTorsor.Hom ψ T' T''} {q : TwoChartTorsor.Hom ψ V' V''}

/-- Maps of families of torsors of the torus move. -/
theorem IsMovedFamily.comp (h : IsMovedFamily r f s l t j a) (hc : s.Commutes s' ρ q) :
    IsMovedFamily r f s' l (ψ t) (q.comp j) (ρ.comp a) where
  moved₀ := (congrArg (·.comp a.map₀) hc.comp₀) ▸ h.moved₀.comp q.hom₀
  moved₁ := (congrArg (·.comp a.map₁) hc.comp₁) ▸ h.moved₁.comp q.hom₁
  moved := (congrArg (·.comp a.map) hc.comp) ▸ h.moved.comp q.homOverlap

end Families

section Regular

variable {k H Λ B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U V V' : AffineTorsor k (AddMonoidAlgebra k Λ) B} {r : HomAlong π (AlgHom.id k B) T U}
  {f : HomAlong π (AlgHom.id k B) T V} {l : Λ →+ ℤ} {j : V →ₐ[k] V'}

/-- A bounded map preserves the degrees after the motion to the time zero. -/
theorem IsMoved.hasDegree {g : T →ₐ[k] V'} (h : IsMoved r f l 0 j g) (hf : IsBounded r l f) {χ : Λ}
    {x : T} (hx : x ∈ weightFunctions r χ) : HasDegree V' l (l χ) (g x) := fun ω hω ↦ by
  rw [h χ x hx ω]
  rcases lt_or_gt_of_ne hω with hω | hω
  · rw [hf χ x hx ω hω, map_zero, smul_zero]
  · rw [zero_pow (by omega), zero_smul]

/-- **A bounded map has the kernel of a reduction to a maximal torus after the motion to the time
zero.** -/
theorem IsMoved.ker_le_ker (hπ : Function.Surjective π)
    (hl : RingHom.ker (π : H →ₐ[k] AddMonoidAlgebra k Λ) ≤
      Parabolic.fixedIdeal (Parabolic.innerAction π) l) (hf : IsBounded r l f)
    {g : HomAlong π (AlgHom.id k B) T V'} (h : IsMoved r f l 0 j g.toAlgHom) :
    RingHom.ker r.toAlgHom ≤ RingHom.ker g.toAlgHom :=
  ker_le_ker_of_hasDegree r hπ hl g fun _ _ hx ↦ h.hasDegree hf hx

end Regular

section Reductions

variable {k H Λ R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing R]
  [Algebra k R] {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
  {T T' : TwoChartTorsor H C R} {U V V' : TwoChartTorsor (AddMonoidAlgebra k Λ) C R}
  {r : FamilyAlong π T U} {f : FamilyAlong π T V} {s : FamilyAlong π T' V'}
  {j : TwoChartTorsor.Hom (AlgHom.id k R) V V'} {a : TwoChartTorsor.Hom (AlgHom.id k R) T T'}

/-- The map of families at the time zero induces a map of reductions to a maximal torus. -/
theorem IsMovedFamily.exists_commutes (h : IsMovedFamily r f s l 0 j a)
    (hπ : Function.Surjective π) (hl : RingHom.ker (π : H →ₐ[k] AddMonoidAlgebra k Λ) ≤
      Parabolic.fixedIdeal (Parabolic.innerAction π) l) (hf : IsBounded r.hom l f.hom) :
    ∃ u : TwoChartTorsor.Hom (AlgHom.id k R) U V', r.Commutes s a u := by
  have h₀ := h.moved₀
  have h₁ := h.moved₁
  have h₂ := h.moved
  rw [zero_tmul] at h₀ h₁ h₂
  exact r.exists_commutes hπ s a
    (h₀.ker_le_ker hπ hl (isBounded_hom₀ hf) (g := (s.compHom a).hom₀))
    (h₁.ker_le_ker hπ hl (isBounded_hom₁ hf) (g := (s.compHom a).hom₁))
    (h₂.ker_le_ker hπ hl hf (g := (s.compHom a).hom))

end Reductions

end SatakeTheory.CoarseFunctor
