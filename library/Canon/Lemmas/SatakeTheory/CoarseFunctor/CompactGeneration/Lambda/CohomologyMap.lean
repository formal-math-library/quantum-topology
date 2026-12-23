/-
Maps of vector bundles on a curve on cohomology, also on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Lines

/-!
# Maps of bundles on cohomology

A map of vector bundles on a curve, given on the generic fibres, acts on sections and on the first
cohomology.  The description of the first cohomology on two charts is natural.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.mapH0`, `SatakeTheory.CoarseFunctor.Lambda.mapH1`.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_quotient_equiv_H1`.
-/

open AlgebraicSet Module CurveField

namespace SatakeTheory.CoarseFunctor.Lambda

section Map

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V V' : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V']
  {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'}

/-- The map of sections of a map of bundles. -/
def mapH0 (φ : V →ₗ[K] V') (h : ∀ x, φ ∈ homLattice L L' x) : H0 L →ₗ[k] H0 L' :=
  (φ.restrictScalars k).restrict fun v hv => by
    rw [H0, Submodule.mem_iInf] at hv ⊢
    exact fun x => h x v (hv x)

/-- The map of adeles of a map of bundles. -/
def mapAdeles (φ : V →ₗ[K] V') (h : ∀ x, φ ∈ homLattice L L' x) : adeles L →ₗ[k] adeles L' :=
  ((φ.restrictScalars k).compLeft (Place k K)).restrict fun _ ha =>
    ha.subset fun x hx hx' => hx (h x _ hx')

/-- The map of first cohomology of a map of bundles. -/
def mapH1 (φ : V →ₗ[K] V') (h : ∀ x, φ ∈ homLattice L L' x) : H1 L →ₗ[k] H1 L' :=
  Submodule.mapQ _ _ (mapAdeles φ h) fun a ha => by
    obtain ⟨β, hβ, _, ⟨v, rfl⟩, hv⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 ha)
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_sup.2
      ⟨fun x => φ (β x), mem_boundedAdeles.2 fun x => h x _ (mem_boundedAdeles.1 hβ x), _,
        ⟨φ v, rfl⟩, funext fun x => ?_⟩))
    exact (map_add φ _ _).symm.trans (congrArg φ (congrFun hv x))

end Map

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V M : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [AddCommGroup M] [Module k M] {L : Place k K → Submodule k V}

/-- **The first cohomology on two charts**, as a module under the endomorphisms of the bundle.  Here
`M` is the space of vectors regular where `t` and `t⁻¹` are finite, and `D` the subspace of sums of
vectors regular where one of them is. -/
theorem exists_quotient_equiv_H1 (hL : IsLatticeFamily L) {t : K} (ht : Transcendental k t)
    (g : M →ₗ[k] V)
    (hgM : ∀ v, v ∈ Set.range g ↔ ∀ x : Place k K, t ∈ x.ring → t⁻¹ ∈ x.ring → v ∈ L x)
    {D : Submodule k M} (hD : ∀ a, a ∈ D ↔ ∃ v₀ v₁ : V, (∀ x : Place k K, t ∈ x.ring → v₀ ∈ L x) ∧
      (∀ x : Place k K, t⁻¹ ∈ x.ring → v₁ ∈ L x) ∧ v₀ + v₁ = g a) :
    ∃ e : (M ⧸ D) ≃ₗ[k] H1 L, ∀ (φ : V →ₗ[K] V) (hφ : ∀ x, φ ∈ homLattice L L x)
      (f : M →ₗ[k] M), (∀ a, g (f a) = φ (g a)) →
        ∀ a, e (D.mkQ (f a)) = mapH1 φ hφ (e (D.mkQ a)) := by
  classical
  have hpoles := finite_setOf_notMem (k := k) t
  have hinv : ∀ x : Place k K, t ∉ x.ring → t⁻¹ ∈ x.ring := fun x hx =>
    (x.ring.mem_or_inv_mem t).resolve_left hx
  let Φ : V →ₗ[k] Place k K → V :=
    LinearMap.pi fun x => if t ∈ x.ring then 0 else LinearMap.id
  have hΦt : ∀ x, t ∈ x.ring → ∀ v, Φ v x = 0 := fun x hx v => by simp [Φ, hx]
  have hΦs : ∀ x, t ∉ x.ring → ∀ v, Φ v x = v := fun x hx v => by simp [Φ, hx]
  have hΦ : ∀ v, Φ v ∈ adeles L := fun v => mem_adeles.2 <| hpoles.subset fun x hx hxt => hx (by
    rw [hΦt x hxt]; exact zero_mem _)
  let ψ : M →ₗ[k] H1 L := Submodule.mkQ _ ∘ₗ Φ.codRestrict (adeles L) hΦ ∘ₗ g
  have hker : D = LinearMap.ker ψ := by
    ext a
    rw [hD, LinearMap.mem_ker]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
    change _ ↔ Φ (g a) ∈ principalPart L
    constructor
    · rintro ⟨v₀, v₁, h₀, h₁, h⟩
      refine Submodule.mem_sup.2 ⟨Φ (g a) - diag k K V v₀, mem_boundedAdeles.2 fun x => ?_,
        _, ⟨v₀, rfl⟩, sub_add_cancel _ _⟩
      rw [Pi.sub_apply, diag_apply]
      by_cases hx : t ∈ x.ring
      · rw [hΦt x hx, zero_sub]
        exact neg_mem (h₀ x hx)
      · rw [hΦs x hx, ← h, add_sub_cancel_left]
        exact h₁ x (hinv x hx)
    · intro h
      obtain ⟨β, hβ, _, ⟨v, rfl⟩, hsum⟩ := Submodule.mem_sup.1 h
      have hβx : ∀ x, Φ (g a) x - v ∈ L x := fun x => by
        rw [← hsum, Pi.add_apply, diag_apply, add_sub_cancel_right]
        exact mem_boundedAdeles.1 hβ x
      have hv : ∀ x : Place k K, t ∈ x.ring → v ∈ L x := fun x hx => by
        have := hβx x
        rwa [hΦt x hx, zero_sub, neg_mem_iff] at this
      refine ⟨v, g a - v, hv, fun x hx' => ?_, add_sub_cancel _ _⟩
      by_cases hx : t ∈ x.ring
      · exact sub_mem ((hgM _).1 ⟨a, rfl⟩ x hx hx') (hv x hx)
      · exact hΦs x hx (g a) ▸ hβx x
  have hsurj : Function.Surjective ψ := fun q => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨v, hv⟩ := exists_forall_sub_mem_lattice hL ht ha
    let a' : Place k K → V := fun x => if t ∈ x.ring then 0 else a x - v
    have ha' : a' ∈ adeles L := mem_adeles.2 <| hpoles.subset fun x hx hxt => hx (by
      simp only [a', if_pos hxt]; exact zero_mem _)
    obtain ⟨w, hw⟩ := exists_forall_sub_mem_lattice hL (fun h => ht (inv_inv t ▸ h.inv)) ha'
    obtain ⟨m, rfl⟩ := (hgM w).2 fun x hx hx' => by
      have := hw x hx'
      rwa [show a' x = 0 from if_pos hx, sub_zero] at this
    refine ⟨m, (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ?_)⟩
    change Φ (g m) - a ∈ principalPart L
    refine Submodule.mem_sup.2 ⟨Φ (g m) - a + diag k K V v, mem_boundedAdeles.2 fun x => ?_,
      _, ⟨-v, rfl⟩, by rw [map_neg, add_neg_cancel_right]⟩
    rw [Pi.add_apply, Pi.sub_apply, diag_apply]
    by_cases hx : t ∈ x.ring
    · rw [hΦt x hx, zero_sub, ← sub_eq_neg_add]
      exact hv x hx
    · have := hw x (hinv x hx)
      rwa [show a' x = a x - v from if_neg hx, ← hΦs x hx (g m), ← sub_add] at this
  subst hker
  refine ⟨ψ.quotKerEquivOfSurjective hsurj, fun φ hφ f hf a => ?_⟩
  change ψ (f a) = mapH1 φ hφ (ψ a)
  refine congrArg (Submodule.mkQ _) (Subtype.ext (funext fun x => ?_))
  change Φ (g (f a)) x = φ (Φ (g a) x)
  by_cases hx : t ∈ x.ring
  · rw [hΦt x hx, hΦt x hx, map_zero]
  · rw [hΦs x hx, hΦs x hx, hf]

end SatakeTheory.CoarseFunctor.Lambda
