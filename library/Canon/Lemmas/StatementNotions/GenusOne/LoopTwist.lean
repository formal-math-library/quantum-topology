/-
The twist of a loop algebra by the other loop of its handle.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CommutingTwist
import Canon.Lemmas.StatementNotions.GenusOne.LocalTorsion
import Canon.Lemmas.StatementNotions.GenusOne.MomentCocentre
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixIntertwiner
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLoop
import Canon.Lemmas.StatementNotions.GenusOne.TwistEquiv
import Canon.Lemmas.StatementNotions.GenusOne.TwistFibre

/-!
# The twist of a loop algebra

Let `F = S ⊗ A` act on a free module `P` over the local ring `S`, such that the dual of `P` is free
over `F` with one generator, and let a Hopf algebra `U` act by a second action that commutes with
`F`.  Then `U` acts on the generator by an automorphism `θ` of `F`.  If `l` is the action of one
loop of a handle and the product of both actions is the moment map, the quotient of the dual by the
moment ideal is the twisted cocentre of `F`, and the other loop is an intertwiner of the actions on
`V ⊗ F`.

## Main results

* `StatementNotions.GenusOne.exists_loop_twist`: **the automorphism `θ` and the moment ideal**.
* `StatementNotions.GenusOne.exists_loop_intertwiner`: **the other loop**.
-/

open Coalgebra HopfAlgebra IsLocalRing Module TensorProduct WithConv

namespace StatementNotions.GenusOne

/-- The generators of a module generate its base changes. -/
theorem mem_span_range_of_isBaseChange {Z R S A U : Type*} [CommRing Z] [CommRing R] [Algebra Z R]
    [CommRing S] [Algebra R S] [AddCommGroup U] [Module Z U] [AddCommGroup A] [Module Z A]
    [Module R A] [IsScalarTower Z R A] {j : U →ₗ[Z] A} (hj : IsBaseChange R j) {i : U → S ⊗[R] A}
    (hi : ∀ u, i u = 1 ⊗ₜ j u) (x : S ⊗[R] A) : x ∈ Submodule.span S (Set.range i) := by
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul s a =>
    induction a using hj.inductionOn with
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | tmul u =>
      rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hi u⟩)
    | smul r a ha =>
      rw [TensorProduct.tmul_smul, algebra_compatible_smul S]
      exact Submodule.smul_mem _ _ ha
    | add a b ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb

variable {k Z R S A P U : Type*} [Field k] [CommRing Z] [CommRing R] [Algebra k R] [Algebra Z R]
  [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Ring U] [HopfAlgebra k U]
  [Algebra Z U] [Ring A] [Algebra Z A] [Algebra R A] [IsScalarTower Z R A] [AddCommGroup P]
  [Module S P] [Module k P] [IsScalarTower k S P]

/-- **The twist of a loop algebra** `S ⊗ A` by the other loop of the handle: the dual of `P` modulo
the moment ideal is the twisted cocentre. -/
theorem exists_loop_twist [Algebra k Z] [IsScalarTower k Z U] [Module.Finite Z U] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra Z S] [IsScalarTower k Z S] [IsScalarTower Z R S]
    [Module.Free S P] [Module.Finite S P] [Nontrivial P] {j : U →ₐ[Z] A}
    (hj : IsBaseChange R j.toLinearMap) {i : U →ₐ[k] S ⊗[R] A} (hi : ∀ u, i u = 1 ⊗ₜ j u)
    {p : Dual S P} {l : S ⊗[R] A →ₐ[S] End S P}
    (hp : Function.Bijective fun f : S ⊗[R] A => p ∘ₗ l f) {r m : U →ₐ[k] End S P}
    (hm : toConv m.toLinearMap =
      toConv ((l.restrictScalars k).comp i).toLinearMap * toConv r.toLinearMap)
    (hlr : ∀ f u, Commute (l f) (r u)) (hS : Function.Bijective (antipode k (A := U)))
    {τ : U →ₐ[k] S ⊗[R] A} (hτ : ∀ u, p ∘ₗ l (τ (antipode k u)) = p ∘ₗ r u)
    -- the twist on the centre
    {ψ : S ≃ₐ[k] S} (hψ : ∀ z, τ (algebraMap Z U z) = ψ (algebraMap Z S z) ⊗ₜ 1)
    (hJ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun z => ψ (algebraMap Z S z) - algebraMap Z S z))
    (χ : S →ₐ[k] k) (hΔ : ∀ z, comul (R := k) (algebraMap Z U z) ∈
      LinearMap.range (TensorProduct.map (IsScalarTower.toAlgHom k Z U).toLinearMap
        (IsScalarTower.toAlgHom k Z U).toLinearMap))
    (hZ : ∀ z, antipode k (algebraMap Z U z) ∈ Set.range (algebraMap Z U))
    -- a faithful representation of the fibre at the unit
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : U →ₐ[k] End k V}
    (hρ : ∀ u, ρ u = 0 →
      u ∈ Ideal.span (algebraMap Z U '' {z | counit (R := k) (algebraMap Z U z) = 0}))
    {L L' : End k V ⊗[k] U} (h : IsRMatrixOn ρ L L') {T : End k V ⊗[k] End S P} (hT : IsUnit T)
    (hTr : ∀ u, T * (1 ⊗ₜ r u) = secondLeg (End k V) r (firstLeg ρ u) * T)
    -- the moment ideal
    {O M : Type*} [CommRing O] [Algebra O S] [Module O P] [IsScalarTower O S P] [Ring M]
    [Algebra O M] {e : M →ₐ[O] End S P} {I : Ideal M}
    (hI : Ideal.span (e '' I) = Ideal.span (m '' {u | counit (R := k) u = 0})) :
    ∃ θ : S ⊗[R] A ≃+* S ⊗[R] A, (∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧ (∀ u, θ (1 ⊗ₜ j u) = τ u) ∧
      ∀ f, p ∘ₗ l f ∈ dualSpan e I ↔ f ∈ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A) := by
  obtain ⟨π, hπp, hπl, hπ⟩ := exists_dualProjection hp
  have hπτ (u : U) : π (r u) = τ (antipode k u) := hp.1 ((hπp _).trans (hτ u).symm)
  have hχ : RingHom.ker χ = maximalIdeal S :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ fun c => ⟨algebraMap k S c, by simp⟩)
  have hχψ (s : S) : χ (ψ s) = χ s := by
    have h1 : s - algebraMap k S (χ s) ∈ maximalIdeal S := hχ ▸ by simp [RingHom.mem_ker]
    have h2 : ψ (s - algebraMap k S (χ s)) ∈ maximalIdeal S :=
      fun hu => h1 ((isUnit_map_iff ψ _).1 hu)
    rw [← hχ, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at h2
    simpa using h2
  have hiz (z : Z) : i (algebraMap Z U z) = algebraMap S _ (algebraMap Z S z) := by
    rw [hi, AlgHom.commutes, IsScalarTower.algebraMap_apply Z R A,
      IsScalarTower.algebraMap_apply Z R S, ← Algebra.TensorProduct.algebraMap_apply',
      IsScalarTower.algebraMap_apply R S (S ⊗[R] A)]
  have hspan : Submodule.span S (Set.range i) = ⊤ :=
    eq_top_iff.2 fun x _ => mem_span_range_of_isBaseChange hj hi x
  have hrz {z z' : Z} (hz : algebraMap Z U z' = antipode k (algebraMap Z U z)) :
      r (algebraMap Z U z) = algebraMap S _ (ψ (algebraMap Z S z')) := by
    refine LinearMap.ext fun x => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff S _).1 fun φ => ?_)
    obtain ⟨f, rfl⟩ := hp.2 φ
    have h1 (x : P) : p (r (algebraMap Z U z) x) = ψ (algebraMap Z S z') * p x := by
      rw [← LinearMap.comp_apply, ← hτ, ← hz, hψ]
      exact (congrArg p (LinearMap.congr_fun (l.commutes _) x)).trans (map_smul p _ x)
    have h2 : l f (r (algebraMap Z U z) x) = r (algebraMap Z U z) (l f x) :=
      LinearMap.congr_fun (hlr f _) x
    simp [h2, h1]
  obtain ⟨θ, hθ, hθτ⟩ := exists_ringEquiv_apply_eq (θ := (τ : U →+* S ⊗[R] A))
    (ψ := (ψ : S ≃+* S)) hj (fun s => ⟨algebraMap k Z (χ s), by
      rw [← IsScalarTower.algebraMap_apply, ← hχ]
      simp [RingHom.mem_ker]⟩) hψ fun u hu => by
    rw [← hi]
    rw [← hχ] at hu ⊢
    refine mem_ker_smul_top_of_twist hp hlr hτ hS h hT hTr
      (Z := (IsScalarTower.toAlgHom k Z U).range) ?_ ?_ (fun u hu => ?_) ?_ hu
    · rintro _ ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := hΔ z
      refine ⟨TensorProduct.map (IsScalarTower.toAlgHom k Z U).rangeRestrict.toLinearMap
        (IsScalarTower.toAlgHom k Z U).rangeRestrict.toLinearMap t, ?_⟩
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      exact ht
    · rintro _ ⟨z, rfl⟩
      exact hZ z
    · refine Ideal.span_mono ?_ (hρ u hu)
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, rfl⟩, hz⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨z', hz'⟩ := hZ z
      exact ⟨_, algebraMap Z S z', hrz hz', (congrArg i hz').symm.trans (hiz z'), hχψ _⟩
  refine ⟨θ, hθ, hθτ, fun f => ?_⟩
  rw [comp_mem_dualSpan_iff hp hπp, hI, mem_twistedCommutators_iff hspan (ψ := (ψ : S →+* S))
    (θ := τ) (fun u => hi u ▸ hθτ u) hθ, ← map_span_counit (l := l.restrictScalars k) i hm hlr
    (π := π.restrictScalars k) hπl hπ hπτ hS.2]
  · rfl
  · intro s
    refine Ideal.span_mono ?_ (hJ s)
    rintro _ ⟨z, rfl⟩
    exact ⟨algebraMap Z U z, by rw [hψ, hiz, map_sub]; rfl, hiz z ▸ Subalgebra.algebraMap_mem _ _⟩

/-- A finite algebra over a commutative ring is Dedekind finite. -/
theorem isDedekindFiniteMonoid_of_finite (S B : Type*) [CommRing S] [Ring B] [Algebra S B]
    [Module.Finite S B] : IsDedekindFiniteMonoid B where
  mul_eq_one_symm {a b} hab := by
    have h : Function.Surjective (LinearMap.mulLeft S a) := fun x => ⟨b * x, by
      rw [LinearMap.mulLeft_apply, ← mul_assoc, hab, one_mul]⟩
    refine OrzechProperty.injective_of_surjective_endomorphism _ h ?_
    simp [← mul_assoc, hab]

/-- **The other loop of the handle as an intertwiner** between the action on `V ⊗ A` and its
twist. -/
theorem exists_loop_intertwiner [Module.Finite R A] {j : U →ₐ[Z] A}
    (hj : IsBaseChange R j.toLinearMap) {i : U →ₐ[k] S ⊗[R] A} (hi : ∀ u, i u = 1 ⊗ₜ j u)
    {p : Dual S P} {l : S ⊗[R] A →ₐ[S] End S P}
    (hp : Function.Bijective fun f : S ⊗[R] A => p ∘ₗ l f) {r m : U →ₐ[k] End S P}
    (hm : toConv m.toLinearMap =
      toConv ((l.restrictScalars k).comp i).toLinearMap * toConv r.toLinearMap)
    (hlr : ∀ f u, Commute (l f) (r u)) (hS : Function.Surjective (antipode k (A := U)))
    {τ : U →ₐ[k] S ⊗[R] A} (hτ : ∀ u, p ∘ₗ l (τ (antipode k u)) = p ∘ₗ r u) {ψ : S ≃ₐ[k] S}
    {θ : S ⊗[R] A ≃+* S ⊗[R] A} (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) (hθτ : ∀ u, θ (1 ⊗ₜ j u) = τ u)
    -- the representation and the inverse of the loop on it
    {E : Type*} [Ring E] [Algebra k E] [Module.Finite k E] {ρ : U →ₐ[k] E} {L L' : E ⊗[k] U}
    (h : IsRMatrixOn ρ L L') {t : E} (ht : IsUnit t) (htL : Commute (t ⊗ₜ[k] (1 : U)) L')
    (hL : contractLegs ρ (L' * L) = t) {C : E ⊗[k] End S P} (hCu : IsUnit C)
    (hC : ∀ u, Commute C (secondLeg E m (firstLeg ρ u)))
    (hCl : ∀ u, secondLeg E ((l.restrictScalars k).comp i) L * C *
        secondLeg E ((l.restrictScalars k).comp i) (firstLeg ρ u) =
      1 ⊗ₜ l (i u) * (secondLeg E ((l.restrictScalars k).comp i) L * C))
    (hCm : secondLeg E m (L' * L) * C * secondLeg E ((l.restrictScalars k).comp i) (L' * L) =
      t ⊗ₜ 1 * secondLeg E ((l.restrictScalars k).comp i) (L' * L) * C)
    -- the action on `V ⊗ A`
    {D : S ⊗[R] A →ₐ[k] E ⊗[k] (S ⊗[R] A)} (hDS : ∀ s, D (s ⊗ₜ 1) = 1 ⊗ₜ (s ⊗ₜ 1))
    (hD : ∀ u, D (i u) = secondLeg E i (firstLeg ρ u)) :
    ∃ Θ : (E ⊗[k] (S ⊗[R] A))ˣ, (∀ u, Θ * D (τ u) = secondLeg E τ (firstLeg ρ u) * Θ) ∧
      Θ * secondLeg E i (L' * L) = secondLeg E τ (L' * L) * Θ := by
  obtain ⟨π, hπp, hπl, hπ⟩ := exists_dualProjection hp
  obtain ⟨hTr, hTX⟩ := h.mul_tmul_eq hm (fun u v => hlr (i u) v) hC hCl htL hCm
  have hlE (y : E ⊗[k] U) : secondLeg E ((l.restrictScalars k).comp i) y =
      secondLeg E (l.restrictScalars k) (secondLeg E i y) := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  have : Module.Finite S ((S ⊗[R] A) ⊗[k] E) :=
    .equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange k S S (S ⊗[R] A) E)
  have := isDedekindFiniteMonoid_of_finite S ((S ⊗[R] A) ⊗[k] E)
  have := IsDedekindFiniteMonoid.of_injective (Algebra.TensorProduct.comm k E (S ⊗[R] A))
    (Algebra.TensorProduct.comm k E (S ⊗[R] A)).injective
  have hDS' (s : S) : D (algebraMap S _ s) = 1 ⊗ₜ algebraMap S _ s := hDS s
  refine h.exists_intertwiner ht htL hL (l := l.restrictScalars k) hlr (π := π.restrictScalars k)
    hπl hπ (θ := τ) (fun u => hp.1 ((hπp _).trans (hτ u).symm)) hS (D := D)
    (R := (IsScalarTower.toAlgHom k S (S ⊗[R] A)).range) ?_ ?_
    (T := secondLeg E ((l.restrictScalars k).comp i) L * C) ((h.isUnit_lower.map _).mul hCu)
    (fun f => ?_) hTr (by rw [← hlE]; exact hTX)
  · rintro _ ⟨s, rfl⟩
    exact ⟨hDS s, fun f => Algebra.commutes s f⟩
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨x, rfl⟩ := θ.surjective x
    induction mem_span_range_of_isBaseChange hj hi x using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, rfl⟩ := h
      rw [hi, hθτ]
      exact Algebra.mem_sup_right ⟨u, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul s x _ hx =>
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (Algebra.mem_sup_left ⟨ψ s, (hθ s).symm⟩) hx
  · induction mem_span_range_of_isBaseChange hj hi f using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, rfl⟩ := h
      rw [hD, ← hlE, hCl]
      rfl
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, mul_add, TensorProduct.tmul_add, add_mul, hx, hy]
    | smul s x _ hx =>
      have h1 (y : E ⊗[k] End S P) : Commute (1 ⊗ₜ[k] algebraMap S (End S P) s) y := by
        induction y using TensorProduct.induction_on with
        | zero => exact .zero_right _
        | add x y hx hy => exact hx.add_right hy
        | tmul e b => exact (Commute.one_left e).tmul (Algebra.commutes s b)
      rw [Algebra.smul_def, map_mul, map_mul, hDS', Algebra.TensorProduct.map_tmul, map_mul,
        AlgHom.restrictScalars_apply, l.commutes, map_one, ← mul_assoc, ← (h1 _).eq, mul_assoc, hx,
        ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end StatementNotions.GenusOne
