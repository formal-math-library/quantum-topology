/-
Torsion in the twisted cocentre of an order, by comparison with a larger order.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BundleTorsion
import Canon.Lemmas.StatementNotions.GenusOne.BundleTransfer

/-!
# No torsion in the twisted cocentre of an order

Two orders `A` and `B` over a regular local ring `R` act on two vector bundles on a projective
scheme and have their endomorphisms. The scheme is smooth over a torus whose functions act on `B`.
Over a flat extension of `R` with compatible automorphisms that fix these functions, the twisted
cocentre of `B` has no torsion. That of `A` is a direct summand of it, so it has none either.

## Main results

* `StatementNotions.GenusOne.isBundle_span_range`: the bundle that a lattice generates.
* `StatementNotions.GenusOne.mem_twistedCommutators_of_bundles`: **no torsion.**
-/

universe u

open CategoryTheory Module
open scoped TensorProduct

namespace StatementNotions.GenusOne

/-- A lattice generates a vector bundle if its charts are projective. -/
theorem isBundle_span_range {R K V N : Type u} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V]
    [Module R V] [Module K V] [IsScalarTower R K V] [AddCommGroup N] [Module R N]
    [Module.Finite R N] {ι : Type} [Fintype ι] {x : ι → K} (hx : ∀ i, x i ≠ 0) (f : N →ₗ[R] V)
    (hf : ∀ i, Projective (chartRing R x i) (Submodule.span (chartRing R x i) (Set.range f)))
    (htop : Submodule.span K (Set.range f) = ⊤) :
    IsBundle x fun i => Submodule.span (chartRing R x i) (Set.range f) := by
  let T (Z : Submodule R V) : Submodule R V :=
    ⨆ j, Z.map ((LinearMap.lsmul K V (x j)).restrictScalars R)
  let Z (n : ℕ) := T^[n] (LinearMap.range f)
  have hT (n) : Z (n + 1) = T (Z n) := Function.iterate_succ_apply' _ _ _
  have hZ (i n) : ∀ w ∈ Z n, x i • w ∈ Z (n + 1) := fun w hw =>
    hT n ▸ Submodule.mem_iSup_of_mem i ⟨w, hw, rfl⟩
  have hgen (n) : ∀ w ∈ Z (n + 1), ∃ v : ι → V, (∀ j, v j ∈ Z n) ∧ w = ∑ j, x j • v j := by
    rw [hT]
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem j w hw =>
      classical
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨Pi.single j v, fun i => by
        obtain rfl | h := eq_or_ne i j
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne h]
          exact zero_mem _, by simp [Pi.single_apply, apply_ite]⟩
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨v, hv, rfl⟩ := hw
      obtain ⟨v', hv', rfl⟩ := hw'
      exact ⟨v + v', fun j => add_mem (hv j) (hv' j), by simp [Finset.sum_add_distrib]⟩
  have h0 : (LinearMap.range f).FG := Module.Finite.iff_fg.1 inferInstance
  refine isBundle_of_forall_mem_iff hx hZ (m := 0) h0 (fun n _ => hgen n)
    (fun i w => mem_span_iff_exists_pow_smul_mem (hx i) hZ hgen) hf fun i => ?_
  exact top_le_iff.1 (htop ▸ Submodule.span_mono Submodule.subset_span)

attribute [local instance] TensorProduct.Algebra.module

/-- **No torsion in the twisted cocentre of an order** `A` on a projective scheme. The order `B` has
central functions on a torus with characters `Λ`, and `d` bounds its projective dimension as a
bimodule over the field. The fixed points of `ψ` have codimension at least `d` less the rank of
`Λ`. -/
theorem mem_twistedCommutators_of_bundles {R L H V W A B Q N : Type u} [CommRing R]
    [IsRegularLocalRing R] [Field L] [Algebra R L] [FaithfulSMul R L] [CommRing H] [Algebra R H]
    [Module.Finite R H] [Algebra H L] [IsScalarTower R H L] [IsFractionRing H L]
    -- the projective scheme
    {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → L} (hx : ∀ l, x l ≠ 0)
    (hsmall : HasSmallFibres R x) (hO : ∀ l, IsRegularRing (chartRing R x l))
    (hO' : ∀ l, IsIntegrallyClosedIn (chartRing R x l) L) {c : L} (hc : c ≠ 0) {h : ι → H}
    (hh : ∀ l, algebraMap H L (h l) = c * x l)
    -- the torus
    {k : Type u} [Field k] [Algebra k R] [Algebra.EssFiniteType k R] [Algebra k L]
    [IsScalarTower k R L] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [Algebra (AddMonoidAlgebra k Λ) L] [IsScalarTower k (AddMonoidAlgebra k Λ) L]
    (hΛ : ∀ l, ∃ (_ : Algebra (AddMonoidAlgebra k Λ) (chartRing R x l))
      (_ : IsScalarTower (AddMonoidAlgebra k Λ) (chartRing R x l) L),
      Algebra.FormallySmooth (AddMonoidAlgebra k Λ) (chartRing R x l))
    -- the first order, and a lattice in the generic fibre of its bundle
    [Ring A] [Algebra R A] [Module.Finite R A] [Projective R A] (α : A →ₗ[R] R)
    (hα : ∀ f : A →ₗ[R] R, ∃! c : A, ∀ b, f b = α (b * c)) {a : ℕ}
    (hA : ∀ M : ModuleCat.{u} A, HasProjectiveDimensionLT M (a + 1))
    [AddCommGroup V] [Module R V] [Module L V] [IsScalarTower R L V] [Module A V]
    [IsScalarTower R A V] [SMulCommClass L A V] [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    [Module A Q] [IsScalarTower R A Q] [Module H Q] [IsScalarTower R H Q] (i : Q →ₗ[R] V)
    (hi : Function.Injective i) (hiV : Submodule.span L (Set.range i) = ⊤)
    (hiA : ∀ (a : A) q, i (a • q) = a • i q) (hiH : ∀ (c : H) q, i (c • q) = algebraMap H L c • i q)
    (hQ : ∀ l, Projective (chartRing R x l) (Submodule.span (chartRing R x l) (Set.range i)))
    {r : ℕ} {e : Fin r → H} (hAV : ∀ g : End L V,
      (∀ l, ∀ v ∈ Submodule.span (chartRing R x l) (Set.range i),
        g v ∈ Submodule.span (chartRing R x l) (Set.range i)) →
      ∃! a : Fin r → A, ∀ v, g v = ∑ l, algebraMap H L (e l) • a l • v)
    -- the second order, and a lattice in the generic fibre of its bundle
    [Ring B] [Algebra k B] [Algebra (AddMonoidAlgebra k Λ) B]
    [IsScalarTower k (AddMonoidAlgebra k Λ) B] [Algebra R B] [Module.Finite R B] [Projective R B]
    (β : B →ₗ[R] R) (hβ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = β (b * c)) {b b' d n : ℕ}
    (hB : ∀ M : ModuleCat.{u} B, HasProjectiveDimensionLT M (b + 1))
    (hB' : ∀ M : ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ), HasProjectiveDimensionLT M (b' + 1))
    (hd : HasProjectiveDimensionLT (ModuleCat.of (B ⊗[k] Bᵐᵒᵖ) B) (d + 1))
    (hdn : d ≤ n + finrank ℤ Λ)
    [AddCommGroup W] [Nontrivial W] [Module R W] [Module L W] [IsScalarTower R L W] [Module B W]
    [IsScalarTower R B W] [SMulCommClass L B W] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module B N] [IsScalarTower R B N] [Module H N] [IsScalarTower R H N] [SMulCommClass B H N]
    (i' : N →ₗ[R] W) (hi' : Function.Injective i') (hiW : Submodule.span L (Set.range i') = ⊤)
    (hiB : ∀ (b : B) m, i' (b • m) = b • i' m)
    (hiH' : ∀ (c : H) m, i' (c • m) = algebraMap H L c • i' m)
    (hN : ∀ l, Projective (chartRing R x l) (Submodule.span (chartRing R x l) (Set.range i')))
    (hBW : ∀ g : End L W, (∀ l, ∀ w ∈ Submodule.span (chartRing R x l) (Set.range i'),
      g w ∈ Submodule.span (chartRing R x l) (Set.range i')) → ∃ b : B, ∀ w, g w = b • w)
    [FaithfulSMul B W]
    (hBΛ : ∀ (t : AddMonoidAlgebra k Λ) (w : W), algebraMap _ B t • w = algebraMap _ L t • w)
    -- the flat extension and its automorphisms
    {S : Type u} [CommRing S] [IsNoetherianRing S] [Algebra R S] [Flat R S]
    (hS : ∀ q : Ideal S, ∀ [q.IsPrime], IsRegularLocalRing (Localization.AtPrime q))
    (ψ : S ≃+* S)
    (hψ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun r => ψ (algebraMap R S r) - algebraMap R S r))
    (θ : S ⊗[R] A ≃+* S ⊗[R] A)
    (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) (η : S ⊗[R] B ≃+* S ⊗[R] B)
    (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hηΛ : ∀ t : AddMonoidAlgebra k Λ, η (1 ⊗ₜ algebraMap _ B t) = 1 ⊗ₜ algebraMap _ B t)
    (κ : S ⊗[R] H ≃+* S ⊗[R] H)
    (σ : Extend R S Q ≃+ Extend R S Q) (hσA : ∀ (a : S ⊗[R] A) q, σ (a • q) = θ a • σ q)
    (hσH : ∀ (c : S ⊗[R] H) q, σ (c • q) = κ c • σ q) (τ : Extend R S N ≃+ Extend R S N)
    (hτB : ∀ (b : S ⊗[R] B) m, τ (b • m) = η b • τ m)
    (hτH : ∀ (c : S ⊗[R] H) m, τ (c • m) = κ c • τ m) {h' : ι → S ⊗[R] H}
    (hs : Ideal.span (Set.range h') = Ideal.span (Set.range fun l => (1 : S) ⊗ₜ[R] h l))
    (hκ : ∀ l l', κ (1 ⊗ₜ h l) * h' l' = κ (1 ⊗ₜ h l') * h' l) {M : Fin r → Fin r → S}
    (hM : ∀ l, κ (1 ⊗ₜ e l) = ∑ l', M l l' ⊗ₜ e l') (htr : IsUnit (∑ l, M l l))
    -- the function
    {f : S} (hf : ∀ q : Ideal S, q.IsPrime → (∀ r, ψ (algebraMap R S r) - algebraMap R S r ∈ q) →
      n ≤ q.height ∧ (f ∈ q → (n + 1 : ℕ) ≤ q.height)) {w : S ⊗[R] A}
    (hw : f • w ∈ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A)) :
    w ∈ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R L).isDomain
  have : IsDomain H := (IsFractionRing.injective H L).isDomain
  have : IsRegularRing R := IsRegularLocalRing.isRegularRing R
  have : Algebra.IsAlgebraic H L := IsLocalization.isAlgebraic L (nonZeroDivisors H)
  have : Algebra.IsAlgebraic R L := .trans R H L
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨j, t, hjt⟩ := exists_retract_of_bundles hx hsmall hO hO' hc hh α hα (fun M _ => ⟨a, hA M⟩)
    i hi hiV hiA hiH hQ hAV β hβ (fun M _ => ⟨b, hB M⟩) i' hi' hiW hiB hiH' hN hBW ψ θ hθ η hη κ σ
    hσA hσH τ hτB hτH hs hκ hM
  have hBC (b : B) (l : ι) : ∀ w ∈ Submodule.span (chartRing R x l) (Set.range i'),
      b • w ∈ Submodule.span (chartRing R x l) (Set.range i') := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨m, rfl⟩ := hw
      exact Submodule.subset_span ⟨b • m, hiB b m⟩
    | zero => simp
    | add w w' _ _ hw hw' => rw [smul_add]; exact add_mem hw hw'
    | smul a w _ hw =>
      change b • (a : L) • w ∈ _
      rw [← smul_comm]
      exact Submodule.smul_mem _ a hw
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (j (Submodule.Quotient.mk w))
  have h1 : f • u ∈ twistedCommutators S (η : S ⊗[R] B →+* S ⊗[R] B) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, hu, ← map_smul,
      ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2 hw, map_zero]
  have h2 := (isBundle_span_range hx i' hN hiW).mem_twistedCommutators_of_smul_mem hsmall hO hO' hΛ
    hBΛ hBC hBW hB' hd hdn hS (ψ : S →+* S) (η : S ⊗[R] B →+* S ⊗[R] B) hη hηΛ hψ hf h1
  have h3 := hjt (Submodule.Quotient.mk w)
  rw [← hu, (Submodule.Quotient.mk_eq_zero _).2 h2, map_zero] at h3
  exact (Submodule.Quotient.mk_eq_zero _).1 (htr.smul_eq_zero.1 h3.symm)

end StatementNotions.GenusOne
