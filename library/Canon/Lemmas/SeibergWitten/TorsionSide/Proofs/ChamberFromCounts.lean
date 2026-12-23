/-
Turaev's theorem for first Betti number one from the series of the chamber invariants.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.Integrality
import Canon.Lemmas.GroupRing.ConeSeries.SurgeryMatch
import Canon.Lemmas.GroupRing.Expansion.Functorial
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.SeibergWitten.Chambers.ConjugateInvariant
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedCount

/-!
# The chamber invariant in the expansion of the torsion, from a surgery presentation

As for higher first Betti number, the series of the chamber invariants read at `-c` and the
torsion solve one equation.  The series is finite below for the level of `t⁻¹`, so it is the
expansion of the torsion with respect to `t⁻¹`.  The same in the chamber of `-t` and charge
conjugation give the expansion of the torsion of the opposite structure with respect to `t`, so
the duality of the torsion is not needed.

* `GroupRing.seriesAction_toRatAdditive_toMultiplicative`: rational and integral series.
* `SeibergWitten.TorsionSide.tExpansion_eq_mul_of_surgery`: the coefficient at `1`.
* `SeibergWitten.TorsionSide.isChamberInvariant_iff_eq_tExpansion_of_surgery`: the clauses.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology GroupRing

namespace GroupRing

/-- The action of an integral element on an integral series, read in rational series. -/
theorem seriesAction_toRatAdditive_toMultiplicative {A : Type*} [AddCommGroup A]
    (x : AddMonoidAlgebra ℤ A) (f : A → ℤ) :
    seriesAction (toRatAdditive (AddMonoidAlgebra.toMultiplicative ℤ A x))
        (fun h : Additive (Multiplicative A) => (f h.toMul.toAdd : ℚ)) =
      fun h => (seriesAction x f h.toMul.toAdd : ℚ) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => funext h; simp
  | add x y hx hy => funext h; simp [hx, hy]
  | single a r =>
    funext h
    simp [toRatAdditive, MonoidAlgebra.lift_single]

/-- A product of factors `g - 1` at elements where a homomorphism to `ℤ` does not vanish is a
denominator of the expansions. -/
theorem toMultiplicative_prod_mem_expansionDenominators {A : Type*} [AddCommGroup A]
    (ψ : A →+ ℤ) {ι : Type*} [Fintype ι] (g : ι → A) (hg : ∀ i, ψ (g i) ≠ 0) :
    AddMonoidAlgebra.toMultiplicative ℤ A (∏ i, (AddMonoidAlgebra.single (g i) 1 - 1)) ∈
      expansionDenominators (Multiplicative A) := by
  rw [map_prod]
  refine prod_mem fun i _ => Submonoid.subset_closure (Or.inr ⟨Multiplicative.ofAdd (g i),
    fun hfin => hg i ?_, ?_⟩)
  · obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have h2 := congrArg (fun y => ψ (Multiplicative.toAdd y)) h1
    simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, map_nsmul, map_zero, nsmul_eq_mul,
      mul_eq_zero, Nat.cast_eq_zero] at h2
    exact h2.resolve_left hn.ne'
  · rw [map_sub, map_one, AddMonoidAlgebra.toMultiplicative_single, MonoidAlgebra.of_apply]

end GroupRing

namespace SeibergWitten.TorsionSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- **The coefficient at `1` of the expansion with respect to `t⁻¹`** of the torsion of each
structure is, up to one sign, the function `SW` whose series satisfies the filling equation. -/
theorem tExpansion_eq_mul_of_surgery (o : Manifold.Orientation (𝓡∂ 3) M)
    (hb : bettiNumber 1 M = 1) (w : HomologyOrientation M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : AddSubgroup.zmultiples (QuotientAddGroup.mk t :
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤)
    (S₀ : SmoothEulerStructure (𝓡∂ 3) M)
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hδ : ∀ S q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
      SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
        q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S))) * q₀)
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ)
    {G' ι κ : Type*} [AddCommGroup G'] [Fintype ι] [Fintype κ]
    (incl : G' →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ψ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ) (hψ : ψ t = 1)
    (g : ι → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (hg : ∀ i, ψ (g i) ≠ 0)
    (h : κ → G') (hh : ∀ j, ψ (incl (h j)) ≠ 0)
    (a : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (ν ν' : ℤˣ)
    (z : AddMonoidAlgebra ℤ G') {J : G' → ℤ} (hJfin : IsFiniteBelow (ψ.comp incl) J)
    (hJ : seriesAction (∏ j, (AddMonoidAlgebra.single (h j) 1 - 1)) J = ⇑z.coeff)
    (hfin : IsFiniteBelow ψ fun c => SW (δ.symm c))
    (hfill : seriesAction (∏ i, (AddMonoidAlgebra.single (g i) 1 - 1)) (fun c => SW (δ.symm c)) =
      seriesAction (AddMonoidAlgebra.single a (ν : ℤ)) (mapSeries incl J))
    (hsurg : ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
      q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          (∏ k : ι ⊕ κ, (AddMonoidAlgebra.single (-(Sum.elim g (incl ∘ h) k)) 1 - 1))) =
        algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          ((ν' : ℤ) • AddMonoidAlgebra.mapDomain (fun c => -(a + incl c)) z)))
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {x : GroupRing.expansionSubalgebra (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (hx : SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w x) :
    GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ x 1 =
      ((ν * ν' : ℤˣ) : ℤ) * (SW S : ℚ) := by
  let A : Type u := (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
  -- the kernel of the level is the torsion, which is finite
  have hker : ∀ c : A, ψ c = 0 → IsOfFinAddOrder c := fun c hc => by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
      (ht.symm ▸ AddSubgroup.mem_top (QuotientAddGroup.mk c))
    have hmem : -(j • t) + c ∈ AddCommGroup.torsion A := QuotientAddGroup.eq.1
      (by rw [QuotientAddGroup.mk_zsmul]; exact hj)
    obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hmem
    have h₀ := congrArg ψ hn0
    simp only [map_nsmul, map_add, map_neg, map_zsmul, hψ, hc, map_zero, smul_eq_mul, mul_one,
      add_zero] at h₀
    obtain rfl : j = 0 := by simpa [hn.ne'] using h₀
    exact (AddCommGroup.mem_torsion c).1 (by simpa using hmem)
  let _ : Module ℤ A := AddCommGroup.toIntModule A
  have hfinA : Module.Finite ℤ A := by
    convert Manifold.finite_homology_one_of_compact (𝓡∂ 3) (M := M)
    exact Subsingleton.elim _ _
  have : _root_.Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion (R := ℤ) (M := A))
  have : _root_.Finite (CommGroup.torsion (Multiplicative A)) :=
    _root_.Finite.of_injective (β := Submodule.torsion ℤ A)
      (fun x => ⟨Multiplicative.toAdd x.1, by
        rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
        exact isOfFinAddOrder_ofMul_iff.2 x.2⟩)
      fun x x' hxx' => Subtype.ext (congrArg (fun c : Submodule.torsion ℤ A =>
        Multiplicative.ofAdd c.1) hxx')
  let ℓ : Additive (Multiplicative A) →+ ℤ := -(ψ.comp (AddEquiv.additiveMultiplicative A))
  have hℓt : ℓ (Additive.ofMul (Multiplicative.ofAdd t)⁻¹) = 1 := by simp [ℓ, hψ]
  have hℓ : ∀ x, ℓ (Additive.ofMul x) = 0 → IsOfFinOrder x := fun x hx =>
    isOfFinAddOrder_ofMul_iff.1 ((AddEquiv.additiveMultiplicative A).symm.toAddMonoidHom
      |>.isOfFinAddOrder (hker (Multiplicative.toAdd x) (by simpa [ℓ] using hx)))
  obtain ⟨x₀, hx₀⟩ := S₀.exists_expansionSubalgebra_eq_maximalAbelianTorsion o hb.ge w
  -- the expansion of the torsion of the base structure
  obtain ⟨hfneg, hfeq⟩ := seriesAction_prod_neg_of_surgery incl ψ g h a ν z hJfin hJ hfin hfill
  have hexp : tExpansionCoeff (Multiplicative.ofAdd t)⁻¹ x₀ =
      fun c => ((((ν * ν' : ℤˣ) : ℤ) * SW (δ.symm (-c.toMul.toAdd)) : ℤ) : ℚ) := by
    refine tExpansionCoeff_eq_of_seriesAction_eq hℓt hℓ
      (toMultiplicative_prod_mem_expansionDenominators ψ
        (fun k => -(Sum.elim g (incl ∘ h) k)) ?_)
      (Subtype.ext (hsurg _ ((hx₀ _).2 rfl))) ?_ ?_
    · rintro (i | j)
      · simpa using hg i
      · simpa using hh j
    · exact fun k => ((hfneg k).image fun c => Additive.ofMul (Multiplicative.ofAdd c)).subset
        fun c hc => ⟨c.toMul.toAdd, ⟨fun h0 => hc.1 (by simp [h0]), hc.2⟩, rfl⟩
    · refine (seriesAction_toRatAdditive_toMultiplicative _
        fun c => ((ν * ν' : ℤˣ) : ℤ) * SW (δ.symm (-c))).trans ?_
      funext c
      have hsmul : seriesAction
          (∏ k : ι ⊕ κ, (AddMonoidAlgebra.single (-(Sum.elim g (incl ∘ h) k)) 1 - 1))
          (fun c : A => ((ν * ν' : ℤˣ) : ℤ) * SW (δ.symm (-c))) =
          ((ν * ν' : ℤˣ) : ℤ) •
            ⇑(AddMonoidAlgebra.mapDomain (fun c => -(a + incl c)) ((ν : ℤ) • z)).coeff := by
        rw [← hfeq, ← map_zsmul]
        rfl
      rw [hsmul, coeff_toRatAdditive]
      have hν : ((ν * ν' : ℤˣ) : ℤ) * (ν : ℤ) = ν' := by
        rw [← Units.val_mul, mul_right_comm, Int.units_mul_self, one_mul]
      have hlin : AddMonoidAlgebra.mapDomain (fun c => -(a + incl c)) ((ν : ℤ) • z) =
          (ν : ℤ) • AddMonoidAlgebra.mapDomain (fun c => -(a + incl c)) z :=
        map_zsmul (AddMonoidHom.mk' (AddMonoidAlgebra.mapDomain fun c => -(a + incl c))
          (AddMonoidAlgebra.mapDomain_add _)) (ν : ℤ) z
      rw [hlin, Pi.smul_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_smul, hν,
        map_zsmul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
      simp [AddMonoidAlgebra.toMultiplicative]
  have hmul : x = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S))) * x₀ :=
    Subtype.ext (hδ S _ _ hx ((hx₀ _).2 rfl))
  rw [hmul, tExpansion_of_mul (not_isOfFinOrder_of_level hℓt)
    (exists_isOfFinOrder_div_zpow_of_level hℓt hℓ)]
  exact (congrFun hexp (Additive.ofMul ((Multiplicative.ofAdd (δ S))⁻¹ * 1))).trans (by simp)

/-- **Turaev's theorem for `b₁ = 1` from a surgery presentation.**  The chamber invariants `SW`
of `t` and `SW'` of `-t` are the coefficients of series on `H₁(M)` through `δ`, with the
equations of the two expansions of one fraction; `ψ` is the level of `t` and `hsurg` the surgery
formula for the torsion.  The sign is that of the two equations, so it depends neither on `t` nor on
the structure `e`.  The second equality is the symmetry of the chamber invariants under charge
conjugation. -/
theorem isChamberInvariant_iff_eq_tExpansion_of_surgery (hb : bettiNumber 1 M = 1)
    (w : HomologyOrientation M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : AddSubgroup.zmultiples (QuotientAddGroup.mk t :
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤)
    (S₀ : SmoothEulerStructure (𝓡∂ 3) M)
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hδ : ∀ S q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
      SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
        q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S))) * q₀)
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ) (hinv : ∀ S, IsChamberInvariant o S t (SW S))
    (SW' : SmoothEulerStructure (𝓡∂ 3) M → ℤ)
    (hinv' : ∀ S, IsChamberInvariant o S (-t) (SW' S))
    {G' ι κ : Type*} [AddCommGroup G'] [Fintype ι] [Fintype κ]
    (incl : G' →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ψ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ) (hψ : ψ t = 1)
    (g : ι → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (hg : ∀ i, ψ (g i) ≠ 0)
    (h : κ → G') (hh : ∀ j, ψ (incl (h j)) ≠ 0)
    (a : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (ν ν' : ℤˣ)
    (z : AddMonoidAlgebra ℤ G') {J J' : G' → ℤ} (hJfin : IsFiniteBelow (ψ.comp incl) J)
    (hJ : seriesAction (∏ j, (AddMonoidAlgebra.single (h j) 1 - 1)) J = ⇑z.coeff)
    (hJfin' : IsFiniteBelow ((-ψ).comp incl) J')
    (hJ' : seriesAction (∏ j, (AddMonoidAlgebra.single (h j) 1 - 1)) J' = ⇑z.coeff)
    (hfin : IsFiniteBelow ψ fun c => SW (δ.symm c))
    (hfin' : IsFiniteBelow (-ψ) fun c => SW' (δ.symm c))
    (hfill : seriesAction (∏ i, (AddMonoidAlgebra.single (g i) 1 - 1)) (fun c => SW (δ.symm c)) =
      seriesAction (AddMonoidAlgebra.single a (ν : ℤ)) (mapSeries incl J))
    (hfill' :
      seriesAction (∏ i, (AddMonoidAlgebra.single (g i) 1 - 1)) (fun c => SW' (δ.symm c)) =
        seriesAction (AddMonoidAlgebra.single a (ν : ℤ)) (mapSeries incl J'))
    (hsurg : ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
      q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          (∏ k : ι ⊕ κ, (AddMonoidAlgebra.single (-(Sum.elim g (incl ∘ h) k)) 1 - 1))) =
        algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          ((ν' : ℤ) • AddMonoidAlgebra.mapDomain (fun c => -(a + incl c)) z)))
    (e : SmoothEulerStructure (𝓡∂ 3) M) :
    ∃ (a b : GroupRing.expansionSubalgebra (Multiplicative
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) (n : ℤ),
      (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = a) ∧
      (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e.conj w q ↔ q = b) ∧
      (∀ m : ℤ, IsChamberInvariant o e t m ↔ m = n) ∧
      GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 = ((ν * ν' : ℤˣ) : ℤ) * n ∧
      GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 =
        GroupRing.tExpansion (Multiplicative.ofAdd t) b 1 := by
  choose x hx using fun S : SmoothEulerStructure (𝓡∂ 3) M =>
    S.exists_expansionSubalgebra_eq_maximalAbelianTorsion o hb.ge w
  have huniq : ∀ {S : SmoothEulerStructure (𝓡∂ 3) M} {t'} {n : ℤ},
      IsChamberInvariant o S t' n → ∀ m, IsChamberInvariant o S t' m ↔ m = n := by
    intro S t' n hS
    obtain ⟨-, ⟨-, htfin⟩, η, f, e', he', v, hv, hf, ho, -, hmk, hp, hη, hn⟩ := hS
    exact isChamberInvariant_iff_eq_of_count hb htfin f hv hf ho hmk hp hη hn
  have hval := tExpansion_eq_mul_of_surgery o hb w t ht S₀ δ hδ SW incl ψ hψ g hg h hh a ν ν' z
    hJfin hJ hfin hfill hsurg ((hx e _).2 rfl)
  refine ⟨x e, x e.conj, SW e, hx e, hx e.conj, huniq (hinv e), hval, ?_⟩
  have hval' := tExpansion_eq_mul_of_surgery o hb w (-t)
    (by rw [QuotientAddGroup.mk_neg, AddSubgroup.zmultiples_neg]; exact ht) S₀ δ hδ SW' incl
    (-ψ) (by simp [hψ]) g (fun i => by simpa using hg i) h (fun j => by simpa using hh j)
    a ν ν' z hJfin' hJ' hfin' hfill' hsurg ((hx e.conj _).2 rfl)
  rw [ofAdd_neg, inv_inv] at hval'
  rw [hval, hval', (huniq (hinv' e.conj) (SW e)).1 (hinv e).conjugate]

end SeibergWitten.TorsionSide
