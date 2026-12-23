import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.LanglandsStatement.FrameWeylAlgebra
import Canon.Lemmas.LanglandsStatement.Semipurity.DeltaQuotient
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Whittaker.Shriek

/-!
# Extensions by modules supported at the origin

Let a finitely generated module over the Weyl algebra have only split extensions by the delta
module at the origin. Then all its extensions by modules on which the coordinates act locally
nilpotently split: a maximal submodule of such a kernel modulo which there is no splitting would
sit below one with a delta module as subquotient. This needs that the Weyl algebra is Noetherian.

## Main results

* `LanglandsSatake.isNoetherianRing_weylAlgebra`: the Weyl algebra is Noetherian.
* `LanglandsSatake.exists_section_of_torsion`: the splitting.
-/

universe u

open Monodromic DerivedGeometry

noncomputable section

set_option maxSynthPendingDepth 3

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] {p : ℕ}

variable (k p) in
/-- The Weyl algebra in finitely many variables is Noetherian. -/
theorem isNoetherianRing_weylAlgebra : IsNoetherianRing (WeylAlgebra k (Fin p)) := by
  have : Algebra.Smooth k (MvPolynomial (Fin p) k) := {}
  let c : CoordinateSystem k (MvPolynomial (Fin p) k) (Fin p) := .ofMvPolynomial AlgEquiv.refl
  have := c.isNoetherianRing_differentialOperators.1
  have hcoord : c.coord = MvPolynomial.X :=
    funext fun i => CoordinateSystem.ofMvPolynomial_coord _ i
  have hbij : Function.Bijective (c.differentialFrame.weylHom (k := k) c.coord
      fun i j => (c.deriv_coord i j).trans (by rcases eq_or_ne i j with rfl | h <;> simp [*])) :=
    c.differentialFrame.weylHom_bijective
        (fun a => (mulOperator (k := k) (A := MvPolynomial (Fin p) k)).commutes a) c.coord _ (by
      rw [hcoord, MvPolynomial.aeval_X_left]
      exact Function.bijective_id)
  exact isNoetherianRing_of_ringEquiv _ (RingEquiv.ofBijective _ hbij).symm

/-- The delta module at the origin. -/
abbrev originModule (k : Type u) [Field k] (p : ℕ) : ModuleCat.{u} (WeylAlgebra k (Fin p)) :=
  Weyl.standardModule (k := k) fun _ : Fin p => false

variable {M₀ : Type u} [AddCommGroup M₀] [Module (WeylAlgebra k (Fin p)) M₀]

/-- The step: a surjection with a vector of the kernel killed by the coordinates splits if it
splits modulo that vector. -/
theorem exists_section_of_vacuum
    (hδ : ∀ (E : Type u) [AddCommGroup E] [Module (WeylAlgebra k (Fin p)) E]
      (q : E →ₗ[WeylAlgebra k (Fin p)] M₀), Function.Surjective q →
      Nonempty (originModule k p ≃ₗ[WeylAlgebra k (Fin p)] LinearMap.ker q) →
        ∃ s : M₀ →ₗ[WeylAlgebra k (Fin p)] E, q ∘ₗ s = LinearMap.id)
    {E : Type u} [AddCommGroup E] [Module (WeylAlgebra k (Fin p)) E]
    (q : E →ₗ[WeylAlgebra k (Fin p)] M₀) {e : E} (he : e ≠ 0) (hq : q e = 0)
    (hX : ∀ l, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) • e = 0)
    {E' : Type u} [AddCommGroup E'] [Module (WeylAlgebra k (Fin p)) E']
    (π : E →ₗ[WeylAlgebra k (Fin p)] E') (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = Submodule.span (WeylAlgebra k (Fin p)) {e})
    (q' : E' →ₗ[WeylAlgebra k (Fin p)] M₀) (hq' : q' ∘ₗ π = q)
    (s' : M₀ →ₗ[WeylAlgebra k (Fin p)] E') (hs' : q' ∘ₗ s' = LinearMap.id) :
    ∃ s : M₀ →ₗ[WeylAlgebra k (Fin p)] E, q ∘ₗ s = LinearMap.id := by
  let E₂ : Submodule (WeylAlgebra k (Fin p)) E := (LinearMap.range s').comap π
  let q₂ : E₂ →ₗ[WeylAlgebra k (Fin p)] M₀ := q ∘ₗ E₂.subtype
  have hq₂ : Function.Surjective q₂ := fun m => by
    obtain ⟨x, hx⟩ := hπ (s' m)
    refine ⟨⟨x, m, hx.symm⟩, ?_⟩
    change q x = m
    rw [← hq', LinearMap.comp_apply, hx]
    exact LinearMap.congr_fun hs' m
  let e₂ : LinearMap.ker q₂ := ⟨⟨e, 0, by
    rw [map_zero, LinearMap.mem_ker.1 (hker ▸ Submodule.mem_span_singleton_self e)]⟩, hq⟩
  have hspan : Submodule.span (WeylAlgebra k (Fin p)) {e₂} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨m, hm⟩ := x.1.2
    have hm0 : m = 0 := by
      have h := congrArg q' hm
      have hx : q x.1.1 = 0 := x.2
      rw [← hq', LinearMap.comp_apply] at hx
      rw [← LinearMap.comp_apply, hs', LinearMap.id_apply, hx] at h
      exact h
    have hx : x.1.1 ∈ Submodule.span (WeylAlgebra k (Fin p)) {e} :=
      hker ▸ (show π x.1.1 = 0 by rw [← hm, hm0, map_zero])
    obtain ⟨P, hP⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.mem_span_singleton.2 ⟨P, Subtype.ext (Subtype.ext hP)⟩
  obtain ⟨φ⟩ := Weyl.exists_equiv_of_vacuum (k := k) (M := LinearMap.ker q₂)
    (fun _ : Fin p => false) (e := e₂) (by simp)
    (fun l _ => Subtype.ext (Subtype.ext (hX l)))
    (fun h => he (congrArg (fun x => x.1.1) h)) hspan
  obtain ⟨s, hs⟩ := hδ E₂ q₂ hq₂ ⟨φ⟩
  exact ⟨E₂.subtype ∘ₗ s, hs⟩

/-- **Extensions by supported modules split if those by the delta module at the origin do.** -/
theorem exists_section_of_torsion [Module.Finite (WeylAlgebra k (Fin p)) M₀]
    (hδ : ∀ (E : Type u) [AddCommGroup E] [Module (WeylAlgebra k (Fin p)) E]
      (q : E →ₗ[WeylAlgebra k (Fin p)] M₀), Function.Surjective q →
      Nonempty (originModule k p ≃ₗ[WeylAlgebra k (Fin p)] LinearMap.ker q) →
        ∃ s : M₀ →ₗ[WeylAlgebra k (Fin p)] E, q ∘ₗ s = LinearMap.id)
    (E : Type u) [AddCommGroup E] [Module (WeylAlgebra k (Fin p)) E]
    (q : E →ₗ[WeylAlgebra k (Fin p)] M₀) (hq : Function.Surjective q)
    (hN : ∀ l, ∀ y ∈ LinearMap.ker q,
      ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) :
    ∃ s : M₀ →ₗ[WeylAlgebra k (Fin p)] E, q ∘ₗ s = LinearMap.id := by
  have := isNoetherianRing_weylAlgebra k p
  obtain ⟨r, m, hm⟩ := Module.Finite.exists_fin (R := WeylAlgebra k (Fin p)) (M := M₀)
  choose g hg using fun i => hq (m i)
  let E₀ := Submodule.span (WeylAlgebra k (Fin p)) (Set.range g)
  have : Module.Finite (WeylAlgebra k (Fin p)) E₀ :=
    Module.Finite.span_of_finite _ (Set.finite_range g)
  let q₀ : E₀ →ₗ[WeylAlgebra k (Fin p)] M₀ := q ∘ₗ E₀.subtype
  have hq₀ : Function.Surjective q₀ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hm, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨g i, Submodule.subset_span ⟨i, rfl⟩⟩, hg i⟩
  suffices H : ∀ (K : Submodule (WeylAlgebra k (Fin p)) E₀) (hK : K ≤ LinearMap.ker q₀),
      ∃ s : M₀ →ₗ[WeylAlgebra k (Fin p)] (E₀ ⧸ K), K.liftQ q₀ hK ∘ₗ s = LinearMap.id by
    obtain ⟨s, hs⟩ := H ⊥ bot_le
    refine ⟨E₀.subtype ∘ₗ (Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap ∘ₗ s,
      LinearMap.ext fun x => ?_⟩
    have h := LinearMap.congr_fun hs x
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective ⊥ (s x)
    rw [LinearMap.comp_apply, ← hy, Submodule.mkQ_apply, Submodule.liftQ_apply] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hy, Submodule.mkQ_apply,
      Submodule.quotEquivOfEqBot_apply_mk]
    exact h
  intro K
  induction K using WellFoundedGT.induction with
  | _ K ih =>
    intro hK
    by_cases hKeq : K = LinearMap.ker q₀
    · refine ⟨(Submodule.quotEquivOfEq _ _ hKeq).symm.toLinearMap ∘ₗ
        (q₀.quotKerEquivOfSurjective hq₀).symm.toLinearMap, LinearMap.ext fun x => ?_⟩
      obtain ⟨y, rfl⟩ := hq₀ x
      subst hKeq
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.quotKerEquivOfSurjective_symm_apply, LinearMap.id_apply]
      rfl
    let q₁ := K.liftQ q₀ hK
    have : Nontrivial (LinearMap.ker q₁) := by
      obtain ⟨y, hy, hyK⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hK hKeq)
      exact ⟨⟨⟨K.mkQ y, hy⟩, 0, fun h => hyK
        ((Submodule.Quotient.mk_eq_zero K).1 (congrArg Subtype.val h))⟩⟩
    obtain ⟨e, he, hX⟩ := Semipurity.exists_vacuum_of_isTorsion (N := LinearMap.ker q₁)
      fun l y => by
        obtain ⟨y, hy⟩ := y
        obtain ⟨x, rfl⟩ := K.mkQ_surjective y
        obtain ⟨a, ha⟩ := hN l x.1 hy
        refine ⟨a, (LinearMap.ker q₁).injective_subtype ?_⟩
        rw [map_smul, map_zero]
        exact (map_smul K.mkQ _ x).symm.trans
          ((congrArg K.mkQ (Subtype.ext ha : (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • x =
              0)).trans
            (map_zero _))
    let L := Submodule.span (WeylAlgebra k (Fin p)) {(e : E₀ ⧸ K)}
    have hKL : K ≤ L.comap K.mkQ := fun x hx => by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).2 hx]
      exact zero_mem _
    have hlt : K < L.comap K.mkQ := by
      refine lt_of_le_of_ne hKL fun h => he (Subtype.ext ?_)
      obtain ⟨x, hx⟩ := K.mkQ_surjective (e : E₀ ⧸ K)
      have hxL : x ∈ L.comap K.mkQ := by
        rw [Submodule.mem_comap, hx]
        exact Submodule.mem_span_singleton_self _
      rw [← h, ← Submodule.Quotient.mk_eq_zero K] at hxL
      rw [← hx, Submodule.mkQ_apply, hxL]
      rfl
    have hle : L.comap K.mkQ ≤ LinearMap.ker q₀ := fun x hx => by
      obtain ⟨P, hP⟩ := Submodule.mem_span_singleton.1 (show K.mkQ x ∈ L from hx)
      have h : q₁ (K.mkQ x) = 0 := by rw [← hP, map_smul, e.2, smul_zero]
      exact h
    obtain ⟨s', hs'⟩ := ih _ hlt hle
    refine exists_section_of_vacuum hδ q₁ (fun h => he (Subtype.ext h)) e.2
      (fun l => congrArg Subtype.val (hX l))
          (Submodule.mapQ K (L.comap K.mkQ) LinearMap.id fun x hx => hKL hx)
      (fun y => ?_) ?_ ((L.comap K.mkQ).liftQ q₀ hle) ?_ s' hs'
    · obtain ⟨x, rfl⟩ := (L.comap K.mkQ).mkQ_surjective y
      exact ⟨K.mkQ x, rfl⟩
    · ext y
      obtain ⟨x, rfl⟩ := K.mkQ_surjective y
      simp only [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply,
        LinearMap.id_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      rfl
    · exact Submodule.linearMap_qext _ rfl

end SatakePackage.LanglandsSatake
