import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.MainEquivalence.SmoothElements

/-!
# Functors of zeros of polynomials

Zeros of finitely many polynomials that lift along all square-zero extensions are the points of a
smooth algebra.  A functor on the points of a prestack in groupoids whose elements over each point
are such zeros has smooth elements.

## Main results

* `Algebra.smooth_quotient_of_lifts`: the algebra.
* `DerivedGeometry.ClassicalPrestack.hasSmoothElements_of_zeros`: the functor.
-/

universe u

open CategoryTheory MvPolynomial

/-- **Zeros of finitely many polynomials that lift along square-zero extensions** are the points of
a smooth algebra. -/
theorem Algebra.smooth_quotient_of_lifts {R : Type u} [CommRing R] {σ τ : Type} [Finite σ]
    [Finite τ] (ρ : τ → MvPolynomial σ R)
    (h : ∀ {S : Type u} [CommRing S] [Algebra R S] (J : Ideal S), J ^ 2 = ⊥ → ∀ s : σ → S,
      (∀ t, aeval s (ρ t) ∈ J) → ∃ s' : σ → S, (∀ i, s' i - s i ∈ J) ∧ ∀ t, aeval s' (ρ t) = 0) :
    Algebra.Smooth R (MvPolynomial σ R ⧸ Ideal.span (Set.range ρ)) where
  formallySmooth := FormallySmooth.iff_comp_surjective.2 fun S _ _ J hJ f => by
    choose s hs using fun i => Ideal.Quotient.mk_surjective (f (Ideal.Quotient.mk _ (X i)))
    have hf : (Ideal.Quotient.mkₐ R J).comp (aeval s) = f.comp (Ideal.Quotient.mkₐ R _) :=
      algHom_ext fun i => by simpa using hs i
    obtain ⟨s', hs', h'⟩ := h J hJ s fun t => by
      refine Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun hf (ρ t)).trans ?_)
      exact (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨t, rfl⟩))).trans
        (map_zero f)
    refine ⟨Ideal.Quotient.liftₐ _ (aeval s') fun p hp => ?_,
      Ideal.Quotient.algHom_ext _ (algHom_ext fun i => ?_)⟩
    · refine (Ideal.span_le (I := RingHom.ker (aeval (R := R) s'))).2 ?_ hp
      rintro _ ⟨t, rfl⟩
      exact h' t
    · change Ideal.Quotient.mk J (aeval s' (X i)) = f (Ideal.Quotient.mk _ (X i))
      rw [aeval_X, ← hs i]
      exact Ideal.Quotient.eq.2 (hs' i)
  finitePresentation := .quotient (Submodule.fg_span (Set.finite_range ρ))

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- **A functor has smooth elements** if over each point they are the zeros of finitely many
polynomials, and such zeros lift along square-zero extensions. -/
theorem hasSmoothElements_of_zeros {F : X.obj ⥤ Type u}
    (h : ∀ a : X.obj, ∃ (σ τ : Type) (_ : Finite σ) (_ : Finite τ)
      (ρ : τ → MvPolynomial σ (X.p.obj a)) (c : ∀ {b : X.obj}, (a ⟶ b) → F.obj b → σ → X.p.obj b),
      (∀ {b b' : X.obj} (f : a ⟶ b) (g : b ⟶ b') (x : F.obj b) (i : σ),
        c (f ≫ g) (F.map g x) i = (X.p.map g).hom (c f x i)) ∧
      (∀ {b : X.obj} (f : a ⟶ b), Function.Injective (c f) ∧ ∀ s : σ → X.p.obj b,
        (∃ x, c f x = s) ↔ ∀ t, (ρ t).eval₂ (X.p.map f).hom.toRingHom s = 0) ∧
      ∀ {S : Type u} [CommRing S] [Algebra (X.p.obj a) S] (J : Ideal S), J ^ 2 = ⊥ → ∀ s : σ → S,
        (∀ t, aeval s (ρ t) ∈ J) →
          ∃ s' : σ → S, (∀ i, s' i - s i ∈ J) ∧ ∀ t, aeval s' (ρ t) = 0) :
    HasSmoothElements F := fun a => by
  obtain ⟨σ, τ, _, _, ρ, c, hc, hz, hl⟩ := h a
  let B := MvPolynomial σ (X.p.obj a) ⧸ Ideal.span (Set.range ρ)
  have hB : Algebra.Smooth (X.p.obj a) B := Algebra.smooth_quotient_of_lifts ρ hl
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso a (S := .of k B)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) B))
  have hmr (r : X.p.obj a) : (X.p.map m).hom r = e.hom.hom (algebraMap (X.p.obj a) B r) :=
    congrArg (fun f => f.hom r) hm
  let s₀ (i : σ) : X.p.obj b := e.hom.hom (Ideal.Quotient.mk _ (.X i))
  have hs₀ (p : MvPolynomial σ (X.p.obj a)) :
      p.eval₂ (X.p.map m).hom.toRingHom s₀ = e.hom.hom (Ideal.Quotient.mk _ p) := by
    have h : eval₂Hom (X.p.map m).hom.toRingHom s₀ =
        e.hom.hom.toRingHom.comp (Ideal.Quotient.mk (Ideal.span (Set.range ρ))) :=
      MvPolynomial.ringHom_ext (fun r => (eval₂_C _ _ r).trans (hmr r)) fun i => eval₂_X _ _ i
    exact DFunLike.congr_fun h p
  have hρ (t : τ) : Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (ρ t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨t, rfl⟩)
  obtain ⟨x₀, hx₀⟩ := ((hz m).2 s₀).2 fun t => (hs₀ (ρ t)).trans (by rw [hρ, map_zero])
  refine ⟨b, m, x₀, ?_, fun {d} f x => ?_⟩
  · have h : (X.p.map m).hom.toRingHom = e.hom.hom.toRingHom.comp (algebraMap (X.p.obj a) B) :=
      RingHom.ext hmr
    exact h ▸ (RingHom.smooth_algebraMap.2 hB).comp
      (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  let g : MvPolynomial σ (X.p.obj a) →ₐ[k] X.p.obj d :=
    { eval₂Hom (X.p.map f).hom.toRingHom (c f x) with
      commutes' r := (eval₂_C _ _ _).trans ((X.p.map f).hom.commutes r) }
  have hg (p) (hp : p ∈ Ideal.span (Set.range ρ)) : g p = 0 := by
    refine (Ideal.span_le (I := RingHom.ker g)).2 ?_ hp
    rintro _ ⟨t, rfl⟩
    exact ((hz f).2 _).1 ⟨x, rfl⟩ t
  let w : X.p.obj b ⟶ X.p.obj d := e.inv ≫ CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ g hg)
  have hw (p : MvPolynomial σ (X.p.obj a)) : w.hom (e.hom.hom (Ideal.Quotient.mk _ p)) = g p :=
    congrArg (fun m => (Ideal.Quotient.liftₐ _ g hg) (m.hom (Ideal.Quotient.mk _ p)))
      e.hom_inv_id
  obtain ⟨χ, hχ, hmχ⟩ := X.exists_factor m f w (by
    ext r
    exact ((congrArg w.hom (hmr r)).trans ((hw (C r)).trans (eval₂_C _ _ r))).symm)
  have key (χ : b ⟶ d) (h : m ≫ χ = f) (i : σ) : c f (F.map χ x₀) i = (X.p.map χ).hom (s₀ i) := by
    subst h
    exact (hc m χ x₀ i).trans (by rw [hx₀])
  have hχ₀ : F.map χ x₀ = x := (hz f).1 (funext fun i => by
    rw [key χ hmχ, hχ]
    exact (hw (.X i)).trans (eval₂_X _ _ i))
  refine ⟨χ, ⟨hmχ, hχ₀⟩, fun χ' ⟨h, h'⟩ => X.hom_ext_of_factor m ?_ (h.trans hmχ.symm)⟩
  rw [← cancel_epi e.hom]
  ext y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h₁ (χ : b ⟶ d) (h : m ≫ χ = f) (h' : F.map χ x₀ = x) :
      (X.p.map χ).hom (e.hom.hom (Ideal.Quotient.mk _ p)) = g p := by
    have e₁ : (X.p.map χ).hom.toRingHom.comp (X.p.map m).hom.toRingHom =
        (X.p.map f).hom.toRingHom := by
      rw [← h, X.p.map_comp]
      rfl
    have e₂ : (X.p.map χ).hom ∘ s₀ = c f x := funext fun i => by
      rw [← h', key χ h, Function.comp_apply]
    rw [← hs₀]
    exact (eval₂_comp_left (X.p.map χ).hom.toRingHom _ s₀ p).trans (by rw [e₁]; exact e₂ ▸ rfl)
  exact (h₁ χ' h h').trans (h₁ χ hmχ hχ₀).symm

end DerivedGeometry.ClassicalPrestack
