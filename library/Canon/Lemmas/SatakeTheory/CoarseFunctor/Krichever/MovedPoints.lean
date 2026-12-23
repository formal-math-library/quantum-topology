import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ConnectionOfDerivation

/-!
# Identifications of inverse images from points moved locally

Let the points of a torsor be moved between two maps of the base locally on the spectrum of
values, naturally, equivariantly and uniquely. Then the moved points glue and give an isomorphism
of the inverse images of the torsor along the two maps.

## Main results

* `SatakeTheory.CoarseFunctor.Krichever.exists_pullbackIso_of_moved_locally`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (pointAlong)

namespace SatakeTheory.CoarseFunctor.Krichever

/-- Points are equal if near every prime they agree wherever some function outside it is
invertible. -/
theorem hom_ext_near {k : Type u} [CommRing k] {Z : Over (Spec (CommRingCat.of k))} {T : Type u}
    [CommRing T] [Algebra k T] {q q' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z}
    (h : ∀ x : PrimeSpectrum T, ∃ r : T, r ∉ x.asIdeal ∧
      ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T'), IsUnit (φ r) →
        algHomEquivSpec φ ≫ q = algHomEquivSpec φ ≫ q') : q = q' :=
  hom_ext_away fun x => by
    obtain ⟨r, hr, h⟩ := h x
    exact ⟨r, hr, h _ _ (IsLocalization.Away.algebraMap_isUnit r)⟩

/-- **A local moving of points between two maps, natural, equivariant and unique, identifies the
inverse images along them.** -/
theorem exists_pullbackIso_of_moved_locally {k : Type u} [CommRing k]
    {Y N : Over (Spec (CommRingCat.of k))} {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {P : SchemeTorsor G Y} {q₂ q₁ : N ⟶ Y} {d : Y ⟶ N} (h₂ : d ≫ q₂ = 𝟙 Y) (h₁ : d ≫ q₁ = 𝟙 Y)
    (rel : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) → Prop)
    (hex : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N)
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot), p ≫ P.proj = c ≫ q₂ →
      ∀ x : PrimeSpectrum T, ∃ r : T, r ∉ x.asIdeal ∧
        ∃ z : (Spec (.of (Localization.Away r))).asOver (Spec (.of k)) ⟶ P.tot,
          z ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ c ≫ q₁ ∧
          rel _ (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ p) z)
    (hcomp : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] {p x},
      rel T p x → ∀ φ : T →ₐ[k] T', rel T' (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ x))
    (hact : ∀ {T : Type u} [CommRing T] [Algebra k T] {p x}, rel T p x →
      ∀ g, rel T (lift p g ≫ P.act) (lift x g ≫ P.act))
    (huniq : ∀ {T : Type u} [CommRing T] [Algebra k T] {p x x'}, rel T p x → rel T p x' →
      x ≫ P.proj = x' ≫ P.proj → x = x')
    (hdiag : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (x : PrimeSpectrum T), ∃ r : T,
        r ∉ x.asIdeal ∧ rel _
          (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ p)
          (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ p)) :
    ∃ e : P.pullback q₂ ≅ P.pullback q₁, P.IsIdOnSection d q₂ q₁ h₂ h₁ e ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T] (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N)
        (p x) (hp : p ≫ P.proj = c ≫ q₂), x ≫ P.proj = c ≫ q₁ → rel T p x →
        pointAlong e c p hp = x := by
  have hfac : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] {r : T}
      (φ : T →ₐ[k] T'), IsUnit (φ r) → ∃ ψ : Localization.Away r →ₐ[k] T',
        ψ.comp (IsScalarTower.toAlgHom k T (Localization.Away r)) = φ := by
    intro T T' _ _ _ _ r φ hr
    refine ⟨{ IsLocalization.Away.lift r hr with commutes' := fun c => ?_ }, AlgHom.ext fun t => ?_⟩
    · have : algebraMap k (Localization.Away r) c = algebraMap T _ (algebraMap k T c) :=
        IsScalarTower.algebraMap_apply k T _ c
      simp [this]
    · simp
  let mov : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) → Prop := fun T _ _ p x =>
    ∀ q : PrimeSpectrum T, ∃ r : T, r ∉ q.asIdeal ∧
      ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T'), IsUnit (φ r) →
        rel T' (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ x)
  have hcomp' : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] {p x},
      mov T p x → ∀ φ : T →ₐ[k] T', mov T' (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ x) := by
    intro T T' _ _ _ _ p x h φ q
    obtain ⟨r, hr, h⟩ := h (PrimeSpectrum.comap φ.toRingHom q)
    refine ⟨φ r, hr, fun T'' _ _ ψ hψ => ?_⟩
    have := h T'' (ψ.comp φ) hψ
    rwa [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc] at this
  have hact' : ∀ {T : Type u} [CommRing T] [Algebra k T] {p x}, mov T p x →
      ∀ g, mov T (lift p g ≫ P.act) (lift x g ≫ P.act) := by
    intro T _ _ p x h g q
    obtain ⟨r, hr, h⟩ := h q
    refine ⟨r, hr, fun T' _ _ φ hφ => ?_⟩
    have := hact (h T' φ hφ) (algHomEquivSpec φ ≫ g)
    rwa [← comp_lift_assoc, ← comp_lift_assoc] at this
  have hdiag' : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot), mov T p p := by
    intro T _ _ p q
    obtain ⟨r, hr, h⟩ := hdiag T p q
    refine ⟨r, hr, fun T' _ _ φ hφ => ?_⟩
    obtain ⟨ψ, rfl⟩ := hfac φ hφ
    rw [algHomEquivSpec_comp_assoc]
    exact hcomp h ψ
  have huniq' : ∀ {T : Type u} [CommRing T] [Algebra k T] {p x x'}, mov T p x → mov T p x' →
      x ≫ P.proj = x' ≫ P.proj → x = x' := by
    intro T _ _ p x x' h h' hx
    refine hom_ext_near fun q => ?_
    obtain ⟨r, hr, h⟩ := h q
    obtain ⟨r', hr', h'⟩ := h' q
    refine ⟨r * r', fun hm => (q.isPrime.mem_or_mem hm).elim hr hr', fun T' _ _ φ hφ => ?_⟩
    rw [map_mul] at hφ
    exact huniq (h T' φ (isUnit_of_mul_isUnit_left hφ)) (h' T' φ (isUnit_of_mul_isUnit_right hφ))
      (by rw [Category.assoc, Category.assoc, hx])
  have hex' : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N)
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot), p ≫ P.proj = c ≫ q₂ →
      ∃! x, x ≫ P.proj = c ≫ q₁ ∧ mov T p x := by
    intro T _ _ c p hp
    choose r hr z hz hrel using hex T c p hp
    obtain ⟨x, hx, -⟩ := existsUnique_glue_away r
      (by
        rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
          Set.eq_empty_iff_forall_notMem]
        exact fun q hq => hr q (hq ⟨q, rfl⟩)) z
      fun i i' T' _ _ φ φ' hφ => by
        have h := hcomp (hrel i) φ
        have h' := hcomp (hrel i') φ'
        rw [← algHomEquivSpec_comp_assoc] at h h'
        rw [hφ] at h
        refine huniq h h' ?_
        rw [Category.assoc, Category.assoc, hz, hz, ← algHomEquivSpec_comp_assoc,
          ← algHomEquivSpec_comp_assoc, hφ]
    have hxp : x ≫ P.proj = c ≫ q₁ := hom_ext_away fun q => ⟨r q, hr q, by
      rw [← Category.assoc, hx q, hz q]⟩
    have hxm : mov T p x := fun q => ⟨r q, hr q, fun T' _ _ φ hφ => by
      obtain ⟨ψ, rfl⟩ := hfac φ hφ
      rw [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, hx q]
      exact hcomp (hrel q) ψ⟩
    exact ⟨x, ⟨hxp, hxm⟩, fun x' hx' => huniq' hx'.2 hxm (hx'.1.trans hxp.symm)⟩
  obtain ⟨e, he, hx⟩ := LanglandsSpectral.exists_pullbackIso_of_moved h₂ h₁ mov hex' hcomp' hact'
    hdiag'
  exact ⟨e, he, fun T _ _ c p x hp hx' h => hx T c p x hp hx' fun q => ⟨1,
      fun h1 => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1), fun T' _ _ φ _ => hcomp h φ⟩⟩

end SatakeTheory.CoarseFunctor.Krichever

end
