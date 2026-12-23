import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci

/-!
# Germs of locally constant functions

A locally constant function on a closed subset of a chart vanishes on an étale neighbourhood of a
point if and only if its value at the point is zero. Let the values be in a projective system of
modules with surjective maps, whose kernels are the multiples of the powers of `ℓ`. Then, for every
map of charts, the functions on the first chart are the inverse images of the functions on the
second, modulo a power of `ℓ`.

## Main results

* `WebsterWilliamson.QuotientStack.exists_map_eq_zero_iff`: the functions that vanish near a point.
* `WebsterWilliamson.QuotientStack.exists_map_eq`: near a point, every function is an inverse image.
* `WebsterWilliamson.QuotientStack.exists_map_eq_zero_iff_exists_smul`: the inverse images that
  vanish near a point.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
  (Z : Set (SemiInvariant S))

theorem exists_map_eq_zero_iff {p : Chart S F}
    (s : LocallyConstant (p.locus Z) (M.obj (.op p.level))) (P : PrimeSpectrum p.ring) :
    (∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        (locallyConstantSheaf F M θ Z).obj.map f.op s = 0) ↔ ∀ h : P ∈ p.locus Z, s ⟨P, h⟩ = 0 := by
  constructor
  · rintro ⟨q, f, hf, ⟨Q, rfl⟩, h⟩ hP
    have hQ := (Chart.comap_mem_locus Z).1 hP
    exact (map_eq_zero_iff _ (hf.bijective_valueMap M θ).1).1 (DFunLike.congr_fun
      (F := LocallyConstant (q.locus Z) (M.obj (.op q.level))) h ⟨Q, hQ⟩)
  · intro h
    have hC : IsClosed (Subtype.val '' (s ⁻¹' {0})ᶜ) :=
      (Chart.isClosed_locus Z p).isClosedEmbedding_subtypeVal.isClosedMap _
        (s.isLocallyConstant {0}).isClosed_compl
    obtain ⟨q, f, hf, hP, hU⟩ := Chart.exists_isEtale_of_isOpen hC.isOpen_compl (P := P) (by
      rintro ⟨Q, hQ, rfl⟩
      exact hQ (h Q.2))
    refine ⟨q, f, hf, hP, LocallyConstant.ext fun Q ↦ ?_⟩
    have hQ : s (Chart.locusMap Z f Q) = 0 := by
      by_contra hQ
      exact hU ⟨Q.1, rfl⟩ ⟨_, hQ, rfl⟩
    exact (congr_arg (valueMap M θ f) hQ).trans (map_zero _)

variable {M} {ℓ : ℕ}
  (hM : ∀ {m n : ℕ} (h : m ≤ n), Function.Surjective (M.map (homOfLE h).op) ∧
    ∀ x, M.map (homOfLE h).op x = 0 ↔ ∃ y, (ℓ : R) ^ m • y = x)
include hM

theorem surjective_valueMap {p q : Chart S F} (f : p ⟶ q) :
    Function.Surjective (valueMap M θ f) := by
  have : IsIso (θ ^ f.power).hom := Iso.isIso_hom _
  exact (ConcreteCategory.bijective_of_isIso ((θ ^ f.power).hom.app (.op p.level))).2.comp
    (hM f.level_le).1

theorem valueMap_eq_zero_iff {p q : Chart S F} (f : p ⟶ q) (x : M.obj (.op q.level)) :
    valueMap M θ f x = 0 ↔ ∃ y, (ℓ : R) ^ p.level • y = x := by
  have : IsIso (θ ^ f.power).hom := Iso.isIso_hom _
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    ((θ ^ f.power).hom.app (.op p.level))).1).trans ((hM f.level_le).2 x)

theorem exists_map_eq {p q : Chart S F} (f : p ⟶ q) (T : PrimeSpectrum p.ring)
    (t : (locallyConstantSheaf F M θ Z).obj.obj (.op p)) :
    ∃ (p' q' : Chart S F) (a : p' ⟶ p) (b : q' ⟶ q) (g : p' ⟶ q')
      (s : (locallyConstantSheaf F M θ Z).obj.obj (.op q')), Chart.IsEtale a ∧ Chart.IsEtale b ∧
        T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ f = g ≫ b ∧
          (locallyConstantSheaf F M θ Z).obj.map a.op t =
            (locallyConstantSheaf F M θ Z).obj.map g.op s := by
  let E := locallyConstantSheaf F M θ Z
  let t' : LocallyConstant (p.locus Z) (M.obj (.op p.level)) := t
  obtain ⟨v, hv⟩ : ∃ v, ∀ h : T ∈ p.locus Z, valueMap M θ f v = t' ⟨T, h⟩ := by
    by_cases h : T ∈ p.locus Z
    · obtain ⟨v, hv⟩ := surjective_valueMap θ hM f (t' ⟨T, h⟩)
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  let s : E.obj.obj (.op q) := (LocallyConstant.const _ v : LocallyConstant (q.locus Z) _)
  obtain ⟨p', a, ha, hT, h⟩ := (exists_map_eq_zero_iff M θ Z (t - E.obj.map f.op s) T).2
    fun h ↦ sub_eq_zero.2 (hv h).symm
  refine ⟨p', q, a, 𝟙 q, a ≫ f, s, ha, .id, hT, (Category.comp_id _).symm, ?_⟩
  rw [map_sub, sub_eq_zero] at h
  simpa using h

theorem exists_map_eq_zero_iff_exists_smul {p q : Chart S F} (f : p ⟶ q) (T : PrimeSpectrum p.ring)
    (s : (locallyConstantSheaf F M θ Z).obj.obj (.op q)) :
    (∃ (p' : Chart S F) (a : p' ⟶ p), Chart.IsEtale a ∧
      T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧
        (locallyConstantSheaf F M θ Z).obj.map a.op
          ((locallyConstantSheaf F M θ Z).obj.map f.op s) = 0) ↔
    ∃ (q' : Chart S F) (b : q' ⟶ q) (u : (locallyConstantSheaf F M θ Z).obj.obj (.op q')),
      Chart.IsEtale b ∧
        T.comap f.algHom.toRingHom ∈ Set.range (PrimeSpectrum.comap b.algHom.toRingHom) ∧
          (locallyConstantSheaf F M θ Z).obj.map b.op s = (ℓ : R) ^ p.level • u := by
  let E := locallyConstantSheaf F M θ Z
  let s' : LocallyConstant (q.locus Z) (M.obj (.op q.level)) := s
  refine (exists_map_eq_zero_iff M θ Z (E.obj.map f.op s) T).trans ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y, ∀ h : T.comap f.algHom.toRingHom ∈ q.locus Z,
        (ℓ : R) ^ p.level • y = s' ⟨_, h⟩ := by
      by_cases hT : T ∈ p.locus Z
      · obtain ⟨y, hy⟩ := (valueMap_eq_zero_iff θ hM f _).1 (h hT)
        exact ⟨y, fun _ ↦ hy⟩
      · exact ⟨0, fun h' ↦ (hT ((Chart.comap_mem_locus Z).1 h')).elim⟩
    let u : E.obj.obj (.op q) := (LocallyConstant.const _ y : LocallyConstant (q.locus Z) _)
    obtain ⟨q', b, hb, hT, h⟩ := (exists_map_eq_zero_iff M θ Z (s - (ℓ : R) ^ p.level • u)
      (T.comap f.algHom.toRingHom)).2 fun h ↦ sub_eq_zero.2 (hy h).symm
    exact ⟨q', b, E.obj.map b.op u, hb, hT, by rwa [map_sub, map_smul, sub_eq_zero] at h⟩
  · rintro ⟨q', b, u, hb, ⟨Q, hQ⟩, hs⟩ hT
    have hQ' : Q ∈ q'.locus Z := (Chart.comap_mem_locus Z).1 (hQ ▸ (Chart.comap_mem_locus Z).2 hT)
    let u' : LocallyConstant (q'.locus Z) (M.obj (.op q'.level)) := u
    obtain ⟨y, hy⟩ := (hb.bijective_valueMap M θ).2 (u' ⟨Q, hQ'⟩)
    refine (valueMap_eq_zero_iff θ hM f _).2 ⟨y, (hb.bijective_valueMap M θ).1 ?_⟩
    rw [map_smul, hy]
    have h := DFunLike.congr_fun (F := LocallyConstant (q'.locus Z) (M.obj (.op q'.level))) hs
      ⟨Q, hQ'⟩
    exact h.symm.trans (congrArg (fun P ↦ valueMap M θ b (s' P)) (Subtype.ext hQ))

omit hM

/-- The quotients of a ring by the powers of `ℓ` form such a system. -/
theorem surjective_quotients (ℓ : ℕ) {m n : ℕ} (h : m ≤ n) :
    Function.Surjective ((localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
      (Ideal.span {(ℓ : R)}))).map (homOfLE h).op) ∧
    ∀ x, (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
      (Ideal.span {(ℓ : R)}))).map (homOfLE h).op x = 0 ↔ ∃ y, (ℓ : R) ^ m • y = x := by
  have hI (m : ℕ) (a : R) : a ∈ Ideal.span {(ℓ : R)} ^ m ↔ ∃ b, (ℓ : R) ^ m * b = a := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact exists_congr fun _ ↦ eq_comm
  refine ⟨Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right h), fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(ℓ : R)} ^ n) x
  refine Ideal.Quotient.eq_zero_iff_mem.trans ⟨fun ha ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := (hI m a).1 ha
    exact ⟨Ideal.Quotient.mk _ b, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(ℓ : R)} ^ n) y
    exact (Submodule.sub_mem_iff_right _ ((hI m _).2 ⟨b, rfl⟩)).1
      (Ideal.pow_le_pow_right h (Ideal.Quotient.eq.1 hy))

end WebsterWilliamson.QuotientStack
