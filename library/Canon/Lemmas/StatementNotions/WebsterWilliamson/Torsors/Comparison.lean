import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.Site

/-!
# Sheaves on all smooth maps to a quotient stack

The site `WebsterWilliamson.QuotientStack.LisseEtale S F` has the smooth maps to the quotient stack
that lift to the space. Its sheaves are the sheaves on all smooth maps.

## Main definitions

* `WebsterWilliamson.QuotientStack.smoothTopology S F`: the étale topology on all smooth maps.

## Main results

* `WebsterWilliamson.QuotientStack.LisseEtale.isEquivalence_restriction`
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsSeparable k F]

attribute [local instance] Torsor.mulAction

open LisseEtale

/-- Two objects with trivial torsors over one object, one of them étale over it, have a common
object over them. -/
theorem LisseEtale.exists_pullback_toSmoothScheme {p q : LisseEtale S F} {r : SmoothScheme S F}
    (f : p.toSmoothScheme ⟶ r) (h : q.toSmoothScheme ⟶ r) (hh : SmoothScheme.IsEtale h)
    (P : PrimeSpectrum p.ring) (Q : PrimeSpectrum q.ring)
    (hPQ : P.comap f.algHom.toRingHom = Q.comap h.algHom.toRingHom) :
    ∃ (s : LisseEtale S F) (h' : s ⟶ p) (f' : s ⟶ q) (T : PrimeSpectrum s.ring),
      LisseEtale.IsEtale h' ∧ (trivialTorsor S F).map h' ≫ f = (trivialTorsor S F).map f' ≫ h ∧
        T.comap h'.algHom.toRingHom = P := by
  let α : r.ring →ₐ[k] p.ring := f.algHom
  let β : r.ring →ₐ[k] q.ring := h.algHom
  let : Algebra r.ring p.ring := α.toRingHom.toAlgebra
  let : Algebra r.ring q.ring := β.toRingHom.toAlgebra
  have : IsScalarTower k r.ring p.ring := .of_algebraMap_eq fun c ↦ (α.commutes c).symm
  have : IsScalarTower k r.ring q.ring := .of_algebraMap_eq fun c ↦ (β.commutes c).symm
  have : Algebra.Etale r.ring q.ring := hh
  obtain ⟨T, hT, -⟩ := exists_primeSpectrum_tensorProduct P Q hPQ
  let s := p.ofEtale (p.ring ⊗[r.ring] q.ring)
  let i : p.ring →ₐ[k] s.ring := IsScalarTower.toAlgHom k p.ring (p.ring ⊗[r.ring] q.ring)
  let j : q.ring →ₐ[k] s.ring :=
    (Algebra.TensorProduct.includeRight (R := r.ring) (A := p.ring) (B := q.ring)).restrictScalars k
  have e : i.comp α = j.comp β := AlgHom.ext fun c ↦
    Algebra.TensorProduct.tmul_one_eq_one_tmul (A := p.ring) (B := q.ring) c
  let σ : r.torsor.ring →ₐ[k] s.ring := i.comp (sectionOf f)
  let τ : r.torsor.ring →ₐ[k] s.ring := j.comp (sectionOf h)
  have hσ : σ.comp r.torsor.base = i.comp α :=
    (AlgHom.comp_assoc ..).trans (congrArg i.comp (sectionOf_comp_base f))
  have hτ : τ.comp r.torsor.base = j.comp β :=
    (AlgHom.comp_assoc ..).trans (congrArg j.comp (sectionOf_comp_base h))
  obtain ⟨g, hg, -⟩ := r.torsor.existsUnique_smul τ σ (hτ.trans (e.symm.trans hσ.symm))
  have h₁ : j.comp q.structureMap = s.structureMap := by
    have h₃ : α.comp r.structureMap = p.structureMap := f.comp_structureMap
    have h₄ : β.comp r.structureMap = q.structureMap := h.comp_structureMap
    rw [← h₄, ← AlgHom.comp_assoc, ← e, AlgHom.comp_assoc, h₃]
    rfl
  have h₂ : g • mapPoint j q.point = s.point := by
    rw [← mapPoint_sectionOf h, ← mapPoint_comp, ← r.torsor.mapPoint_smul]
    refine (congrArg (mapPoint · r.torsor.point) hg).trans ((mapPoint_comp ..).trans ?_)
    rw [mapPoint_sectionOf f]
    rfl
  let f' : s ⟶ q := .mk j h₁ g⁻¹ (inv_smul_eq_iff.2 h₂.symm)
  refine ⟨s, p.ofEtaleMap _, f', T, isEtale_ofEtaleMap _ _, ?_, hT⟩
  refine sectionOf_injective ((sectionOf_comp (sectionOf_map _) f).trans
    (Eq.trans ?_ (sectionOf_comp (sectionOf_map f') h).symm))
  refine Eq.trans ?_ (hg.symm.trans (congrArg (· • τ) (inv_inv g).symm))
  exact (congrArg (· • σ) inv_one).trans (one_smul _ _)

namespace SmoothScheme

variable {p q r : SmoothScheme S F}

/-- Étale morphisms have base changes, étale locally. -/
theorem IsEtale.exists_pullback {f : p ⟶ r} {h : q ⟶ r} (hh : IsEtale h)
    (P : PrimeSpectrum p.ring) (Q : PrimeSpectrum q.ring)
    (hPQ : P.comap f.algHom.toRingHom = Q.comap h.algHom.toRingHom) :
    ∃ (s : SmoothScheme S F) (h' : s ⟶ p) (f' : s ⟶ q) (T : PrimeSpectrum s.ring), IsEtale h' ∧
      h' ≫ f = f' ≫ h ∧ T.comap h'.algHom.toRingHom = P := by
  obtain ⟨p₀, a, ha, ha'⟩ := exists_etale_map p
  obtain ⟨q₀, b, hb, hb'⟩ := exists_etale_map q
  obtain ⟨P₀, rfl⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 ha').2 P
  obtain ⟨Q₀, rfl⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hb').2 Q
  obtain ⟨s, h', f', T, hh', e, hT⟩ := exists_pullback_toSmoothScheme (a ≫ f) (b ≫ h)
    (hb.comp hh) P₀ Q₀ hPQ
  refine ⟨s.toSmoothScheme, (trivialTorsor S F).map h' ≫ a, (trivialTorsor S F).map f' ≫ b, T,
    ((isEtale_map_iff h').2 hh').comp ha,
    (Category.assoc ..).trans (e.trans (Category.assoc ..).symm), ?_⟩
  rw [← hT, ← algHom_map h']
  rfl

end SmoothScheme

variable (S F) in
/-- The étale topology on the smooth maps to a quotient stack from affine schemes of finite type: a
sieve covers an object, if every point of the object lies in the image of an étale morphism of the
sieve. -/
def smoothTopology : GrothendieckTopology (SmoothScheme S F) where
  sieves p := {R | ∀ P : PrimeSpectrum p.ring, ∃ (q : SmoothScheme S F) (f : q ⟶ p), R f ∧
    SmoothScheme.IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom)}
  top_mem' p P := ⟨p, 𝟙 p, trivial, .id, P, rfl⟩
  pullback_stable' p q R f hR P := by
    obtain ⟨r, h, hR, hh, Q, hQ⟩ := hR (P.comap f.algHom.toRingHom)
    obtain ⟨s, h', f', T, hh', e, h₁⟩ := hh.exists_pullback P Q hQ.symm
    exact ⟨s, h', by rw [Sieve.pullback_apply, e]; exact R.downward_closed hR f', hh', T, h₁⟩
  transitive' p R hR R' hR' P := by
    obtain ⟨q, f, hf, hf', Q, rfl⟩ := hR P
    obtain ⟨s, g, hg, hg', T, rfl⟩ := hR' hf Q
    exact ⟨s, g ≫ f, hg, hg'.comp hf', T, rfl⟩

instance : (trivialTorsor S F).IsCoverDense (smoothTopology S F) where
  is_cover u P := by
    obtain ⟨p, f, hf, hf'⟩ := exists_etale_map u
    exact ⟨_, f, Presieve.in_coverByImage (trivialTorsor S F) (Y := p) f, hf,
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hf').2 P⟩

instance isDenseSubsite_trivialTorsor :
    (trivialTorsor S F).IsDenseSubsite (lisseEtaleTopology S F) (smoothTopology S F) where
  functorPushforward_mem_iff {p R} := by
    refine ⟨fun h P ↦ ?_, fun h P ↦ ?_⟩
    · obtain ⟨u, f, ⟨q, g, a, hg, e⟩, hf, Q, hQ⟩ := h P
      obtain ⟨q₀, b, hb, hb'⟩ := exists_etale_map u
      obtain ⟨Q₀, rfl⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hb').2 Q
      obtain ⟨c, hc⟩ := (trivialTorsor S F).map_surjective (X := q₀) (b ≫ a)
      have e' : (trivialTorsor S F).map (c ≫ g) = b ≫ f := by
        rw [Functor.map_comp, hc, e]
        exact Category.assoc ..
      refine ⟨q₀, c ≫ g, R.downward_closed hg c, ?_, Q₀, ?_⟩
      · rw [← isEtale_map_iff, e']
        exact hb.comp hf
      · rw [← hQ, ← algHom_map, e']
        rfl
    · obtain ⟨q, f, hf, hf', Q, rfl⟩ := h P
      exact ⟨_, (trivialTorsor S F).map f, Sieve.image_mem_functorPushforward _ _ hf,
        (isEtale_map_iff f).2 hf', Q, by rw [algHom_map]; rfl⟩

variable (S F) in
/-- **The maps that lift to the space are enough.** Restriction is an equivalence from the sheaves
on all smooth maps to a quotient stack to the sheaves on the maps that lift to the space. -/
theorem LisseEtale.isEquivalence_restriction (R : Type) [CommRing R] :
    ((trivialTorsor S F).sheafPushforwardContinuous (ModuleCat.{0} R) (lisseEtaleTopology S F)
      (smoothTopology S F)).IsEquivalence := by
  have (u : (SmoothScheme S F)ᵒᵖ) : Limits.HasLimitsOfShape
      (StructuredArrow u (trivialTorsor S F).op) (ModuleCat.{0} R) :=
    Limits.hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  infer_instance

end WebsterWilliamson.QuotientStack
