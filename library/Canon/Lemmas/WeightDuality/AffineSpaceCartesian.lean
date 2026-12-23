import Canon.Lemmas.WeightDuality.SectionInverseImage
import Canon.Lemmas.WeightDuality.SmoothCartesian
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# Sheaves that are compatible with inverse images from affine spaces

Let `K` be a sheaf on the lisse-étale site of an algebraic quotient stack, whose restrictions to the
small étale sites of the schemes over the stack are noetherian. If the restriction to every affine
space over such a scheme is isomorphic to the inverse image of the restriction to the scheme, by any
isomorphism, then `K` is compatible with all inverse images.

## Main results

* `WeightDuality.isCartesian_of_affineSpace`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry WebsterWilliamson QuotientStack EtaleDuality
open LisseEtale

noncomputable section

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p q : LisseEtale S F} {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- A map of functions that is compatible with the maps to `q` comes from a morphism over `q`. -/
theorem exists_hom_of_comp {r : LisseEtale S F} (π : r ⟶ q) (f : p ⟶ q) (φ : r.ring →ₐ[k] p.ring)
    (hφ : φ.comp π.algHom = f.algHom) : ∃ h : p ⟶ r, h.algHom = φ ∧ h ≫ π = f := by
  refine ⟨.mk φ ?_ ((mapGroup φ π.translation)⁻¹ * f.translation) ?_, rfl,
    Hom.ext hφ (mul_inv_cancel_left _ _)⟩
  · rw [← π.comp_structureMap, ← AlgHom.comp_assoc, hφ, f.comp_structureMap]
  · rw [mul_smul, f.translation_smul, ← hφ, mapPoint_comp, ← π.translation_smul, mapPoint_smul,
      inv_smul_smul]

/-- The kernel of the values of functions at a point. -/
abbrev valuePrime (z : p.ring →ₐ[k] F) : PrimeSpectrum p.ring :=
  (⊥ : PrimeSpectrum F).comap z.toRingHom

/-- Every point of an affine space over `q` lies on a section. -/
theorem exists_section_of_mvPolynomial {r : LisseEtale S F} {π : r ⟶ q} {d : ℕ}
    (e : MvPolynomial (Fin d) q.ring ≃+* r.ring)
    (he : e.toRingHom.comp MvPolynomial.C = π.algHom.toRingHom) {z : r.ring →ₐ[k] F}
    (hz : z.comp r.structureMap = AlgHom.id k F) :
    ∃ s : q ⟶ r, s ≫ π = 𝟙 q ∧ (z.comp π.algHom).comp s.algHom = z := by
  let σ : MvPolynomial (Fin d) q.ring →+* q.ring :=
    MvPolynomial.eval fun i ↦ q.structureMap (z (e (.X i)))
  have hσ (x : q.ring) : σ (e.symm (π.algHom x)) = x := by
    rw [show π.algHom x = e (.C x) from congr($he x).symm, e.symm_apply_apply]
    exact MvPolynomial.eval_C x
  obtain ⟨s, hs, hs'⟩ := exists_hom_of_comp π (𝟙 q) ⟨σ.comp e.symm.toRingHom, fun c ↦ by
    rw [← π.algHom.commutes]
    exact hσ _⟩ (AlgHom.ext hσ)
  have h : (z.toRingHom.comp π.algHom.toRingHom).comp σ = z.toRingHom.comp e.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · exact (congrArg (fun a ↦ z (π.algHom a)) (MvPolynomial.eval_C c)).trans congr(z ($he c)).symm
    · refine (congrArg (fun a ↦ z (π.algHom a)) (MvPolynomial.eval_X i)).trans ?_
      exact congr(z ($π.comp_structureMap _)).trans congr($hz _)
  refine ⟨s, hs', AlgHom.ext fun x ↦ ?_⟩
  rw [hs]
  exact congr($h (e.symm x)).trans (congrArg z (e.apply_symm_apply x))

variable (K) in
/-- Near a point of `p`, the sheaf on `p` is the inverse image of the sheaf on `q`. -/
def IsInverseImageAt (f : p ⟶ q) (T : PrimeSpectrum p.ring) : Prop :=
  (∀ t : K.obj.obj (op p), ∃ (p' q' : LisseEtale S F) (a : p' ⟶ p) (b : q' ⟶ q) (g : p' ⟶ q')
    (s : K.obj.obj (op q')), LisseEtale.IsEtale a ∧ LisseEtale.IsEtale b ∧
      T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ f = g ≫ b ∧
        K.obj.map a.op t = K.obj.map g.op s) ∧
  ∀ s : K.obj.obj (op q), Weil.VanishesAt K (K.obj.map f.op s) T →
    Weil.VanishesAt K s (T.comap f.algHom.toRingHom)

/-- The restriction to an étale scheme over an affine space is the inverse image near every point
with values in `F`. -/
theorem isInverseImageAt_value {r : LisseEtale S F} {h : p ⟶ r} (hh : LisseEtale.IsEtale h)
    {π : r ⟶ q} {d : ℕ} (e : MvPolynomial (Fin d) q.ring ≃+* r.ring)
    (he : e.toRingHom.comp MvPolynomial.C = π.algHom.toRingHom)
    [IsNoetherianObject ((lisseToSmall q R).obj K)]
    (i : (EtaleSheaf.pull R (schemeMap π)).obj ((lisseToSmall q R).obj K) ≅
      (lisseToSmall r R).obj K) {z : p.ring →ₐ[k] F}
    (hz : z.comp p.structureMap = AlgHom.id k F) :
    IsInverseImageAt K (h ≫ π) (valuePrime z) := by
  obtain ⟨s, hs, hs'⟩ := exists_section_of_mvPolynomial (z := z.comp h.algHom) e he
    (by rw [AlgHom.comp_assoc, h.comp_structureMap, hz])
  have hiso := isIso_lissePull_of_comp_eq_id hs i
  obtain ⟨q', c, b, T, hc, w, hT, hT'⟩ := hh.exists_pullback (f := s)
    ((valuePrime z).comap (h ≫ π).algHom.toRingHom) (valuePrime z)
    (congrArg (fun y : r.ring →ₐ[k] F ↦ (⊥ : PrimeSpectrum F).comap y.toRingHom) hs')
  have hb : b ≫ h ≫ π = c := by
    rw [← Category.assoc, ← w, Category.assoc, hs, Category.comp_id]
  refine ⟨fun t ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨p', a, j, ha, hp', -⟩ := hc.exists_isPullback (h ≫ π)
    let b' : q' ⟶ p' := hp'.lift b (𝟙 _) (by rw [hb, Category.id_comp])
    have hb₁ : b' ≫ a = b := hp'.lift_fst _ _ _
    have hb₂ : b' ≫ j = 𝟙 _ := hp'.lift_snd _ _ _
    let u := K.obj.map a.op t - K.obj.map j.op (K.obj.map b.op t)
    have hu : K.obj.map b'.op u = 0 := by
      rw [map_sub, map_comp_section, map_comp_section, hb₁, hb₂, op_id, K.obj.map_id, sub_eq_zero]
      rfl
    obtain ⟨p'', v, hv, ⟨T', hT''⟩, h₀⟩ := vanishesAt_of_isIso_lissePull hiso hc (ha.comp hh)
      (g := b') (by rw [← Category.assoc, hb₁, w]) (s := u) (T := T)
      ⟨q', 𝟙 q', .id, ⟨T, rfl⟩, by rw [hu, map_zero]⟩
    refine ⟨p'', q', v ≫ a, c, v ≫ j, K.obj.map b.op t, hv.comp ha, hc, ⟨T', ?_⟩, ?_, ?_⟩
    · refine (congrArg (PrimeSpectrum.comap a.algHom.toRingHom) hT'').trans ?_
      exact (congrArg (fun v : q' ⟶ p ↦ T.comap v.algHom.toRingHom) hb₁).trans hT'
    · rw [Category.assoc, Category.assoc, hp'.w]
    · rw [map_sub, sub_eq_zero, map_comp_section, map_comp_section] at h₀
      exact h₀
  · rw [← hT'] at hx
    have h₁ := Weil.vanishesAt_map b hx
    rw [map_comp_section, hb] at h₁
    exact hT ▸ Weil.vanishesAt_of_map hc h₁

/-- The sections on `p` are the inverse images of the sections on `q`, if they are near the points
with values in `F` of all étale schemes over `p`. -/
theorem isInverseImageOnSections_of_value [IsAlgClosed F] {f : p ⟶ q}
    (h : ∀ {p' : LisseEtale S F} (a : p' ⟶ p), LisseEtale.IsEtale a → ∀ z : p'.ring →ₐ[k] F,
      z.comp p'.structureMap = AlgHom.id k F → IsInverseImageAt K (a ≫ f) (valuePrime z)) :
    Weil.IsInverseImageOnSections K f := fun T ↦ by
  refine ⟨fun t ↦ ?_, fun s ⟨p', a, ha, ⟨T', hT'⟩, hs⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hT⟩ := p.exists_value T
    obtain ⟨p', q', a, b, g, s, ha, hb, hz', w, hs⟩ := (h (𝟙 p) .id z hz).1 t
    rw [Category.id_comp] at w
    exact ⟨p', q', a, b, g, s, ha, hb, ((PrimeSpectrum.le_iff_specializes _ _).1 hT).mem_open
      (Weil.isOpenMap_spectrumMap ha).isOpen_range hz', w, hs⟩
  · obtain ⟨z, hz, hT⟩ := p'.exists_value T'
    have h₁ := (h a ha z hz).2 s ⟨p', 𝟙 p', .id, ⟨valuePrime z, rfl⟩, by
      rw [← map_comp_section, hs, map_zero]⟩
    have h₂ := (((PrimeSpectrum.le_iff_specializes T' (valuePrime z)).1 hT).map
      (Weil.spectrumMap (a ≫ f)).continuous).mem_open (isOpen_setOf_vanishesAt s) h₁
    rw [← hT']
    exact h₂

variable (q) in
/-- There are affine spaces over the schemes over a stack. -/
theorem exists_affineSpace (d : ℕ) : ∃ (r : LisseEtale S F) (π : r ⟶ q)
    (e : MvPolynomial (Fin d) q.ring ≃+* r.ring),
      e.toRingHom.comp MvPolynomial.C = π.algHom.toRingHom := by
  let i : q.ring →ₐ[k] MvPolynomial (Fin d) q.ring := IsScalarTower.toAlgHom k q.ring _
  have hi : i.toRingHom.Smooth := RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩
  let r : LisseEtale S F := ⟨⟨.of k (MvPolynomial (Fin d) q.ring), i.comp q.structureMap,
    mapPoint i q.point⟩, .comp (RingHom.finiteType_algebraMap.2 inferInstance) q.finiteType,
      isSmooth_mapPoint q.isSmooth i hi⟩
  exact ⟨r, .mk (p := r) i rfl 1 (one_smul _ _), RingEquiv.refl _, rfl⟩

/-- A sheaf is compatible with inverse images, if its restrictions to small étale sites are
noetherian and the restriction to every affine space is isomorphic to the inverse image of the
restriction to the base. -/
theorem isCartesian_of_affineSpace [S.IsAlgebraic] [IsAlgClosure k F]
    (h₁ : ∀ p, IsNoetherianObject ((lisseToSmall p R).obj K))
    (h₂ : ∀ {p q : LisseEtale S F} (f : q ⟶ p) (d : ℕ)
      (e : MvPolynomial (Fin d) p.ring ≃+* q.ring),
        e.toRingHom.comp MvPolynomial.C = f.algHom.toRingHom →
          Nonempty ((EtaleSheaf.pull R (schemeMap f)).obj ((lisseToSmall p R).obj K) ≅
            (lisseToSmall q R).obj K)) : IsCartesian S F R K := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine isCartesian_of_smooth fun {p q} f hf T ↦ ?_
  let : Algebra q.ring p.ring := f.algHom.toRingHom.toAlgebra
  have : Algebra.Smooth q.ring p.ring := hf
  obtain ⟨c, hc, hc'⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth q.ring T.asIdeal
  obtain ⟨d, φ, hφ, hφ'⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (RingHom.isStandardSmooth_algebraMap.2 hc')
  have : Algebra.Etale p.ring (Localization.Away c) := .of_isLocalizationAway c
  let a := p.ofEtaleMap (Localization.Away c)
  obtain ⟨r, π, e, he⟩ := exists_affineSpace q d
  have hφ₁ (x : q.ring) : φ (e.symm (π.algHom x)) = (a ≫ f).algHom x := by
    rw [show π.algHom x = e (.C x) from congr($he x).symm, e.symm_apply_apply]
    exact congr($hφ x)
  obtain ⟨h, hh, hπ⟩ := exists_hom_of_comp π (a ≫ f) ⟨φ.comp e.symm.toRingHom, fun c ↦ by
    rw [← π.algHom.commutes, ← (a ≫ f).algHom.commutes]
    exact hφ₁ _⟩ (AlgHom.ext hφ₁)
  have hh' : LisseEtale.IsEtale h := by
    rw [LisseEtale.IsEtale, hh]
    exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.symm.bijective) hφ'
  obtain ⟨i⟩ := h₂ π d e he
  have := h₁ q
  have H : Weil.IsInverseImageOnSections K (a ≫ f) :=
    isInverseImageOnSections_of_value fun a' ha' z hz ↦ by
      rw [← hπ, ← Category.assoc]
      exact isInverseImageAt_value (ha'.comp hh') e he i hz
  obtain ⟨T', hT'⟩ : T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away c) c).symm ▸ hc
  have ha : LisseEtale.IsEtale a := p.isEtale_ofEtaleMap _
  refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨p', q', a', b, g, s, ha', hb, ⟨T'', hT''⟩, w, hs⟩ := (H T').1 (K.obj.map a.op t)
    refine ⟨p', q', a' ≫ a, b, g, s, ha'.comp ha, hb, ⟨T'', ?_⟩, (Category.assoc _ _ _).trans w,
      (map_comp_section a' a t).symm.trans hs⟩
    exact (congrArg (PrimeSpectrum.comap a.algHom.toRingHom) hT'').trans hT'
  · rw [← hT'] at hs ⊢
    exact (H T').2 s (map_comp_section a f s ▸ Weil.vanishesAt_map a hs)

end WeightDuality
