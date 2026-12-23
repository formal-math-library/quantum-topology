import Canon.StatementNotions.WebsterWilliamson.LisseEtale
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.InducedTopology

/-!
# The lisse-étale topology and the étale topology of schemes

The coverings of the lisse-étale site of a quotient stack are those of the étale topology of
schemes, and the étale sheaves on schemes restrict to sheaves.

## Main results

* `WebsterWilliamson.QuotientStack.LisseEtale.IsEtale.exists_isPullback`: étale morphisms of the
  site have base changes, and these are the base changes of schemes.
* `WebsterWilliamson.QuotientStack.LisseEtale.mem_lisseEtaleTopology_iff`: a sieve is a covering if
  and only if its image generates a covering of schemes.
-/

open AlgebraicGeometry CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

variable (S F) in
/-- The functions on the schemes over a quotient stack. -/
def functions : (LisseEtale S F)ᵒᵖ ⥤ CommRingCat.{0} where
  obj p := .of p.unop.ring
  map f := CommRingCat.ofHom f.unop.algHom.toRingHom

variable (S F) in
/-- The schemes over a quotient stack as schemes. -/
def scheme : LisseEtale S F ⥤ Scheme.{0} := (functions S F).rightOp ⋙ Scheme.Spec

variable {p q r : LisseEtale S F}

/-- Étale morphisms have base changes, and these are base changes of schemes. -/
theorem IsEtale.exists_isPullback (f : p ⟶ r) {h : q ⟶ r} (hh : IsEtale h) :
    ∃ (s : LisseEtale S F) (h' : s ⟶ p) (f' : s ⟶ q), IsEtale h' ∧ IsPullback h' f' f h ∧
      IsPullback ((scheme S F).map h') ((scheme S F).map f') ((scheme S F).map f)
        ((scheme S F).map h) := by
  let : Algebra r.ring p.ring := f.algHom.toRingHom.toAlgebra
  let : Algebra r.ring q.ring := h.algHom.toRingHom.toAlgebra
  have : IsScalarTower k r.ring p.ring := .of_algebraMap_eq fun c ↦ (f.algHom.commutes c).symm
  have : Algebra.Etale r.ring q.ring := hh
  let s := p.ofEtale (p.ring ⊗[r.ring] q.ring)
  let i : p.ring →ₐ[k] s.ring := IsScalarTower.toAlgHom k p.ring (p.ring ⊗[r.ring] q.ring)
  have e (c : r.ring) : (Algebra.TensorProduct.includeRight (R := r.ring) (A := p.ring)).toRingHom
      (h.algHom c) = i (f.algHom c) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm
  let j : q.ring →ₐ[k] s.ring :=
    ⟨(Algebra.TensorProduct.includeRight (R := r.ring)).toRingHom, fun c ↦ by
      rw [← h.algHom.commutes, ← i.commutes, ← f.algHom.commutes]
      exact e _⟩
  have e' : j.comp h.algHom = i.comp f.algHom := AlgHom.ext e
  let h' : s ⟶ p := p.ofEtaleMap _
  let f' : s ⟶ q := .mk j (by
    rw [← h.comp_structureMap, ← AlgHom.comp_assoc, e', AlgHom.comp_assoc, f.comp_structureMap]
    rfl) ((mapGroup j h.translation)⁻¹ * mapGroup i f.translation) (by
    change _ • mapPoint i p.point = _
    rw [mul_smul, ← mapPoint_smul, f.translation_smul, ← mapPoint_comp, ← e', mapPoint_comp,
      ← h.translation_smul, mapPoint_smul, inv_smul_smul])
  let P := CommRingCat.isPushout_tensorProduct r.ring p.ring q.ring
  refine ⟨s, h', f', isEtale_ofEtaleMap _ _, .mk' ?_ (fun t φ φ' h₁ h₂ ↦ ?_)
    (fun t a b hab ↦ ?_), (P.op.map Scheme.Spec).flip⟩
  · exact Hom.ext e'.symm ((mul_one _).trans (mul_inv_cancel_left _ _).symm)
  · have h₃ : (functions S F).map φ.op = (functions S F).map φ'.op :=
      P.hom_ext congr((functions S F).map ($h₁).op) congr((functions S F).map ($h₂).op)
    have h₄ (ψ : t ⟶ s) : (ψ ≫ h').translation = ψ.translation :=
      (congrArg (· * ψ.translation) (map_one (mapGroup ψ.algHom))).trans (one_mul _)
    exact Hom.ext (AlgHom.ext fun x ↦ congr(($h₃).hom x))
      ((h₄ φ).symm.trans (congr(($h₁).translation).trans (h₄ φ')))
  · let c := P.desc ((functions S F).map a.op) ((functions S F).map b.op)
      congr((functions S F).map ($hab).op)
    have h₁ (x : p.ring) : c.hom (i x) = a.algHom x :=
      congr(($(P.inl_desc ((functions S F).map a.op) ((functions S F).map b.op) _)).hom x)
    have h₂ (x : q.ring) : c.hom (j x) = b.algHom x :=
      congr(($(P.inr_desc ((functions S F).map a.op) ((functions S F).map b.op) _)).hom x)
    let c' : s.ring →ₐ[k] t.ring := ⟨c.hom, fun x ↦
      (congrArg c.hom (i.commutes x).symm).trans ((h₁ _).trans (a.algHom.commutes x))⟩
    have h₃ : c'.comp i = a.algHom := AlgHom.ext h₁
    have h₄ : c'.comp j = b.algHom := AlgHom.ext h₂
    let l : t ⟶ s := .mk c' ((congrArg (AlgHom.comp · p.structureMap) h₃).trans a.comp_structureMap)
      a.translation (by
        rw [a.translation_smul, ← h₃]
        exact mapPoint_comp c' i p.point)
    refine ⟨l, Hom.ext h₃ ((congrArg (· * a.translation) (map_one (mapGroup c'))).trans
      (one_mul _)), Hom.ext h₄ ?_⟩
    have h₅ : mapGroup a.algHom f.translation * a.translation =
        mapGroup b.algHom h.translation * b.translation := congr(($hab).translation)
    change mapGroup c' (_ * _) * a.translation = _
    rw [map_mul, map_inv, ← mapGroup_comp, ← mapGroup_comp, h₃, h₄, mul_assoc, h₅,
      inv_mul_cancel_left]

theorem isEtale_iff (f : p ⟶ q) : IsEtale f ↔ Etale ((scheme S F).map f) :=
  (HasRingHomProperty.Spec_iff (φ := (functions S F).map f.op)).symm

theorem IsEtale.preservesLimit (f : p ⟶ r) {h : q ⟶ r} (hh : IsEtale h) :
    Limits.PreservesLimit (Limits.cospan f h) (scheme S F) := by
  obtain ⟨s, h', f', -, H, H'⟩ := hh.exists_isPullback f
  exact Limits.preservesLimit_of_preserves_limit_cone H.isLimit
    ((Limits.isLimitMapConePullbackConeEquiv (scheme S F) H.w).symm H'.isLimit)

variable (S F) in
/-- The families of étale morphisms that cover a scheme over a quotient stack. -/
def etalePrecoverage : Precoverage (LisseEtale S F) := Scheme.etalePrecoverage.comap (scheme S F)

theorem isEtale_of_mem {R : Presieve p} (hR : R ∈ etalePrecoverage S F p) {f : q ⟶ p} (hf : R f) :
    IsEtale f :=
  (isEtale_iff f).2 (hR.2 (R.map_map hf))

instance : (etalePrecoverage S F).HasPullbacks where
  hasPullbacks_of_mem f hR := ⟨fun hg ↦ by
    obtain ⟨s, h', f', -, H, -⟩ := (isEtale_of_mem hR hg).exists_isPullback f
    exact H.flip.hasPullback⟩

theorem isStableUnderBaseChange_precoverage (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] : (Scheme.precoverage P).IsStableUnderBaseChange :=
  inferInstance

instance : Scheme.etalePrecoverage.{0}.IsStableUnderBaseChange :=
  @isStableUnderBaseChange_precoverage _ Etale.etale_isStableUnderBaseChange

instance : (etalePrecoverage S F).IsStableUnderBaseChange where
  mem_coverings_of_isPullback f hf q g P p₁ p₂ h := by
    have H (i) := (isEtale_of_mem hf (.mk i)).preservesLimit g
    change Presieve.map _ _ ∈ Scheme.etalePrecoverage _ at hf ⊢
    rw [Presieve.map_ofArrows] at hf ⊢
    exact Precoverage.mem_coverings_of_isPullback _ hf _ _ _ fun i ↦ (h i).map (scheme S F)

instance : (etalePrecoverage S F).PullbacksPreservedBy (scheme S F) where
  preservesPairwisePullbacks_of_mem _ _ hR :=
    ⟨fun _ _ f _ _ hg ↦ (isEtale_of_mem hR hg).preservesLimit f⟩

theorem lisseEtaleTopology_le : lisseEtaleTopology S F ≤ (etalePrecoverage S F).toGrothendieck := by
  intro p R hR
  let R' : Presieve p := fun q f ↦ R f ∧ IsEtale f
  have h : R' ∈ etalePrecoverage S F p := by
    refine ⟨fun P ↦ ?_, ?_⟩
    · obtain ⟨q, f, hf, hf', Q, hQ⟩ := hR P
      exact ⟨_, _, Presieve.map_map ⟨hf, hf'⟩, Q, hQ⟩
    · rintro _ _ ⟨hf⟩
      exact (isEtale_iff _).1 hf.2
  exact GrothendieckTopology.superset_covering _ ((Sieve.generate_le_iff _ _).2 fun _ _ h ↦ h.1)
    (Precoverage.generate_mem_toGrothendieck h)

/-- The étale sheaves on schemes restrict to sheaves on the lisse-étale site. -/
instance : (scheme S F).IsContinuous (lisseEtaleTopology S F) Scheme.etaleTopology :=
  Functor.le_inducedTopology_iff.1 (lisseEtaleTopology_le.trans
    (Functor.le_inducedTopology_iff.2 (Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
      (scheme S F) (etalePrecoverage S F) Scheme.etalePrecoverage le_rfl)))

/-- An étale map of schemes that factors over a morphism of the site lies in the site. -/
theorem exists_isEtale {p q : LisseEtale S F} (g : q ⟶ p) {U : Scheme.{0}}
    (a : U ⟶ (scheme S F).obj q) [h : Etale (a ≫ (scheme S F).map g)] (y : U) :
    ∃ (s : LisseEtale S F) (f : s ⟶ q), IsEtale (f ≫ g) ∧
      a y ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  obtain ⟨z, hz⟩ := hV.range_fromSpec.ge hyV
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (hV.fromSpec ≫ a)
  have e : Spec.map ((functions S F).map g.op ≫ ψ) = hV.fromSpec ≫ a ≫ (scheme S F).map g :=
    (Spec.map_comp _ _).trans ((congrArg (· ≫ (scheme S F).map g) hψ).trans (Category.assoc _ _ _))
  have h₁ : (ψ.hom.comp g.algHom.toRingHom).Etale := by
    refine HasRingHomProperty.Spec_iff.1 (?_ : Etale (Spec.map ((functions S F).map g.op ≫ ψ)))
    rw [e]
    exact Etale.etale_comp hV.fromSpec (a ≫ (scheme S F).map g)
  let B := Γ(U, V)
  let := (ψ.hom.comp g.algHom.toRingHom).toAlgebra
  let : Algebra k B := Algebra.compHom B (algebraMap k p.ring)
  have : IsScalarTower k p.ring B := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale p.ring B := h₁
  let ψ' : q.ring →ₐ[k] (p.ofEtale B).ring :=
    ⟨ψ.hom, fun c ↦ congrArg ψ.hom (g.algHom.commutes c).symm⟩
  refine ⟨p.ofEtale B, .mk ψ' ?_ (mapGroup ψ' g.translation)⁻¹ ?_, h₁, z, ?_⟩
  · rw [← g.comp_structureMap]
    rfl
  · rw [inv_smul_eq_iff, ← mapPoint_smul, g.translation_smul, ← mapPoint_comp]
    rfl
  · rw [← hz]
    exact congr($hψ z)

theorem mem_lisseEtaleTopology_iff {p : LisseEtale S F} (R : Sieve p) :
    R ∈ lisseEtaleTopology S F p ↔
      R.functorPushforward (scheme S F) ∈ Scheme.etaleTopology ((scheme S F).obj p) := by
  refine Iff.trans ⟨fun h ↦ ?_, fun ⟨𝒰, h𝒰⟩ P ↦ ?_⟩ Scheme.mem_grothendieckTopology_iff.symm
  · choose q f hf hf' Q hQ using h
    let 𝒰 : Scheme.Cover (Scheme.precoverage @Etale) ((scheme S F).obj p) :=
      .mkOfCovers (PrimeSpectrum p.ring) (fun P ↦ (scheme S F).obj (q P))
        (fun P ↦ (scheme S F).map (f P)) (fun P ↦ ⟨P, Q P, hQ P⟩)
        fun P ↦ HasRingHomProperty.Spec_iff.2 (hf' P)
    refine ⟨𝒰, ?_⟩
    rintro _ _ ⟨P⟩
    exact ⟨_, f P, 𝟙 _, hf P, (Category.id_comp _).symm⟩
  · obtain ⟨h₁, h₂⟩ := (Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀
    obtain ⟨i, y, rfl⟩ := h₁ P
    obtain ⟨q, g, a, hg, e⟩ := h𝒰 _ _ ⟨i⟩
    have := h₂ i
    rw [e] at this ⊢
    obtain ⟨s, f, hf, z, hz⟩ := exists_isEtale g a y
    refine ⟨s, f ≫ g, R.downward_closed hg f, hf, z, ?_⟩
    exact congrArg (PrimeSpectrum.comap g.algHom.toRingHom) hz

end WebsterWilliamson.QuotientStack.LisseEtale
