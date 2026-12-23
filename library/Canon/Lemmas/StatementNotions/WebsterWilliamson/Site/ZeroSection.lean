import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineAcyclic

/-!
# Zero sections of affine bundles

Semi-invariant functions on the source of an affine bundle vanish on exactly one point over each
point of the target. So the closed substack where they vanish has the same functions as the target.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsZeroSection`: the functions vanish on exactly one point
  over each point.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsUniversal.bijective_quotient`: the functions on the closed
  substack are those on the target.
* `WebsterWilliamson.QuotientStack.isIso_homEquiv_locallyConstantPullback`: the locally constant
  functions on the target are the direct image of those on the closed substack.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

open PrimeSpectrum in
/-- Two closed subsets with the same functions are homeomorphic. -/
theorem isHomeomorph_of_surjective_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} (hg : Function.Surjective g) (hgf : Function.Surjective (g.comp f))
    {E : Set (PrimeSpectrum A)} {E' : Set (PrimeSpectrum B)}
    (hE : zeroLocus (RingHom.ker (g.comp f)) = E) (hE' : zeroLocus (RingHom.ker g) = E')
    {i : E' → E} (hi : ∀ P, (i P).1 = P.1.comap f) : IsHomeomorph i := by
  rw [← range_comap_of_surjective _ _ hgf] at hE
  rw [← range_comap_of_surjective _ _ hg] at hE'
  subst hE hE'
  let a := (isClosedEmbedding_comap_of_surjective _ _ hgf).isEmbedding.toHomeomorph
  let b := (isClosedEmbedding_comap_of_surjective _ _ hg).isEmbedding.toHomeomorph
  have : i = b.symm.trans a := funext fun P ↦ by
    obtain ⟨p, rfl⟩ := b.surjective P
    exact Subtype.ext ((hi _).trans congr((a $(b.symm_apply_apply p)).1).symm)
  exact this ▸ (b.symm.trans a).isHomeomorph

section

variable {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map S T}

/-- The functions in `Z` vanish on exactly one point over each point of the target. -/
def Map.IsZeroSection (φ : Map S T) (Z : Set (SemiInvariant S)) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (y : T.Points A),
    ∃! x : S.Points A, φ.onPoints x = y ∧ ∀ c ∈ Z, c.value x = 0

/-- The functions on the closed substack are those on the target. -/
theorem Map.IsUniversal.bijective_quotient {A B : Type} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] {y : T.Points A} {x : S.Points B}
    {h : T.Group B} (hx : φ.IsUniversal y x h)
    (hφ : ∀ (C : Type) [CommRing C] [Algebra k C], Function.Bijective (φ.onGroup C))
    {Z : Set (SemiInvariant S)} (hZ : φ.IsZeroSection Z) : Function.Bijective
      (algebraMap A (B ⧸ Ideal.span ((fun c ↦ SemiInvariant.value c x) '' Z))) := by
  let I := Ideal.span ((fun c ↦ SemiInvariant.value c x) '' Z)
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := hZ A y
  obtain ⟨⟨σ, g⟩, ⟨h₁, h₂, h₃⟩, -⟩ := hx.existsUnique (AlgHom.id k A) s 1
    (by rw [one_smul, hs, mapPoint_id])
  have hv {C : Type} [CommRing C] [Algebra k C] {u : S.Group C} {x₁ x₂ : S.Points C}
      (hu : u • x₁ = x₂) (h₁ : ∀ c ∈ Z, c.value x₁ = 0) : ∀ c ∈ Z, c.value x₂ = 0 := fun c hc ↦ by
    rw [← hu]
    exact ((c.associated_value_smul u x₁).eq_zero_iff).2 (h₁ c hc)
  have hσ : ∀ c ∈ Z, σ (c.value x) = 0 := fun c hc ↦ by
    rw [c.map_value]
    exact hv h₂ hs' c hc
  let π : B →ₐ[k] B ⧸ I := Ideal.Quotient.mkₐ k I
  let j : A →ₐ[k] B ⧸ I := IsScalarTower.toAlgHom k A (B ⧸ I)
  have hτ {τ : B →ₐ[k] B ⧸ I} (e : τ.comp (IsScalarTower.toAlgHom k A B) = j) :
      mapGroup τ h • φ.onPoints (mapPoint τ x) = mapPoint j y := by
    rw [φ.onPoints_mapPoint, ← mapPoint_smul, hx.smul_onPoints, ← mapPoint_comp, e]
  have e' : (j.comp σ).comp (IsScalarTower.toAlgHom k A B) = j := by
    rw [AlgHom.comp_assoc, h₁, AlgHom.comp_id]
  obtain ⟨u, hu⟩ := (hφ (B ⧸ I)).2 ((mapGroup (j.comp σ) h)⁻¹ * mapGroup π h)
  have hux : u • mapPoint π x = mapPoint (j.comp σ) x := by
    have hπ : ∀ c ∈ Z, c.value (mapPoint π x) = 0 := fun c hc ↦ by
      rw [← c.map_value]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨c, hc, rfl⟩)
    refine (hZ (B ⧸ I) _).unique ⟨rfl, hv rfl hπ⟩ ⟨?_, fun c hc ↦ ?_⟩
    · rw [φ.onPoints_smul, hu, mul_smul, hτ rfl, eq_inv_smul_iff, hτ e']
    · rw [← c.map_value, AlgHom.comp_apply, hσ c hc, map_zero]
  have key := (hx.existsUnique j (mapPoint π x) (mapGroup π h) (hτ rfl)).unique (y₁ := (π, 1))
    (y₂ := (j.comp σ, u)) ⟨rfl, one_smul _ _, by rw [map_one, mul_one]⟩
      ⟨e', hux, by rw [hu, mul_inv_cancel_left]⟩
  refine ⟨fun a a' ha ↦ ?_, fun b ↦ ?_⟩
  · have hI : I ≤ RingHom.ker σ := Ideal.span_le.2 (by rintro _ ⟨c, hc, rfl⟩; exact hσ c hc)
    have := hI (Ideal.Quotient.eq.1 ha)
    rw [← map_sub, RingHom.mem_ker] at this
    exact sub_eq_zero.1 (congr($h₁ (a - a')).symm.trans this)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨σ b, congr($key.1 b).symm⟩

end

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F}
  {adj : chartMap hφ ⊣ v} {Z : Set (SemiInvariant T)} {Z' : Set (SemiInvariant S)}
  {h : ∀ c ∈ Z, c.pullback φ ∈ Z'}

theorem isHomeomorph_locusMap {q : Chart T F} (hq : Function.Bijective (locusUnit adj h q)) :
    IsHomeomorph (Chart.locusMap Z (adj.counit.app q) ∘
      Set.inclusion (locus_subset_locus_chartMap hφ h (v.obj q))) := by
  let p := v.obj q
  let f : q.ring →+* p.ring := (adj.counit.app q).algHom.toRingHom
  let g : p.ring →+* p.locusRing Z' := Ideal.Quotient.mk _
  have hgf : g.comp f = (locusUnit adj h q).toRingHom.comp (Ideal.Quotient.mk _) := rfl
  refine isHomeomorph_of_surjective_comp (f := f) (g := g) Ideal.Quotient.mk_surjective ?_ ?_ ?_
    fun _ ↦ rfl
  · rw [hgf]
    exact hq.2.comp Ideal.Quotient.mk_surjective
  · have : RingHom.ker (g.comp f) = q.locusIdeal Z := Ideal.ext fun a ↦
      (map_eq_zero_iff (locusUnit adj h q) hq.1).trans Ideal.Quotient.eq_zero_iff_mem
    exact Set.ext fun P ↦
      (congrArg (· ≤ P.asIdeal) this).to_iff.trans (Chart.mem_locus_iff Z q).symm
  · have : RingHom.ker g = p.locusIdeal Z' := Ideal.mk_ker
    exact Set.ext fun P ↦
      (congrArg (· ≤ P.asIdeal) this).to_iff.trans (Chart.mem_locus_iff Z' p).symm

variable {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

/-- The locally constant functions on a closed substack of the target are the direct image of those
on a closed substack with the same functions. -/
theorem isIso_homEquiv_locallyConstantPullback (hl : ∀ q, (v.obj q).level = q.level)
    (hq : ∀ q, Function.Bijective (locusUnit adj h q)) :
    IsIso ((adjointSectionsAdjunction R adj).homEquiv _ _ (locallyConstantPullback hφ h M θ)) := by
  let α := (adjointSectionsAdjunction R adj).homEquiv _ _ (locallyConstantPullback hφ h M θ)
  have : IsIso ((sheafToPresheaf _ _).map α) := (NatTrans.isIso_iff_isIso_app _).2 fun q ↦ by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    let p := v.obj q.unop
    let f : (chartMap hφ).obj p ⟶ q.unop := adj.counit.app q.unop
    let i : p.locus Z' ≃ₜ q.unop.locus Z := (isHomeomorph_locusMap (hq q.unop)).homeomorph
    let β (s : LocallyConstant (q.unop.locus Z) (M.obj (.op q.unop.level))) :
      LocallyConstant (p.locus Z') (M.obj (.op p.level)) := α.hom.app q s
    have hβ (s) (P) : β s P = valueMap M θ f (s (i P)) := by
      have : α = (adjointSectionsAdjunction R adj).unit.app _ ≫
          (adjointSections R adj).map (locallyConstantPullback hφ h M θ) :=
        Adjunction.homEquiv_unit ..
      exact DFunLike.congr_fun (F := LocallyConstant (p.locus Z') (M.obj (.op p.level)))
        (ConcreteCategory.congr_hom congr(($this).hom.app q) s) P
    have : IsIso (homOfLE f.level_le) := ⟨homOfLE (hl q.unop).ge, rfl, rfl⟩
    have : IsIso (θ ^ f.power).hom := Iso.isIso_hom _
    have : IsIso ((θ ^ f.power).hom.app (.op p.level)) := inferInstance
    have : IsIso (valueMap M θ f) := IsIso.comp_isIso
    have hβ' : Function.Bijective β := by
      refine ⟨fun s s' h ↦ LocallyConstant.ext fun P ↦
        (ConcreteCategory.bijective_of_isIso (valueMap M θ f)).1 ?_, fun t ↦
          ⟨(t.comap ⟨i.symm, i.symm.continuous⟩).map (inv (valueMap M θ f)),
            LocallyConstant.ext fun P ↦ (hβ _ P).trans ?_⟩⟩
      · rw [← i.apply_symm_apply P, ← hβ, ← hβ, h]
      · exact (ConcreteCategory.congr_hom (IsIso.inv_hom_id (valueMap M θ f)) _).trans
          (congrArg t (i.symm_apply_apply P))
    exact hβ'
  exact isIso_of_reflects_iso α (sheafToPresheaf _ _)

/-- The functions on a zero section of an affine bundle over a chart are those on the chart. -/
theorem Map.IsAffineBundle.bijective_locusUnit {ι : Type} [Finite ι] (hφ : φ.IsAffineBundle ι)
    (hφ' : ∀ (C : Type) [CommRing C] [Algebra k C], Function.Bijective (φ.onGroup C))
    (hZ : φ.IsZeroSection Z') (h : ∀ c ∈ (∅ : Set (SemiInvariant T)), c.pullback φ ∈ Z')
    (q : Chart T F) : Function.Bijective (locusUnit (hφ.adjunction F) h q) := by
  have h₁ : q.locusIdeal ∅ = ⊥ := by rw [Chart.locusIdeal, Set.image_empty, Ideal.span_empty]
  have h₂ : Function.Bijective (Ideal.Quotient.mk (q.locusIdeal ∅)) :=
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 (Ideal.mk_ker.trans h₁), Ideal.Quotient.mk_surjective⟩
  rw [← Function.Bijective.of_comp_iff _ h₂, locusUnit, hφ.counit_adjunction]
  exact (hφ q.ring q.point).choose_spec.choose_spec.bijective_quotient hφ' hZ

end WebsterWilliamson.QuotientStack
