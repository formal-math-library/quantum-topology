import Canon.Lemmas.MainEquivalence.Push.HasUniversalPush
import Canon.Lemmas.MainEquivalence.Push.SectionData
import Canon.Lemmas.MainEquivalence.Push.UniversalBorelBundles

/-!
# Sections of a line with a universal push

Near each line of large degree there are a universal section and a free atlas of the bundles for a
Borel subgroup whose push along the section has a given type for the torus.  Let the type of these
bundles be pushed along the section by a second cocharacter, which exceeds the first one enough on
the positive roots.  Then the lines of the positive roots have large degrees, so there is a
universal bundle for the Borel subgroup with this type.

## Main results

* `MainEquivalence.exists_mapOver_of_push`: pushes by trivial contractions are natural.
* `MainEquivalence.exists_hom_of_pushes`: types that are pushed twice are natural in the line.
* `MainEquivalence.exists_forall_universalSectionData`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard HopfAlgebra
open HopfAlgebra.BorelTorus TensorProduct SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

section Pushes

variable {k : Type u} [CommRing k] {M : Over (Spec (CommRingCat.of k))} [GrpObj M]
  {c' c₁ : Contraction M}

/-- **Pushes by a trivial contraction** are natural, whatever the sections are. -/
theorem exists_mapOver_of_push (hc₁ : c₁.act = snd _ _) {Y Y' : Over (Spec (CommRingCat.of k))}
    {f : Y' ⟶ Y} {L : SchemeTorsor (lineUnits k) Y} {L' : SchemeTorsor (lineUnits k) Y'}
    {V T : SchemeTorsor M Y} {V' T' : SchemeTorsor M Y'} {s : SectionOfLine L}
    {s' : SectionOfLine L'} (h : PushMap c₁ s V (𝟙 _) T) (h' : PushMap c₁ s' V' (𝟙 _) T')
    (l : MapOver f L' L) (n : MapOver f V' V) : Nonempty (MapOver f T' T) := by
  let p := pushBaseChange h n l (s' := s.comap l.act_hom) rfl (Category.comp_id f)
  have e : pushCocycle c₁ (s.comap l.act_hom) V' = pushCocycle c₁ s' V' :=
    (pushCocycle_eq_centralMul hc₁ _ V').trans (pushCocycle_eq_centralMul hc₁ s' V').symm
  obtain ⟨m, -⟩ := h'.existsUnique_mapOver ⟨p.hom, p.hom_proj,
    p.act_hom.trans (congrArg (fun κ => lift (fst _ _ ≫ p.hom) κ ≫ T.act) e)⟩
  exact ⟨m⟩

variable {X : Over (Spec (CommRingCat.of k))} {V₀ : BunPoint X M}

/-- The push by `c₁` of the type whose push by `c'` is `V₀` is natural in the line. -/
theorem exists_hom_of_pushes (hc' : c'.act = snd _ _) (hc₁ : c₁.act = snd _ _)
    {v w : BunPoint X (lineUnits k)} (g : v ⟶ w) {f₁ : V₀.algebra ⟶ v.algebra}
    {f₂ : V₀.algebra ⟶ w.algebra} (hf : f₁ ≫ g.map = f₂) {s₁ t₁ : SectionOfLine v.torsor}
    {s₂ t₂ : SectionOfLine w.torsor}
    {V₁ T₁ : SchemeTorsor M (X ⊗ (algSpec (.of k)).obj (op v.algebra))}
    {V₂ T₂ : SchemeTorsor M (X ⊗ (algSpec (.of k)).obj (op w.algebra))}
    (h₁ : PushMap c' s₁ V₁ (X ◁ (algSpec (.of k)).map f₁.op) V₀.torsor)
    (h₂ : PushMap c' s₂ V₂ (X ◁ (algSpec (.of k)).map f₂.op) V₀.torsor)
    (τ₁ : PushMap c₁ t₁ V₁ (𝟙 _) T₁) (τ₂ : PushMap c₁ t₂ V₂ (𝟙 _) T₂) :
    ∃ m : (⟨v.algebra, T₁⟩ : BunPoint X M) ⟶ ⟨w.algebra, T₂⟩, m.map = g.map := by
  subst hf
  obtain ⟨n, -⟩ := exists_mapOver_of_pushMap hc' h₁ h₂ (whiskerLeft_algSpec_comp X f₁ g.map)
    g.torsor
  obtain ⟨m⟩ := exists_mapOver_of_push hc₁ τ₁ τ₂ g.torsor n
  exact ⟨⟨g.map, m⟩, rfl⟩

end Pushes

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Universal sections and free atlases** exist near each line of large degree, and the type has a
universal push by each cocharacter that exceeds the given one enough. -/
theorem exists_forall_universalSectionData (hH : IsReductive k H)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap r)) {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    (hcμ : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp
      P.torusRestriction)) (F : SchemeTorsor P.torusGroup X)
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
    (hψ₀ : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F)} (m : E ⟶ E'),
      m.right.map (ψ₀ E) = ψ₀ E') :
    ∃ N : ℕ, ∀ {ν : Λ →+ ℤ} (_ : ∀ α ∈ P.positiveRoots, μ α + N ≤ ν α)
      {c₁ : Contraction P.torusGroup} (_ : c₁.act = snd _ _)
      (_ : c₁.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν))
      {ℓ : BunPoint X (lineUnits k)}
      {T : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
      (q : ℓ ⟶ ⟨.of k k, T⟩) {d : ℕ}, 0 < d →
      (T.associatedBundle (FDComod.character k (1 : ℤ))).HasLineDegree
        (snd X ((algSpec (.of k)).obj (op (.of k k)))).left d → 2 * curveGenus X < d + 2 →
      ∃ f, q.map f ≠ 0 ∧ ∃ h n : ℕ, d + 1 = h + curveGenus X ∧
        (n : ℤ) ≤ μ P.twoRho * d + N ∧ ∀ {ℓ' : BunPoint X (lineUnits k)} (g : ℓ ⟶ ℓ'),
        IsUnit (g.map f) → ∃ (V : BunPoint X P.torusGroup) (t : TypePush c' V (constantType F))
          (m : ℓ' ⟶ ⟨V.algebra, t.line⟩) (x : Fin h → V.algebra)
          (z : (⟨V.algebra, t.line⟩ : BunPoint X (lineUnits k)) ⟶ ℓ')
          (s₀ : SectionOfLine ℓ'.torsor)
          (ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra)
          (b : BundlesOfType X (groupMap r) V) (y : Fin n → b.right.algebra),
          IsUniversalSection m t.sec ∧ IsSectionCoordinates m t.sec x ∧ m ≫ z = 𝟙 ℓ' ∧
            z.torsor.hom ≫ t.sec.toFun = (s₀.smul 0).toFun ∧
            (∀ {E E' : BundlesOfType X (groupMap r) V} (m : E ⟶ E'),
              m.right.map (ψ E) = ψ E') ∧ t.IsPullbackFunction c ψ ψ₀ ∧
            BunUnipotent.IsFreeExtension b.hom.map y ∧
            IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) b ∧
            t.HasUniversalPush (groupMap r) c₁ := by
  obtain ⟨N, hN⟩ := exists_forall_sectionData hH hr hc' hc hμ hcμ F hψ₀
  have hI (V : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) (χ : Λ) :
      (V.associatedBundle (FDComod.character k χ)).IsInvertible :=
    let ⟨i⟩ := nonempty_characterLine_iso V χ
    (inducedAlong (characterMap k χ) V).isInvertible_characterLine.of_iso i
  choose e he using fun χ => exists_hasFibreDegree (hI (constantType F).torsor χ)
  refine ⟨N + ∑ᶠ α ∈ P.positiveRoots, (2 * curveGenus X + (e α).natAbs),
    fun {ν} hν {c₁} hc₁ hcν {ℓ T} q {d} hd hdeg hdg => ?_⟩
  obtain ⟨f₁, hf₁, h, n, hh, hn, H₁⟩ := hN q hdeg hdg
  let b (A : CommAlgCat.{u} k) : (constantType F).algebra ⟶ A :=
    CommAlgCat.ofHom (Algebra.ofId k A)
  have hb {A B : CommAlgCat.{u} k} (f : (constantType F).algebra ⟶ A) (g : A ⟶ B) (f') :
      f ≫ g = f' := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  -- the types for the lines, and their pushes
  obtain ⟨s⟩ := nonempty_sectionOfLine ℓ
  obtain ⟨V, _, hV⟩ := exists_typePush hc' (b ℓ.algebra) ℓ.torsor
  obtain ⟨p, -⟩ := hV s
  obtain ⟨V₁, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c₁ s V)
  obtain ⟨s'⟩ := nonempty_sectionOfLine (⟨.of k k, T⟩ : BunPoint X (lineUnits k))
  obtain ⟨V', _, hV'⟩ := exists_typePush hc' (b (.of k k)) T
  obtain ⟨p', -⟩ := hV' s'
  obtain ⟨V₁', ⟨τ'⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c₁ s' V')
  obtain ⟨q₁, hq₁⟩ := exists_hom_of_pushes hc' hc₁ q (hb _ _ _) p p' τ τ'
  have hχ χ : HasFibreDegree (V₁'.associatedBundle (FDComod.character k χ))
      (e χ + (ν χ - μ χ) * d) := by
    have hd' := hasFibreDegree_of_hasLineDegree hdeg
    have h₀ := hasFibreDegree_of_pushMap hc' (hc.cocharacter_eq hr hcμ) p' (he χ) hd'
    let t : TypePush c₁ ⟨.of k k, V'⟩ ⟨.of k k, V₁'⟩ := ⟨T, s', 𝟙 _, { τ' with
      hom_proj := τ'.hom_proj.trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _).symm) }⟩
    obtain ⟨a, ha⟩ := exists_hasFibreDegree (hI V₁' χ)
    have h₁ := (hasFibreDegree_of_pushMap hc₁ hcν t.map ha hd').eq (hI V' χ)
      (IsLocalRing.closedPoint k) h₀
    rwa [show e χ + (ν χ - μ χ) * d = a by linear_combination -h₁]
  obtain ⟨f₂, hf₂, H₂⟩ := exists_forall_universalBundle_borel hH hr (V₁ := ⟨.of k k, V₁'⟩)
    Function.bijective_id q₁ hχ fun α hα => by
      have h₀ : 2 * curveGenus X + (e α).natAbs ≤
          ∑ᶠ α ∈ P.positiveRoots, (2 * curveGenus X + (e α).natAbs) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ P.finite_positiveRoots]
        exact Finset.single_le_sum (f := fun α => 2 * curveGenus X + (e α).natAbs)
          (fun _ _ => Nat.zero_le _) (P.finite_positiveRoots.mem_toFinset.2 hα)
      have h₁ := hν α hα
      have h₂ : ν α - μ α ≤ (ν α - μ α) * d := le_mul_of_one_le_right (by omega) (by omega)
      omega
  refine ⟨f₁ * f₂, ?_, h, n, hh, hn.trans (by gcongr; exact Nat.le_add_right _ _),
    fun {ℓ'} g hg => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (M₀ := k) hf₁ (hq₁ ▸ hf₂)
  · rw [map_mul] at hg
    obtain ⟨W, t, m, x, z, s₀, ψ, a, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
      H₁ g (isUnit_of_mul_isUnit_left hg)
    obtain ⟨W₁, ⟨σ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c₁ t.sec W.torsor)
    obtain ⟨m₁, hm₁⟩ := exists_hom_of_pushes hc' hc₁ (g ≫ m) (hb _ _ _) p t.map τ σ
    obtain ⟨E, hE, hE'⟩ := H₂ m₁ (by
      rw [hm₁]
      exact (isUnit_of_mul_isUnit_right hg).map m.map.hom)
    exact ⟨W, t, m, x, z, s₀, ψ, a, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, ⟨W.algebra, W₁⟩,
      ⟨t.line, t.sec, 𝟙 _, { σ with
        hom_proj := σ.hom_proj.trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _).symm) }⟩,
      ⟨𝟙 _, .idMap t.line (whiskerLeft_algSpec_id X _), Category.id_comp _⟩, E, inferInstance, rfl,
      hE, hE'⟩

end MainEquivalence

end
