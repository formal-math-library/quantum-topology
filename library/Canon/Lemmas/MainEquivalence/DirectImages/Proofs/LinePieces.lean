import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ChowLines
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ClosedSubsetChart

/-!
# Pieces of proper schemes in products of projective lines

Every closed subset of a proper scheme over a field has a dense open part that is also an open part
of a closed subscheme of a product of projective lines, and this closed subscheme maps to the
scheme.  The products of lines enter through any class of schemes that contains the line and is
closed under products.

Original citation: Hartshorne, Algebraic Geometry.
See more: Chow's lemma; Stacks Project, Tag 0200.

## Main definitions and results

* `AlgebraicGeometry.LinePiece`
* `AlgebraicGeometry.exists_linePiece`
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of k)) → Prop)
  (T : Over (Spec (CommRingCat.of k)))

/-- A **piece** of a scheme: a closed subscheme of a proper member of a class maps properly to the
scheme, and over the immersed piece this map is an isomorphism. -/
structure LinePiece where
  /-- The member of the class. -/
  ambient : Over (Spec (CommRingCat.of k))
  /-- Its closed subscheme. -/
  closure : Over (Spec (CommRingCat.of k))
  /-- The inclusion of the closed subscheme. -/
  toAmbient : closure ⟶ ambient
  /-- The map to the scheme. -/
  toScheme : closure ⟶ T
  /-- The piece. -/
  piece : Scheme.{u}
  /-- Its place in the closed subscheme. -/
  lift : piece ⟶ closure.left
  /-- Its place in the scheme. -/
  incl : piece ⟶ T.left
  mem : C ambient.hom
  isProper_ambient : IsProper ambient.hom
  isClosedImmersion_toAmbient : IsClosedImmersion toAmbient.left
  isProper_toScheme : IsProper toScheme.left
  isImmersion_incl : IsImmersion incl
  isPullback : IsPullback lift (𝟙 piece) toScheme.left incl

namespace LinePiece

variable {C T} (p : LinePiece C T)

instance : IsProper p.ambient.hom := p.isProper_ambient

instance : IsClosedImmersion p.toAmbient.left := p.isClosedImmersion_toAmbient

instance : IsProper p.toScheme.left := p.isProper_toScheme

instance : IsImmersion p.incl := p.isImmersion_incl

end LinePiece

/-- A map that is an isomorphism over an open subset has sections over what maps there. -/
theorem exists_isPullback_of_isIso_restrict {X Y U : Scheme.{u}} (π : X ⟶ Y) (V : Y.Opens)
    [IsIso (π ∣_ V)] (i : U ⟶ Y) (hi : Set.range i ⊆ V) :
    ∃ j : U ⟶ X, IsPullback j (𝟙 U) π i := by
  let i' : U ⟶ V.toScheme := IsOpenImmersion.lift V.ι i (by rwa [Scheme.Opens.range_ι])
  have h₁ : IsPullback (i' ≫ inv (π ∣_ V)) (𝟙 U) (π ∣_ V) i' := .of_vert_isIso ⟨by simp⟩
  have h₂ := h₁.paste_horiz (isPullback_morphismRestrict π V).flip
  rw [IsOpenImmersion.lift_fac] at h₂
  exact ⟨_, h₂⟩

variable (hline : C (projectiveLine k).hom)
  (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of k)) (r : R ⟶ Spec (.of k)),
    C q → C r → C (pullback.fst q r ≫ q))

include hline hprod in
/-- **Every closed subset of a proper scheme has a dense open piece.** -/
theorem exists_linePiece {T : Over (Spec (CommRingCat.of k))} [IsProper T.hom] {Z : Set T.left}
    (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ (V : Set T.left) (p : LinePiece C T), IsOpen V ∧ (Z ∩ V).Nonempty ∧
      Set.range p.incl = Z ∩ V := by
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  -- an integral open part of the closed subset, and its closure
  let I := Scheme.IdealSheafData.vanishingIdeal (X := T.left) ⟨Z, hZ⟩
  have hrange : Set.range I.subschemeι = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : Nonempty I.subscheme := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨w, -⟩ := hrange.ge hz
    exact ⟨w⟩
  obtain ⟨O, hO⟩ := LanglandsTheory.exists_isOpen_isIntegral I.subscheme
  have := O.ι.isIntegral_image
  let z : O.ι.image ⟶ T.left := O.ι.imageι ≫ I.subschemeι
  obtain ⟨Q, t, Γ, π, h, V, hC, ht, hV, hΓ, hπ, hsurj, hiso, hcomp, -, -, hcl⟩ :=
    exists_chow_of_exists_isImmersion (z ≫ T.hom) C
      (fun _ _ y _ => exists_isImmersion_lineProduct C hline hprod y) hprod
  let U := O.ι.toImage ⁻¹ᵁ V
  have hU : (U : Set O.toScheme).Nonempty := by
    obtain ⟨v⟩ := hV
    exact O.ι.toImage.denseRange.exists_mem_open V.isOpen ⟨v.1, v.2⟩
  obtain ⟨j, hj⟩ := exists_isPullback_of_isIso_restrict π V (U.ι ≫ O.ι.toImage) (by
    rintro _ ⟨x, rfl⟩
    exact x.2)
  have h₂ : IsPullback (U.ι ≫ O.ι.toImage) (𝟙 U.toScheme) z (U.ι ≫ O.ι ≫ I.subschemeι) :=
    .of_vert_isIso_mono ⟨by simp [z]⟩
  have h₃ := hj.paste_vert h₂
  rw [Category.comp_id] at h₃
  obtain ⟨W, hW, hWU⟩ := I.subschemeι.isEmbedding.isInducing.isOpen_iff.1 (O.ι ''ᵁ U).isOpen
  have hi : Set.range (U.ι ≫ O.ι ≫ I.subschemeι) = Z ∩ W := by
    rw [← hrange, Set.inter_comm, ← Set.image_preimage_eq_inter_range, hWU]
    change Set.range (I.subschemeι ∘ O.ι ∘ U.ι) = I.subschemeι '' (O.ι '' U)
    rw [Set.range_comp, Set.range_comp, Scheme.Opens.range_ι]
  let a : Over.mk (h ≫ t) ⟶ T := Over.homMk (π ≫ z) (by simpa using hcomp)
  refine ⟨W, ⟨Over.mk t, Over.mk (h ≫ t), Over.homMk h, a, U.toScheme, j, U.ι ≫ O.ι ≫ I.subschemeι,
    hC, ht, hcl inferInstance, inferInstanceAs (IsProper (π ≫ z)), inferInstance, h₃⟩, hW, ?_, hi⟩
  rw [← hi]
  obtain ⟨x, hx⟩ := hU
  exact ⟨_, ⟨x, hx⟩, rfl⟩

end AlgebraicGeometry

end
