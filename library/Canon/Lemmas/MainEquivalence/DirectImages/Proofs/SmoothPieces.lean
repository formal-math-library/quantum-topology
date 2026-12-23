import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LinePieces

/-!
# Open pieces of smooth proper schemes

Let a smooth proper scheme be covered by finitely many affine open neighbourhoods of a point.  Then
an open neighbourhood of the point is also an open part of a closed subscheme of a product of
projective lines that maps to the scheme.

Original citation: Hartshorne, Algebraic Geometry.
See more: Chow's lemma; Stacks Project, Tag 0200.

## Main results

* `AlgebraicGeometry.exists_linePiece_of_affineCover`
-/

universe u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of k)) → Prop)
  (hline : C (projectiveLine k).hom)
  (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of k)) (r : R ⟶ Spec (.of k)),
    C q → C r → C (pullback.fst q r ≫ q))

include hline hprod in
/-- **A smooth proper scheme that is covered by affine open neighbourhoods of a point has an open
piece around this point.** -/
theorem exists_linePiece_of_affineCover {T : Over (Spec (CommRingCat.of k))} [IsProper T.hom]
    [Smooth T.hom] {x : T.left} {ι : Type*} [Finite ι] {U : ι → T.left.Opens}
    (hU : ∀ j, IsAffineOpen (U j) ∧ x ∈ U j) (hU' : ⨆ j, U j = ⊤) :
    ∃ p : LinePiece C T, IsOpenImmersion p.incl ∧ x ∈ Set.range p.incl := by
  classical
  have := Fintype.ofFinite ι
  have : IsReduced T.left := isReduced_of_smooth T.hom
  let V : T.left.Opens := ⟨irreducibleComponent x,
    Scheme.isOpen_of_mem_irreducibleComponents_of_smooth T.hom
      (irreducibleComponent_mem_irreducibleComponents x)⟩
  have : IrreducibleSpace V :=
    isIrreducible_iff_irreducibleSpace.1 isIrreducible_irreducibleComponent
  have : IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced V.toScheme
  have : IsClosedImmersion V.ι := .of_isPreimmersion V.ι (V.range_ι ▸ isClosed_irreducibleComponent)
  let x' : V.toScheme := ⟨x, mem_irreducibleComponent⟩
  let z : V.toScheme ⟶ Spec (.of k) := V.ι ≫ T.hom
  have hV (j : ι) : IsAffineOpen (V.ι ⁻¹ᵁ U j) := (hU j).1.preimage V.ι
  have (j : ι) : IsAffine (V.ι ⁻¹ᵁ U j).toScheme := hV j
  obtain ⟨_, ⟨(U₀ : V.toScheme.Opens), hU₀, rfl⟩, hxU₀, hle⟩ :=
    V.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (show x' ∈ ⋂ j, ((V.ι ⁻¹ᵁ U j : V.toScheme.Opens) : Set V.toScheme) from
        Set.mem_iInter.2 fun j => (hU j).2)
      (isOpen_iInter_of_finite fun j => (V.ι ⁻¹ᵁ U j).isOpen)
  have hle (j : ι) : U₀ ≤ V.ι ⁻¹ᵁ U j := fun y hy => Set.mem_iInter.1 (hle hy) j
  choose P p g hCp hp hg hgs using fun j : ι =>
    exists_isImmersion_lineProduct C hline hprod ((V.ι ⁻¹ᵁ U j).ι ≫ z)
  have hne : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨j, -⟩ := Opens.mem_iSup.1 (hU'.ge (Set.mem_univ x) : x ∈ ⨆ j, U j)
    exact ⟨j, Finset.mem_univ j⟩
  obtain ⟨Q, t, hCt, ht, q, hqt, hlift⟩ := Chow.exists_target C hprod P p hCp Finset.univ hne
  obtain ⟨j, hjt, hjq⟩ := hlift U₀.toScheme (U₀.ι ≫ z) (fun j => V.toScheme.homOfLE (hle j) ≫ g j)
    fun j => by rw [Category.assoc, hgs, Scheme.homOfLE_ι_assoc]
  have : Nonempty U₀.toScheme := ⟨⟨x', hxU₀⟩⟩
  have : IsAffine U₀.toScheme := hU₀
  have : QuasiCompact (U₀.ι ≫ z) := inferInstance
  have : QuasiCompact U₀.ι := QuasiCompact.of_comp U₀.ι z
  obtain ⟨Z', π, h, hint, hπ, hcomp, himm, hiso, hclosed⟩ := Chow.exists_proper_isImmersion z t
    (fun j => V.ι ⁻¹ᵁ U j) (by rw [← Scheme.Hom.preimage_iSup, hU']; rfl) P p g hgs
    (fun j => q j (Finset.mem_univ j)) (fun j => hqt j _) U₀ hle j hjt (fun j => hjq j _)
  obtain ⟨l, hl⟩ := exists_isPullback_of_isIso_restrict π U₀ U₀.ι (by
    rintro _ ⟨y, rfl⟩
    exact y.2)
  have h₁ : IsPullback U₀.ι (𝟙 U₀.toScheme) V.ι (U₀.ι ≫ V.ι) := .of_vert_isIso_mono ⟨by simp⟩
  have h₂ := hl.paste_vert h₁
  rw [Category.comp_id] at h₂
  let a : Over.mk (h ≫ t) ⟶ T := Over.homMk (π ≫ V.ι) (by simpa using hcomp)
  have h₃ : IsOpenImmersion (U₀.ι ≫ V.ι) := inferInstance
  exact ⟨⟨Over.mk t, Over.mk (h ≫ t), Over.homMk h, a, U₀.toScheme, l, U₀.ι ≫ V.ι, hCt, ht,
    hclosed inferInstance, inferInstanceAs (IsProper (π ≫ V.ι)), inferInstance, h₂⟩, h₃,
    ⟨x', hxU₀⟩, rfl⟩

end AlgebraicGeometry

end
