import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints
import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient

/-!
# Finitely many schemes over an algebraic quotient stack

The affine open parts of a variety are smooth over its quotient by an affine algebraic group. So
every smooth scheme over the quotient is étale locally a scheme over one of finitely many.

## Main result

* `Supplements.WebsterWilliamson.exists_finite_schemes`
-/

open AlgebraicGeometry CategoryTheory Opposite TensorProduct WebsterWilliamson QuotientStack

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k]

section

variable {X : Over (Spec (.of k))} {A B : CommAlgCat.{0} k} {j : (algSpec (.of k)).obj (op A) ⟶ X}

/-- A map from an affine scheme to a scheme with values in an affine open part. -/
theorem exists_map_comp_eq [IsOpenImmersion j.left] {y : (algSpec (.of k)).obj (op B) ⟶ X}
    (h : Set.range y.left ⊆ Set.range j.left) :
    ∃ f : A ⟶ B, (algSpec (.of k)).map f.op ≫ j = y := by
  let g : (algSpec (.of k)).obj (op B) ⟶ (algSpec (.of k)).obj (op A) :=
    Over.homMk (IsOpenImmersion.lift j.left y.left h) (by
      rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w])
  refine ⟨((algSpec.fullyFaithful (R := .of k)).preimage g).unop, ?_⟩
  rw [Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage]
  exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

theorem eq_of_map_comp_eq [IsOpenImmersion j.left] {f g : A ⟶ B}
    (h : (algSpec (.of k)).map f.op ≫ j = (algSpec (.of k)).map g.op ≫ j) : f = g := by
  refine Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := .of k)).map_injective
    (Over.OverMorphism.ext ((cancel_mono j.left).1 congr(($h).left))))

end

variable {S : QuotientStack k}

/-- The points of an affine algebraic group with values in the quotient by an ideal with square zero
have lifts. -/
theorem surjective_mapGroup [S.IsAlgebraic] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
    (hI : I ^ 2 = ⊥) : Function.Surjective (mapGroup (S := S) (Ideal.Quotient.mkₐ k I)) := by
  obtain ⟨G, hG, hG', ⟨e⟩⟩ := IsAlgebraic.exists_group (S := S)
  obtain ⟨⟨H⟩, ⟨i⟩⟩ := essImage_algSpec.2 hG
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  have h : Smooth ((algSpec (.of k)).obj (op H)).hom := by
    rw [← Over.w i.hom]
    exact smooth_comp i.hom.left G.hom
  have : Algebra.Smooth k H := RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h)
  intro g
  obtain ⟨f, hf⟩ := exists_map_comp_eq (j := i.hom) (y := e.hom.app (.of k (B ⧸ I)) g)
    (fun x _ ↦ i.hom.left.surjective x)
  obtain ⟨f', hf'⟩ := Algebra.FormallySmooth.comp_surjective k H I hI f.hom
  refine ⟨e.inv.app (.of k B) ((algSpec (.of k)).map (CommAlgCat.ofHom f').op ≫ i.hom), ?_⟩
  refine (congr($(e.inv.naturality (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))) _)).symm.trans ?_
  refine (congrArg (e.inv.app (.of k (B ⧸ I))) ?_).trans
    congr($(e.hom_inv_id_app (.of k (B ⧸ I))) g)
  refine Eq.trans ?_ hf
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.hom) ?_)
  refine ((algSpec (.of k)).map_comp _ _).symm.trans (congrArg (algSpec (.of k)).map ?_)
  exact congrArg Quiver.Hom.op (CommAlgCat.hom_ext hf')

section

variable {X : Over (Spec (.of k))} (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)
  {A : CommAlgCat.{0} k}

/-- The maps from an affine scheme to the space of a quotient stack, as points. -/
def schemePoint : ((algSpec (.of k)).obj (op A) ⟶ X) ≃ S.Points A := (e.app A).toEquiv.symm

theorem mapPoint_schemePoint {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (j : (algSpec (.of k)).obj (op A) ⟶ X) : mapPoint f (schemePoint e j) =
      schemePoint e (A := .of k B) ((algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ j) :=
  congr($(e.inv.naturality (CommAlgCat.ofHom f)) j).symm

/-- An affine open part of the space of an algebraic quotient stack is smooth over the stack. -/
theorem isSmooth_schemePoint [S.IsAlgebraic] (j : (algSpec (.of k)).obj (op A) ⟶ X)
    [IsOpenImmersion j.left] : IsSmooth (schemePoint e j) := by
  intro B _ _ I hI y f g h
  obtain ⟨g, rfl⟩ := surjective_mapGroup hI g
  obtain ⟨z, hz⟩ := (schemePoint e (A := .of k B)).surjective (g⁻¹ • y : S.Points B)
  let π := Ideal.Quotient.mkₐ k I
  have h₁ : (algSpec (.of k)).map (CommAlgCat.ofHom π).op ≫ z =
      (algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ j := by
    have e₁ := mapPoint_schemePoint e (A := .of k B) π z
    have e₂ := mapPoint_schemePoint e f j
    have e₃ : mapPoint π (schemePoint e z) = mapPoint f (schemePoint e j) := by
      rw [hz, mapPoint_smul, ← h, map_inv, inv_smul_smul]
    exact (schemePoint e).injective (e₁.symm.trans (e₃.trans e₂))
  have h₂ : Function.Surjective ((algSpec (.of k)).map (CommAlgCat.ofHom π).op).left := by
    have : I ≤ nilradical B := fun a ha ↦
      ⟨2, Ideal.mem_bot.1 (Eq.subst (motive := (a ^ 2 ∈ ·)) hI (Ideal.pow_mem_pow ha 2))⟩
    exact (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical this).2
  have h₃ : Set.range z.left ⊆ Set.range j.left := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨p, rfl⟩ := h₂ p
    exact ⟨_, congr(($h₁.symm).left p)⟩
  obtain ⟨f', rfl⟩ := exists_map_comp_eq h₃
  have h₄ : f' ≫ CommAlgCat.ofHom π = CommAlgCat.ofHom f := eq_of_map_comp_eq (by
    rw [op_comp, Functor.map_comp, Category.assoc, h₁])
  exact ⟨f'.hom, g, congrArg (·.hom) h₄, rfl,
    (congrArg (g • ·) ((mapPoint_schemePoint e f'.hom j).trans hz)).trans (smul_inv_smul g y)⟩

end

/-- The maps to the scheme of a smooth point. -/
theorem nonempty_hom_scheme [Fintype k] {F : Type} [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {x : S.Points A} (hx : IsSmooth x) {q : LisseEtale S F} {f : A →ₐ[k] q.ring}
    (hf : mapPoint f x = q.point) : Nonempty (q ⟶ hx.scheme F) := by
  let g : F ⊗[k] A →ₐ[k] q.ring := Algebra.TensorProduct.productMap q.structureMap f
  have hg : g.comp Algebra.TensorProduct.includeRight = f := by simp [g]
  exact ⟨.mk (q := hx.scheme F) g (Algebra.TensorProduct.productMap_left ..) 1
    ((one_smul _ _).trans (hf.symm.trans ((congrArg (mapPoint · x) hg.symm).trans
      (mapPoint_comp ..))))⟩

variable (S) in
/-- Every scheme over an algebraic quotient stack is étale locally a scheme over one of finitely
many. -/
theorem exists_finite_schemes [S.IsAlgebraic] [Fintype k] (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] : ∃ (ι : Type) (_ : Finite ι) (p : ι → LisseEtale S F),
      ∀ (q : LisseEtale S F) (P : PrimeSpectrum q.ring),
        ∃ (q' : LisseEtale S F) (f : q' ⟶ q) (i : ι) (_ : q' ⟶ p i),
          LisseEtale.IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) := by
  obtain ⟨X, hX, _, -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  have : CompactSpace (Spec (.of k)) := inferInstance
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let 𝒰 := X.left.affineCover.finiteSubcover
  let U (i : 𝒰.I₀) : Over (Spec (.of k)) := Over.mk (𝒰.f i ≫ X.hom)
  have h (i : 𝒰.I₀) : ∃ (A : CommAlgCat.{0} k) (_ : Algebra.FiniteType k A)
      (j : (algSpec (.of k)).obj (op A) ⟶ X), IsOpenImmersion j.left ∧
        Set.range (𝒰.f i) ⊆ Set.range j.left := by
    obtain ⟨⟨A⟩, ⟨a⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X i)) :
      IsAffine (U i).left)
    have : IsIso a.hom.left := inferInstanceAs (IsIso ((Over.forget _).map a.hom))
    have h : LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom := by
      rw [← Over.w a.hom]
      exact inferInstanceAs (LocallyOfFiniteType (a.hom.left ≫ 𝒰.f i ≫ X.hom))
    let u : U i ⟶ X := Over.homMk (𝒰.f i)
    refine ⟨A, RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h), a.hom ≫ u,
      inferInstanceAs (IsOpenImmersion (a.hom.left ≫ 𝒰.f i)), ?_⟩
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := a.hom.left.surjective u
    exact ⟨v, rfl⟩
  choose A hA j hj hj' using h
  refine ⟨𝒰.I₀, inferInstance, fun i ↦ (isSmooth_schemePoint e (j i)).scheme F, fun q P ↦ ?_⟩
  obtain ⟨y, hy⟩ := (schemePoint e (A := .of k q.ring)).surjective q.point
  obtain ⟨i, hi⟩ : ∃ i, y.left P ∈ Set.range (j i).left := ⟨_, hj' _ (𝒰.covers _)⟩
  obtain ⟨_, ⟨b, rfl⟩, hb, hb'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := P)
      (u := y.left ⁻¹' Set.range (j i).left) hi
        ((j i).left.isOpenEmbedding.isOpen_range.preimage y.left.continuous)
  have : Algebra.Etale q.ring (Localization.Away b) := .of_isLocalizationAway b
  let l := IsScalarTower.toAlgHom k q.ring (Localization.Away b)
  have hl := PrimeSpectrum.localization_away_comap_range (Localization.Away b) b
  obtain ⟨g, hg⟩ := exists_map_comp_eq (A := A i) (B := .of k (Localization.Away b)) (j := j i)
    (y := (algSpec (.of k)).map (CommAlgCat.ofHom l).op ≫ y) (by
      rintro _ ⟨z, rfl⟩
      exact hb' (hl.le ⟨z, rfl⟩))
  have h₁ : mapPoint g.hom (schemePoint e (j i)) = (q.ofEtale (Localization.Away b)).point :=
    (mapPoint_schemePoint e g.hom (j i)).trans ((congrArg (schemePoint e) hg).trans
      ((mapPoint_schemePoint e (A := .of k q.ring) l y).symm.trans (congrArg (mapPoint l) hy)))
  obtain ⟨h⟩ := nonempty_hom_scheme (F := F) (q := q.ofEtale (Localization.Away b)) (f := g.hom)
    (isSmooth_schemePoint e (j i)) h₁
  exact ⟨_, q.ofEtaleMap (Localization.Away b), i, h, q.isEtale_ofEtaleMap _, hl.ge hb⟩

end Supplements.WebsterWilliamson
