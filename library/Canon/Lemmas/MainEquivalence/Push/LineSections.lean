import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.MainEquivalence.UniversalSection

/-!
# Sections of a line on two charts

A line on the product of a curve with an affine scheme is restricted to two charts of the curve.
Its frames on a chart are the spectrum of an algebra, and a section of the line is a function on
the frames, so it is given by two elements of these algebras that agree on the overlap.

## Main definitions

* `MainEquivalence.lineMonoidEquiv`: maps from an affine scheme to the affine line are functions.
* `MainEquivalence.chartPair`: the functions on the charts that belong to a section.

## Main results

* `MainEquivalence.chartPair_mem`, `MainEquivalence.chartPair_injective`,
  `MainEquivalence.exists_chartPair_eq`: sections of a line are the sections of its restriction.
* `MainEquivalence.chartPair_comap`, `MainEquivalence.chartPair_smul`: they are natural and linear.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BeilinsonDrinfeldGrassmannian (IsBaseChange IsOpenPair)
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (AffineTorsor)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open scoped TensorProduct MonObj

namespace MainEquivalence

section Values

variable {k : Type u} [CommRing k] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B]

/-- Maps from an affine scheme to the affine line are its functions. -/
def lineMonoidEquiv : ((Spec (.of A)).asOver (Spec (.of k)) ⟶ lineMonoid k) ≃* A :=
  Spec.mapMulEquiv.symm.trans
    ((AddMonoidAlgebra.liftMulEquiv k A ℕ).symm.trans (powersMulHom A).symm)

/-- The function of a map of spectra is the image of the coordinate. -/
theorem lineMonoidEquiv_algHomEquivSpec (f : AddMonoidAlgebra k ℕ →ₐ[k] A) :
    lineMonoidEquiv (algHomEquivSpec f) = f (.single 1 1) := by
  have : Spec.mapMulEquiv.symm (algHomEquivSpec f) = WithConv.toConv f :=
    Spec.mapMulEquiv.symm_apply_apply (WithConv.toConv f)
  rw [lineMonoidEquiv, MulEquiv.trans_apply, this]
  rfl

/-- Inverse images of functions. -/
theorem lineMonoidEquiv_comp (g : A →ₐ[k] B)
    (f : (Spec (.of A)).asOver (Spec (.of k)) ⟶ lineMonoid k) :
    lineMonoidEquiv (algHomEquivSpec g ≫ f) = g (lineMonoidEquiv f) := by
  obtain ⟨f, rfl⟩ := algHomEquivSpec.surjective f
  rw [← algHomEquivSpec_comp, lineMonoidEquiv_algHomEquivSpec, lineMonoidEquiv_algHomEquivSpec]
  rfl

/-- The function of `lineFunction a` is `a`. -/
theorem lineMonoidEquiv_lineFunction {A : CommAlgCat.{u} k} (a : A) :
    lineMonoidEquiv (lineFunction a) = a :=
  (lineMonoidEquiv_algHomEquivSpec _).trans (by simp)

/-- The coordinate on the multiplicative group. -/
theorem lineMonoidEquiv_lineUnitsInclusion :
    lineMonoidEquiv (lineUnitsInclusion k) = AddMonoidAlgebra.single (1 : ℤ) (1 : k) := by
  rw [lineUnitsInclusion, lineMonoidEquiv_algHomEquivSpec]
  simp

/-- The functions on the spectrum of a comodule algebra that are sections of a line. -/
theorem coact_lineMonoidEquiv_iff {ρ : RightComodule k (AddMonoidAlgebra k ℤ) A}
    (hρ : ρ.IsAlgebraCoaction) (f : (Spec (.of A)).asOver (Spec (.of k)) ⟶ lineMonoid k) :
    ρ.coact (lineMonoidEquiv f) = lineMonoidEquiv f ⊗ₜ .single (-1) 1 ↔
      (SchemeTorsor.specAct hρ ≫ f) * (snd _ _ ≫ lineUnitsInclusion k) = fst _ _ ≫ f := by
  rw [← cancel_epi (specTensorIso A (AddMonoidAlgebra k ℤ)).hom, MonObj.comp_mul,
    SchemeTorsor.specAct, Category.assoc, Iso.hom_inv_id_assoc, specTensorIso_hom_snd_assoc,
    specTensorIso_hom_fst_assoc, ← lineMonoidEquiv.injective.eq_iff, map_mul, lineMonoidEquiv_comp,
    lineMonoidEquiv_comp, lineMonoidEquiv_comp, lineMonoidEquiv_lineUnitsInclusion,
    RightComodule.IsAlgebraCoaction.algHom_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.includeLeft_apply]
  have hT : AddMonoidAlgebra.single (-1 : ℤ) (1 : k) * .single 1 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    rfl
  have hu : IsUnit ((1 : A) ⊗ₜ[k] AddMonoidAlgebra.single (1 : ℤ) (1 : k)) :=
    .of_mul_eq_one (1 ⊗ₜ .single (-1) 1) (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm, hT]
      rfl)
  rw [← hT, ← mul_one (lineMonoidEquiv f), ← Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    hu.mul_left_inj]

end Values

section Torsors

variable {k : Type u} [CommRing k] {Y Y' : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {L' : SchemeTorsor (lineUnits k) Y'}

/-- A section is determined by its function. -/
theorem SectionOfLine.ext {s t : SectionOfLine L} (h : s.toFun = t.toFun) : s = t := by
  obtain ⟨f, hf⟩ := s
  obtain ⟨g, hg⟩ := t
  obtain rfl : f = g := h
  rfl

/-- The inverse image of a section under an equivariant map. -/
def SectionOfLine.comap (s : SectionOfLine L) {q : L'.tot ⟶ L.tot}
    (hq : L'.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ L.act) : SectionOfLine L' where
  toFun := q ≫ s.toFun
  act_mul := by
    have h := lift (fst L'.tot (lineUnits k) ≫ q) (snd L'.tot (lineUnits k)) ≫= s.act_mul
    rwa [MonObj.comp_mul, lift_snd_assoc, lift_fst_assoc, ← reassoc_of% hq, Category.assoc] at h

/-- Sections of a line glue along an open pair. -/
theorem SectionOfLine.exists_glue {V₁ V₂ D : Over (Spec (CommRingCat.of k))}
    {P₁ : SchemeTorsor (lineUnits k) V₁} {P₂ : SchemeTorsor (lineUnits k) V₂}
    {R : SchemeTorsor (lineUnits k) D} {j₁ : V₁ ⟶ Y} {j₂ : V₂ ⟶ Y} {i₁ : D ⟶ V₁}
    {i₂ : D ⟶ V₂} {q₁ : P₁.tot ⟶ L.tot} {q₂ : P₂.tot ⟶ L.tot} {a : R.tot ⟶ P₁.tot}
    {b : R.tot ⟶ P₂.tot} (h₁ : IsBaseChange P₁ L j₁ q₁) (h₂ : IsBaseChange P₂ L j₂ q₂)
    (ha : IsBaseChange R P₁ i₁ a) (hb : IsBaseChange R P₂ i₂ b) (hD : IsPullback i₁ i₂ j₁ j₂)
    (w : a ≫ q₁ = b ≫ q₂) (hV : IsOpenPair j₁ j₂) (s₁ : SectionOfLine P₁) (s₂ : SectionOfLine P₂)
    (ws : a ≫ s₁.toFun = b ≫ s₂.toFun) :
    ∃ s : SectionOfLine L, q₁ ≫ s.toFun = s₁.toFun ∧ q₂ ≫ s.toFun = s₂.toFun := by
  have hp := h₁.isOpenPair h₂ hV
  obtain ⟨f, hf₁, hf₂⟩ := hp.exists_desc (h₁.isPullback_inter h₂ ha hb hD w) _ _ ws
  have hpG : IsOpenPair (lift (fst P₁.tot (lineUnits k) ≫ q₁) (snd P₁.tot (lineUnits k)))
      (lift (fst P₂.tot (lineUnits k) ≫ q₂) (snd P₂.tot (lineUnits k))) :=
    hp.of_isPullback (isPullback_map_fst q₁ _) (isPullback_map_fst q₂ _)
  refine ⟨⟨f, hpG.hom_ext ?_ ?_⟩, hf₁, hf₂⟩
  · rw [MonObj.comp_mul, ← reassoc_of% h₁.act, hf₁, lift_snd_assoc, s₁.act_mul, lift_fst_assoc,
      Category.assoc, hf₁]
  · rw [MonObj.comp_mul, ← reassoc_of% h₂.act, hf₂, lift_snd_assoc, s₂.act_mul, lift_fst_assoc,
      Category.assoc, hf₂]

end Torsors

instance finitePresentation_lineUnits {k : Type u} [Field k] :
    Algebra.FinitePresentation k (AddMonoidAlgebra k ℤ) :=
  Algebra.FinitePresentation.of_finiteType.1 inferInstance

section Affine

variable {k : Type u} [Field k] {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B']

variable (k) in
/-- The comatrix of the line with a given torsor of frames. -/
abbrev lineComatrix : Fin 1 → Fin 1 → AddMonoidAlgebra k ℤ := fun _ _ ↦ .single (-1) 1

/-- It is a comatrix. -/
theorem isComatrix_lineComatrix (k : Type u) [Field k] :
    FDComod.IsComatrix (k := k) (lineComatrix k) :=
  ⟨fun _ _ ↦ by simp, fun i j ↦ by simp [Subsingleton.elim i j]⟩

/-- The functions on the frames over an affine scheme that are sections of the line. -/
theorem mem_rows_lineComatrix_iff {T : AffineTorsor k (AddMonoidAlgebra k ℤ) B}
    (f : (Spec (.of T)).asOver (Spec (.of k)) ⟶ lineMonoid k) :
    (fun _ ↦ lineMonoidEquiv f) ∈ T.rows (lineComatrix k) ↔
      (SchemeTorsor.specAct T.isAlgebraCoaction ≫ f) * (snd _ _ ≫ lineUnitsInclusion k) =
        fst _ _ ≫ f := by
  refine Iff.trans ?_ (coact_lineMonoidEquiv_iff T.isAlgebraCoaction f)
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).trans ?_
  simp

/-- Sections of a line on an affine scheme are the rows of its comatrix. -/
def sectionRowsEquiv (T : AffineTorsor k (AddMonoidAlgebra k ℤ) B) :
    SectionOfLine T.torsor ≃ T.rows (lineComatrix k) where
  toFun s := ⟨fun _ ↦ lineMonoidEquiv (A := T) s.toFun, (mem_rows_lineComatrix_iff _).2 s.act_mul⟩
  invFun v := ⟨lineMonoidEquiv.symm (v.1 0), (mem_rows_lineComatrix_iff (T := T) _).1 (by
    convert v.2 using 1
    exact funext fun i ↦ (lineMonoidEquiv.apply_symm_apply _).trans
      (congrArg v.1 (Subsingleton.elim _ _)))⟩
  left_inv s := SectionOfLine.ext (lineMonoidEquiv.symm_apply_apply _)
  right_inv v := Subtype.ext (funext fun i ↦
    (lineMonoidEquiv.apply_symm_apply _).trans (congrArg v.1 (Subsingleton.elim _ _)))

/-- The rows of inverse images. -/
theorem mapRows_sectionRowsEquiv {φ : B →ₐ[k] B'} {T : AffineTorsor k (AddMonoidAlgebra k ℤ) B}
    {T' : AffineTorsor k (AddMonoidAlgebra k ℤ) B'} (f : AffineTorsor.Hom φ T T')
    (s : SectionOfLine T.torsor) :
    f.mapRows (sectionRowsEquiv T s) = sectionRowsEquiv T' (s.comap f.isBaseChange.act) :=
  Subtype.ext (funext fun _ ↦ (lineMonoidEquiv_comp f.toAlgHom _).symm)

/-- The rows of a product with a function on the base. -/
theorem sectionRowsEquiv_smul {X : Over (Spec (CommRingCat.of k))} {ℓ : BunPoint X (lineUnits k)}
    {φ : ℓ.algebra →ₐ[k] B}
    {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X ⊗ (algSpec (.of k)).obj (op ℓ.algebra)}
    (hj : j ≫ snd _ _ = algHomEquivSpec φ) {T : AffineTorsor k (AddMonoidAlgebra k ℤ) B}
    {q : T.torsor.tot ⟶ ℓ.torsor.tot} (h : IsBaseChange T.torsor ℓ.torsor j q) (a : ℓ.algebra)
    (s : SectionOfLine ℓ.torsor) :
    sectionRowsEquiv T ((s.smul a).comap h.act) = φ a • sectionRowsEquiv T (s.comap h.act) := by
  have hq : q ≫ ℓ.torsor.proj ≫ snd _ _ ≫ lineFunction a =
      algHomEquivSpec (IsScalarTower.toAlgHom k B T) ≫ algHomEquivSpec φ ≫ lineFunction a := by
    rw [reassoc_of% h.isPullback.w, reassoc_of% hj]
    rfl
  have hv : lineMonoidEquiv (A := T) (q ≫ ℓ.torsor.proj ≫ snd _ _ ≫ lineFunction a) =
      algebraMap B T (φ a) := by
    refine (congrArg (lineMonoidEquiv (A := T)) hq).trans ?_
    rw [lineMonoidEquiv_comp]
    refine congrArg (algebraMap B T) ((lineMonoidEquiv_comp φ _).trans ?_)
    rw [lineMonoidEquiv_lineFunction]
  refine Subtype.ext (funext fun _ ↦ Eq.trans ?_ (Algebra.smul_def _ _).symm)
  refine (congrArg (lineMonoidEquiv (A := T)) (MonObj.comp_mul _ _ _)).trans ?_
  exact (map_mul _ _ _).trans (congrArg (· * _) hv)

end Affine

section Charts

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {ℓ ℓ' : BunPoint X (lineUnits k)}
  (A : Restriction C ℓ)

/-- The functions on the charts that belong to a section of a line. -/
def chartPair (s : SectionOfLine ℓ.torsor) :
    A.family.P₀.rows (lineComatrix k) × A.family.P₁.rows (lineComatrix k) :=
  (sectionRowsEquiv _ (s.comap A.isRealisation.isBaseChange₀.act),
    sectionRowsEquiv _ (s.comap A.isRealisation.isBaseChange₁.act))

/-- Without a twist the sections are the pairs that agree on the overlap. -/
theorem mem_sections_zero_iff {x : A.family.P₀.rows (lineComatrix k) ×
      A.family.P₁.rows (lineComatrix k)} : x ∈ A.family.sections (lineComatrix k) 0 ↔
        A.family.ι₀.mapRows x.1 = A.family.ι₁.mapRows x.2 := by
  simp [TwoChartTorsor.sections, TwoChartTorsor.cech, sub_eq_zero]

/-- The functions of a section agree on the overlap. -/
theorem chartPair_mem (s : SectionOfLine ℓ.torsor) :
    chartPair A s ∈ A.family.sections (lineComatrix k) 0 := by
  refine (mem_sections_zero_iff A).2 ?_
  refine (mapRows_sectionRowsEquiv _ _).trans (Eq.trans ?_ (mapRows_sectionRowsEquiv _ _).symm)
  exact congrArg _ (SectionOfLine.ext ((reassoc_of% A.isRealisation.comm) s.toFun))

/-- A section is determined by its functions on the charts. -/
theorem chartPair_injective : Function.Injective (chartPair A) := by
  intro s t h
  have h₀ := congrArg SectionOfLine.toFun ((sectionRowsEquiv _).injective (congrArg Prod.fst h))
  have h₁ := congrArg SectionOfLine.toFun ((sectionRowsEquiv _).injective (congrArg Prod.snd h))
  exact SectionOfLine.ext ((A.isRealisation.isBaseChange₀.isOpenPair A.isRealisation.isBaseChange₁
    (C.isOpenPair_chart ℓ.algebra)).hom_ext h₀ h₁)

/-- Functions on the charts that agree on the overlap come from a section. -/
theorem exists_chartPair_eq
    {x : A.family.P₀.rows (lineComatrix k) × A.family.P₁.rows (lineComatrix k)}
    (hx : x ∈ A.family.sections (lineComatrix k) 0) : ∃ s, chartPair A s = x := by
  obtain ⟨x₀, x₁⟩ := x
  obtain ⟨s₀, rfl⟩ := (sectionRowsEquiv _).surjective x₀
  obtain ⟨s₁, rfl⟩ := (sectionRowsEquiv _).surjective x₁
  have h := ((mapRows_sectionRowsEquiv _ _).symm.trans ((mem_sections_zero_iff A).1 hx)).trans
    (mapRows_sectionRowsEquiv _ _)
  obtain ⟨s, h₀, h₁⟩ := SectionOfLine.exists_glue A.isRealisation.isBaseChange₀
    A.isRealisation.isBaseChange₁ A.family.ι₀.isBaseChange A.family.ι₁.isBaseChange
    (C.isPullback_chart ℓ.algebra) A.isRealisation.comm (C.isOpenPair_chart ℓ.algebra) s₀ s₁
    (congrArg SectionOfLine.toFun ((sectionRowsEquiv _).injective h))
  exact ⟨s, Prod.ext (congrArg (sectionRowsEquiv _) (SectionOfLine.ext h₀))
    (congrArg (sectionRowsEquiv _) (SectionOfLine.ext h₁))⟩

/-- The functions of inverse images. -/
theorem chartPair_comap {A : Restriction C ℓ} {A' : Restriction C ℓ'} (m : ℓ ⟶ ℓ')
    (s : SectionOfLine ℓ.torsor) :
    chartPair A' (s.comap m.torsor.act_hom) = (A.hom A' m).mapPair (chartPair A s) := by
  refine Prod.ext (Eq.trans ?_ (mapRows_sectionRowsEquiv _ _).symm)
    (Eq.trans ?_ (mapRows_sectionRowsEquiv _ _).symm)
  · exact congrArg (sectionRowsEquiv _)
      (SectionOfLine.ext ((reassoc_of% (A.hom_spec A' m).1) s.toFun).symm)
  · exact congrArg (sectionRowsEquiv _)
      (SectionOfLine.ext ((reassoc_of% (A.hom_spec A' m).2) s.toFun).symm)

/-- The functions of a product with a function on the base. -/
theorem chartPair_smul (a : ℓ.algebra) (s : SectionOfLine ℓ.torsor) :
    chartPair A (s.smul a) = A.family.baseSMul _ a (chartPair A s) :=
  Prod.ext (sectionRowsEquiv_smul (prodChart_snd _ _) A.isRealisation.isBaseChange₀ a s)
    (sectionRowsEquiv_smul (prodChart_snd _ _) A.isRealisation.isBaseChange₁ a s)

end Charts

end MainEquivalence

end
