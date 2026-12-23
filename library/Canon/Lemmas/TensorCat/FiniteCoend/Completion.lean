/-
The coend of a finite tensor category exists, and right exact functors keep it.
-/
import Canon.Lemmas.TensorCat.DualCoend
import Canon.Lemmas.TensorCat.FiniteCoend.Generator
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.TensorCat.FiniteTensorCategory

/-!
# The coend of a finite tensor category in a completion

In a finite tensor category the coend of `X ⊗ ᘁX` exists: it is the cokernel of one morphism
between finite direct sums of copies of `G ⊗ ᘁG`, where `G` is a projective generator.  So every
right exact functor to a larger category, such as a cocompletion, sends it to the coend there, and
its pairing to the pairing there: taking the coend in the completion gives nothing new.

* `FurtherNotions.exists_isDualCoend`, `FurtherNotions.exists_isLeftCoendPairing`: the coend and its pairing
  exist in a finite tensor category.
* `FurtherNotions.isDualCoend_map`: right exact functors keep the coend.
* `FurtherNotions.isLeftCoendPairing_iff_isPairingOfCoend_map`: the pairing of the coend in the category
  is the pairing of the coend in a completion.
* `FurtherNotions.exists_iso_of_isPairingOfCoend`: the coend and the pairing in a completion come from
  the category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u v₂ u₂

namespace FurtherNotions

attribute [local instance] Abelian.hasFiniteBiproducts

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [LeftRigidCategory C] {G : C}

/-- The differences of the two actions of the endomorphisms `b j` of `G` on `G ⊗ ᘁG`. -/
noncomputable def actionDiff {n : ℕ} (b : Fin n → (G ⟶ G)) :
    (⨁ fun _ : Fin n => G ⊗ (ᘁG : C)) ⟶ G ⊗ (ᘁG : C) :=
  biproduct.desc fun j => b j ▷ (ᘁG : C) - G ◁ (ᘁ(b j))

omit [MonoidalPreadditive C] in
/-- The differences vanish after a morphism that does not tell the two actions apart. -/
theorem actionDiff_comp_eq_zero_iff {n : ℕ} {b : Fin n → (G ⟶ G)} {W : C}
    {u : G ⊗ (ᘁG : C) ⟶ W} :
    actionDiff b ≫ u = 0 ↔ ∀ j, b j ▷ (ᘁG : C) ≫ u = G ◁ (ᘁ(b j)) ≫ u := by
  refine ⟨fun h j => ?_, fun h => biproduct.hom_ext' _ _ fun j => ?_⟩
  · have := congrArg (biproduct.ι (fun _ => G ⊗ (ᘁG : C)) j ≫ ·) h
    simpa [actionDiff, Preadditive.sub_comp, sub_eq_zero] using this
  · simp [actionDiff, Preadditive.sub_comp, h j]

variable {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- A dinatural family whose member at a generator is a cokernel of the differences is a coend, also
after a right exact functor. -/
theorem isDualCoend_map_of_isColimit {D : Type u₂} [Category.{v₂} D] [Preadditive D] (ι : C ⥤ D)
    [ι.Additive] [PreservesFiniteColimits ι] (hG : Covers G) (hi : IsDinaturalDual (𝟭 C) i) {n : ℕ}
    {b : Fin n → (G ⟶ G)} {w : actionDiff b ≫ i G = 0}
    (hc : IsColimit (CokernelCofork.ofπ (i G) w)) :
    IsDualCoend ι (ι.obj F) fun L => ι.map (i L) := by
  have hd : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A := fun f => hi f
  have hepi : Epi (i G) := epi_of_isColimit_cofork hc
  refine ⟨fun A B f => by rw [← ι.map_comp, ← ι.map_comp, hd], fun Z g hg => ?_⟩
  have hz : ι.map (actionDiff b) ≫ g G = 0 := by
    rw [actionDiff, biproduct.desc_eq, ι.map_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ι.map_comp, ι.map_sub, Category.assoc, Preadditive.sub_comp, hg (b j), sub_self, comp_zero]
  obtain ⟨h, hh⟩ : ∃ h : ι.obj F ⟶ Z, ι.map (i G) ≫ h = g G :=
    ⟨_, (CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _ hc ι) (g G) hz).2⟩
  refine ⟨h, fun L => hG.map_hom_ext ι fun s => ?_, fun h' hh' =>
    (cancel_epi (ι.map (i G))).1 ((hh' G).trans hh.symm)⟩
  dsimp only
  rw [← ι.map_comp_assoc, hd, ι.map_comp_assoc, hh, hg]

/-- The coend is a quotient of `G ⊗ ᘁG` for a generator `G`. -/
theorem Covers.epi_of_isDualCoend (hG : Covers G) (hF : IsDualCoend (𝟭 C) F i) : Epi (i G) := by
  have hd : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A := fun f => hF.1 f
  refine ⟨fun u v huv => hF.hom_ext fun L => hG.map_hom_ext (𝟭 C) fun s => ?_⟩
  simp only [Functor.id_map]
  rw [← Category.assoc, ← Category.assoc, hd, Category.assoc, Category.assoc, huv]

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The coend is a cokernel of the differences of the two actions on `G ⊗ ᘁG`. -/
theorem nonempty_isColimit_of_isDualCoend [Projective G] (hG : Covers G)
    (hF : IsDualCoend (𝟭 C) F i) {n : ℕ} {b : Fin n → (G ⟶ G)}
    (hb : ⊤ ≤ Submodule.span k (Set.range b)) :
    ∃ w : actionDiff b ≫ i G = 0, Nonempty (IsColimit (CokernelCofork.ofπ (i G) w)) := by
  have hd : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A := fun f => hF.1 f
  have hepi := hG.epi_of_isDualCoend hF
  refine ⟨actionDiff_comp_eq_zero_iff.2 fun j => hd (b j), ⟨Cofork.IsColimit.ofExistsUnique
    fun s => ?_⟩⟩
  obtain ⟨g, hg, hgG⟩ := hG.exists_isDinaturalDual k hb s.π
    (actionDiff_comp_eq_zero_iff.1 (CokernelCofork.condition s))
  obtain ⟨h, hh, -⟩ := hF.2 g hg
  have hG' := (hh G).trans hgG
  exact ⟨h, hG', fun h' hh' => (cancel_epi (i G)).1 (hh'.trans hG'.symm)⟩

end Abelian

section Finite

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [LeftRigidCategory C]

/-- **The coend exists** in a finite tensor category. -/
theorem exists_isDualCoend (hC : IsFiniteTensorCategory k C) :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F), IsDualCoend (𝟭 C) F i := by
  obtain ⟨A, hA⟩ := hC.2.abelian
  subst hA
  have := hC.2
  have := hC.1.monoidalPreadditiveB
  have := hC.1.monoidalLinear
  obtain ⟨G, hG, hcov⟩ := exists_projective_covers (C := C) k
  have := hC.2.finite_hom G G
  let b := Module.finBasis k (G ⟶ G)
  obtain ⟨i, hi, hiG⟩ := hcov.exists_isDinaturalDual k b.span_eq.ge (cokernel.π (actionDiff b))
    (actionDiff_comp_eq_zero_iff.1 (cokernel.condition _))
  have hc : ∀ p, p = cokernel.π (actionDiff b) →
      ∃ w : actionDiff b ≫ p = 0, Nonempty (IsColimit (CokernelCofork.ofπ p w)) := by
    rintro _ rfl
    exact ⟨cokernel.condition _, ⟨cokernelIsCokernel _⟩⟩
  obtain ⟨w, ⟨hw⟩⟩ := hc (i G) hiG
  exact ⟨_, i, isDualCoend_map_of_isColimit (𝟭 C) hcov hi hw⟩

variable {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- **Right exact functors keep the coend** of a finite tensor category. -/
theorem isDualCoend_map (hC : IsFiniteTensorCategory k C) (hF : IsDualCoend (𝟭 C) F i)
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (ι : C ⥤ D) [ι.Additive]
    [PreservesFiniteColimits ι] : IsDualCoend ι (ι.obj F) fun L => ι.map (i L) := by
  obtain ⟨A, hA⟩ := hC.2.abelian
  subst hA
  have := hC.2
  have := hC.1.monoidalPreadditiveB
  have := hC.1.monoidalLinear
  obtain ⟨G, hG, hcov⟩ := exists_projective_covers (C := C) k
  have := hC.2.finite_hom G G
  obtain ⟨w, ⟨hw⟩⟩ := nonempty_isColimit_of_isDualCoend k hcov hF
    (Module.finBasis k (G ⟶ G)).span_eq.ge
  exact isDualCoend_map_of_isColimit ι hcov hF.1 hw

variable [BraidedCategory C]

/-- **The coend and its pairing exist** in a braided finite tensor category. -/
theorem exists_isLeftCoendPairing (hC : IsFiniteTensorCategory k C) :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C), IsLeftCoendPairing F i ω := by
  let _ := BraidedCategory.rightRigidCategoryOfLeftRigidCategory (C := C)
  obtain ⟨F, i, hF⟩ := exists_isDualCoend hC
  exact ⟨F, i, (existsUnique_isLeftCoendPairing hF).exists⟩

variable {ω : F ⊗ F ⟶ 𝟙_ C} {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]
  (ι : C ⥤ D) [ι.Monoidal] [ι.Additive] [PreservesFiniteColimits ι]

/-- **The pairing in a completion** is the image of the pairing of the coend in a finite tensor
category, for every right exact monoidal functor to a larger category. -/
theorem isPairingOfCoend_map (hC : IsFiniteTensorCategory k C) (h : IsLeftCoendPairing F i ω) :
    IsPairingOfCoend ι (ι.obj F) (fun L => ι.map (i L))
      (Functor.LaxMonoidal.μ ι F F ≫ ι.map ω ≫ Functor.OplaxMonoidal.η ι) := by
  refine ⟨isDualCoend_map hC h.1 ι, fun X Y => ?_⟩
  rw [← h.2, ι.map_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc]

/-- For a full subcategory by a right exact monoidal functor the pairing of the coend in the finite
tensor category is the pairing of the coend in the larger category, whenever that coend lies in the
subcategory. -/
theorem isLeftCoendPairing_iff_isPairingOfCoend_map [ι.Full] [ι.Faithful]
    (hC : IsFiniteTensorCategory k C) :
    IsLeftCoendPairing F i ω ↔
      IsPairingOfCoend ι (ι.obj F) (fun L => ι.map (i L))
        (Functor.LaxMonoidal.μ ι F F ≫ ι.map ω ≫ Functor.OplaxMonoidal.η ι) := by
  refine ⟨isPairingOfCoend_map ι hC, fun h => ⟨⟨fun A B f => ι.map_injective ?_, fun Z g hg => ?_⟩,
    fun X Y => ι.map_injective ?_⟩⟩
  · simpa using h.1.1 f
  · obtain ⟨a, ha, hu⟩ := h.1.2 (fun L => ι.map (g L)) fun A B f => by
      simpa using congrArg ι.map (hg f)
    obtain ⟨a, rfl⟩ := ι.map_surjective a
    exact ⟨a, fun L => ι.map_injective (by simpa using ha L), fun b hb => ι.map_injective
      (hu _ fun L => by simpa using congrArg ι.map (hb L))⟩
  · have := h.2 X Y
    rw [Functor.LaxMonoidal.μ_natural_assoc, cancel_epi, ← Category.assoc, cancel_mono] at this
    rw [ι.map_comp, this]

/-- The coend and the pairing in a completion are, up to an isomorphism, the images of the coend and
of its pairing in the finite tensor category itself. -/
theorem exists_iso_of_isPairingOfCoend (hC : IsFiniteTensorCategory k C) {F' : D}
    {i' : ∀ X : C, ι.obj (X ⊗ (ᘁX : C)) ⟶ F'} {ω' : F' ⊗ F' ⟶ 𝟙_ D}
    (h : IsPairingOfCoend ι F' i' ω') :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C) (e : ι.obj F ≅ F'),
      IsLeftCoendPairing F i ω ∧ (∀ X, ι.map (i X) ≫ e.hom = i' X) ∧
        (e.hom ⊗ₘ e.hom) ≫ ω' =
          Functor.LaxMonoidal.μ ι F F ≫ ι.map ω ≫ Functor.OplaxMonoidal.η ι := by
  obtain ⟨F, i, ω, hω⟩ := exists_isLeftCoendPairing hC
  have hm := isPairingOfCoend_map ι hC hω
  obtain ⟨e, he, -⟩ := hm.1.existsUnique_iso h.1
  refine ⟨F, i, ω, e, hω, he, ?_⟩
  obtain ⟨A, hA⟩ := hC.2.abelian
  subst hA
  have := hC.2
  have := hC.1.monoidalPreadditiveB
  obtain ⟨G, -, hcov⟩ := exists_projective_covers (C := C) k
  have := hcov.epi_of_isDualCoend hω.1
  have := BraidedCategory.exactPairing_swap (ᘁ(G ⊗ (ᘁG : C)) : C) (G ⊗ (ᘁG : C))
  have := (tensorLeftAdjunction (ᘁF : C) F).isLeftAdjoint
  have := (tensorRightAdjunction (G ⊗ (ᘁG : C)) (ᘁ(G ⊗ (ᘁG : C)) : C)).isLeftAdjoint
  have hr : Epi (i G ▷ (G ⊗ (ᘁG : C))) := (tensorRight (G ⊗ (ᘁG : C))).map_epi (i G)
  have hl : Epi (F ◁ i G) := (tensorLeft F).map_epi (i G)
  have hi : Epi (i G ⊗ₘ i G) := by
    rw [MonoidalCategory.tensorHom_def]
    infer_instance
  have hG : Epi (ι.map (i G) ⊗ₘ ι.map (i G)) := by
    rw [← epi_comp_iff_of_isIso _ (Functor.LaxMonoidal.μ ι F F), Functor.LaxMonoidal.μ_natural]
    infer_instance
  rw [← cancel_epi (ι.map (i G) ⊗ₘ ι.map (i G)), hm.2, ← h.2, ← he, ← Category.assoc,
    tensorHom_comp_tensorHom]

end Finite

end FurtherNotions
