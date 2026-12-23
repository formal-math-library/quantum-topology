import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualBases
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Strand
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The induced object of the Drinfeld centre

For a finite splitting family with isomorphisms to the double duals of non-zero traces, the
biproduct over the members `A` of `(A ⊗ X) ⊗ Aᘁ` carries a half-braiding: the crossing with `U`
sums, over dual bases of the morphisms between a member and `U ⊗` a member, the basis vector on the
left and the mate of its dual on the right.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits Module

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [HasFiniteBiproducts C] {ι : Type w} [Fintype ι] {s : ι → C}
  (h : IsSplittingFamily k s) (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) (X : C)

omit [HasFiniteBiproducts C] [Fintype ι] in
/-- A closed mate is a scalar: it is given by the ratio of the dimensions of the ends. -/
theorem mateIncl_comp_mateProj {δ : ι → k} (h : IsSplittingFamily k s)
    (h1 : 𝟙 (𝟙_ C) ≠ 0) (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C))
    (hδ0 : ∀ i, δ i ≠ 0) {U : C} {i j : ι} (q : s i ⟶ U ⊗ s j) (p : U ⊗ s j ⟶ s i) (c : k)
    (hqp : q ≫ p = c • 𝟙 (s i)) :
    mateIncl (ψ i) (ψ j) q ≫ mateProj p = (c * δ i * (δ j)⁻¹) • 𝟙 ((s j)ᘁ : C) := by
  obtain ⟨μ, hμ⟩ := h.exists_smul_rightDual j (mateIncl (ψ i) (ψ j) q ≫ mateProj p)
  have hcl := closed_mateIncl_mateProj (ψ i) (ψ j) p q
  rw [hμ, hqp, Linear.comp_smul, Category.comp_id, rightQuantumTrace_smul, hδ] at hcl
  have hj : coevalVia (ψ j) ≫ ε_ (s j) ((s j)ᘁ : C) = δ j • 𝟙 (𝟙_ C) := by
    rw [← hδ j]; simp [coevalVia, rightQuantumTrace]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    id_whiskerRight, Category.id_comp, hj, smul_smul] at hcl
  rw [hμ, ← smul_left_injective k h1 hcl, mul_assoc, mul_inv_cancel₀ (hδ0 j), mul_one]

/-- The summand of the induced object at a member. -/
abbrev inductionSummand (s : ι → C) (i : ι) : C :=
  (s i ⊗ X) ⊗ ((s i)ᘁ : C)

/-- The block of the induced half-braiding at `U` from the member `i` to the member `j`. -/
noncomputable def inductionBlock (U : C) (i j : ι) :
    inductionSummand X s i ⊗ U ⟶ U ⊗ inductionSummand X s j :=
  ∑ b, strand X (h.incl (U ⊗ s j) i b) (mateProj (h.proj (U ⊗ s j) i b))

/-- The block of the inverse half-braiding. -/
noncomputable def inductionBlockInv (U : C) (j i : ι) :
    U ⊗ inductionSummand X s j ⟶ inductionSummand X s i ⊗ U :=
  (δ j * (δ i)⁻¹) •
    ∑ b, coStrand X (h.proj (U ⊗ s j) i b) (mateIncl (ψ i) (ψ j) (h.incl (U ⊗ s j) i b))

omit [Preadditive C] [HasFiniteBiproducts C] [MonoidalPreadditive C] in
/-- A morphism before a mate goes inside the mate. -/
theorem whiskerLeft_comp_mateProj {U V J K : C} (f : U ⟶ V) (p : V ⊗ K ⟶ J) :
    (Jᘁ : C) ◁ f ≫ mateProj p = mateProj (f ▷ K ≫ p) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ (U ◁ η_ K (Kᘁ : C) ≫ f ▷ (K ⊗ (Kᘁ : C))) ⊗≫
        (Jᘁ : C) ◁ p ▷ (Kᘁ : C) ⊗≫ ε_ J (Jᘁ : C) ▷ (Kᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [mateProj]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [mateProj]; monoidal

/-- A strand with the mate of a morphism on the right, as a bilinear map. -/
private noncomputable def mateStrandHom (U V : C) (i j : ι) :
    (s i ⟶ V ⊗ s j) →ₗ[k] (U ⊗ s j ⟶ s i) →ₗ[k]
      (inductionSummand X s i ⊗ U ⟶ V ⊗ inductionSummand X s j) :=
  (strandHom X U V (s i) (s j) ((s i)ᘁ : C) ((s j)ᘁ : C)).compl₂ (mateProjHom (s j) U (s i))

omit [HasFiniteBiproducts C] [Fintype ι] in
@[simp]
private theorem mateStrandHom_apply (U V : C) (i j : ι) (g : s i ⟶ V ⊗ s j)
    (p : U ⊗ s j ⟶ s i) :
    mateStrandHom (k := k) X U V i j g p = strand X g (mateProj p) :=
  rfl

omit [HasFiniteBiproducts C] in
/-- A block of the induced half-braiding is natural in the strand. -/
theorem inductionBlock_naturality {U V : C} (f : U ⟶ V) (i j : ι) :
    inductionSummand X s i ◁ f ≫ inductionBlock h X V i j =
      inductionBlock h X U i j ≫ f ▷ inductionSummand X s j := by
  have key := h.sum_natural (f ▷ s j) i (mateStrandHom X U V i j)
  simp only [mateStrandHom_apply] at key
  simp only [inductionBlock, Preadditive.comp_sum, Preadditive.sum_comp, strand_naturality_left,
    strand_naturality_right, whiskerLeft_comp_mateProj, key]

omit [HasFiniteBiproducts C] in
/-- The blocks at a tensor product are the products of the blocks, as matrices. -/
theorem inductionBlock_tensor (U V : C) (i l : ι) :
    inductionBlock h X (U ⊗ V) i l =
      ∑ j, (α_ _ U V).inv ≫ inductionBlock h X U i j ▷ V ≫ (α_ _ _ _).hom ≫
        U ◁ inductionBlock h X V j l ≫ (α_ _ _ _).inv := by
  symm
  calc
    _ = ∑ j, ∑ c, ∑ b, strand X (h.incl (U ⊗ s j) i b ≫ U ◁ h.incl (V ⊗ s l) j c ≫ (α_ _ _ _).inv)
        (mateProj ((α_ U V (s l)).hom ≫ U ◁ h.proj (V ⊗ s l) j c ≫ h.proj (U ⊗ s j) i b)) := by
      simp only [inductionBlock, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
        Preadditive.sum_comp, mateProj_comp, strand_comp_strand]
    _ = ∑ j, ∑ c, ∑ d, strand X (h.incl ((U ⊗ V) ⊗ s l) i d)
        (mateProj ((α_ U V (s l)).hom ≫ U ◁ h.proj (V ⊗ s l) j c ≫
          U ◁ h.incl (V ⊗ s l) j c ≫ (α_ _ _ _).inv ≫ h.proj ((U ⊗ V) ⊗ s l) i d)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
      have key := h.sum_natural (U ◁ h.incl (V ⊗ s l) j c ≫ (α_ _ _ _).inv) i
        ((mateStrandHom X (U ⊗ V) (U ⊗ V) i l).compl₂
          (Linear.leftComp k (s i) ((α_ U V (s l)).hom ≫ U ◁ h.proj (V ⊗ s l) j c)))
      simpa using key
    _ = inductionBlock h X (U ⊗ V) i l := by
      rw [inductionBlock]
      rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [← mateStrandHom_apply (k := k), ← map_sum,
        ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum, h.total]
      simp

omit [HasFiniteBiproducts C] in
/-- The block matrix times the inverse block matrix has identities on the diagonal. -/
theorem inductionBlock_comp_inv (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (hδ0 : ∀ i, δ i ≠ 0) (U : C) (i : ι) :
    ∑ j, inductionBlock h X U i j ≫ inductionBlockInv h ψ δ X U j i = 𝟙 _ := by
  have key := sum_mateProj_mateIncl h h1 hδ U (fun j i => finrank k (s i ⟶ U ⊗ s j))
    (fun j i b => h.proj (U ⊗ s j) i b) (fun j i b => h.incl (U ⊗ s j) i b)
    (fun j => h.total (U ⊗ s j)) i
  calc
    _ = ∑ j, (δ j * (δ i)⁻¹) • ∑ b, (α_ _ _ _).hom ≫ (s i ⊗ X) ◁
        (mateProj (h.proj (U ⊗ s j) i b) ≫ mateIncl (ψ i) (ψ j) (h.incl (U ⊗ s j) i b)) ≫
          (α_ _ _ _).inv := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [inductionBlock, inductionBlockInv, Linear.comp_smul, Preadditive.sum_comp,
        Preadditive.comp_sum, strand_comp_coStrand]
      refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
      rw [Finset.sum_eq_single b]
      · simp [h.incl_proj]
      · intro c _ hc
        simp [h.incl_proj, hc, tensorHom_def]
      · simp
    _ = (δ i)⁻¹ • ((α_ _ _ _).hom ≫ (s i ⊗ X) ◁ (∑ j, δ j •
        ∑ b, mateProj (h.proj (U ⊗ s j) i b) ≫ mateIncl (ψ i) (ψ j) (h.incl (U ⊗ s j) i b)) ≫
          (α_ _ _ _).inv) := by
      simp [Finset.smul_sum, smul_smul, whiskerLeft_sum, Preadditive.comp_sum,
        Preadditive.sum_comp, mul_comm]
    _ = _ := by rw [key]; simp [hδ0 i]

omit [MonoidalLinear k C] [HasFiniteBiproducts C] in
/-- The block matrix times the inverse block matrix vanishes off the diagonal, term by term. -/
theorem inductionBlock_comp_inv_of_ne {i l : ι} (hil : i ≠ l) (U : C) (j : ι) :
    inductionBlock h X U i j ≫ inductionBlockInv h ψ δ X U j l = 0 := by
  simp [inductionBlock, inductionBlockInv, Preadditive.sum_comp, Preadditive.comp_sum,
    strand_comp_coStrand, h.incl_proj_of_ne (U ⊗ s j) hil, tensorHom_def]

omit [HasFiniteBiproducts C] in
/-- The inverse block matrix times the block matrix has identities on the diagonal. -/
theorem inductionBlockInv_comp (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (hδ0 : ∀ i, δ i ≠ 0) (U : C) (j : ι) :
    ∑ i, inductionBlockInv h ψ δ X U j i ≫ inductionBlock h X U i j = 𝟙 _ := by
  calc
    _ = ∑ i, ∑ b, (whiskerRightIso (α_ U (s j) X) ((s j)ᘁ : C) ≪≫
        α_ U (s j ⊗ X) ((s j)ᘁ : C)).inv ≫
          (h.proj (U ⊗ s j) i b ≫ h.incl (U ⊗ s j) i b) ▷ X ▷ ((s j)ᘁ : C) ≫
          (whiskerRightIso (α_ U (s j) X) ((s j)ᘁ : C) ≪≫
            α_ U (s j ⊗ X) ((s j)ᘁ : C)).hom := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [inductionBlock, inductionBlockInv, Linear.smul_comp, Preadditive.sum_comp,
        Preadditive.comp_sum, coStrand_comp_strand, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [mateIncl_comp_mateProj ψ h h1 hδ hδ0 _ _ 1 (by simp [h.incl_proj])]
        simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
          Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul]
        rw [show δ j * (δ i)⁻¹ * (1 * δ i * (δ j)⁻¹) = 1 by field_simp [hδ0 i, hδ0 j], one_smul]
      · intro c _ hc
        rw [mateIncl_comp_mateProj ψ h h1 hδ hδ0 _ _ 0 (by simp [h.incl_proj, hc])]
        simp [tensorHom_def]
      · simp
    _ = _ := by
      simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, h.total]
      simp

omit [HasFiniteBiproducts C] in
/-- The inverse block matrix times the block matrix vanishes off the diagonal, term by term. -/
theorem inductionBlockInv_comp_of_ne {j l : ι} (hjl : j ≠ l) (U : C) (i : ι) :
    inductionBlockInv h ψ δ X U j i ≫ inductionBlock h X U i l = 0 := by
  simp [inductionBlock, inductionBlockInv, Preadditive.sum_comp, Preadditive.comp_sum,
    coStrand_comp_strand, tensorHom_def,
    h.comp_rightDual_eq_zero ψ hjl (mateIncl (ψ _) (ψ _) _ ≫ mateProj _)]

variable (s) in
/-- The underlying object of the induced object of the centre. -/
noncomputable abbrev inductionCarrier : C :=
  ⨁ fun i => inductionSummand X s i

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [HasFiniteBiproducts C] [Linear k C] in
/-- The product of two matrices of morphisms. -/
private theorem sum_comp_sum {P Q R : C} {F G H : ι → C} (a : ∀ i, P ⟶ F i) (b : ∀ j, G j ⟶ Q)
    (a' : ∀ j, Q ⟶ G j) (b' : ∀ l, H l ⟶ R) (hne : ∀ i j, i ≠ j → b i ≫ a' j = 0)
    (hid : ∀ j, b j ≫ a' j = 𝟙 _) (M : ∀ i j, F i ⟶ G j) (N : ∀ j l, G j ⟶ H l) :
    (∑ i, ∑ j, a i ≫ M i j ≫ b j) ≫ (∑ j, ∑ l, a' j ≫ N j l ≫ b' l) =
      ∑ i, ∑ l, a i ≫ (∑ j, M i j ≫ N j l) ≫ b' l := by
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Preadditive.comp_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [reassoc_of% (hid j)]
  · intro j' _ hj
    simp [reassoc_of% (hne j j' hj.symm)]
  · simp

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [HasFiniteBiproducts C] [Linear k C] [Fintype ι] in
/-- `biproduct.total`, for an index type in any universe. -/
theorem total_biproduct {J : Type*} [Fintype J] (F : J → C) [HasBiproduct F] :
    ∑ j, biproduct.π F j ≫ biproduct.ι F j = 𝟙 (⨁ F) :=
  IsBilimit.total (biproduct.isBilimit F)

/-- The induced object: a left adjoint to forgetting the half-braiding, at `X`. -/
noncomputable def inductionObj (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (hδ0 : ∀ i, δ i ≠ 0) :
    DrinfeldCenter C :=
  ⟨inductionCarrier s X,
    { β := fun U =>
        { hom := ∑ i, ∑ j, biproduct.π _ i ▷ U ≫ inductionBlock h X U i j ≫ U ◁ biproduct.ι _ j
          inv := ∑ j, ∑ i, U ◁ biproduct.π _ j ≫ inductionBlockInv h ψ δ X U j i ≫
            biproduct.ι _ i ▷ U
          hom_inv_id := by
            rw [sum_comp_sum]
            · calc
                _ = ∑ i, biproduct.π (fun l => inductionSummand X s l) i ▷ U ≫
                    biproduct.ι (fun l => inductionSummand X s l) i ▷ U := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_eq_single i]
                  · simp [inductionBlock_comp_inv h ψ δ X h1 hδ hδ0]
                  · intro l _ hl
                    simp [inductionBlock_comp_inv_of_ne h ψ δ X hl.symm U]
                  · simp
                _ = _ := by
                  simp only [← comp_whiskerRight, ← sum_whiskerRight]
                  rw [total_biproduct]
                  simp
            · intro i j hij
              simp [← MonoidalCategory.whiskerLeft_comp, biproduct.ι_π_ne _ hij]
            · intro j
              simp [← MonoidalCategory.whiskerLeft_comp]
          inv_hom_id := by
            rw [sum_comp_sum]
            · calc
                _ = ∑ j, U ◁ biproduct.π (fun l => inductionSummand X s l) j ≫
                    U ◁ biproduct.ι (fun l => inductionSummand X s l) j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_eq_single j]
                  · simp [inductionBlockInv_comp h ψ δ X h1 hδ hδ0]
                  · intro l _ hl
                    simp [inductionBlockInv_comp_of_ne h ψ δ X hl.symm U]
                  · simp
                _ = _ := by
                  simp only [← MonoidalCategory.whiskerLeft_comp, ← whiskerLeft_sum]
                  rw [total_biproduct]
                  simp
            · intro i j hij
              simp [← comp_whiskerRight, biproduct.ι_π_ne _ hij]
            · intro j
              simp [← comp_whiskerRight] }
      monoidal := fun U V => by
        symm
        calc
          _ = (∑ i, ∑ j,
            ((α_ _ U V).inv ≫ biproduct.π (fun l => inductionSummand X s l) i ▷ U ▷ V) ≫
                (inductionBlock h X U i j ▷ V ≫ (α_ _ _ _).hom) ≫
                U ◁ (biproduct.ι (fun l => inductionSummand X s l) j ▷ V)) ≫
              ∑ j, ∑ l, U ◁ (biproduct.π (fun l => inductionSummand X s l) j ▷ V) ≫
                U ◁ inductionBlock h X V j l ≫
                (U ◁ V ◁ biproduct.ι (fun l => inductionSummand X s l) l ≫ (α_ _ _ _).inv) := by
            simp [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
          _ = ∑ i, ∑ l, biproduct.π _ i ▷ (U ⊗ V) ≫ (∑ j, (α_ _ _ _).inv ≫
              inductionBlock h X U i j ▷ V ≫ (α_ _ _ _).hom ≫
              U ◁ inductionBlock h X V j l ≫ (α_ _ _ _).inv) ≫ (U ⊗ V) ◁ biproduct.ι _ l := by
            rw [sum_comp_sum]
            · simp [Preadditive.sum_comp, Preadditive.comp_sum]
            · intro i j hij
              simp [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
                biproduct.ι_π_ne _ hij]
            · intro j
              simp [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
          _ = _ := by simp only [inductionBlock_tensor h X U V]
      naturality := fun {U V} f => by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [whisker_exchange_assoc, reassoc_of% (inductionBlock_naturality h X f i j),
          ← whisker_exchange] }⟩

end Canon.DrinfeldCenter
