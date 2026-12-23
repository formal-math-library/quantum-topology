import Canon.Lemmas.Links3.Proofs.SLnSkein.ComoduleMatrix
import Canon.Lemmas.QuantumMatrix.RFormSeparation
import Canon.Lemmas.VerlindeSL.Weights

/-!
# The ribbon category of the vector representation of quantum `sl_n`

Some proofs take words in the two directions of a strand as objects of the category of strands
coloured by the vector representation, and natural matrices as morphisms. The official category
consists of comodules of `O_q(SL_n)`. The proofs use the mirror image of its ribbon structure: the
reverse braiding and the inverse twist. A faithful ribbon functor relates the two. It is an
equivalence if `v` is not a root of unity. For `v = 1` and `n ≥ 2` every matrix is natural for the
braidings, and no functor that sends the vector comodule to a strand is full.

## Main results

* `exists_ribbonFunctor`: the functor.
* `not_full_of_iso`: the case `v = 1`.
-/

open CategoryTheory MonoidalCategory SLnSkein QuantumGroup FDComod

namespace Published3.Links.SLnVector

variable {v : ℂˣ} {n : ℕ}

attribute [local instance] formBraiding

/-- A map of comodules as a morphism of the category of words. -/
noncomputable def wordHom {u w : Word Bool} (f : comodule v n u ⟶ comodule v n w) :
    (⟨u⟩ : SLnSkein.VectorCat ℂ n v) ⟶ ⟨w⟩ :=
  ⟨⟨wordMat f, isNatural_wordMat f⟩, GenBraiding.NatObj.hom_ext (by
    have h := congrArg wordMat ((SLnVector.VectorCat.twist v n).inv.naturality f)
    rw [wordMat_comp, wordMat_comp, ← twist_eq, ← twist_eq] at h
    exact h.symm)⟩

/-- Morphisms of the category of words with the same matrix are equal. -/
theorem hom_ext {u w : Word Bool} {f g : (⟨u⟩ : SLnSkein.VectorCat ℂ n v) ⟶ ⟨w⟩}
    (h : f.1.1 = g.1.1) : f = g :=
  GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext h)

/-- An identity of comodules is an identity. -/
theorem wordHom_id (u : Word Bool) : wordHom (𝟙 (comodule v n u)) = 𝟙 _ := hom_ext (wordMat_id u)

/-- A composite of maps of comodules is a composite. -/
theorem wordHom_comp {u w z : Word Bool} (f : comodule v n u ⟶ comodule v n w)
    (g : comodule v n w ⟶ comodule v n z) : wordHom (f ≫ g) = wordHom f ≫ wordHom g :=
  hom_ext (wordMat_comp f g)

/-- A tensor product with a comodule on the right is a tensor product with a word. -/
theorem wordHom_whiskerRight {u w : Word Bool} (f : comodule v n u ⟶ comodule v n w)
    (z : Word Bool) : wordHom (u := .tensor u z) (w := .tensor w z) (f ▷ comodule v n z) =
      wordHom f ▷ (⟨z⟩ : SLnSkein.VectorCat ℂ n v) :=
  hom_ext (wordMat_whiskerRight f z)

/-- A tensor product with a comodule on the left is a tensor product with a word. -/
theorem wordHom_whiskerLeft (z : Word Bool) {u w : Word Bool}
    (f : comodule v n u ⟶ comodule v n w) :
    wordHom (u := .tensor z u) (w := .tensor z w) (comodule v n z ◁ f) =
      (⟨z⟩ : SLnSkein.VectorCat ℂ n v) ◁ wordHom f :=
  hom_ext (wordMat_whiskerLeft z f)

/-- An associator of comodules is an associator. -/
theorem wordHom_associator (u w z : Word Bool) :
    wordHom (u := .tensor (.tensor u w) z) (w := .tensor u (.tensor w z))
      (α_ (comodule v n u) (comodule v n w) (comodule v n z)).hom =
        (α_ (⟨u⟩ : SLnSkein.VectorCat ℂ n v) ⟨w⟩ ⟨z⟩).hom :=
  hom_ext (wordMat_associator u w z)

/-- A left unitor of comodules is a left unitor. -/
theorem wordHom_leftUnitor (u : Word Bool) :
    wordHom (u := .tensor .unit u) (w := u) (λ_ (comodule v n u)).hom =
      (λ_ (⟨u⟩ : SLnSkein.VectorCat ℂ n v)).hom :=
  hom_ext (wordMat_leftUnitor u)

/-- A right unitor of comodules is a right unitor. -/
theorem wordHom_rightUnitor (u : Word Bool) :
    wordHom (u := .tensor u .unit) (w := u) (ρ_ (comodule v n u)).hom =
      (ρ_ (⟨u⟩ : SLnSkein.VectorCat ℂ n v)).hom :=
  hom_ext (wordMat_rightUnitor u)

/-- A braiding of comodules by the r-form is a braiding. -/
theorem wordHom_braiding (u w : Word Bool) :
    wordHom (u := .tensor u w) (w := .tensor w u) (β_ (comodule v n u) (comodule v n w)).hom =
      (β_ (⟨u⟩ : SLnSkein.VectorCat ℂ n v) ⟨w⟩).hom :=
  hom_ext (braid_eq u w).symm

/-- The inverse of the twist of a comodule is a twist. -/
theorem wordHom_twist (u : Word Bool) :
    wordHom ((SLnVector.VectorCat.twist v n).inv.app (comodule v n u)) =
      (SLnSkein.VectorCat.twist ℂ n v).hom.app ⟨u⟩ :=
  hom_ext (twist_eq u).symm

/-- An isomorphism of comodules of words is an isomorphism of words. -/
noncomputable def wordIso {u w : Word Bool} (e : comodule v n u ≅ comodule v n w) :
    (⟨u⟩ : SLnSkein.VectorCat ℂ n v) ≅ ⟨w⟩ where
  hom := wordHom e.hom
  inv := wordHom e.inv
  hom_inv_id := by rw [← wordHom_comp, e.hom_inv_id, wordHom_id]
  inv_hom_id := by rw [← wordHom_comp, e.inv_hom_id, wordHom_id]

/-- Every object of the official category is isomorphic to the comodule of a word. -/
theorem exists_word (X : SLnVector.VectorCat v n) :
    ∃ w, Nonempty (X ≅ comodule v n w) := by
  induction X using SLnVector.VectorCat.induction with
  | unit => exact ⟨.unit, ⟨Iso.refl _⟩⟩
  | strand => exact ⟨.gen true, ⟨Iso.refl _⟩⟩
  | dual D p => exact ⟨.gen false, ⟨ObjectProperty.isoMk _ (rightDualIso p (dualPairing v n))⟩⟩
  | tensor X Y iX iY =>
    obtain ⟨u, ⟨e⟩⟩ := iX
    obtain ⟨w, ⟨f⟩⟩ := iY
    exact ⟨.tensor u w, ⟨e ⊗ᵢ f⟩⟩

/-- Different maps of comodules are different morphisms of words. -/
theorem wordHom_injective {u w : Word Bool} :
    Function.Injective (wordHom : (comodule v n u ⟶ comodule v n w) → _) := fun _ _ h =>
  ObjectProperty.hom_ext _ (FDComod.hom_ext (mat_injective (wordBasis v n u) (wordBasis v n w)
    (congrArg (fun f => f.1.1) h)))

/-- Every matrix is the matrix of a linear map. -/
theorem exists_mat_eq {X Y : RMat ℂ} {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (b : Module.Basis X.ι ℂ M) (c : Module.Basis Y.ι ℂ N) (g : X ⟶ Y) :
    ∃ f : M →ₗ[ℂ] N, mat b c f = g := by
  refine ⟨b.constr ℂ fun i => ∑ j, g i j • c j, ?_⟩
  ext i j
  rw [mat, b.constr_basis, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

/-- If `v` is not a root of unity, every morphism of words is a map of comodules. -/
theorem wordHom_surjective (hv : ∀ m : ℕ, 0 < m → v ^ m ≠ 1) {u w : Word Bool} :
    Function.Surjective (wordHom : (comodule v n u ⟶ comodule v n w) → _) := fun g => by
  obtain ⟨f, hf⟩ := exists_mat_eq (wordBasis v n u) (wordBasis v n w) g.1.1
  have hr := g.1.2.right true
  have hl := g.1.2.left true
  rw [braidR_eq, braidR_eq] at hr
  rw [← GenBraiding.braid_gen_left, ← GenBraiding.braid_gen_left, braid_eq, braid_eq] at hl
  have h : f ∈ homSubmodule (comodule v n u).obj (comodule v n w).obj := by
    refine OqSL.mem_homSubmodule_of_braidMap (Published3.SLnVector.scale_pow_mul v n)
      (fun hn m hm => ?_) ?_ ?_
    · rw [← pow_mul]
      exact hv _ (by positivity)
    · refine mat_injective (tensorBasis (wordBasis v n u) (wordBasis v n (.gen true)))
        (tensorBasis (wordBasis v n (.gen true)) (wordBasis v n w)) ?_
      rw [mat_comp _ (tensorBasis (wordBasis v n w) (wordBasis v n (.gen true))),
        mat_comp _ (tensorBasis (wordBasis v n (.gen true)) (wordBasis v n u)), LinearMap.rTensor,
        LinearMap.lTensor, mat_map, mat_map, hf, mat_id, tensorHom_id, id_tensorHom]
      exact hr
    · refine mat_injective (tensorBasis (wordBasis v n (.gen true)) (wordBasis v n u))
        (tensorBasis (wordBasis v n w) (wordBasis v n (.gen true))) ?_
      rw [mat_comp _ (tensorBasis (wordBasis v n (.gen true)) (wordBasis v n w)),
        mat_comp _ (tensorBasis (wordBasis v n u) (wordBasis v n (.gen true))), LinearMap.rTensor,
        LinearMap.lTensor, mat_map, mat_map, hf, mat_id, tensorHom_id, id_tensorHom]
      exact hl
  exact ⟨ObjectProperty.homMk ⟨f, h⟩, hom_ext hf⟩

/-- A word whose comodule is isomorphic to an object. -/
noncomputable def toWord (X : SLnVector.VectorCat v n) : Word Bool :=
  (exists_word X).choose

/-- An isomorphism of an object with the comodule of its word. -/
noncomputable def toWordIso (X : SLnVector.VectorCat v n) :
    X ≅ comodule v n (toWord X) :=
  (exists_word X).choose_spec.some

variable (v n)

/-- The functor from the official category to the category of words. -/
noncomputable def wordFunctor : SLnVector.VectorCat v n ⥤ SLnSkein.VectorCat ℂ n v where
  obj X := ⟨toWord X⟩
  map {X Y} f := wordHom ((toWordIso X).inv ≫ f ≫ (toWordIso Y).hom)
  map_id X := by rw [Category.id_comp, Iso.inv_hom_id, wordHom_id]
  map_comp f g := by rw [← wordHom_comp]; simp

/-- The functor keeps tensor products. -/
noncomputable def wordFunctorCore : (wordFunctor v n).CoreMonoidal where
  εIso := wordIso (u := .unit) (toWordIso (𝟙_ _))
  μIso X Y := wordIso (u := .tensor (toWord X) (toWord Y))
    ((toWordIso X ⊗ᵢ toWordIso Y).symm ≪≫ toWordIso (X ⊗ Y))
  μIso_hom_natural_left {X Y} f Z := by
    change wordHom _ ▷ (⟨toWord Z⟩ : SLnSkein.VectorCat ℂ n v) ≫ wordHom _ =
      wordHom _ ≫ wordHom _
    rw [← wordHom_whiskerRight, ← wordHom_comp, ← wordHom_comp]
    refine congrArg wordHom ?_
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc]
    simp
  μIso_hom_natural_right {X Y} Z f := by
    change (⟨toWord Z⟩ : SLnSkein.VectorCat ℂ n v) ◁ wordHom _ ≫ wordHom _ =
      wordHom _ ≫ wordHom _
    rw [← wordHom_whiskerLeft, ← wordHom_comp, ← wordHom_comp]
    refine congrArg wordHom ?_
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc]
    simp
  associativity X Y Z := by
    change wordHom _ ▷ (⟨toWord Z⟩ : SLnSkein.VectorCat ℂ n v) ≫ wordHom _ ≫ wordHom _ =
      (α_ (⟨toWord X⟩ : SLnSkein.VectorCat ℂ n v) ⟨toWord Y⟩ ⟨toWord Z⟩).hom ≫
        (⟨toWord X⟩ : SLnSkein.VectorCat ℂ n v) ◁ wordHom _ ≫ wordHom _
    rw [← wordHom_whiskerRight, ← wordHom_whiskerLeft, ← wordHom_associator, ← wordHom_comp,
      ← wordHom_comp, ← wordHom_comp, ← wordHom_comp]
    refine congrArg wordHom ?_
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    rw [associator_naturality_assoc]
  left_unitality X := by
    change (λ_ (⟨toWord X⟩ : SLnSkein.VectorCat ℂ n v)).hom =
      wordHom _ ▷ (⟨toWord X⟩ : SLnSkein.VectorCat ℂ n v) ≫ wordHom _ ≫ wordHom _
    rw [← wordHom_whiskerRight, ← wordHom_leftUnitor, ← wordHom_comp, ← wordHom_comp]
    refine congrArg wordHom ?_
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.id_comp,
      id_tensorHom, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  right_unitality X := by
    change (ρ_ (⟨toWord X⟩ : SLnSkein.VectorCat ℂ n v)).hom =
      (⟨toWord X⟩ : SLnSkein.VectorCat ℂ n v) ◁ wordHom _ ≫ wordHom _ ≫ wordHom _
    rw [← wordHom_whiskerLeft, ← wordHom_rightUnitor, ← wordHom_comp, ← wordHom_comp]
    refine congrArg wordHom ?_
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.id_comp,
      tensorHom_id, rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The functor sends braidings by the r-form to braidings. -/
@[instance_reducible]
noncomputable def wordFunctorBraided : (wordFunctor v n).Braided where
  toMonoidal := (wordFunctorCore v n).toMonoidal
  braided X Y := by
    change wordHom _ ≫ wordHom _ =
      (β_ (⟨toWord X⟩ : SLnSkein.VectorCat ℂ n v) ⟨toWord Y⟩).hom ≫ wordHom _
    rw [← wordHom_braiding, ← wordHom_comp, ← wordHom_comp]
    refine congrArg wordHom ?_
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
    exact BraidedCategory.braiding_naturality_assoc _ _ _

/-- **The ribbon category of the vector representation.** A faithful ribbon functor from the mirror
image of the official category, which has the reverse braiding and the inverse twist, to the
category of words sends the vector comodule to a strand. Every word is the image of an object up to
isomorphism. The functor is full if `v` is not a root of unity. -/
theorem exists_ribbonFunctor : ∃ (F : SLnVector.VectorCat v n ⥤
    SLnSkein.VectorCat ℂ n v)
    (_ : @Functor.Braided _ _ _ (@reverseBraiding _ _ _ (SLnVector.VectorCat.braidedCategory v n))
      _ _ _ _ F),
    TensorCat.IsRibbonFunctor F (SLnVector.VectorCat.twist v n).symm
      (SLnSkein.VectorCat.twist ℂ n v) ∧ F.Faithful ∧ F.EssSurj ∧
      ((∀ m : ℕ, 0 < m → v ^ m ≠ 1) → F.Full) ∧
      Nonempty (F.obj (SLnVector.VectorCat.strand v n) ≅ ⟨.gen true⟩) := by
  refine ⟨wordFunctor v n, wordFunctorBraided v n, ⟨isRibbon_symm v n,
    SLnSkein.VectorCat.isRibbon_twist v, fun X => ?_⟩, ⟨fun {X Y f g} h => ?_⟩, ⟨fun X => ?_⟩,
    fun hv => ⟨fun {X Y} g => ?_⟩, ⟨wordIso (w := .gen true) (toWordIso _).symm⟩⟩
  · refine Eq.trans (congrArg wordHom ?_) (wordHom_twist (toWord X))
    rw [Iso.inv_comp_eq]
    exact ((SLnVector.VectorCat.twist v n).inv.naturality (toWordIso X).hom).symm
  · have h' := wordHom_injective h
    rwa [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right] at h'
  · exact ⟨comodule v n X.word, ⟨wordIso (w := X.word) (toWordIso _).symm⟩⟩
  · obtain ⟨h, rfl⟩ := wordHom_surjective hv g
    exact ⟨(toWordIso X).hom ≫ h ≫ (toWordIso Y).inv, congrArg wordHom (by simp)⟩

variable {v n}

/-- For `v = 1` a crossing exchanges its two strands. -/
theorem crossing_one (x y : Bool) :
    (SLnSkein.crossing (1 : ℂˣ) x y : strandObj ℂ n ⊗ strandObj ℂ n ≅ _).hom =
      RMat.perm Prod.swap := by
  ext ⟨a, b⟩ ⟨c, d⟩
  change crossWeight (1 : ℂˣ) x y a b c d = if (b, a) = (c, d) then 1 else 0
  rw [crossWeight]
  split_ifs with h h' h'
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    simp [rPos, posSwap, posStay, qParam]
  · rw [rPos, if_neg fun e => h' (Prod.ext e.1.symm e.2.symm)]
    simp [posStay, qParam]
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    simp [mixNeg_apply, qParam]
  · rw [mixNeg_apply, if_neg fun e => h' (Prod.ext e.2 e.1)]
    simp [qParam]

/-- For `v = 1` every matrix is natural. -/
theorem isNatural_one (g : strandObj ℂ n ⟶ strandObj ℂ n) :
    (vectorBraiding (R := ℂ) n 1).IsNatural (u := .gen true) (w := .gen true) g := by
  have key (a b : Bool) (X Y : strandObj ℂ n ⊗ strandObj ℂ n ⟶ strandObj ℂ n ⊗ strandObj ℂ n)
      (h : ∀ p q : Fin n × Fin n, X p q = Y p.swap q.swap) :
      X ≫ (SLnSkein.crossing 1 a b).hom = (SLnSkein.crossing 1 a b).hom ≫ Y := by
    rw [crossing_one]
    refine RMat.hom_ext fun p q => ?_
    refine (RMat.comp_perm_apply X _ (Prod.swap : Fin n × Fin n → Fin n × Fin n)
      Prod.swap_swap Prod.swap_swap p q).trans (Eq.trans ?_ (RMat.perm_comp_apply _ Y p q).symm)
    rw [h, Prod.swap_swap]
  exact ⟨fun a => key true a _ _ fun p q => by
      rw [RMat.whiskerRight_apply, RMat.whiskerLeft_apply]
      rfl,
    fun a => key a true _ _ fun p q => by
      rw [RMat.whiskerRight_apply, RMat.whiskerLeft_apply]
      rfl⟩

/-- For `v = 1` every matrix is a morphism of a strand. -/
noncomputable def strandHom (g : strandObj ℂ n ⟶ strandObj ℂ n) :
    (⟨.gen true⟩ : SLnSkein.VectorCat ℂ n 1) ⟶ ⟨.gen true⟩ :=
  ⟨⟨g, isNatural_one g⟩, GenBraiding.NatObj.hom_ext (by
    change ((vectorBraiding (R := ℂ) n 1).t true).hom ≫ g =
      g ≫ ((vectorBraiding (R := ℂ) n 1).t true).hom
    rw [vectorBraiding_t, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])⟩

/-- The diagonal torus acts on the vector comodule by diagonal matrices. -/
theorem act_torusChar_apply {q : ℂˣ} (d : Fin n → ℂ) (hd : ∏ i, d i = 1) (x : Fin n → ℂ)
    (j : Fin n) : (act (VerlindeSL.torusChar q d hd).toLinearMap (OqSL.vectorComodule q n) x :
      Fin n → ℂ) j = d j * x j := by
  have h : act (VerlindeSL.torusChar q d hd).toLinearMap (OqSL.vectorComodule q n) =
      (LinearMap.pi fun j => d j • LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) := by
    refine (Pi.basisFun ℂ (Fin n)).ext fun l => funext fun j => ?_
    rw [Pi.basisFun_apply, VerlindeSL.act_vectorComodule_single, Finset.sum_eq_single l]
    · obtain rfl | h := eq_or_ne j l
      · simp [VerlindeSL.torusChar_x]
      · simp [h]
    · intro s _ hs
      rw [AlgHom.toLinearMap_apply, VerlindeSL.torusChar_x, if_neg hs, zero_smul]
    · exact fun h => absurd (Finset.mem_univ l) h
  rw [h]
  rfl

/-- A map of comodules multiplies each vector of the standard basis of the vector comodule by a
number. -/
theorem exists_apply_single {q : ℂˣ} (f : OqSL.vectorComodule q n ⟶ OqSL.vectorComodule q n)
    (i : Fin n) :
    ∃ t : ℂ, Hom.toLinearMap f (Pi.single i 1 : Fin n → ℂ) = t • (Pi.single i 1 : Fin n → ℂ) := by
  refine ⟨(Hom.toLinearMap f (Pi.single i 1 : Fin n → ℂ) : Fin n → ℂ) i, funext fun j => ?_⟩
  by_cases hij : j = i
  · rw [hij, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [Pi.smul_apply, Pi.single_eq_of_ne hij, smul_zero]
  obtain ⟨d, hd, hne⟩ := VerlindeSL.exists_torus_ne (μ := Pi.single i 1) (μ' := Pi.single j 1)
    (by rw [Finset.sum_pi_single', Finset.sum_pi_single']; simp) fun h => by
      simpa [Ne.symm hij] using congrFun h i
  have h' := LinearMap.congr_fun (act_comm (VerlindeSL.torusChar q d hd).toLinearMap f)
    (Pi.single i 1 : Fin n → ℂ)
  have hi : act (VerlindeSL.torusChar q d hd).toLinearMap (OqSL.vectorComodule q n)
      (Pi.single i 1 : Fin n → ℂ) = d i • (Pi.single i 1 : Fin n → ℂ) := funext fun l => by
    rw [act_torusChar_apply]
    obtain rfl | h := eq_or_ne l i
    · simp
    · simp [h]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hi, map_smul] at h'
  have hj := congrFun h' j
  rw [act_torusChar_apply] at hj
  exact (mul_eq_mul_right_iff.1 hj).resolve_left (by simpa [Pi.single_apply] using hne)

/-- Maps of the vector comodule commute. -/
theorem comp_comm_vectorComodule {q : ℂˣ}
    (f g : OqSL.vectorComodule q n ⟶ OqSL.vectorComodule q n) : f ≫ g = g ≫ f := by
  refine FDComod.hom_ext ((Pi.basisFun ℂ (Fin n)).ext fun i => ?_)
  obtain ⟨s, hs⟩ := exists_apply_single f i
  obtain ⟨t, ht⟩ := exists_apply_single g i
  rw [Pi.basisFun_apply]
  change Hom.toLinearMap g (Hom.toLinearMap f _) = Hom.toLinearMap f (Hom.toLinearMap g _)
  rw [hs, ht, map_smul, map_smul, hs, ht, smul_comm]

/-- For `v = 1` and `n ≥ 2` no functor that sends the vector comodule to a strand is full. -/
theorem not_full_of_iso (F : SLnVector.VectorCat 1 (n + 2) ⥤ SLnSkein.VectorCat ℂ (n + 2) 1)
    (e : F.obj (SLnVector.VectorCat.strand 1 (n + 2)) ≅ ⟨.gen true⟩) : ¬ F.Full := fun _ => by
  let a (i j : Fin (n + 2)) : strandObj ℂ (n + 2) ⟶ strandObj ℂ (n + 2) := Matrix.single i j 1
  obtain ⟨f, hf⟩ := F.map_surjective (e.hom ≫ strandHom (a 0 1) ≫ e.inv)
  obtain ⟨g, hg⟩ := F.map_surjective (e.hom ≫ strandHom (a 1 0) ≫ e.inv)
  have h : f ≫ g = g ≫ f := ObjectProperty.hom_ext _ (comp_comm_vectorComodule f.hom g.hom)
  have hF := congrArg F.map h
  rw [F.map_comp, F.map_comp, hf, hg] at hF
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left] at hF
  simp only [← Category.assoc, Iso.cancel_iso_inv_right] at hF
  have ha : (a 0 1 ≫ a 1 0) 0 0 = (a 1 0 ≫ a 0 1) 0 0 := congrArg (fun k => k.1.1 0 0) hF
  rw [RMat.comp_apply, RMat.comp_apply] at ha
  simp [a, Matrix.single_apply] at ha

end Published3.Links.SLnVector
