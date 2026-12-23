/-
The centralizer of a modular subcategory of a Drinfeld centre as a minimal extension of super
vector spaces.
-/
import Canon.Lemmas.DrinfeldCenter.CentralizerForget
import Canon.Lemmas.DrinfeldCenter.HalfBraidingPair
import Canon.Lemmas.ModularExtension.Mext.FermionExtension
import Canon.Lemmas.ModularExtension.Mext.Invariant

/-!
# A fermion in the centralizer of a modular subcategory of a Drinfeld centre

Let `α` be a linear braided embedding of a braided fusion category `A` into the Drinfeld centre
of a category `F` such that every object of `F` is a retract of the underlying object of some
`α X`, and suppose that the centralizer `K'` of the image of `α` is a non-degenerate braided
fusion category; this holds for a modular `A` and a positive spherical `F`
(`TensorCat.DrinfeldCenter.isFusion_centralizer_essImage`).  An object of `K'` is determined
by its underlying object (`TensorCat.DrinfeldCenter.exists_iso_of_centralizer_essImage`).

Let moreover `J₁ J₂ : B ⥤ A` be monoidal functors from a braided fusion category `B` whose
images centralize each other and whose composites with `α` have isomorphic underlying objects
in `F`, with the underlying object of `J₁` full, and `ψ` an object of `B` with `ψ ⊗ ψ ≅ 𝟙`
such that the unit object and `ψ` are the only transparent simple objects of `B`.  Let `G` be
an object of `K'` with the underlying object of `α (J₁ ψ)`.  If every simple object of `A` that
centralizes `J₁ ψ` and `J₂ ψ` is a product `J₁ b ⊗ J₂ b'`, then every simple object of `K'`
that centralizes `G` is the unit object or `G`; if the braiding of `J₁ ψ` with itself is `-𝟙`,
the object `G` is a fermion and `K'` is a minimal extension of super vector spaces.

* `TensorCat.exists_comp_eq_smul_of_decomposition`,
  `TensorCat.nonempty_iso_of_retract_of_simple`: retracts of a direct sum whose endomorphisms
  are scalars.
* `TensorCat.DrinfeldCenter.nonempty_iso_unit_or_of_centralize`: the simple objects of `K'`
  that centralize `G`.
* `TensorCat.DrinfeldCenter.exists_isMinimalExtension_centralizer_essImage`: the minimal
  extension.
* `TensorCat.DrinfeldCenter.centralCharge_pow_sixteen_of_isMinimalExtension`,
  `TensorCat.DrinfeldCenter.exists_boson_of_centralCharge_eq_one`: when `K'` is a minimal
  extension of super vector spaces, the central charge of `A` is a sixteenth root of unity,
  and if it is `1` the centre has a boson in `K'` whose double braiding with the fermion
  is `-1`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Retract

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {F : Type u} [Category.{v} F] [Preadditive F] (Ψ : D ⥤ F) [Ψ.Additive]

/-- Let `V` be a non-zero object all of whose endomorphisms are scalars, and a retract of the
image under an additive functor `Ψ` of a direct sum.  Then the composite of `V ⟶ Ψ X`, the
projection to some summand, its inclusion and `Ψ X ⟶ V` is a non-zero multiple of the
identity. -/
theorem exists_comp_eq_smul_of_decomposition [Linear ℂ F] {I : Type w} {S : I → D} {X : D}
    (dec : Semisimple.Decomposition S X) {V : F} (hV : 𝟙 V ≠ 0)
    (hEnd : ∀ g : V ⟶ V, ∃ c : ℂ, g = c • 𝟙 V) (r : Retract V (Ψ.obj X)) :
    ∃ (j : Fin dec.n) (c : ℂ), c ≠ 0 ∧
      (r.i ≫ Ψ.map (dec.π j)) ≫ Ψ.map (dec.ι j) ≫ r.r = c • 𝟙 V := by
  choose c hc using fun j : Fin dec.n =>
    hEnd ((r.i ≫ Ψ.map (dec.π j)) ≫ Ψ.map (dec.ι j) ≫ r.r)
  by_contra hcon
  have h0 : ∀ j, c j = 0 := fun j => by
    by_contra hj
    exact hcon ⟨j, c j, hj, hc j⟩
  apply hV
  calc 𝟙 V = r.i ≫ Ψ.map (∑ j, dec.π j ≫ dec.ι j) ≫ r.r := by
        rw [dec.total, Ψ.map_id, Category.id_comp, r.retract]
    _ = ∑ j, (r.i ≫ Ψ.map (dec.π j)) ≫ Ψ.map (dec.ι j) ≫ r.r := by
        rw [Ψ.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Ψ.map_comp, Category.assoc, Category.assoc]
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hc j, h0 j, zero_smul]

/-- A non-zero retract of the image of a simple object under a full additive functor is
isomorphic to that image. -/
theorem nonempty_iso_of_retract_of_simple [HasKernels D] [Ψ.Full] {c : D} [Simple c] {V : F}
    (hV : 𝟙 V ≠ 0) (r : Retract V (Ψ.obj c)) : Nonempty (V ≅ Ψ.obj c) := by
  obtain ⟨q, hq⟩ := Ψ.map_surjective (r.r ≫ r.i)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Ψ.map_zero] at hq
    apply hV
    calc 𝟙 V = r.i ≫ (r.r ≫ r.i) ≫ r.r := by
          rw [Category.assoc, r.retract, Category.comp_id, r.retract]
      _ = 0 := by rw [← hq, zero_comp, comp_zero]
  have hiso : IsIso (r.r ≫ r.i) := by
    have : IsIso q := isIso_of_hom_simple hq0
    rw [← hq]
    infer_instance
  have hid : r.r ≫ r.i = 𝟙 (Ψ.obj c) := by
    rw [← cancel_epi (r.r ≫ r.i), Category.comp_id, Category.assoc, r.retract_assoc]
  exact ⟨⟨r.i, r.r, r.retract, hid⟩⟩

end Retract

namespace DrinfeldCenter

section Centralize

variable {F : Type u} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion ℂ A]
  (α : A ⥤ DrinfeldCenter F) [α.Braided] [α.Additive] [α.Linear ℂ] [α.Faithful]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]
  (J₁ J₂ : B ⥤ A) [J₁.Monoidal] [J₁.Additive] [J₂.Monoidal]

/-- **The objects of the centralizer that centralize the fermion.**  Let every object of `F` be
a retract of the underlying object of some `α X`, let the images of `J₁` and `J₂` centralize
each other and the underlying objects of `α (J₁ b)` and `α (J₂ b)` be isomorphic, let the
underlying object of `α ∘ J₁` be a full functor, and let the unit object and `ψ`, with
`ψ ⊗ ψ ≅ 𝟙`, be the only transparent simple objects of `B`.  Let every simple object of `A`
that centralizes `J₁ ψ` and `J₂ ψ` be a product `J₁ b ⊗ J₂ b'`, and `G` be an object of the
centre that centralizes the image of `α` and has the underlying object of `α (J₁ ψ)`.  Then an
object `Y` of the centre that centralizes the image of `α` and `G`, and whose underlying
object is non-zero with scalar endomorphisms, is isomorphic to the unit object or to `G`. -/
theorem nonempty_iso_unit_or_of_centralize
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((forget F).obj (α.obj X))))
    (hfull : (J₁ ⋙ α ⋙ forget F).Full) {ψ : B} (eψ : ψ ⊗ ψ ≅ 𝟙_ B)
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    (φ : ∀ b : B, (forget F).obj (α.obj (J₁.obj b)) ≅ (forget F).obj (α.obj (J₂.obj b)))
    (hcomm : ∀ c b : B, Centralize (J₁.obj c) (J₂.obj b))
    (hrefl : ∀ c b : B, Centralize (J₁.obj c) (J₁.obj b) → Centralize c b)
    (hdec : ∀ S : A, Simple S → Centralize (J₁.obj ψ) S → Centralize (J₂.obj ψ) S →
      ∃ b b' : B, Nonempty (S ≅ J₁.obj b ⊗ J₂.obj b'))
    {G : DrinfeldCenter F} (hG : centralizer α.essImage G)
    (u : (forget F).obj G ≅ (forget F).obj (α.obj (J₁.obj ψ)))
    {Y : DrinfeldCenter F} (hY : centralizer α.essImage Y) (hYG : Centralize Y G)
    (hV : 𝟙 ((forget F).obj Y) ≠ 0)
    (hEnd : ∀ g : (forget F).obj Y ⟶ (forget F).obj Y, ∃ c : ℂ, g = c • 𝟙 _) :
    Nonempty (Y ≅ 𝟙_ (DrinfeldCenter F)) ∨ Nonempty (Y ≅ G) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := A)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := A)
  have := IsLocallyFinite.hasKernels ℂ B
  let Ψ : B ⥤ F := J₁ ⋙ α ⋙ forget F
  -- the tensor squares of the fermions
  have e₀ : (forget F).obj G ⊗ (forget F).obj G ≅ 𝟙_ F :=
    (u ⊗ᵢ u) ≪≫ Functor.Monoidal.μIso Ψ ψ ψ ≪≫ Ψ.mapIso eψ ≪≫ (Functor.Monoidal.εIso Ψ).symm
  have e₁ : J₁.obj ψ ⊗ J₁.obj ψ ≅ 𝟙_ A :=
    Functor.Monoidal.μIso J₁ ψ ψ ≪≫ J₁.mapIso eψ ≪≫ (Functor.Monoidal.εIso J₁).symm
  have e₂ : J₂.obj ψ ⊗ J₂.obj ψ ≅ 𝟙_ A :=
    Functor.Monoidal.μIso J₂ ψ ψ ≪≫ J₂.mapIso eψ ≪≫ (Functor.Monoidal.εIso J₂).symm
  -- a simple summand `S` of an object over `Y` that `Y` does not avoid
  obtain ⟨X, ⟨r⟩⟩ := hdom ((forget F).obj Y)
  obtain ⟨dec⟩ := Semisimple.nonempty_decomposition_simpleClass_out (k := ℂ) X
  obtain ⟨j, c, hc0, hc⟩ := exists_comp_eq_smul_of_decomposition (α ⋙ forget F) dec hV hEnd r
  have hSs : Simple (dec.idx j).1.out := (dec.idx j).2
  have ha : r.i ≫ (α ⋙ forget F).map (dec.π j) ≠ 0 := by
    intro h0
    rw [h0, zero_comp] at hc
    exact hV ((smul_eq_zero.1 hc.symm).resolve_left hc0)
  -- the half-braidings of `G` and of `α (J₁ ψ)`, `α (J₂ ψ)` agree at the underlying object of `Y`
  have hU1 := (centralize_iff_of_iso u (hY _ (α.obj_mem_essImage (J₁.obj ψ)))).1 hYG
  have hU2 := (centralize_iff_of_iso (u ≪≫ φ ψ) (hY _ (α.obj_mem_essImage (J₂.obj ψ)))).1 hYG
  have hSG : Centralize (α.obj (dec.idx j).1.out) G := (hG _ (α.obj_mem_essImage _)).symm
  -- hence `S` centralizes `J₁ ψ` and `J₂ ψ`
  have hS1 : Centralize (J₁.obj ψ) (dec.idx j).1.out := by
    rcases Sixteen.centralize_or_anticentralize e₁ (dec.idx j).1.out with h | h
    · exact h
    · exfalso
      have h' := doubleBraiding_map_eq_smul α (doubleBraiding_symm_of_smul h)
      rw [neg_smul, one_smul] at h'
      exact ha (eq_zero_of_halfBraiding_eq_neg u e₀ hU1
        (whiskerRight_comp_halfBraiding_eq_neg_of_centralize u hSG h') _)
  have hS2 : Centralize (J₂.obj ψ) (dec.idx j).1.out := by
    rcases Sixteen.centralize_or_anticentralize e₂ (dec.idx j).1.out with h | h
    · exact h
    · exfalso
      have h' := doubleBraiding_map_eq_smul α (doubleBraiding_symm_of_smul h)
      rw [neg_smul, one_smul] at h'
      exact ha (eq_zero_of_halfBraiding_eq_neg (u ≪≫ φ ψ) e₀ hU2
        (whiskerRight_comp_halfBraiding_eq_neg_of_centralize (u ≪≫ φ ψ) hSG h') _)
  obtain ⟨b, b', ⟨s⟩⟩ := hdec _ hSs hS1 hS2
  -- the underlying object of `Y` is a retract of the underlying object of `α (J₁ (b ⊗ b'))`
  let t : (forget F).obj (α.obj (dec.idx j).1.out) ≅ Ψ.obj (b ⊗ b') :=
    (α ⋙ forget F).mapIso s ≪≫ (Functor.Monoidal.μIso (α ⋙ forget F) _ _).symm ≪≫
      whiskerLeftIso _ (φ b').symm ≪≫ Functor.Monoidal.μIso Ψ b b'
  let r' : Retract ((forget F).obj Y) (Ψ.obj (b ⊗ b')) :=
    { i := (r.i ≫ (α ⋙ forget F).map (dec.π j)) ≫ t.hom
      r := t.inv ≫ (c⁻¹ • ((α ⋙ forget F).map (dec.ι j) ≫ r.r))
      retract := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, Linear.comp_smul, hc, smul_smul,
          inv_mul_cancel₀ hc0, one_smul] }
  -- and of the underlying object of `α (J₁ c₀)` for a simple object `c₀`, hence isomorphic to it
  obtain ⟨dec'⟩ := Semisimple.nonempty_decomposition_simpleClass_out (k := ℂ) (b ⊗ b')
  obtain ⟨j', c', hc0', hc'⟩ := exists_comp_eq_smul_of_decomposition Ψ dec' hV hEnd r'
  have hc₀s : Simple (dec'.idx j').1.out := (dec'.idx j').2
  obtain ⟨w⟩ := nonempty_iso_of_retract_of_simple Ψ hV
    (⟨r'.i ≫ Ψ.map (dec'.π j'), c'⁻¹ • (Ψ.map (dec'.ι j') ≫ r'.r), by
      rw [Linear.comp_smul, hc', smul_smul, inv_mul_cancel₀ hc0', one_smul]⟩ :
      Retract ((forget F).obj Y) (Ψ.obj (dec'.idx j').1.out))
  -- `c₀` is transparent
  have hc₀ : mugerCenter B (dec'.idx j').1.out := by
    rw [mugerCenter_iff]
    intro b₀
    apply hrefl
    apply Centralize.of_map α
    have h1 := whiskerRight_comp_halfBraiding_of_centralize (φ b₀)
      (hY _ (α.obj_mem_essImage (J₁.obj b₀))) (hY _ (α.obj_mem_essImage (J₂.obj b₀)))
    exact (centralize_iff_of_iso (φ b₀) (Centralize.map α (hcomm _ b₀))).2
      (whiskerRight_comp_halfBraiding_of_iso (φ b₀) w h1)
  rcases hψ _ hc₀s hc₀ with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · left
    obtain ⟨φ', -⟩ := exists_iso_of_centralizer_essImage α hdom hY (centralizer_unit _)
      (w ≪≫ Ψ.mapIso i ≪≫ (Functor.Monoidal.εIso Ψ).symm)
    exact ⟨φ'⟩
  · right
    obtain ⟨φ', -⟩ := exists_iso_of_centralizer_essImage α hdom hY hG
      (w ≪≫ Ψ.mapIso i ≪≫ u.symm)
    exact ⟨φ'⟩

end Centralize

section Odd

variable {F : Type u} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F] {A : Type u₁} [Category.{v₁} A]
  (α : A ⥤ DrinfeldCenter F)

/-- The double braiding in the centre of an object `G` isomorphic to the image of the fermion
under a functor `j` from super vector spaces to the centralizer of the image of `α`, with an
object of the centralizer that is odd for `j`, is `-𝟙`. -/
theorem doubleBraiding_eq_neg_of_isOdd
    {j : SVec.1 ⥤ (centralizer α.essImage).FullSubcategory} {G : DrinfeldCenter F}
    (i : (j.obj SVec.fermion).obj ≅ G) {e : (centralizer α.essImage).FullSubcategory}
    (he : Sixteen.IsOdd j e) :
    (β_ G e.obj).hom ≫ (β_ e.obj G).hom = -𝟙 (G ⊗ e.obj) := by
  have h1 : (β_ (j.obj SVec.fermion).obj e.obj).hom ≫ (β_ e.obj (j.obj SVec.fermion).obj).hom =
      (-1 : ℂ) • 𝟙 ((j.obj SVec.fermion).obj ⊗ e.obj) := by
    rw [neg_one_smul]
    exact congrArg (·.hom) he
  have h2 := doubleBraiding_eq_smul_of_iso i (Iso.refl e.obj) h1
  rwa [neg_one_smul] at h2

end Odd

section Minimal

variable {F : Type u} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion ℂ A]
  (α : A ⥤ DrinfeldCenter F) [α.Braided] [α.Additive] [α.Linear ℂ] [α.Faithful]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]
  (J₁ J₂ : B ⥤ A) [J₁.Monoidal] [J₁.Additive] [J₂.Monoidal]

/-- **A centralizer in a Drinfeld centre as a minimal extension of super vector spaces.**  Let
every object of `F` be a retract of the underlying object of some `α X` for a braided functor
`α` to the centre of `F` whose centralizer is a fusion category with trivial Müger centre.  Let
`J₁ J₂ : B ⥤ A` and `ψ` be as in
`TensorCat.DrinfeldCenter.nonempty_iso_unit_or_of_centralize`, the braiding of `J₁ ψ` with
itself being `-𝟙`.  Then for every object `G` of the centre that centralizes the image of `α`
and has the underlying object of `α (J₁ ψ)` there is a braided functor from the category of
super vector spaces to the centralizer of the image of `α` that is a minimal extension and
sends the fermion to an object isomorphic to `G`. -/
theorem exists_isMinimalExtension_centralizer_essImage
    [IsFusion ℂ (centralizer α.essImage).FullSubcategory]
    (hKM : HasTrivialMugerCenter (centralizer α.essImage).FullSubcategory)
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((forget F).obj (α.obj X))))
    (hfull : (J₁ ⋙ α ⋙ forget F).Full) {ψ : B} (eψ : ψ ⊗ ψ ≅ 𝟙_ B)
    (hβ : (β_ (J₁.obj ψ) (J₁.obj ψ)).hom = -𝟙 (J₁.obj ψ ⊗ J₁.obj ψ))
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    (φ : ∀ b : B, (forget F).obj (α.obj (J₁.obj b)) ≅ (forget F).obj (α.obj (J₂.obj b)))
    (hcomm : ∀ c b : B, Centralize (J₁.obj c) (J₂.obj b))
    (hrefl : ∀ c b : B, Centralize (J₁.obj c) (J₁.obj b) → Centralize c b)
    (hdec : ∀ S : A, Simple S → Centralize (J₁.obj ψ) S → Centralize (J₂.obj ψ) S →
      ∃ b b' : B, Nonempty (S ≅ J₁.obj b ⊗ J₂.obj b'))
    {G : DrinfeldCenter F} (hG : centralizer α.essImage G)
    (u : (forget F).obj G ≅ (forget F).obj (α.obj (J₁.obj ψ))) :
    ∃ (j : SVec.1 ⥤ (centralizer α.essImage).FullSubcategory) (_ : j.Braided),
      IsMinimalExtension j ∧ Nonempty ((j.obj SVec.fermion).obj ≅ G) := by
  -- the braiding of `G` with itself
  have hβG : (β_ G G).hom = -𝟙 (G ⊗ G) := by
    refine braiding_self_eq_neg_of_iso u (hG _ (α.obj_mem_essImage _)) ?_
    have h1 := Functor.LaxBraided.braided (F := α) (J₁.obj ψ) (J₁.obj ψ)
    rw [hβ, Functor.map_neg, α.map_id, Preadditive.comp_neg, Category.comp_id] at h1
    rw [← cancel_mono (Functor.LaxMonoidal.μ α (J₁.obj ψ) (J₁.obj ψ)), ← h1,
      Preadditive.neg_comp, Category.id_comp]
  -- the tensor square of `G`
  obtain ⟨e, -⟩ := exists_iso_of_centralizer_essImage α hdom (centralizer_tensor hG hG)
    (centralizer_unit _)
    ((u ⊗ᵢ u) ≪≫ Functor.Monoidal.μIso (J₁ ⋙ α ⋙ forget F) ψ ψ ≪≫
      (J₁ ⋙ α ⋙ forget F).mapIso eψ ≪≫ (Functor.Monoidal.εIso (J₁ ⋙ α ⋙ forget F)).symm)
  have hc : ∀ Y : (centralizer α.essImage).FullSubcategory, Simple Y →
      Centralize Y (⟨G, hG⟩ : (centralizer α.essImage).FullSubcategory) →
      Nonempty (Y ≅ 𝟙_ (centralizer α.essImage).FullSubcategory) ∨
        Nonempty (Y ≅ (⟨G, hG⟩ : (centralizer α.essImage).FullSubcategory)) := by
    intro Y hYs hYc
    have hV : 𝟙 ((forget F).obj Y.obj) ≠ 0 := by
      intro h0
      apply id_nonzero Y
      apply ObjectProperty.hom_ext
      apply hom_ext
      exact h0
    have hEnd : ∀ g : (forget F).obj Y.obj ⟶ (forget F).obj Y.obj,
        ∃ c : ℂ, g = c • 𝟙 ((forget F).obj Y.obj) := by
      intro g
      obtain ⟨φ', hφ'⟩ := exists_map_eq_of_centralizer_essImage α hdom Y.property Y.property g
      obtain ⟨c, hc⟩ := FSymbol.exists_eq_smul_id_of_simple (k := ℂ) Y (ObjectProperty.homMk φ')
      refine ⟨c, ?_⟩
      have h1 : φ' = c • 𝟙 Y.obj := congrArg (·.hom) hc
      rw [← hφ', h1]
      rfl
    rcases nonempty_iso_unit_or_of_centralize α J₁ J₂ hdom hfull eψ hψ φ hcomm hrefl hdec hG u
      Y.property (Centralize.map (centralizer α.essImage).ι hYc) hV hEnd with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact Or.inl ⟨ObjectProperty.isoMk _ i⟩
    · exact Or.inr ⟨ObjectProperty.isoMk _ i⟩
  obtain ⟨j, hj, hmin, ⟨i⟩⟩ := exists_isMinimalExtension_of_fermion hKM
    (f := (⟨G, hG⟩ : (centralizer α.essImage).FullSubcategory)) (ObjectProperty.isoMk _ e)
    (ObjectProperty.hom_ext _ hβG) hc
  exact ⟨j, hj, hmin, ⟨(centralizer α.essImage).ι.mapIso i⟩⟩

end Minimal

section Main

variable {F : Type u} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F] [RigidCategory F] [PivotalCategoryB F]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A]
  (α : A ⥤ DrinfeldCenter F) [α.Braided] [α.Additive] [α.Linear ℂ] [α.Full] [α.Faithful]
  {θ' : 𝟭 A ≅ 𝟭 A}

/-- **The central charge of a modular subcategory of a Drinfeld centre whose centralizer is a
minimal extension of super vector spaces.**  Let `F` be a fusion category over `ℂ` with a
positive spherical structure and `α` a linear braided full embedding into its Drinfeld centre
of a modular category `A` with twist `θ'` that carries `θ'` to the twist of the centre.  If
some braided functor from the category of super vector spaces to the centralizer of the image
of `α` is a minimal extension, the multiplicative central charge of `A` is a sixteenth root of
unity. -/
theorem centralCharge_pow_sixteen_of_isMinimalExtension
    (h : IsPositiveSpherical maxCyclotomicReal.toReal F) (hA : IsModular ℂ θ')
    (hα : PreservesTwist α θ' (pivotalTwist (DrinfeldCenter F) pivotalIso pivotalIso_naturality))
    {j : SVec.1 ⥤ (centralizer α.essImage).FullSubcategory} [j.Braided]
    (hj : IsMinimalExtension j) : centralCharge (RingHom.id ℂ) θ' ^ 16 = 1 := by
  let _ := (centralizer α.essImage).rightRigidFullSubcategory
    fun _ hX => centralizer_of_exactPairing hX
  have h1 := centralCharge_mul_centralCharge_centralizer_essImage α h hA hα
  have h2 := hj.centralCharge_pow_sixteen (isPositiveTwist_restrictTwist_centralizer h α.essImage)
  have h3 := congrArg (· ^ 16) h1
  simp only [mul_pow, one_pow] at h3
  rwa [h2, mul_one] at h3

/-- **The boson of the centralizer when the central charge is trivial.**  Under the hypotheses
of `TensorCat.DrinfeldCenter.centralCharge_pow_sixteen_of_isMinimalExtension`, let `G` be an
object of the centre isomorphic to the image of the fermion.  If the multiplicative central
charge of `A` is `1`, the centre has an object `e` that centralizes the image of `α`, with
`e ⊗ e ≅ 𝟙`, whose braiding with itself is the identity and whose double braiding with `G` is
`-𝟙`. -/
theorem exists_boson_of_centralCharge_eq_one
    (h : IsPositiveSpherical maxCyclotomicReal.toReal F) (hA : IsModular ℂ θ')
    (hα : PreservesTwist α θ' (pivotalTwist (DrinfeldCenter F) pivotalIso pivotalIso_naturality))
    {j : SVec.1 ⥤ (centralizer α.essImage).FullSubcategory} [j.Braided]
    (hj : IsMinimalExtension j) {G : DrinfeldCenter F} (i : (j.obj SVec.fermion).obj ≅ G)
    (h1 : centralCharge (RingHom.id ℂ) θ' = 1) :
    ∃ e : DrinfeldCenter F, centralizer α.essImage e ∧
      Nonempty (e ⊗ e ≅ 𝟙_ (DrinfeldCenter F)) ∧ (β_ e e).hom = 𝟙 (e ⊗ e) ∧
      (β_ G e).hom ≫ (β_ e G).hom = -𝟙 (G ⊗ e) := by
  let _ := (centralizer α.essImage).rightRigidFullSubcategory
    fun _ hX => centralizer_of_exactPairing hX
  have h2 := centralCharge_mul_centralCharge_centralizer_essImage α h hA hα
  rw [h1, one_mul] at h2
  obtain ⟨e, -, hodd, hβ, ⟨t⟩⟩ := hj.exists_boson_of_centralCharge_eq_one
    (isPositiveTwist_restrictTwist_centralizer h α.essImage) h2
  exact ⟨e.obj, e.property, ⟨(centralizer α.essImage).ι.mapIso t⟩, congrArg (·.hom) hβ,
    doubleBraiding_eq_neg_of_isOdd α i hodd⟩

end Main

end DrinfeldCenter

end TensorCat
