import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.Lemmas.SmallIndexSubfactors.GHJ.Objects

/-!
# The six even bimodules of the subfactor of index `3 + √3`

Let a full faithful linear monoidal functor carry the connections of `A₁₁` to itself into a
category with a Frobenius class whose generator is the image of the connection `V`. Splitting the
images of `1` and of the flip off the images of `U`, `V` and of their products with the flip
gives six objects of the class, one for each even vertex of the path, and their multiplications
with the generator.

## Main statements

* `SmallIndexSubfactors.GHJ.hasMultiplicity_of_retract`: a direct summand of an object with
  multiplicities has multiplicities.
* `SmallIndexSubfactors.GHJ.exists_evenObjects`: the six objects and their properties.
-/

open CategoryTheory Limits MonoidalCategory Module Subfactor

namespace SmallIndexSubfactors

namespace GHJ

universe v u

section Retract

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [HasBinaryBiproducts C]
  {K : ObjectProperty C} (hK : K.IsSchurClass ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → C}

include hK in
/-- A member that is a retract of a sum of members of an orthonormal family is such a sum. -/
theorem hasMultiplicity_of_retract (hT : ∀ a, K (T a))
    (horth : ∀ a b, finrank ℂ (T a ⟶ T b) = if a = b then 1 else 0) {Z Z' : C} {n : ι → ℕ}
    (h : K.HasMultiplicity ℂ T n Z') (r : Retract Z Z') (hZ : K Z) :
    K.HasMultiplicity ℂ T (fun a => finrank ℂ (T a ⟶ Z)) Z := by
  obtain ⟨Z₀, hZ₀, h0, hform⟩ := hK.exists_remainder hT horth hZ
  have hzero : IsZero Z₀ := by
    refine hK.isZero_of_finrank_end_eq_zero hZ₀ ?_
    have h1 : finrank ℂ (Z' ⟶ Z₀) = 0 := by
      simp [h.2 _ hZ₀, h0]
    have := hK.finite h.1 hZ₀
    have hle : finrank ℂ (Z ⟶ Z₀) ≤ finrank ℂ (Z' ⟶ Z₀) :=
      LinearMap.finrank_le_finrank_of_injective (f := Linear.leftComp ℂ Z₀ r.r) fun f g hfg => by
        have h2 := congrArg (fun φ => r.i ≫ φ) hfg
        simpa using h2
    have h3 := hform Z₀ hZ₀
    omega
  refine ⟨hZ, fun W hW => ?_⟩
  have : Subsingleton (Z₀ ⟶ W) := ⟨fun f g => hzero.eq_of_src f g⟩
  rw [hform W hW, finrank_zero_of_subsingleton, add_zero]

end Retract

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C] {K : ObjectProperty C} {G : C}

/-- The numbers of paths of length two between the six even bimodules. -/
def evenTable (a b : Fin 6) : ℕ :=
  algebraCount (evenVertex a) (evenVertex b)

variable (K G) in
/-- Six orthonormal members, one for each even vertex of `A₁₁`, with their products with the
generator, all of them summands of its third power. -/
structure IsEvenObjects (T : Fin 6 → C) : Prop where
  /-- They are members. -/
  prop : ∀ a, K (T a)
  /-- They are orthonormal. -/
  orth : ∀ a b, finrank ℂ (T a ⟶ T b) = if a = b then 1 else 0
  /-- The first is the unit. -/
  unit : Nonempty (T 0 ≅ 𝟙_ C)
  /-- The products with the generator on the right. -/
  right : ∀ a, K.HasMultiplicity ℂ T (evenTable a) (T a ⊗ G)
  /-- The products with the generator on the left. -/
  left : ∀ a b, finrank ℂ (G ⊗ T a ⟶ T b) = evenTable a b
  /-- They are summands of the third power of the generator. -/
  cube : ∀ a, Nonempty (Retract (T a) ((G ⊗ G) ⊗ G))

/-- The six connections from which the six objects are split off. -/
noncomputable def parent : Fin 6 → ConnCat source :=
  ![𝟙_ (ConnCat source), adjacencyObj, flipObj ⊗ algebraObj, algebraObj,
    flipObj ⊗ adjacencyObj, flipObj]

/-- Multiplication by `V` on the two sides gives the same rows on the six connections. -/
theorem row_algebraObj_tensor_parent (i : Fin 6) (c : Fin 11) :
    row (algebraObj ⊗ parent i) c = row (parent i ⊗ algebraObj) c := by
  rw [row_tensor_algebraObj, row, edgeCount_tensorObj]
  fin_cases i <;>
    simp only [parent, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      row, edgeCount_tensorObj, edgeCount_tensorUnit, edgeCount_flipObj, edgeCount_adjacencyObj,
      edgeCount_algebraObj] <;>
    revert c <;> decide +kernel

variable (hK : K.IsFrobeniusClass ℂ G) (Φ : ConnCat source ⥤ C) [Φ.Monoidal] [Φ.Additive]
  [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful] (hΦ : ∀ d, K (Φ.obj d))

omit [HasBinaryBiproducts C] [MonoidalCategory C] [Φ.Monoidal] in
/-- The morphisms between images are counted by the rows. -/
theorem finrank_map_hom (d d' : ConnCat source) :
    finrank ℂ (Φ.obj d ⟶ Φ.obj d') = ∑ b, row d b * row d' b :=
  (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ (X := d) (Y := d'))
    ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq.symm.trans (finrank_hom_eq_sum_row d d')

variable (K) in
/-- `W` behaves at the vertex `a` of the path: `Hom (W, Φ d)` reads off the row of `d` there, and
morphisms into `W` are read off at `a` from those into the six connections. -/
structure IsVertexObject (W : C) (a : Fin 11) : Prop where
  /-- It is a member. -/
  prop : K W
  /-- The morphisms out of it. -/
  hom : ∀ d, finrank ℂ (W ⟶ Φ.obj d) = row d a
  /-- The morphisms into it. -/
  into : ∀ (W' : C) (f : Fin 11 → ℕ), K W' →
    (∀ i, finrank ℂ (W' ⟶ Φ.obj (parent i)) = ∑ b, row (parent i) b * f b) →
      finrank ℂ (W' ⟶ W) = f a
  /-- It is a summand of an image. -/
  retract : ∃ d, Nonempty (Retract W (Φ.obj d))

include hΦ in
omit [HasBinaryBiproducts C] [MonoidalCategory C] [Φ.Monoidal] in
/-- The image of a connection with a unit row. -/
theorem isVertexObject_map {i : Fin 6} {a : Fin 11}
    (hrow : ∀ b, row (parent i) b = if a = b then 1 else 0) :
    IsVertexObject K Φ (Φ.obj (parent i)) a where
  prop := hΦ _
  hom d := by simp [finrank_map_hom, hrow]
  into W' f _ h := by simp [h i, hrow]
  retract := ⟨parent i, ⟨Retract.refl _⟩⟩

include hK hΦ in
omit [Φ.Monoidal] in
/-- The complement of an image with a unit row in an image with a row of two vertices. -/
theorem exists_isVertexObject_complement {i i₀ : Fin 6} {a₀ a : Fin 11}
    (h₀ : ∀ b, row (parent i₀) b = if a₀ = b then 1 else 0)
    (h : ∀ b, row (parent i) b = (if a₀ = b then 1 else 0) + if a = b then 1 else 0)
    (hne : a₀ ≠ a) : ∃ W, IsVertexObject K Φ W a := by
  have hend : finrank ℂ (Φ.obj (parent i₀) ⟶ Φ.obj (parent i₀)) = 1 := by
    simp [finrank_map_hom, h₀]
  have hne' : finrank ℂ (Φ.obj (parent i₀) ⟶ Φ.obj (parent i)) ≠ 0 := by
    simp [finrank_map_hom, h₀, h, hne.symm]
  obtain ⟨W, hW, ⟨e⟩⟩ := hK.exists_iso_biprod (hΦ _) (hΦ _) hend hne'
  refine ⟨W, hW, fun d => ?_, fun W' f hW' hf => ?_, parent i,
    ⟨⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩⟩⟩
  · have h1 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) e (Iso.refl (Φ.obj d))
    rw [hK.finrank_biprod_hom (hΦ _) hW (hΦ d), finrank_map_hom, finrank_map_hom] at h1
    simp [h₀, h, add_mul, Finset.sum_add_distrib] at h1
    omega
  · have h1 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl W') e
    rw [hK.finrank_hom_biprod (hΦ _) hW hW', hf, hf] at h1
    simp [h₀, h, add_mul, Finset.sum_add_distrib] at h1
    omega

include hK hΦ in
/-- **The six even objects.** -/
theorem exists_evenObjects (e : Φ.obj algebraObj ≅ G) :
    ∃ T : Fin 6 → C, IsEvenObjects K G T := by
  have hu : ∀ b, row (parent 0) b = if 0 = b then 1 else 0 := row_tensorUnit
  have hf : ∀ b, row (parent 5) b = if 10 = b then 1 else 0 := row_flipObj
  have hV : ∀ a, ∃ W, IsVertexObject K Φ W (evenVertex a) := by
    intro a
    fin_cases a
    · exact ⟨_, isVertexObject_map Φ hΦ hu⟩
    · exact exists_isVertexObject_complement hK Φ hΦ (i := 1) hu row_adjacencyObj (by decide)
    · exact exists_isVertexObject_complement hK Φ hΦ (i := 2) hf row_flipObj_tensor_algebraObj
        (by decide)
    · exact exists_isVertexObject_complement hK Φ hΦ (i := 3) hu row_algebraObj (by decide)
    · exact exists_isVertexObject_complement hK Φ hΦ (i := 4) hf row_flipObj_tensor_adjacencyObj
        (by decide)
    · exact ⟨_, isVertexObject_map Φ hΦ hf⟩
  choose T hT using hV
  have horth : ∀ a b, finrank ℂ (T a ⟶ T b) = if a = b then 1 else 0 := by
    intro a b
    rw [(hT b).into (T a) (fun c => if evenVertex a = c then 1 else 0) (hT a).prop
      fun i => by simp [(hT a).hom]]
    exact if_congr ((show Function.Injective evenVertex by decide).eq_iff) rfl rfl
  have hKT : ∀ a, K (T a) := fun a => (hT a).prop
  have hmult : ∀ d, K.HasMultiplicity ℂ T (fun a => row d (evenVertex a)) (Φ.obj d) := by
    intro d
    refine ⟨hΦ d, fun W hW => ?_⟩
    rw [hK.toIsSchurClass.finrank_hom_eq_sum_of_finrank_end_eq hKT horth (hΦ d) ?_ hW]
    · simp [(hT _).hom]
    · simp only [(hT _).hom, finrank_map_hom, sum_row_mul, sq]
  have hG : ∀ d, Φ.obj d ⊗ G ≅ Φ.obj (d ⊗ algebraObj) := fun d =>
    whiskerLeftIso (Φ.obj d) e.symm ≪≫ Functor.Monoidal.μIso Φ d algebraObj
  have hG' : ∀ d, G ⊗ Φ.obj d ≅ Φ.obj (algebraObj ⊗ d) := fun d =>
    whiskerRightIso e.symm (Φ.obj d) ≪≫ Functor.Monoidal.μIso Φ algebraObj d
  have hTG : ∀ a b, finrank ℂ (T a ⊗ G ⟶ T b) = evenTable a b := by
    intro a b
    refine (hT b).into _ (algebraCount (evenVertex a)) (hK.prop_tensor (hKT a) hK.prop_gen)
      fun i => ?_
    rw [hK.finrank_tensorRight (hKT a) (hΦ _),
      ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl _) (hG _), (hT a).hom,
      row_tensor_algebraObj]
    exact Finset.sum_congr rfl fun b _ => by
      rw [algebraCount, algebraCount]; simp only [mul_comm (intertwiner b _)]
  have hunit : Nonempty (T 0 ≅ 𝟙_ C) := by
    have h1 : finrank ℂ (T 0 ⟶ Φ.obj (parent 0)) ≠ 0 := by
      rw [(hT 0).hom, hu]
      decide
    have h2 : finrank ℂ (Φ.obj (parent 0) ⟶ Φ.obj (parent 0)) = 1 := by
      simp [finrank_map_hom, hu]
    obtain ⟨i⟩ := hK.toIsSchurClass.nonempty_iso_of_finrank_ne_zero (hKT 0) (hΦ _)
      (by simp [horth]) h2 h1
    exact ⟨i ≪≫ (Functor.Monoidal.εIso Φ).symm⟩
  refine ⟨T, hKT, horth, hunit, fun a => ?_, fun a b => ?_, fun a => ?_⟩
  · obtain ⟨d, ⟨r⟩⟩ := (hT a).retract
    have r' : Retract (T a ⊗ G) (Φ.obj (d ⊗ algebraObj)) :=
      (r.map (tensorRight G)).trans (Retract.ofIso (hG d))
    have h1 := hasMultiplicity_of_retract hK.toIsSchurClass hKT horth (hmult (d ⊗ algebraObj))
      r' (hK.prop_tensor (hKT a) hK.prop_gen)
    convert h1 using 1
    funext b
    rw [← hTG a b]
    exact hK.finrank_comm (hK.prop_tensor (hKT a) hK.prop_gen) (hKT b)
  · refine (hT b).into _ (algebraCount (evenVertex a)) (hK.prop_tensor hK.prop_gen (hKT a))
      fun i => ?_
    rw [hK.finrank_tensorLeft (hKT a) (hΦ _),
      ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl _) (hG' _), (hT a).hom,
      row_algebraObj_tensor_parent, row_tensor_algebraObj]
    exact Finset.sum_congr rfl fun b _ => by
      rw [algebraCount, algebraCount]; simp only [mul_comm (intertwiner b _)]
  · have h3 : (G ⊗ G) ⊗ G ≅ Φ.obj ((algebraObj ⊗ algebraObj) ⊗ algebraObj) :=
      whiskerRightIso (whiskerRightIso e.symm G ≪≫ hG algebraObj) G ≪≫ hG _
    have hne : finrank ℂ (T a ⟶ Φ.obj ((algebraObj ⊗ algebraObj) ⊗ algebraObj)) ≠ 0 := by
      rw [(hT a).hom]
      simp only [row_tensor_algebraObj, row_algebraObj]
      revert a
      decide +kernel
    obtain ⟨Z, -, ⟨i⟩⟩ := hK.exists_iso_biprod (hKT a) (hΦ _) (by simp [horth]) hne
    exact ⟨(⟨biprod.inl ≫ i.inv, i.hom ≫ biprod.fst, by simp⟩ : Retract _ _).trans
      (Retract.ofIso h3.symm)⟩

end GHJ

end SmallIndexSubfactors
