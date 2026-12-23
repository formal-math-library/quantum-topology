/-
A realisation of the fusion rules of the group with two elements in the category of super
vector spaces, with trivial F-symbols and the Koszul sign as R-symbols, and the embedding of
super vector spaces in a braided category with such a realisation.
-/
import Canon.Lemmas.FSymbol.Normalized
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.FSymbol.Restrict
import Canon.Lemmas.ModularExtension.Sixteen.Data
import Canon.Lemmas.TensorCat.SVec
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The fusion data of super vector spaces

* `TensorCat.Sixteen.svecF`, `TensorCat.Sixteen.svecR`: the fusion data of `sVec` on the labels
  `ZMod 2`: trivial F-symbols, and the R-symbols of the Koszul sign.
* `TensorCat.Sixteen.eq_svec_of_rSymbol`: a unital realisation of the fusion rules of `ZMod 2`
  in a braided category in which the braiding of the object `X 1` with itself acts by `-1`
  has these F-symbols and R-symbols.
* `TensorCat.Sixteen.svecRealization`: such a realisation of `sVec`, by the unit object and the
  fermion; it generates `sVec`.
* `TensorCat.Sixteen.svecEmbedding Q`: the functor from `sVec` to a category with a
  realisation `Q` of the fusion rules of `ZMod 2`; it is linear, full and faithful, braided
  when `Q` is unital with `R^{11}_0 = -1` (`svecEmbeddingBraided`), sends the fermion to an
  object isomorphic to `Q.X 1`, and its essential image holds the objects with a
  decomposition into the objects of `Q`.
-/

namespace TensorCat.Sixteen

open CategoryTheory MonoidalCategory Limits

universe v u

/-- The F-symbols of super vector spaces on the labels `ZMod 2`: they are `1` on the
admissible labels. -/
def svecF : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℂ :=
  groupF fun _ _ _ => 1

/-- The Koszul sign: `-1` on two odd degrees and `1` otherwise. -/
def svecBraid (x y : ZMod 2) : ℂ :=
  if x = 1 ∧ y = 1 then -1 else 1

/-- The R-symbols of super vector spaces on the labels `ZMod 2`: the Koszul sign. -/
def svecR : ZMod 2 → ZMod 2 → ZMod 2 → ℂ :=
  groupR svecBraid

section Symbols

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- A unital realisation of the fusion rules of `ZMod 2` in a braided category, in which the
braiding of the object of the label `1` with itself acts by `-1`, has trivial F-symbols and
the Koszul sign as R-symbols. -/
theorem eq_svec_of_rSymbol (Q : FSymbol.Realization ℂ C (groupFusion (ZMod 2)))
    {ε : 𝟙_ C ≅ Q.X 0} (hu : Q.IsUnital 0 ε) (hr : Q.rSymbol 1 1 0 = -1) :
    Q.fSymbol = svecF ∧ Q.rSymbol = svecR := by
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hn := Q.fSymbol_normalized hu
  have hp := Q.fSymbol_pentagon
  have hs := Q.fSymbol_supported
  have hG := Q.fSymbol_isInverse
  -- the only F-symbol not fixed by the unit is `1`, by the hexagon equation
  have hν : Q.fSymbol 1 1 1 1 0 0 = 1 := by
    have hne : Q.fSymbol 1 1 1 1 0 0 ≠ 0 :=
      hG.ne_zero hs (show groupFusion (ZMod 2) 1 1 0 by decide)
        (show groupFusion (ZMod 2) 0 1 1 by decide) (by decide)
    have hex := Q.rSymbol_hexagon 1 1 1 1 0 0
    rw [Finset.sum_eq_single 0, hu.rSymbol_right 1, hr] at hex
    · refine mul_right_cancel₀ hne ?_
      linear_combination hex
    · intro y _ hy
      have hy1 : y = 1 := (hcases y).resolve_left hy
      subst hy1
      rw [hs.eq_zero (fun h => absurd h.2.2.1 (by decide)), zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ 0) h
  refine ⟨?_, ?_⟩
  · funext s t u v x y
    by_cases hadm : s + t = x ∧ t + u = y ∧ x + u = v
    · obtain ⟨rfl, rfl, rfl⟩ := hadm
      rw [svecF, groupF, if_pos ⟨rfl, rfl, rfl⟩]
      rcases hcases t with rfl | rfl
      · have h := hn s u (s + u) rfl
        simpa using h
      · rcases hcases s with rfl | rfl
        · have h := hn.left_unit hp hs hG hu.fusion_left (t := 1) (u := u) (y := 1 + u) rfl
          simpa using h
        · rcases hcases u with rfl | rfl
          · have h := hn.right_unit hp hs hG hu.fusion_right (s := 1) (t := 1) (x := 1 + 1) rfl
            simpa using h
          · exact hν
    · rw [svecF, groupF, if_neg hadm]
      refine hs.eq_zero fun h => hadm ⟨h.1, h.2.2.1, h.2.1⟩
  · funext s t u
    by_cases hadm : s + t = u
    · subst hadm
      rw [svecR, groupR, if_pos rfl, svecBraid]
      rcases hcases s with rfl | rfl
      · have h := hu.rSymbol_left t
        rw [if_neg (fun h' => absurd h'.1 (by decide))]
        simpa using h
      · rcases hcases t with rfl | rfl
        · have h := hu.rSymbol_right 1
          rw [if_neg (fun h' => absurd h'.2 (by decide))]
          simpa using h
        · rw [if_pos ⟨rfl, rfl⟩]
          exact hr
    · rw [svecR, groupR, if_neg hadm]
      exact Q.rSymbol_eq_zero hadm

end Symbols

section SVec

open Module

/-- The simple super vector space of a degree: the unit object in degree `0` and the fermion in
degree `1`. -/
noncomputable def svecObj (x : ZMod 2) : SVec.1 :=
  if x = 0 then 𝟙_ SVec.1 else SVec.fermion

theorem svecObj_zero : svecObj 0 = 𝟙_ SVec.1 :=
  if_pos rfl

theorem svecObj_one : svecObj 1 = SVec.fermion :=
  if_neg (by decide)

theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

instance simple_svecObj (x : ZMod 2) : Simple (svecObj x) := by
  rcases zmod_two_cases x with rfl | rfl
  · rw [svecObj_zero]
    infer_instance
  · rw [svecObj_one]
    infer_instance

/-- The tensor product of the simple super vector spaces of two degrees is the one of the sum
of the degrees. -/
theorem nonempty_svecObj_tensor_iso (s t : ZMod 2) :
    Nonempty (svecObj s ⊗ svecObj t ≅ svecObj (s + t)) := by
  rcases zmod_two_cases s with rfl | rfl
  · rw [svecObj_zero, zero_add]
    exact ⟨λ_ _⟩
  · rcases zmod_two_cases t with rfl | rfl
    · rw [svecObj_zero, add_zero]
      exact ⟨ρ_ _⟩
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl, svecObj_one, svecObj_zero]
      exact SVec.nonempty_fermion_tensor_fermion_iso_unit

/-- The simple super vector spaces of two different degrees are not isomorphic. -/
theorem eq_of_nonempty_svecObj_iso {s t : ZMod 2} (h : Nonempty (svecObj s ≅ svecObj t)) :
    s = t := by
  obtain ⟨e⟩ := h
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl
  · rfl
  · rw [svecObj_zero, svecObj_one] at e
    exact absurd ⟨e.symm⟩ SVec.not_nonempty_fermion_iso_unit
  · rw [svecObj_zero, svecObj_one] at e
    exact absurd ⟨e⟩ SVec.not_nonempty_fermion_iso_unit
  · rfl

/-- The category of super vector spaces has a unital realisation of the fusion rules of
`ZMod 2` by the unit object and the fermion, which generates it and has trivial F-symbols and
the Koszul sign as R-symbols. -/
theorem exists_svecRealization :
    ∃ (R : FSymbol.Realization ℂ SVec.1 (groupFusion (ZMod 2))) (ε : 𝟙_ SVec.1 ≅ R.X 0),
      R.IsUnital 0 ε ∧ R.Generates ∧ R.fSymbol = svecF ∧ R.rSymbol = svecR ∧ R.X = svecObj := by
  have := fun X Y : SVec.1 => IsLocallyFinite.finite_hom (k := ℂ) X Y
  have hone : ∀ s t u : ZMod 2, groupFusion (ZMod 2) s t u →
      finrank ℂ (svecObj u ⟶ svecObj s ⊗ svecObj t) = 1 := by
    intro s t u h
    obtain ⟨e⟩ := nonempty_svecObj_tensor_iso s t
    have : Simple (svecObj s ⊗ svecObj t) := Simple.of_iso e
    have h' : s + t = u := h
    subst h'
    exact (finrank_hom_simple_simple_eq_one_iff ℂ _ _).2 ⟨e.symm⟩
  have hzero : ∀ s t u : ZMod 2, ¬groupFusion (ZMod 2) s t u →
      finrank ℂ (svecObj u ⟶ svecObj s ⊗ svecObj t) = 0 := by
    intro s t u h
    obtain ⟨e⟩ := nonempty_svecObj_tensor_iso s t
    have : Simple (svecObj s ⊗ svecObj t) := Simple.of_iso e
    exact (finrank_hom_simple_simple_eq_zero_iff ℂ _ _).2
      ⟨fun i => h (eq_of_nonempty_svecObj_iso ⟨i ≪≫ e⟩).symm⟩
  obtain ⟨R, ε, hu, hg, hX⟩ := FSymbol.Realization.exists_of_simples (k := ℂ)
    (N := groupFusion (ZMod 2)) svecObj simple_svecObj
    (fun s t h => eq_of_nonempty_svecObj_iso h)
    (fun Z hZ => by
      rcases SVec.nonempty_iso_unit_or_fermion_of_simple Z with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
      · exact ⟨0, ⟨i ≪≫ eqToIso svecObj_zero.symm⟩⟩
      · exact ⟨1, ⟨i ≪≫ eqToIso svecObj_one.symm⟩⟩)
    0 ⟨eqToIso svecObj_zero.symm⟩
    (fun s t => by rw [groupFusion, zero_add])
    (fun s t => by rw [groupFusion, add_zero])
    hone hzero
  have h1 : R.X 1 = SVec.fermion := by rw [hX, svecObj_one]
  have hβ : (β_ (R.X 1) (R.X 1)).hom = -𝟙 (R.X 1 ⊗ R.X 1) := by
    rw [h1]
    exact SVec.braiding_fermion_fermion
  have hr : R.rSymbol 1 1 0 = -1 := by
    rw [FSymbol.Realization.rSymbol, hβ, Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, R.v_w 1 1 0 (by decide), ← neg_one_smul ℂ (𝟙 (R.X 0)), R.coeff_smul_id]
  obtain ⟨hF, hR⟩ := eq_svec_of_rSymbol R hu hr
  exact ⟨R, ε, hu, hg, hF, hR, hX⟩

/-- The realisation of the fusion rules of `ZMod 2` in the category of super vector spaces, by
the unit object and the fermion, with trivial F-symbols and the Koszul sign as R-symbols. -/
noncomputable def svecRealization : FSymbol.Realization ℂ SVec.1 (groupFusion (ZMod 2)) :=
  exists_svecRealization.choose

/-- The identification of the unit object with the object of the label `0` of the realisation
of super vector spaces. -/
noncomputable def svecRealizationUnit : 𝟙_ SVec.1 ≅ svecRealization.X 0 :=
  exists_svecRealization.choose_spec.choose

theorem svecRealization_isUnital : svecRealization.IsUnital 0 svecRealizationUnit :=
  exists_svecRealization.choose_spec.choose_spec.1

theorem svecRealization_generates : svecRealization.Generates :=
  exists_svecRealization.choose_spec.choose_spec.2.1

theorem svecRealization_fSymbol : svecRealization.fSymbol = svecF :=
  exists_svecRealization.choose_spec.choose_spec.2.2.1

theorem svecRealization_rSymbol : svecRealization.rSymbol = svecR :=
  exists_svecRealization.choose_spec.choose_spec.2.2.2.1

theorem svecRealization_X : svecRealization.X = svecObj :=
  exists_svecRealization.choose_spec.choose_spec.2.2.2.2

theorem svecRealization_X_one : svecRealization.X 1 = SVec.fermion := by
  rw [svecRealization_X, svecObj_one]

end SVec

section Embedding

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [HasFiniteBiproducts C]
  (Q : FSymbol.Realization ℂ C (groupFusion (ZMod 2)))

/-- The functor from super vector spaces to a category with a realisation of the fusion rules
of `ZMod 2`: the unit object and the fermion go to objects isomorphic to `Q.X 0` and `Q.X 1`,
and a morphism to the morphism with the same coefficients. -/
noncomputable def svecEmbedding : SVec.1 ⥤ C :=
  FSymbol.transferFunctor svecRealization Q svecRealization_generates

instance svecEmbedding_additive : (svecEmbedding Q).Additive :=
  FSymbol.transferFunctor_additive _ _ _

instance svecEmbedding_linear : (svecEmbedding Q).Linear ℂ :=
  FSymbol.transferFunctor_linear _ _ _

instance svecEmbedding_full : (svecEmbedding Q).Full :=
  FSymbol.transferFunctor_full _ _ _

instance svecEmbedding_faithful : (svecEmbedding Q).Faithful :=
  FSymbol.transferFunctor_faithful _ _ _

/-- The functor from super vector spaces to a braided category with a unital realisation of
the fusion rules of `ZMod 2` is braided, when the braiding of the object `Q.X 1` with itself
acts by `-1`. -/
@[instance_reducible]
noncomputable def svecEmbeddingBraided {ε : 𝟙_ C ≅ Q.X 0} (hu : Q.IsUnital 0 ε)
    (hr : Q.rSymbol 1 1 0 = -1) : (svecEmbedding Q).Braided :=
  FSymbol.transferFunctorBraided svecRealization Q svecRealization_generates
    (svecRealization_fSymbol.trans (eq_svec_of_rSymbol Q hu hr).1.symm)
    (svecRealization_rSymbol.trans (eq_svec_of_rSymbol Q hu hr).2.symm)
    svecRealization_isUnital hu

/-- The image of the fermion is isomorphic to the object of the label `1`. -/
noncomputable def svecEmbeddingObjFermion : (svecEmbedding Q).obj SVec.fermion ≅ Q.X 1 :=
  (svecEmbedding Q).mapIso (eqToIso svecRealization_X_one.symm) ≪≫
    FSymbol.transferFunctorObjIso svecRealization Q svecRealization_generates
      (svecRealization.single 1) (Q.single 1)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- Every object with a decomposition into the objects of the realisation is in the essential
image of the functor from super vector spaces. -/
theorem essImage_svecEmbedding {I : ZMod 2 → Type} [∀ s, Fintype (I s)] {Y : C}
    (d : Q.Decomp I Y) : (svecEmbedding Q).essImage Y := by
  have : HasFiniteBiproducts SVec.1 := IsLocallyFinite.hasFiniteBiproducts ℂ SVec.1
  exact ⟨svecRealization.sumObj I, ⟨FSymbol.transferFunctorObjIso svecRealization Q
    svecRealization_generates (svecRealization.sumDecomp I) d⟩⟩

end Embedding

section Restrict

/-- The labels of the unit object and of the fermion, indexed by the degrees. -/
def svecLabel {S : Type} (e p : S) (x : ZMod 2) : S :=
  if x = 0 then e else p

variable {S : Type} {N : S → S → S → Prop} {e p : S}

theorem svecLabel_zero (e p : S) : svecLabel e p 0 = e :=
  if_pos rfl

theorem svecLabel_one (e p : S) : svecLabel e p 1 = p :=
  if_neg (by decide)

theorem svecLabel_injective (hep : e ≠ p) : Function.Injective (svecLabel e p) := by
  intro x y h
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl
  · rfl
  · rw [svecLabel_zero, svecLabel_one] at h
    exact absurd h hep
  · rw [svecLabel_zero, svecLabel_one] at h
    exact absurd h.symm hep
  · rfl

/-- The fusion rules of `ZMod 2` are those of two labels `e` and `p`, when `e` is a unit for
the fusion rules and `p ⊗ p` has the only channel `e`. -/
theorem groupFusion_iff_svecLabel (hl : ∀ s t, N e s t ↔ s = t) (hr : ∀ s t, N s e t ↔ s = t)
    (hep : e ≠ p) (hpp : ∀ u, N p p u ↔ u = e) (s t u : ZMod 2) :
    groupFusion (ZMod 2) s t u ↔ N (svecLabel e p s) (svecLabel e p t) (svecLabel e p u) := by
  rcases zmod_two_cases s with rfl | rfl
  · rw [svecLabel_zero, hl, (svecLabel_injective hep).eq_iff, groupFusion, zero_add]
  · rcases zmod_two_cases t with rfl | rfl
    · rw [svecLabel_zero, hr, (svecLabel_injective hep).eq_iff, groupFusion, add_zero]
    · rw [svecLabel_one, hpp]
      rcases zmod_two_cases u with rfl | rfl
      · rw [svecLabel_zero]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [svecLabel_one]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h.symm hep⟩

/-- The labels `e` and `p` are closed under fusion. -/
theorem mem_range_svecLabel (hl : ∀ s t, N e s t ↔ s = t) (hr : ∀ s t, N s e t ↔ s = t)
    (hpp : ∀ u, N p p u ↔ u = e) (s t : ZMod 2) (x : S)
    (h : N (svecLabel e p s) (svecLabel e p t) x) : x ∈ Set.range (svecLabel e p) := by
  rcases zmod_two_cases s with rfl | rfl
  · rw [svecLabel_zero, hl] at h
    exact ⟨t, h⟩
  · rcases zmod_two_cases t with rfl | rfl
    · rw [svecLabel_zero, hr] at h
      exact ⟨1, h⟩
    · rw [svecLabel_one, hpp] at h
      exact ⟨0, by rw [svecLabel_zero, h]⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [Fintype S] (Q : FSymbol.Realization ℂ C N) {ε : 𝟙_ C ≅ Q.X e}

/-- The realisation of the fusion rules of `ZMod 2` by the objects of the labels `e` and `p`
of a unital realisation in which `p ⊗ p` has the only channel `e`. -/
def svecRestrict (hu : Q.IsUnital e ε) (hep : e ≠ p) (hpp : ∀ u, N p p u ↔ u = e) :
    FSymbol.Realization ℂ C (groupFusion (ZMod 2)) :=
  Q.restrict (svecLabel e p) (svecLabel_injective hep)
    (groupFusion_iff_svecLabel hu.fusion_left hu.fusion_right hep hpp)
    (mem_range_svecLabel hu.fusion_left hu.fusion_right hpp)

variable (hu : Q.IsUnital e ε) (hep : e ≠ p) (hpp : ∀ u, N p p u ↔ u = e)

/-- The restricted realisation is unital. -/
theorem svecRestrict_isUnital : (svecRestrict Q hu hep hpp).IsUnital 0 ε :=
  FSymbol.Realization.IsUnital.restrict Q (svecLabel e p) (svecLabel_injective hep)
    (groupFusion_iff_svecLabel hu.fusion_left hu.fusion_right hep hpp)
    (mem_range_svecLabel hu.fusion_left hu.fusion_right hpp) (e := 0) hu

/-- The R-symbol of the restricted realisation on the channel of `p ⊗ p`. -/
theorem svecRestrict_rSymbol [BraidedCategory C] :
    (svecRestrict Q hu hep hpp).rSymbol 1 1 0 = Q.rSymbol p p e :=
  rfl

/-- A decomposition of an object into copies of the objects of the labels `e` and `p` only is
a decomposition for the restricted realisation. -/
def svecRestrictDecomp {J : S → Type} [∀ s, Fintype (J s)] {Y : C} (d : Q.Decomp J Y)
    (hJ : ∀ s, s ≠ e → s ≠ p → IsEmpty (J s)) :
    (svecRestrict Q hu hep hpp).Decomp (fun x => J (svecLabel e p x)) Y where
  ι x i := d.ι (svecLabel e p x) i
  π x i := d.π (svecLabel e p x) i
  ι_π x i := d.ι_π (svecLabel e p x) i
  ι_π_of_ne x i j h := d.ι_π_of_ne (svecLabel e p x) i j h
  sum_π_ι := by
    rw [← d.sum_π_ι]
    refine Fintype.sum_of_injective (svecLabel e p) (svecLabel_injective hep) _ _
      (fun s hs => ?_) (fun _ => rfl)
    have := hJ s (fun h => hs ⟨0, by rw [svecLabel_zero, h]⟩)
      (fun h => hs ⟨1, by rw [svecLabel_one, h]⟩)
    exact Finset.sum_of_isEmpty _

end Restrict

end TensorCat.Sixteen
