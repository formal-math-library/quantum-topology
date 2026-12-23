import Canon.Lemmas.TensorCat.VecG.CoendHopf
import Canon.Lemmas.TensorCat.VecG.CoendPairing
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.TensorCat.CoendMonodromy

/-!
# The monodromies and the antipode map of the coend of graded vector spaces, as matrices

For a finite abelian group `G` and an abelian 3-cocycle `ζ` with trivial associator, the coend of
`VecG k ω` has the basis `e_g`, and its Hopf algebra is the group algebra.  In coordinates its
antipode is `e_g ↦ e_{g⁻¹}`, its right monodromy with an object multiplies
`e_g ⊗ x` by the value of the pairing at `g` and the degree of `x`, and its monodromy with
itself multiplies `e_g ⊗ e_h` by the value of the pairing at `g` and `h`.

* `TensorCat.VecG.coendMul`, `TensorCat.VecG.coendCounit`, `TensorCat.VecG.coendAntipode`: the
  structure.
* `TensorCat.VecG.coendRightMonodromy`, `TensorCat.VecG.coendMonodromyIso`: the monodromies.
-/

universe u

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- For a trivial associator the braiding scalars are multiplicative in the second variable. -/
theorem braid_mul_right (g h l : G) : ζ.1.2 g (h * l) = ζ.1.2 g h * ζ.1.2 g l := by
  have := ζ.2.2.1 g h l
  change (mulAbelianCocycles₃.toCocycle ζ).1 h l g * _ *
    (mulAbelianCocycles₃.toCocycle ζ).1 g h l =
    _ * (mulAbelianCocycles₃.toCocycle ζ).1 h g l * _ at this
  rw [h1, h1, h1, one_mul, mul_one, mul_one] at this
  rw [this, mul_comm]

/-- For a trivial associator the braiding with the unit is trivial. -/
theorem braid_one_right (g : G) : ζ.1.2 g 1 = 1 := by
  have := braid_mul_right ζ h1 g 1 1
  rw [mul_one] at this
  exact left_eq_mul.1 this

/-- The braiding of an object with `Y ⊗ Y∨` acts on the diagonal by `1`. -/
theorem mat_evaluation (L : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (p : L.ι × L.ι) (u : PUnit) :
    mat (ε_ (ᘁL : VecG k (mulAbelianCocycles₃.toCocycle ζ)) L) p u =
      if p.1 = p.2 then 1 else 0 := by
  change mat (evL L) p u = _
  rw [mat_evL, evLScalar_eq_one ζ h1, Units.val_one]

variable [Fintype G] [DecidableEq G]

omit h1 in
variable (k) in
/-- The multiplication of the coend, `e_g ⊗ e_h ↦ e_{gh}`: that of the group algebra. -/
noncomputable abbrev coendMul : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  shiftMul ζ 1

omit h1 in
theorem mat_coendMul (g h x : G) :
    mat (coendMul k ζ) (g, h) x = if g * h = x then 1 else 0 := by
  rw [coendMul, shiftMul, mat_smap]
  change (if g * h * 1⁻¹ = x then (1 : k) else 0) = _
  rw [inv_one, mul_one]

omit h1 in
/-- The entries of `i_L ⊗ i_M` followed by a morphism out of `F ⊗ F`. -/
theorem mat_tensorHom_coendι_comp {Z : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (t : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ Z)
    (L M : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (a a' : L.ι) (b b' : M.ι) (z : Z.ι) :
    mat ((coendι L ⊗ₘ coendι M) ≫ t) ((a, a'), (b, b')) z =
      if a = a' ∧ b = b' then mat t (L.deg a, M.deg b) z else 0 := by
  rw [mat_comp_apply]
  change ∑ q : G × G, _ = _
  rw [Finset.sum_eq_single (L.deg a, M.deg b)]
  · rw [mat_tensorHom, mat_coendι, mat_coendι]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
  · rintro ⟨g, h⟩ _ hq
    rw [mat_tensorHom, mat_coendι, mat_coendι]
    by_cases ha : a = a' ∧ L.deg a = g
    · by_cases hb : b = b' ∧ M.deg b = h
      · exact absurd (by rw [ha.2, hb.2]) hq
      · simp [hb]
    · simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The morphism `coendMul` is the multiplication of the coend. -/
theorem isDualCoendMul_coendMul
    (hF : IsDualCoend (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι) :
    IsDualCoendMul (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) hF (coendMul k ζ) := by
  exact (isDualCoendMul_iff_LM _).2 (tensorHom_coendι_comp_shiftMul ζ h1)

omit h1 in
variable (k) in
/-- The counit of the coend: `e_g ↦ 1`. -/
abbrev coendCounit : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
    𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  coendSum k ζ

/-- `coendCounit` composed with `i_L` is the evaluation. -/
theorem coendι_comp_coendCounit (L : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    coendι L ≫ coendCounit k ζ = ε_ (ᘁL : VecG k (mulAbelianCocycles₃.toCocycle ζ)) L := by
  apply hom_ext
  rintro ⟨a, b⟩ u
  rw [mat_coendι_comp, mat_coendSum, mat_evaluation ζ h1]
  exact if_congr eq_comm rfl rfl

omit h1 in
/-- The right monodromy of an object with the coend: `e_g ⊗ x` is multiplied by the value of
the pairing at `g` and the degree of `x`. -/
def coendRightMonodromy (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗ X ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗ X :=
  mono (Equiv.refl (G × X.ι)) (Obj.DegPreserving.refl _)
    (fun p : G × X.ι => (pairingScalar ζ p.1 (X.deg p.2) : k))

omit h1 in
theorem mat_coendRightMonodromy (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (g g' : G)
    (x x' : X.ι) : mat (coendRightMonodromy ζ X) (g, x) (g', x') =
      if (g, x) = (g', x') then (pairingScalar ζ g (X.deg x) : k) else 0 :=
  rfl

/-- `coendRightMonodromy` satisfies the equations of the right monodromy. -/
theorem whiskerRight_coendι_comp_coendRightMonodromy
    (L X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    coendι L ▷ X ≫ coendRightMonodromy ζ X =
      ((α_ L (dual L) X).hom ≫ L ◁ ((β_ (dual L) X).hom ≫ (β_ X (dual L)).hom) ≫
        (α_ L (dual L) X).inv) ≫ coendι L ▷ X := by
  rw [double_braiding_eq, associator_hom_eq, associator_inv_eq, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono]
  apply hom_ext
  rintro ⟨⟨a, b⟩, x⟩ (q : G × X.ι)
  rw [coendRightMonodromy, mat_comp_mono, mat_mono_comp, mat_whiskerRight, mat_whiskerRight]
  simp only [Equiv.trans_apply]
  change (if x = q.2 then mat (coendι L) (a, b) q.1 else 0) * _ =
    _ * if x = q.2 then mat (coendι L) (a, b) q.1 else 0
  by_cases hx : x = q.2
  · rw [if_pos hx, mat_coendι]
    by_cases ha : a = b ∧ L.deg a = q.1
    · obtain ⟨rfl, hg⟩ := ha
      rw [if_pos ⟨rfl, hg⟩]
      change (1 : k) * (pairingScalar ζ q.1 (X.deg q.2) : k) = _
      rw [← hg, ← hx, pairingScalar_eq_of_assoc ζ h1]
      simp [h1]
      rfl
    · rw [if_neg ha, zero_mul, mul_zero]
  · rw [if_neg hx, zero_mul, mul_zero]

omit h1 in
/-- The monodromy of the coend with itself: `e_g ⊗ e_h` is multiplied by the value of the
pairing at `g` and `h`. -/
def coendMonodromyIso : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≅
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  monoIso (Equiv.refl (G × G)) (Obj.DegPreserving.refl _)
    (fun p : G × G => pairingScalar ζ p.1 p.2)

/-- `coendMonodromyIso` satisfies the equations of the monodromy. -/
theorem tensorHom_coendι_comp_coendMonodromyIso
    (L M : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (coendι L ⊗ₘ coendι M) ≫ (coendMonodromyIso ζ).hom =
      ((α_ L (dual L) (M ⊗ dual M)).hom ≫
        L ◁ ((α_ (dual L) M (dual M)).inv ≫
          ((β_ (dual L) M).hom ≫ (β_ M (dual L)).hom) ▷ dual M ≫
          (α_ (dual L) M (dual M)).hom) ≫
        (α_ L (dual L) (M ⊗ dual M)).inv) ≫ (coendι L ⊗ₘ coendι M) := by
  rw [double_braiding_eq, associator_hom_eq, associator_inv_eq, associator_hom_eq,
    associator_inv_eq, mono_whiskerRight, mono_comp_mono, mono_comp_mono, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono]
  apply hom_ext
  rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ (q : G × G)
  rw [coendMonodromyIso, monoIso_hom, mat_comp_mono, mat_mono_comp]
  simp only [Equiv.trans_apply]
  change mat (coendι L ⊗ₘ coendι M) ((a, a'), (b, b')) q * _ =
    _ * mat (coendι L ⊗ₘ coendι M) ((a, a'), (b, b')) q
  rw [mat_tensorHom, mat_coendι, mat_coendι]
  by_cases ha : a = a' ∧ L.deg a = q.1
  · by_cases hb : b = b' ∧ M.deg b = q.2
    · obtain ⟨rfl, hg⟩ := ha
      obtain ⟨rfl, hh⟩ := hb
      rw [if_pos ⟨rfl, hg⟩, if_pos ⟨rfl, hh⟩]
      change (1 : k) * 1 * (pairingScalar ζ q.1 q.2 : k) = _
      rw [← hg, ← hh, pairingScalar_eq_of_assoc ζ h1]
      simp [h1]
      rfl
    · simp [hb]
  · simp [ha]

omit h1 in
/-- The antipode of the coend: `e_g ↦ e_{g⁻¹}`. -/
def coendAntipode : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≅
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  monoIso (Equiv.inv G) (fun _ => rfl) (fun _ => 1)

omit h1 in
theorem mat_coendAntipode (g h : G) :
    mat (coendAntipode ζ).hom g h = if g⁻¹ = h then (1 : k) else 0 :=
  rfl

/-- The unit `i_𝟙` of the coend is the basis vector `e_1`. -/
theorem coev_comp_coendι_one :
    (letI : HasLeftDual (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) :=
        LeftRigidCategory.leftDual (𝟙_ _)
     Functor.LaxMonoidal.ε (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) ≫
      (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))).map
        (η_ (ᘁ(𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) : VecG k (mulAbelianCocycles₃.toCocycle ζ))
          (𝟙_ _) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫ coendι (𝟙_ _)) =
    coendBasis k ζ 1 := by
  let I : VecG k (mulAbelianCocycles₃.toCocycle ζ) := 𝟙_ _
  change 𝟙 I ≫ (coevL I ≫ (ρ_ (dual I)).hom ≫ (λ_ (dual I)).inv) ≫ coendι I = _
  rw [Category.id_comp, rightUnitor_hom_eq, leftUnitor_inv_eq, mono_comp_mono]
  apply hom_ext
  rintro ⟨⟩ (g : G)
  rw [Category.assoc, mat_comp_apply]
  change ∑ q : PUnit × PUnit, _ = _
  rw [Finset.sum_eq_single (PUnit.unit, PUnit.unit)]
  · rw [mat_mono_comp, mat_coendBasis]
    simp only [h1, Units.val_one, one_mul]
    change (if (PUnit.unit : PUnit.{1}) = PUnit.unit then (1 : k) else 0) *
      (if (PUnit.unit : PUnit.{1}) = PUnit.unit ∧ (1 : G) = g then 1 else 0) = _
    simp [eq_comm]
  · rintro ⟨⟨⟩, ⟨⟩⟩ _ hq
    exact absurd rfl hq
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype G] [DecidableEq G] in
/-- The entries of the comultiplication tangle. -/
theorem mat_coendComulLeg_apply (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (a b : X.ι)
    (c c' d d' : X.ι) :
    mat (coendComulLeg X) (a, b) ((c, c'), (d, d')) =
      if a = c ∧ c' = d ∧ d' = b then 1 else 0 := by
  classical
  change mat ((ρ_ X).inv ▷ dual X ≫ (X ◁ coevL X) ▷ dual X ≫ (α_ X (dual X) X).inv ▷ dual X ≫
    (α_ (X ⊗ dual X) X (dual X)).hom) _ _ = _
  rw [VecG.mat_coendComulLeg ζ h1 X a b]
  exact if_congr (and_congr_left' eq_comm) rfl rfl

omit [Fintype G] [DecidableEq G] in
/-- The entries of the comultiplication followed by `γ ⊗ 1` and the multiplication. -/
theorem mat_coendComulLeg_comp {Z : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (t : (X ⊗ dual X) ⊗ (X ⊗ dual X) ⟶ Z) (a b : X.ι) (z : Z.ι) :
    mat (coendComulLeg X ≫ t) (a, b) z = ∑ c, mat t ((a, c), (c, b)) z := by
  rw [mat_comp_apply]
  change ∑ q : (X.ι × X.ι) × (X.ι × X.ι), _ = _
  simp only [Fintype.sum_prod_type, mat_coendComulLeg_apply ζ h1, ite_and, ite_mul, one_mul,
    zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel]

/-- The left antipode equation, in coordinates. -/
theorem coendComulLeg_comp_antipode_left
    (γ : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ))
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (a b : X.ι) (x : G) :
    mat (coendComulLeg X ≫ ((coendι X ≫ γ) ⊗ₘ coendι X) ≫ coendMul k ζ) (a, b) x =
      if b = a then mat γ (X.deg a) (x * (X.deg a)⁻¹) else 0 := by
  rw [show (coendι X ≫ γ) ⊗ₘ coendι X = (coendι X ⊗ₘ coendι X) ≫ (γ ⊗ₘ 𝟙 _) by
      rw [tensorHom_comp_tensorHom, Category.comp_id],
    Category.assoc, mat_coendComulLeg_comp ζ h1]
  have h : ∀ c : X.ι, mat ((coendι X ⊗ₘ coendι X) ≫ (γ ⊗ₘ 𝟙 _) ≫ coendMul k ζ) ((a, c), (c, b)) x =
      if a = c ∧ c = b then mat ((γ ⊗ₘ 𝟙 _) ≫ coendMul k ζ) (X.deg a, X.deg c) x else 0 :=
    fun c => mat_tensorHom_coendι_comp ζ
      (Z := coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ((γ ⊗ₘ 𝟙 _) ≫ coendMul k ζ) X X a c c b x
  simp only [h, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [show (if a = b then _ else (0 : k)) = if b = a then _ else 0 from if_congr eq_comm rfl rfl]
  refine if_congr Iff.rfl ?_ rfl
  rw [mat_comp_apply]
  change ∑ q : G × G, _ = _
  rw [Finset.sum_eq_single (x * (X.deg a)⁻¹, X.deg a)]
  · rw [mat_tensorHom, mat_coendMul, mat_id_apply_self]
    simp
  · rintro ⟨g, h⟩ _ hq
    rw [mat_tensorHom, mat_coendMul]
    by_cases hh : X.deg a = h
    · rw [if_neg, mul_zero]
      intro hx
      exact hq (by rw [← hx, hh, mul_inv_cancel_right])
    · rw [mat_id_apply_ne _ hh, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The right antipode equation, in coordinates. -/
theorem coendComulLeg_comp_antipode_right
    (γ : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ))
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (a b : X.ι) (x : G) :
    mat (coendComulLeg X ≫ (coendι X ⊗ₘ (coendι X ≫ γ)) ≫ coendMul k ζ) (a, b) x =
      if b = a then mat γ (X.deg a) ((X.deg a)⁻¹ * x) else 0 := by
  rw [show coendι X ⊗ₘ (coendι X ≫ γ) = (coendι X ⊗ₘ coendι X) ≫ (𝟙 _ ⊗ₘ γ) by
      rw [tensorHom_comp_tensorHom, Category.comp_id],
    Category.assoc, mat_coendComulLeg_comp ζ h1]
  have h : ∀ c : X.ι, mat ((coendι X ⊗ₘ coendι X) ≫ (𝟙 _ ⊗ₘ γ) ≫ coendMul k ζ) ((a, c), (c, b)) x =
      if a = c ∧ c = b then mat ((𝟙 _ ⊗ₘ γ) ≫ coendMul k ζ) (X.deg a, X.deg c) x else 0 :=
    fun c => mat_tensorHom_coendι_comp ζ
      (Z := coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ((𝟙 _ ⊗ₘ γ) ≫ coendMul k ζ) X X a c c b x
  simp only [h, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [show (if a = b then _ else (0 : k)) = if b = a then _ else 0 from if_congr eq_comm rfl rfl]
  refine if_congr Iff.rfl ?_ rfl
  rw [mat_comp_apply]
  change ∑ q : G × G, _ = _
  rw [Finset.sum_eq_single (X.deg a, (X.deg a)⁻¹ * x)]
  · rw [mat_tensorHom, mat_coendMul, mat_id_apply_self]
    simp
  · rintro ⟨g, h⟩ _ hq
    rw [mat_tensorHom, mat_coendMul]
    by_cases hg : X.deg a = g
    · rw [if_neg, mul_zero]
      intro hx
      exact hq (by rw [← hx, hg, inv_mul_cancel_left])
    · rw [mat_id_apply_ne _ hg, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end VecG

end TensorCat
