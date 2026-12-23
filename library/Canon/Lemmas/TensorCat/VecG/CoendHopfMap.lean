import Canon.TensorCat.TwoModular
import Canon.Lemmas.TensorCat.CocompletionSeparation
import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.Lemmas.TensorCat.VecG.CoendHopfMatrix
import Canon.Lemmas.TensorCat.VecG.InvolutionTwoModular

/-!
# The Hopf structure of the coend in the image of graded vector spaces

An additive monoidal functor out of graded vector spaces carries the multiplication, the
monodromies and the antipode of the coend to those of the coend of the target; the loop of a
morphism `a : 𝟙 ⟶ F` around an object of degree `h` is `∑ a_g P(g, h)`.

* `TensorCat.VecG.isDualCoendMul_map`, `isRightMonodromy_map`, `isCoendMonodromy_map`,
  `TensorCat.VecG.tensorHom_map_coendι_jointly_epi`: the transported structure.
* `TensorCat.VecG.loop_map`, `TensorCat.VecG.mat_loop`: the loops.
* `TensorCat.VecG.isTwoModular_nondegenerate`: nondegenerate pairings give 2-modular categories.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

section Map

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- The image of the multiplication is the multiplication. -/
theorem isDualCoendMul_map :
    IsDualCoendMul Φ (isDualCoend_map Φ)
      (Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ)) := by
  intro L M
  have h := isDualCoendMul_coendMul ζ h1 isDualCoend_coendObj L M
  rw [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.id_comp] at h
  rw [Functor.LaxMonoidal.μ_natural_assoc, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]
  exact ⟨congrArg (fun T => Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map T) h.1,
    congrArg (fun T => Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map T) h.2⟩

/-- The image of the right monodromy is the right monodromy. -/
theorem isRightMonodromy_map (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    IsRightMonodromy Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) X (onTensor Φ (coendRightMonodromy ζ X)) := by
  refine ⟨isDualCoend_map Φ, fun L => ?_⟩
  simp only [onTensor]
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← Φ.map_comp_assoc,
    whiskerRight_coendι_comp_coendRightMonodromy ζ h1, Φ.map_comp, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural_left]
  simp only [Category.assoc]
  rfl

omit [Φ.Additive] h1 in
/-- The image of the monodromy of the coend with itself, as an automorphism. -/
noncomputable def monodromyIsoMap :
    Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗
        Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ≅
      Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗
        Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) :=
  Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso (coendMonodromyIso ζ) ≪≫
    (Functor.Monoidal.μIso Φ _ _).symm

omit [Preadditive D] [Φ.Additive] h1 in
theorem monodromyIsoMap_hom :
    (monodromyIsoMap Φ).hom = onTensor Φ (coendMonodromyIso ζ).hom := by
  simp [monodromyIsoMap, onTensor]

omit [Preadditive D] [Φ.Additive] h1 in
theorem monodromyIsoMap_inv :
    (monodromyIsoMap Φ).inv = onTensor Φ (coendMonodromyIso ζ).inv := by
  simp [monodromyIsoMap, onTensor]

omit h1 in
/-- The morphisms out of the tensor square of the image of the coend are determined on the
images of the components. -/
theorem tensorHom_map_coendι_jointly_epi ⦃Z : D⦄
    (a b : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗
      Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⟶ Z)
    (h : ∀ L M, (Φ.map (coendι L) ⊗ₘ Φ.map (coendι M)) ≫ a =
      (Φ.map (coendι L) ⊗ₘ Φ.map (coendι M)) ≫ b) : a = b := by
  rw [← cancel_epi (Functor.OplaxMonoidal.δ Φ _ _), ← Category.id_comp (Functor.OplaxMonoidal.δ Φ _ _ ≫ a),
    ← Category.id_comp (Functor.OplaxMonoidal.δ Φ _ _ ≫ b), ← Φ.map_id]
  have hid : (𝟙 (coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
      coendObj k (mulAbelianCocycles₃.toCocycle ζ))) =
      ∑ g, ∑ g', ((coendCoord (mulAbelianCocycles₃.toCocycle ζ) g ⊗ₘ
        coendCoord (mulAbelianCocycles₃.toCocycle ζ) g') ≫
        (coendι (single k _ g) ⊗ₘ coendι (single k _ g'))) := by
    simp only [tensorHom_comp_tensorHom]
    simp only [← tensor_sum, ← sum_tensor, sum_coendCoord_comp_coendι, id_tensorHom_id]
  rw [hid]
  simp only [Φ.map_sum, Φ.map_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  simp only [Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc, h]

/-- The image of the monodromy of the coend with itself is the monodromy. -/
theorem isCoendMonodromy_map :
    IsCoendMonodromy Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) (monodromyIsoMap Φ).hom := by
  refine ⟨isDualCoend_map Φ, tensorHom_map_coendι_jointly_epi Φ, fun L M => ?_⟩
  rw [monodromyIsoMap_hom]
  simp only [onTensor]
  rw [Functor.LaxMonoidal.μ_natural_assoc, ← Φ.map_comp_assoc,
    tensorHom_coendι_comp_coendMonodromyIso ζ h1, Φ.map_comp, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural]
  simp only [Category.assoc]
  rfl

omit h1 in
omit [Fintype G] [DecidableEq G] [Preadditive D] [Φ.Additive] in
/-- The value of an image loop at a morphism of the target that comes from the source. -/
theorem loop_map {A X : VecG k (mulAbelianCocycles₃.toCocycle ζ)} (a : 𝟙_ _ ⟶ A)
    (e : A ⊗ X ⟶ X) :
    (λ_ (Φ.obj X)).inv ≫ (Functor.LaxMonoidal.ε Φ ≫ Φ.map a) ▷ Φ.obj X ≫
        Functor.LaxMonoidal.μ Φ A X ≫ Φ.map e =
      Φ.map ((λ_ X).inv ≫ a ▷ X ≫ e) := by
  rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, ← Φ.map_comp, ← Φ.map_comp]

omit [Preadditive D] [Φ.Additive] h1 in
/-- The composite of the image of the right monodromy with the image of the counit. -/
theorem rightMonodromy_counit_map (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    onTensor Φ (coendRightMonodromy ζ X) ≫
        (Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ) ▷ Φ.obj X ≫
          (λ_ (Φ.obj X)).hom =
      Functor.LaxMonoidal.μ Φ _ X ≫
        Φ.map (coendRightMonodromy ζ X ≫ coendCounit k ζ ▷ X ≫ (λ_ X).hom) := by
  simp only [onTensor, comp_whiskerRight, Category.assoc]
  rw [Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.OplaxMonoidal.left_unitality_hom,
    ← Φ.map_comp, ← Φ.map_comp]

omit h1 in
omit [Fintype G] [DecidableEq G] [Preadditive D] [Φ.Additive] in
/-- The two absorption equations of an integral pass to the image. -/
theorem absorbs_map {H : VecG k (mulAbelianCocycles₃.toCocycle ζ)} {m : H ⊗ H ⟶ H}
    {ε : H ⟶ 𝟙_ _} {σ : 𝟙_ _ ⟶ H} (h : (λ_ H).inv ≫ σ ▷ H ≫ m = ε ≫ σ ∧ (ρ_ H).inv ≫ H ◁ σ ≫ m = ε ≫ σ) :
    (λ_ _).inv ≫ (Functor.LaxMonoidal.ε Φ ≫ Φ.map σ) ▷ Φ.obj H ≫
          Functor.LaxMonoidal.μ Φ H H ≫ Φ.map m =
        (Φ.map ε ≫ Functor.OplaxMonoidal.η Φ) ≫ Functor.LaxMonoidal.ε Φ ≫ Φ.map σ ∧
      (ρ_ _).inv ≫ Φ.obj H ◁ (Functor.LaxMonoidal.ε Φ ≫ Φ.map σ) ≫
          Functor.LaxMonoidal.μ Φ H H ≫ Φ.map m =
        (Φ.map ε ≫ Functor.OplaxMonoidal.η Φ) ≫ Functor.LaxMonoidal.ε Φ ≫ Φ.map σ := by
  refine ⟨?_, ?_⟩
  · rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.LaxMonoidal.left_unitality_inv_assoc, Category.assoc,
      Functor.Monoidal.η_ε_assoc, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map h.1
  · rw [whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
      Functor.LaxMonoidal.right_unitality_inv_assoc, Category.assoc,
      Functor.Monoidal.η_ε_assoc, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map h.2

end Map

section Sums

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ)
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

/-- The morphism `c ∑ e_g` from the unit object to the coend. -/
def coendUniform (c : k) : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  ofMat (Matrix.of fun (_ : PUnit) (_ : G) => c) (fun _ _ h => absurd rfl h)

theorem mat_coendUniform (c : k) (u : PUnit) (g : G) : mat (coendUniform ζ c) u g = c := rfl

/-- The endomorphism induced by the twist, as an automorphism. -/
def coendTwistIso : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≅
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  monoIso (Equiv.refl G) (Obj.DegPreserving.refl _) (fun g => ζ.1.2 g g)

theorem coendTwistIso_hom : (coendTwistIso ζ).hom = coendTwist ζ := rfl

theorem mat_comp_coendTwistIso_inv {W : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (a : W ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (w : W.ι) (g : G) :
    mat (a ≫ (coendTwistIso ζ).inv) w g = mat a w g * ((ζ.1.2 g g)⁻¹ : kˣ) := by
  rw [coendTwistIso, monoIso_inv, mat_comp_mono]
  simp

theorem mat_comp_coendTwist {W : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (a : W ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (w : W.ι) (g : G) :
    mat (a ≫ coendTwist ζ) w g = mat a w g * (ζ.1.2 g g : k) := by
  rw [coendTwist, mat_comp_mono]
  simp

include h1

/-- The loop of a morphism `a : 𝟙 ⟶ F` around an object. -/
theorem mat_loop (a : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
    coendObj k (mulAbelianCocycles₃.toCocycle ζ))
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (x y : X.ι) :
    mat ((λ_ X).inv ≫ a ▷ X ≫ coendRightMonodromy ζ X ≫ coendCounit k ζ ▷ X ≫ (λ_ X).hom) x y =
      if x = y then ∑ g, mat a PUnit.unit g * (pairingScalar ζ g (X.deg x) : k) else 0 := by
  rw [leftUnitor_inv_eq, mat_mono_comp, h1, Units.val_one, one_mul, leftUnitor_hom_eq,
    coendRightMonodromy, mat_comp_apply]
  change ∑ q : G × X.ι, mat (a ▷ X) (PUnit.unit, x) q * _ = _
  rw [Fintype.sum_prod_type, show (if x = y then ∑ g, mat a PUnit.unit g *
      (pairingScalar ζ g (X.deg x) : k) else 0) = ∑ g, if x = y then mat a PUnit.unit g *
      (pairingScalar ζ g (X.deg x) : k) else 0 by split_ifs <;> simp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [mat_whiskerRight, if_pos rfl, mat_mono_comp, mat_comp_mono, mat_whiskerRight]
    simp only [h1, inv_one, Units.val_one, mul_one]
    change mat a PUnit.unit g * ((pairingScalar ζ g (X.deg x) : k) *
      (if x = y then mat (coendCounit k ζ) g PUnit.unit else 0)) = _
    rw [mat_coendSum]
    split_ifs <;> simp
  · intro b _ hb
    rw [mat_whiskerRight]
    change (if x = b then _ else 0) * _ = 0
    rw [if_neg (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `c ∑ e_g` absorbs the multiplication from both sides. -/
theorem coendUniform_absorbs (c : k) :
    (λ_ _).inv ≫ coendUniform ζ c ▷ _ ≫ coendMul k ζ = coendCounit k ζ ≫ coendUniform ζ c ∧
      (ρ_ _).inv ≫ _ ◁ coendUniform ζ c ≫ coendMul k ζ =
        coendCounit k ζ ≫ coendUniform ζ c := by
  have hR : ∀ (g x : G), mat (coendCounit k ζ ≫ coendUniform ζ c) g x = c := fun g x => by
    rw [mat_comp_apply]
    change ∑ u : PUnit, _ = _
    rw [Fintype.sum_unique, mat_coendSum, mat_coendUniform, one_mul]
  refine ⟨hom_ext fun (g : G) (x : G) => ?_, hom_ext fun (g : G) (x : G) => ?_⟩
  · rw [hR, leftUnitor_inv_eq, mat_mono_comp, h1, Units.val_one, one_mul, mat_comp_apply]
    change ∑ q : G × G, _ = _
    rw [Finset.sum_eq_single (x * g⁻¹, g)]
    · rw [mat_whiskerRight, mat_coendMul]
      change (if g = g then c else 0) * _ = c
      simp
    · rintro ⟨a, b⟩ _ hq
      rw [mat_whiskerRight, mat_coendMul]
      change (if g = b then c else 0) * _ = 0
      by_cases hb : g = b
      · rw [if_pos hb, if_neg, mul_zero]
        intro hx
        exact hq (by rw [← hx, hb, mul_inv_cancel_right])
      · rw [if_neg hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hR, rightUnitor_inv_eq, mat_mono_comp]
    simp only [h1, inv_one, Units.val_one, one_mul]
    rw [mat_comp_apply]
    change ∑ q : G × G, _ = _
    rw [Finset.sum_eq_single (g, g⁻¹ * x)]
    · rw [mat_whiskerLeft, mat_coendMul]
      change (if g = g then c else 0) * _ = c
      simp
    · rintro ⟨a, b⟩ _ hq
      rw [mat_whiskerLeft, mat_coendMul]
      change (if g = a then c else 0) * _ = 0
      by_cases ha : g = a
      · rw [if_pos ha, if_neg, mul_zero]
        intro hx
        exact hq (by rw [← hx, ha, inv_mul_cancel_left])
      · rw [if_neg ha, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

end Sums

section Integral

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Abelian D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

omit [Fintype G] [DecidableEq G] h1 in
/-- Graded vector spaces over a field of squares with a ribbon structure are a noetherian abelian
ribbon category. -/
theorem isNoetherianAbelianRibbon_of_squares
    (hsq : ∀ a : k, IsSquare a) (θ : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≅ 𝟭 _)
    (hθ : IsRibbon θ) : IsNoetherianAbelianRibbon k θ :=
  ⟨hθ, (isTensor (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)).abelian,
    ⟨inferInstance, inferInstance⟩, unit_end, hsq, finite_hom, isNoetherianObject _,
    small_skeleton _⟩

omit h1 in
/-- Nondegenerate graded vector spaces are 2-modular. -/
theorem isTwoModular_nondegenerate [Φ.Full] [Φ.Faithful] (hι : IsCocompletion Φ)
    (hC : IsNoetherianAbelianRibbon k (twist ζ))
    (hnd : ∀ v : G → k, (∀ h, ∑ g : G, v g * (pairingScalar ζ g h : k) = 0) → v = 0) :
    IsTwoModular k Φ (twist ζ) (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) (imagePairing Φ)
      (Φ.map (𝟙 (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))) := by
  obtain ⟨K, incl, hann, hc, hT'⟩ := exists_isPairingAnnihilator_map Φ
    (fun _ _ a b h => hι.hom_ext a b h) (isPairingCokernel_id _ hnd)
    (fun q hq => by rw [eq_zero_of_whiskerRight_comp_coendPairing _ hnd q hq, zero_comp])
  exact ⟨hC, hι, isPairingOfCoend_map Φ, ⟨_, ⟨Iso.refl _⟩⟩, K, incl, hann, hc,
    Φ.map (coendTwist ζ),
    fun L => by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg Φ.map (coendι_comp_coendTwist _ L),
    hT' _ (coendTwist ζ) (by simp), Φ.map (coendTwist ζ), by simp⟩

end Integral

section Loops

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- The transported multiplication is the only one. -/
theorem eq_map_coendMul
    {hF : IsDualCoend Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L))}
    {m : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗
        Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
      Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))}
    (hm : IsDualCoendMul Φ hF m) : m = Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ) :=
  tensorHom_map_coendι_jointly_epi Φ _ _ fun L M =>
    (hm L M).1.trans ((isDualCoendMul_map Φ h1) L M).1.symm

/-- The image of the right monodromy is the only one. -/
theorem eq_onTensor_coendRightMonodromy {X : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    {Ω : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗ Φ.obj X ⟶
      Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗ Φ.obj X}
    (hΩ : IsRightMonodromy Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) X Ω) : Ω = onTensor Φ (coendRightMonodromy ζ X) :=
  (hΩ.1.whiskerRight X).hom_ext fun L =>
    (hΩ.2 L).trans ((isRightMonodromy_map Φ h1 X).2 L).symm

omit [Φ.Additive] in
/-- A morphism to the image of the coend that absorbs multiplication from the left is
`c ∑ e_g`. -/
theorem exists_eq_map_coendUniform_of_left [Φ.Full] [Φ.Faithful]
    {σ : 𝟙_ D ⟶ Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))}
    (h : (λ_ _).inv ≫ σ ▷ _ ≫ Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ) =
      (Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ) ≫ σ) :
    ∃ c : k, σ = Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendUniform ζ c) := by
  obtain ⟨s, hs⟩ := Φ.map_surjective (Functor.OplaxMonoidal.η Φ ≫ σ)
  have hσ : σ = Functor.LaxMonoidal.ε Φ ≫ Φ.map s := by
    rw [hs, Functor.Monoidal.ε_η_assoc]
  refine ⟨mat s PUnit.unit 1, hσ.trans (congrArg (fun t => Functor.LaxMonoidal.ε Φ ≫ Φ.map t)
    (hom_ext fun u (g : G) => ?_))⟩
  have he := h
  rw [hσ, loop_map, Category.assoc, Functor.Monoidal.η_ε_assoc, ← Φ.map_comp] at he
  let x : (coendObj k (mulAbelianCocycles₃.toCocycle ζ)).ι := g
  have hg := congrArg (fun (T : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
    coendObj k (mulAbelianCocycles₃.toCocycle ζ)) => mat T x x) (Φ.map_injective he)
  dsimp only [x] at hg
  rw [mat_comp_apply (coendCounit k ζ) s] at hg
  change _ = ∑ v : PUnit, _ at hg
  rw [Fintype.sum_unique, mat_coendSum, one_mul, leftUnitor_inv_eq, mat_mono_comp, h1,
    Units.val_one, one_mul, mat_comp_apply] at hg
  change ∑ q : G × G, _ = _ at hg
  rw [Finset.sum_eq_single (1, g)] at hg
  · rw [mat_whiskerRight, mat_coendMul] at hg
    change (if g = g then mat s PUnit.unit 1 else 0) * _ = mat s PUnit.unit g at hg
    simp only [one_mul, if_true, mul_one] at hg
    exact hg.symm
  · rintro ⟨a, b⟩ _ hq
    rw [mat_whiskerRight, mat_coendMul]
    change (if g = b then mat s PUnit.unit a else 0) * _ = 0
    by_cases hb : g = b
    · rw [if_pos hb, if_neg, mul_zero]
      intro hx
      exact hq (by rw [← hb, mul_eq_right] at hx; rw [hx, hb])
    · rw [if_neg hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A left integral of the image of the coend whose two twisted loops around every object are
`l θ⁻¹` and `l⁻¹ θ` is `c ∑ e_g`, with the twisted sums of the pairing equal to `l θ⁻¹` and
`l⁻¹ θ`. -/
theorem twisted_sums_of_loops [Φ.Full] [Φ.Faithful]
    {hF : IsDualCoend Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L))}
    {m : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗
        Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
      Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))}
    {ε : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⟶ 𝟙_ D}
    {N : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
      Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))}
    {T : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ≅
      Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))}
    {μ' : 𝟙_ D ⟶ Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))} {l : kˣ}
    (hm : IsDualCoendMul Φ hF m)
    (hε : ∀ L, Φ.map (coendι L) ≫ ε =
      Φ.map (ε_ (ᘁL : VecG k (mulAbelianCocycles₃.toCocycle ζ)) L) ≫ Functor.OplaxMonoidal.η Φ)
    (hμ : (λ_ _).inv ≫ μ' ▷ _ ≫ m = ε ≫ μ')
    (hN : ∀ L, Φ.map (coendι L) ≫ N = Φ.map ((twist ζ).hom.app L ▷
      (ᘁL : VecG k (mulAbelianCocycles₃.toCocycle ζ))) ≫ Φ.map (coendι L))
    (hT : T.hom = N)
    (hX : ∀ X, ∃ (Ω : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗ Φ.obj X ⟶
        Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗ Φ.obj X)
      (e : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗ Φ.obj X ⟶ Φ.obj X),
      IsRightMonodromy Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
        (fun L => Φ.map (coendι L)) X Ω ∧
      e = Ω ≫ ε ▷ Φ.obj X ≫ (λ_ (Φ.obj X)).hom ∧
      (λ_ (Φ.obj X)).inv ≫ (μ' ≫ T.hom) ▷ Φ.obj X ≫ e =
        Φ.map ((l : k) • (twist ζ).inv.app X) ∧
      (λ_ (Φ.obj X)).inv ≫ (μ' ≫ T.inv) ▷ Φ.obj X ≫ e =
        Φ.map (((l⁻¹ : kˣ) : k) • (twist ζ).hom.app X)) :
    ∃ c : k, μ' = Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendUniform ζ c) ∧
      (∀ h, ∑ g, c * (ζ.1.2 g g : k) * (pairingScalar ζ g h : k) =
        l * ((ζ.1.2 h h)⁻¹ : kˣ)) ∧
      ∀ h, ∑ g, c * ((ζ.1.2 g g)⁻¹ : kˣ) * (pairingScalar ζ g h : k) =
        ((l⁻¹ : kˣ) : k) * ζ.1.2 h h := by
  have hm' := eq_map_coendMul Φ h1 hm
  have hε' : ε = Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ := hF.hom_ext fun L => by
    rw [hε L, ← Φ.map_comp_assoc, coendι_comp_coendCounit ζ h1]
  rw [hm', hε'] at hμ
  obtain ⟨c, rfl⟩ := exists_eq_map_coendUniform_of_left Φ h1 hμ
  have hN' : N = Φ.map (coendTwist ζ) := hF.hom_ext fun L => by
    rw [hN L, ← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map (coendι_comp_coendTwist _ L).symm
  have hT' : T = Φ.mapIso (coendTwistIso ζ) := Iso.ext (by
    rw [Φ.mapIso_hom, coendTwistIso_hom, hT, hN'])
  subst hT'
  have key : ∀ h : G,
      (∑ g, c * (ζ.1.2 g g : k) * (pairingScalar ζ g h : k) =
        l * ((ζ.1.2 h h)⁻¹ : kˣ)) ∧
        ∑ g, c * ((ζ.1.2 g g)⁻¹ : kˣ) * (pairingScalar ζ g h : k) =
          ((l⁻¹ : kˣ) : k) * ζ.1.2 h h := by
    intro h
    obtain ⟨Ω, e, hΩ, he, hl, hli⟩ := hX (single k _ h)
    rw [hε', eq_onTensor_coendRightMonodromy Φ h1 hΩ, rightMonodromy_counit_map] at he
    subst he
    rw [Category.assoc, Φ.mapIso_hom, ← Φ.map_comp, loop_map] at hl
    rw [Category.assoc, Φ.mapIso_inv, ← Φ.map_comp, loop_map] at hli
    have h' := congrArg (fun T => mat T PUnit.unit PUnit.unit) (Φ.map_injective hl)
    have h'' := congrArg (fun T => mat T PUnit.unit PUnit.unit) (Φ.map_injective hli)
    simp only [mat_loop ζ h1, coendTwistIso_hom, mat_smul_apply] at h' h''
    change (if (PUnit.unit : PUnit.{1}) = PUnit.unit then _ else 0) =
      _ * (if (PUnit.unit : PUnit.{1}) = PUnit.unit then (((ζ.1.2 h h)⁻¹ : kˣ) : k) else 0) at h'
    change (if (PUnit.unit : PUnit.{1}) = PUnit.unit then _ else 0) =
      _ * (if (PUnit.unit : PUnit.{1}) = PUnit.unit then (ζ.1.2 h h : k) else 0) at h''
    rw [if_pos rfl, if_pos rfl] at h' h''
    refine ⟨Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h',
      Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h''⟩
    · rw [mat_comp_coendTwist, mat_coendUniform]
    · rw [mat_comp_coendTwistIso_inv, mat_coendUniform]
  exact ⟨c, rfl, fun h => (key h).1, fun h => (key h).2⟩

end Loops


end VecG

end TensorCat
