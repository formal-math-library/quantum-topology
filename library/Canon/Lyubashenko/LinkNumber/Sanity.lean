import Canon.Lyubashenko.LinkNumber
import Canon.Lyubashenko.CTangle.Sanity
import Canon.TensorCat.DualCoendMul.Sanity
import Canon.TensorCat.DualCoendAntipode.Sanity
import Canon.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.CoendHopfMatrix
import Canon.Lemmas.TensorCat.VecG.InvolutionTwoModular
import Canon.Lemmas.ModifiedTrace.VecValues
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.Lemmas.Lyubashenko.Line

/-!
# Tests for the numbers of a framed link and an invariant element of the coend

The unknot with framing `0`: its induced morphism is the counit of the coend, so that its number
at `α` is the counit applied to `α`; in finite-dimensional complex vector spaces it is `α`
itself.  In super vector spaces, at the odd vector of the coend, it has the number `1` and
the once twisted unknot the number `-1`.  A link with at least one component has the invariant
`0` at `α = 0`, and no other; in the category with one object and the morphisms `ℚ` a link with
`m` components has `c ^ m` at `c`, and no other.  When tensoring in `Ĉ` has right adjoints on both
sides, the setting of the source, the induced morphism is unique.
-/

namespace Lyubashenko.LinkNumberSanity

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- With one factor the legs are `i_X`, up to the unit object. -/
theorem powLegs_one_comp (X : Fin 1 → C) {Z : D} (h : F ⟶ Z) :
    powLegs ι i 1 X ≫ (ρ_ F).hom ≫ h =
      ι.map (ρ_ (X 0 ⊗ (ᘁ(X 0) : C))).hom ≫ i (X 0) ≫ h := by
  simp [powLegs, cutObj, BraidRep.tensorPow, tensorHom_def']

/-- The first power of `α` is `α`, up to the unit object. -/
theorem powPoint_one_comp (α : 𝟙_ D ⟶ F) {Z : D} (h : F ⟶ Z) :
    powPoint α 1 ≫ (ρ_ F).hom ≫ h = α ≫ h := by
  simp [powPoint, BraidRep.tensorPow, tensorHom_id, unitors_inv_equal]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {m : ℕ}
  {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
  {hF : TensorCat.IsDualCoend ι F i}
  {hf : IsCutTangle f L}

/-- A tangle induces at most one morphism `F^{⊗m} ⟶ 𝟙` when the morphisms
`i_{X₁} ⊗ ⋯ ⊗ i_{X_m}` determine the morphisms out of `F^{⊗m}`. -/
theorem eq_of_isInducedMorphism
    (hepi : ∀ a b : BraidRep.tensorPow F m ⟶ 𝟙_ D,
      (∀ X : Fin m → C, powLegs ι i m X ≫ a = powLegs ι i m X ≫ b) → a = b)
    {Φ Φ' : BraidRep.tensorPow F m ⟶ 𝟙_ D}
    (h : IsInducedMorphism hθ ι hF hf Φ) (h' : IsInducedMorphism hθ ι hF hf Φ') :
    Φ = Φ' :=
  hepi Φ Φ' fun X => (h X).trans (h' X).symm

/-- The unknot with framing `0`: the counit `ε` of the coend, the morphism with
`ε ∘ i_X = ev_X`, is the induced morphism of its tangle. -/
theorem isInducedMorphism_cap {L : Knot.FramedLink (ℝ × ℝ × ℝ) 1}
    (hf : IsCutTangle (m := 1) (TangleB.FramedHom.cap true) L) {e : F ⟶ 𝟙_ D}
    (he : ∀ X : C, i X ≫ e = ι.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι) :
    IsInducedMorphism hθ ι hF hf ((ρ_ F).hom ≫ e) := by
  intro X
  rw [powLegs_one_comp, he, CTangleSanity.cTangleMorphism_cap]
  exact (ι.map_comp_assoc _ _ _).symm

open TangleB TangleB.RibbonCat in
/-- The once twisted unknot induces the morphism `e` with `e ∘ i_X = ev_X ∘ (θ_X ⊗ 1)`. -/
theorem isInducedMorphism_twist_cap {L : Knot.FramedLink (ℝ × ℝ × ℝ) 1}
    (hf : IsCutTangle (m := 1) (FramedHom.stacking.comp (FramedHom.stacking.tensor
      (FramedHom.stacking.real
        ((twistPt false).hom : RibbonCat.ofList [false] ⟶ RibbonCat.ofList [false]) :
          FramedHom [false] [false]) (FramedHom.strands [true])) (FramedHom.cap true)) L)
    {e : F ⟶ 𝟙_ D} (he : ∀ X : C, i X ≫ e =
      ι.map (θ.hom.app X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι) :
    IsInducedMorphism hθ ι hF hf ((ρ_ F).hom ≫ e) := by
  intro X
  rw [powLegs_one_comp, he, CTangleSanity.cTangleMorphism_twist_cap]
  exact (ι.map_comp_assoc _ _ _).symm

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The counit of the coend exists and is unique. -/
theorem existsUnique_counit (h : TensorCat.IsDualCoend ι F i) :
    ∃! e : F ⟶ 𝟙_ D,
      ∀ X : C, i X ≫ e = ι.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι :=
  h.2 _ fun A B f => by
    rw [← ι.map_comp_assoc, ← ι.map_comp_assoc, leftAdjointMate_comp_evaluation]

variable [ι.Full] [ι.Faithful]

/-- The number is the endomorphism of `𝟙_C` that `ι` carries to `Φ(T_L) ∘ α^{⊗m}`. -/
theorem map_linkNumber {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ D}
    (hΦ : IsInducedMorphism hθ ι hF hf Φ) (α : 𝟙_ D ⟶ F) :
    Functor.LaxMonoidal.ε ι ≫ ι.map (linkNumber hθ ι hΦ α) ≫ Functor.OplaxMonoidal.η ι =
      powPoint α m ≫ Φ := by
  simp [linkNumber]

/-- The number depends on the tangle and on `α` alone. -/
theorem linkNumber_eq_of_isInducedMorphism
    (hepi : ∀ a b : BraidRep.tensorPow F m ⟶ 𝟙_ D,
      (∀ X : Fin m → C, powLegs ι i m X ≫ a = powLegs ι i m X ≫ b) → a = b)
    {Φ Φ' : BraidRep.tensorPow F m ⟶ 𝟙_ D}
    (h : IsInducedMorphism hθ ι hF hf Φ) (h' : IsInducedMorphism hθ ι hF hf Φ')
    (α : 𝟙_ D ⟶ F) : linkNumber hθ ι h α = linkNumber hθ ι h' α := by
  obtain rfl := eq_of_isInducedMorphism ι hθ hepi h h'
  rfl

/-- The number of the unknot with framing `0` at `α` is the counit applied to `α`. -/
theorem linkNumber_cap {L : Knot.FramedLink (ℝ × ℝ × ℝ) 1}
    (hepi : ∀ a b : BraidRep.tensorPow F 1 ⟶ 𝟙_ D,
      (∀ X : Fin 1 → C, powLegs ι i 1 X ≫ a = powLegs ι i 1 X ≫ b) → a = b)
    {hf : IsCutTangle (m := 1) (TangleB.FramedHom.cap true) L} {e : F ⟶ 𝟙_ D}
    (he : ∀ X : C, i X ≫ e = ι.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι)
    {Φ : BraidRep.tensorPow F 1 ⟶ 𝟙_ D} (hΦ : IsInducedMorphism hθ ι hF hf Φ)
    (α : 𝟙_ D ⟶ F) :
    Functor.LaxMonoidal.ε ι ≫ ι.map (linkNumber hθ ι hΦ α) ≫ Functor.OplaxMonoidal.η ι =
      α ≫ e := by
  refine (map_linkNumber ι hθ hΦ α).trans ?_
  rw [eq_of_isInducedMorphism ι hθ hepi hΦ (isInducedMorphism_cap ι hθ hf he)]
  exact powPoint_one_comp α e

/-- At `α = 0` every link with at least one component has the invariant `0` and no other. -/
theorem eq_zero_of_isLinkInvariant_zero [Preadditive D] [MonoidalPreadditive D] [ι.Additive]
    {n : ℕ} {L : Knot.FramedLink (ℝ × ℝ × ℝ) (n + 1)}
    {γ : F ⟶ F} {hγ : TensorCat.IsDualCoendAntipode ι F i γ} {z : 𝟙_ C ⟶ 𝟙_ C}
    (h : IsLinkInvariant hθ ι hF hγ (Limits.zero_comp : (0 : 𝟙_ D ⟶ F) ≫ γ = 0) L z) :
    z = 0 := by
  obtain ⟨f, hf, Φ, hΦ, rfl⟩ := h
  apply ι.map_injective
  simp [linkNumber, powPoint, BraidRep.tensorPow]

section Vect

open CategoryTheory.RibbonCoendSanity TensorCat.DualCoendMulSanity ModifiedTrace

attribute [local instance] TiedVect.rigidV TiedVect.dualUnit

/-- In finite-dimensional complex vector spaces, where the coend is `𝟙` with the evaluations,
the morphisms `ev_X ⊗ 𝟙` determine the morphisms out of `𝟙 ⊗ 𝟙`. -/
theorem powLegs_vect_jointly_epi
    (a b : BraidRep.tensorPow (𝟙_ TiedVect.V) 1 ⟶ 𝟙_ TiedVect.V)
    (h : ∀ X : Fin 1 → TiedVect.V,
      powLegs (𝟭 TiedVect.V) (fun L => ε_ (ᘁL : TiedVect.V) L) 1 X ≫ a =
        powLegs (𝟭 TiedVect.V) (fun L => ε_ (ᘁL : TiedVect.V) L) 1 X ≫ b) : a = b := by
  have h0 := h fun _ => 𝟙_ TiedVect.V
  let e := ε_ (ᘁ(𝟙_ TiedVect.V) : TiedVect.V) (𝟙_ TiedVect.V)
  have h1 : (e ⊗ₘ 𝟙 (𝟙_ TiedVect.V)) ≫ a = (e ⊗ₘ 𝟙 (𝟙_ TiedVect.V)) ≫ b := by
    have e1 : powLegs (𝟭 TiedVect.V) (fun L => ε_ (ᘁL : TiedVect.V) L) 1
        (fun _ => 𝟙_ TiedVect.V) = e ⊗ₘ 𝟙 (𝟙_ TiedVect.V) := Category.id_comp _
    exact (congrArg (· ≫ a) e1).symm.trans (h0.trans (congrArg (· ≫ b) e1))
  have : IsIso e := ⟨⟨TiedVect.unitCoev, TiedVect.ev_unitCoev, TiedVect.unitCoev_ev⟩⟩
  exact (cancel_epi ((asIso e) ⊗ᵢ Iso.refl (𝟙_ TiedVect.V)).hom).1 h1

/-- In finite-dimensional complex vector spaces the identity is the antipode of the coend. -/
theorem isDualCoendAntipode_vect :
    TensorCat.IsDualCoendAntipode (𝟭 TiedVect.V) (𝟙_ TiedVect.V)
      (fun L => ε_ (ᘁL : TiedVect.V) L) (𝟙 _) := by
  refine ⟨isDualCoend_vect, fun L => ?_⟩
  rw [Category.comp_id, Functor.id_map, TensorCat.dualCoendAntipodeTangle, Category.assoc,
    TensorCat.whiskerLeft_leftDualLoop_comp_evaluation, Iso.hom_inv_id_assoc]

/-- In finite-dimensional complex vector spaces there is a framed circle, the unknot with
framing `0`, whose invariant at every scalar `α` is `α`, and at `α = 0` nothing else. -/
theorem exists_isLinkInvariant_vect :
    ∃ L : Knot.FramedLink (ℝ × ℝ × ℝ) 1,
      (∀ t, (L.toFun 0 t).2.1 = 0 ∧ L.framing 0 t = (0, -1, 0)) ∧
      (∀ α : 𝟙_ TiedVect.V ⟶ 𝟙_ TiedVect.V,
        IsLinkInvariant (fgModuleCat_isRibbon_refl ℂ) (𝟭 TiedVect.V) isDualCoend_vect isDualCoendAntipode_vect (Category.comp_id α) L α) ∧
      ¬ IsLinkInvariant (fgModuleCat_isRibbon_refl ℂ) (𝟭 TiedVect.V) isDualCoend_vect isDualCoendAntipode_vect
          (Category.comp_id (0 : 𝟙_ TiedVect.V ⟶ 𝟙_ TiedVect.V)) L (𝟙 _) := by
  obtain ⟨L, hL, hplane⟩ := CTangleSanity.exists_isCutTangle_cap
  have he : ∀ X : TiedVect.V, ε_ (ᘁX : TiedVect.V) X ≫ 𝟙 _ =
      (𝟭 TiedVect.V).map (ε_ (ᘁX : TiedVect.V) X) ≫ Functor.OplaxMonoidal.η (𝟭 TiedVect.V) :=
    fun X => by simp
  refine ⟨L, hplane, fun α => ⟨_, hL, _,
    isInducedMorphism_cap (𝟭 TiedVect.V) (fgModuleCat_isRibbon_refl ℂ) hL he, ?_⟩, fun h => ?_⟩
  · have h := linkNumber_cap (𝟭 TiedVect.V) (fgModuleCat_isRibbon_refl ℂ) powLegs_vect_jointly_epi he
      (isInducedMorphism_cap (𝟭 TiedVect.V)
        (fgModuleCat_isRibbon_refl ℂ) (hF := isDualCoend_vect) hL he) α
    simpa using h
  · have h0 := eq_zero_of_isLinkInvariant_zero (𝟭 TiedVect.V) (fgModuleCat_isRibbon_refl ℂ)
      (n := 0) h
    exact CategoryTheory.RibbonCoendSanity.vect_prepWitness_not_isZero_unit
      ((Limits.IsZero.iff_id_eq_zero _).2 h0)

end Vect

section Sections

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
  (ι : C ⥤ D) [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- If finitely many of the `i_X` split `F`, their tensor products split `F^{⊗m}`. -/
theorem exists_sum_comp_powLegs {J : Type} [Fintype J] (Y : J → C)
    (s : ∀ j, F ⟶ ι.obj (Y j ⊗ (ᘁ(Y j) : C))) (hs : ∑ j, s j ≫ i (Y j) = 𝟙 F) :
    ∀ m, ∃ (K : Type) (_ : Fintype K) (X : K → Fin m → C)
      (S : ∀ k, BraidRep.tensorPow F m ⟶ ι.obj (cutObj m (X k))),
      ∑ k, S k ≫ powLegs ι i m (X k) = 𝟙 _
  | 0 => by
    refine ⟨Unit, inferInstance, fun _ => Fin.elim0,
      fun _ => Functor.LaxMonoidal.ε ι, ?_⟩
    exact (Fintype.sum_unique _).trans (Functor.Monoidal.ε_η ι)
  | m + 1 => by
    obtain ⟨K, hK, X, S, hS⟩ := exists_sum_comp_powLegs Y s hs m
    refine ⟨J × K, inferInstance, fun p => Fin.cons (Y p.1) (X p.2),
      fun p => (s p.1 ⊗ₘ S p.2) ≫
        Functor.LaxMonoidal.μ ι (Y p.1 ⊗ (ᘁ(Y p.1) : C)) (cutObj m (X p.2)), ?_⟩
    have h : ∀ p : J × K, ((s p.1 ⊗ₘ S p.2) ≫
        Functor.LaxMonoidal.μ ι (Y p.1 ⊗ (ᘁ(Y p.1) : C)) (cutObj m (X p.2))) ≫
          powLegs ι i (m + 1) (Fin.cons (Y p.1) (X p.2)) =
        (s p.1 ≫ i (Y p.1)) ⊗ₘ (S p.2 ≫ powLegs ι i m (X p.2)) := fun p => by
      show (_ ≫ _) ≫ (Functor.OplaxMonoidal.δ ι _ _ ≫ (i (Y p.1) ⊗ₘ powLegs ι i m (X p.2))) = _
      rw [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom]
    refine ((Finset.sum_congr rfl fun p _ => h p).trans (Fintype.sum_prod_type _)).trans ?_
    show ∑ x, ∑ y, ((s x ≫ i (Y x)) ⊗ₘ (S y ≫ powLegs ι i m (X y))) =
      𝟙 (F ⊗ BraidRep.tensorPow F m)
    simp only [← tensor_sum, ← sum_tensor, hS, hs]
    exact id_tensorHom_id _ _

/-- If finitely many of the `i_X` split `F`, the morphisms `i_{X₁} ⊗ ⋯ ⊗ i_{X_m}` determine the
morphisms out of `F^{⊗m}`. -/
theorem powLegs_jointly_epi {J : Type} [Fintype J] (Y : J → C)
    (s : ∀ j, F ⟶ ι.obj (Y j ⊗ (ᘁ(Y j) : C))) (hs : ∑ j, s j ≫ i (Y j) = 𝟙 F) {m : ℕ}
    (a b : BraidRep.tensorPow F m ⟶ 𝟙_ D)
    (h : ∀ X : Fin m → C, powLegs ι i m X ≫ a = powLegs ι i m X ≫ b) : a = b := by
  obtain ⟨K, hK, X, S, hS⟩ := exists_sum_comp_powLegs ι Y s hs m
  rw [← Category.id_comp a, ← Category.id_comp b, ← hS, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun k _ => by rw [Category.assoc, Category.assoc, h]

end Sections

section Twisted

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- If the tangle of a knot represents the morphisms `g_X`, then its number at `α` is the
morphism `e` with `e ∘ i_X = g_X`, applied to `α`. -/
theorem linkNumber_of_one_cut [ι.Full] [ι.Faithful] (hθ : TensorCat.IsRibbon θ)
    {L : Knot.FramedLink (ℝ × ℝ × ℝ) 1} {f : TangleB.FT.of (cutWord 1) ⟶ TangleB.FT.of []}
    (hf : IsCutTangle f L) (hF : TensorCat.IsDualCoend ι F i)
    {g : ∀ X : C, X ⊗ (ᘁX : C) ⟶ 𝟙_ C}
    (hg : ∀ X : Fin 1 → C, cTangleMorphism hθ hf X = (ρ_ _).hom ≫ g (X 0))
    {e : F ⟶ 𝟙_ D} (he : ∀ X : C, i X ≫ e = ι.map (g X) ≫ Functor.OplaxMonoidal.η ι) :
    ∃ hΦ : IsInducedMorphism hθ ι hF hf ((ρ_ F).hom ≫ e), ∀ α : 𝟙_ D ⟶ F,
      Functor.LaxMonoidal.ε ι ≫ ι.map (linkNumber hθ ι hΦ α) ≫ Functor.OplaxMonoidal.η ι =
        α ≫ e := by
  have h : IsInducedMorphism hθ ι hF hf ((ρ_ F).hom ≫ e) := fun X => by
    rw [powLegs_one_comp, he, hg]
    exact (ι.map_comp_assoc _ _ _).symm
  exact ⟨h, fun α => (map_linkNumber ι hθ h α).trans (powPoint_one_comp α e)⟩

end Twisted

section SVec

open TensorCat TensorCat.VecG groupCohomology

/-- The super vector spaces over `ℚ`, in the matrix model. -/
abbrev SVecQ : Type 1 := VecG ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ))

/-- In super vector spaces the morphisms `i_{X₁} ⊗ ⋯ ⊗ i_{X_m}` determine the morphisms out of
`F^{⊗m}`. -/
theorem powLegs_sVec_jointly_epi {m : ℕ}
    (a b : BraidRep.tensorPow (coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ))) m ⟶ 𝟙_
        SVecQ)
    (h : ∀ X : Fin m → SVecQ, powLegs (𝟭 SVecQ) coendι m X ≫ a = powLegs (𝟭 SVecQ) coendι m X ≫ b) :
    a = b :=
  powLegs_jointly_epi (𝟭 SVecQ) (single ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)))
    (coendCoord (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)))
    (sum_coendCoord_comp_coendι _) a b h

/-- A super line is sent to the scalar `r g` in degree `g`. -/
def coendFunctional (r : Multiplicative (ZMod 2) → ℚ) :
    coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)) ⟶ 𝟙_ SVecQ :=
  ofMat (Matrix.of fun (g : Multiplicative (ZMod 2)) (_ : PUnit) => r g)
    (fun _ _ h => absurd rfl h)

theorem mat_coendι_comp_coendFunctional (r : Multiplicative (ZMod 2) → ℚ) (L : SVecQ) (a b : L.ι) :
    mat (coendι L ≫ coendFunctional r) (a, b) PUnit.unit = if a = b then r (L.deg a) else 0 := by
  rw [mat_comp_apply]
  change ∑ g : Multiplicative (ZMod 2), (if a = b ∧ L.deg a = g then (1 : ℚ) else 0) * r g = _
  by_cases h : a = b <;> simp [h]

/-- In super vector spaces over `ℚ`, with the invariant vector `α` of the odd line in the coend,
the planar unknot has the number `1` and the once twisted unknot the number `-1`. -/
theorem exists_linkNumber_sVec :
    ∃ (hF : IsDualCoend (𝟭 SVecQ) (coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)))
        coendι)
      (γ : coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)) ⟶
        coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)))
      (hγ : IsDualCoendAntipode (𝟭 SVecQ) (coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle
          ℚ))) coendι γ)
      (α : 𝟙_ SVecQ ⟶ coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ))) (hα : α ≫ γ = α)
      (L L' : Knot.FramedLink (ℝ × ℝ × ℝ) 1),
      (∀ t, (L.toFun 0 t).2.1 = 0 ∧ L.framing 0 t = (0, -1, 0)) ∧
      IsLinkInvariant (isRibbon_twist (sVecCocycle ℚ)) (𝟭 SVecQ) hF hγ hα L (𝟙 _) ∧
      IsLinkInvariant (isRibbon_twist (sVecCocycle ℚ)) (𝟭 SVecQ) hF hγ hα L' (-𝟙 _) := by
  obtain ⟨γ, hγ, -⟩ := DualCoendAntipodeSanity.existsUnique_isDualCoendAntipode
    (isDualCoend_coendObj (k := ℚ) (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)))
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)).1 a b c = 1 := fun _ _ _ => rfl
  have hev : ∀ (L : SVecQ), coendι L ≫ coendFunctional (fun _ => 1) = ε_ (ᘁL : SVecQ) L := fun L =>
      by
    apply hom_ext
    rintro ⟨a, b⟩ ⟨⟩
    rw [mat_coendι_comp_coendFunctional, mat_evaluation (sVecCocycle ℚ) h1]
  have htw : ∀ (L : SVecQ), coendι L ≫ coendFunctional (fun g => ((sVecCocycle ℚ).1.2 g g : ℚ)) =
      (twist (sVecCocycle ℚ)).hom.app L ▷ (ᘁL : SVecQ) ≫ ε_ (ᘁL : SVecQ) L := fun L => by
    apply hom_ext
    rintro ⟨a, b⟩ ⟨⟩
    rw [mat_coendι_comp_coendFunctional]
    refine Eq.trans ?_ (mat_whiskerRight_comp _ _ _ _).symm
    simp [mat_twist_hom_app, mat_evaluation (sVecCocycle ℚ) h1]
  have hα : coendBasis ℚ (sVecCocycle ℚ) u ≫ γ = coendBasis ℚ (sVecCocycle ℚ) u := by
    let S : SVecQ := single ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)) u
    have hu : ∀ t : 𝟙_ SVecQ ⟶ coendObj ℚ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ)),
        (∀ g, g ≠ u → mat t PUnit.unit g = 0) →
          t ≫ coendFunctional (fun _ => 1) = coendBasis ℚ (sVecCocycle ℚ) u ≫ coendFunctional (fun
              _ => 1) →
            t = coendBasis ℚ (sVecCocycle ℚ) u := by
      intro t h0 he
      apply hom_ext
      rintro ⟨⟩ g
      rw [mat_coendBasis]
      by_cases hg : g = u
      · subst hg
        have e := congrArg (fun T => mat T PUnit.unit PUnit.unit) he
        rw [mat_coendBasis_comp, mat_comp_apply] at e
        change ∑ g, _ * (1 : ℚ) = (1 : ℚ) at e
        rw [Finset.sum_eq_single u (fun g _ hg => by rw [h0 g hg, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), mul_one] at e
        rw [if_pos rfl, e]
      · rw [if_neg hg, h0 g hg]
    refine hu _ (fun g hg => ?_) ?_
    · have hb : coendBasis ℚ (sVecCocycle ℚ) u = coendBasis ℚ (sVecCocycle ℚ) u ≫ coendCoord _ u ≫
        coendι S := by
        apply hom_ext
        rintro ⟨⟩ y
        rw [mat_coendBasis_comp, mat_coendBasis, mat_comp_apply]
        change _ = ∑ p : PUnit × PUnit, (if u = u then (1 : ℚ) else 0) *
          (if p.1 = p.2 ∧ u = y then 1 else 0)
        simp [eq_comm]
      have hS : coendι S ≫ γ = dualCoendAntipodeTangle S ≫ coendι (ᘁS : SVecQ) := hγ.2 S
      rw [hb, Category.assoc, Category.assoc, hS, ← Category.assoc, ← Category.assoc,
        mat_comp_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [mat_coendι, if_neg, mul_zero]
      rintro ⟨-, hp⟩
      exact hg (hp.symm.trans (show u⁻¹ = u by decide))
    · rw [Category.assoc, DualCoendAntipodeSanity.comp_counit hγ
        (p := 𝟙 _) (e := coendFunctional fun _ => 1) fun L => (hev L).trans (Category.comp_id
            _).symm]
  have hF := isDualCoend_coendObj (k := ℚ) (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℚ))
  obtain ⟨L, hL, hp, hLv⟩ := CTangleSanity.exists_cTangleMorphism_cap (isRibbon_twist (sVecCocycle
      ℚ))
  obtain ⟨L', hL', hLv'⟩ := CTangleSanity.exists_cTangleMorphism_twist_cap (isRibbon_twist
      (sVecCocycle ℚ))
  obtain ⟨hΦ, hn⟩ := linkNumber_of_one_cut (𝟭 SVecQ) (isRibbon_twist (sVecCocycle ℚ)) hL hF
    hLv
    (fun X => (hev X).trans (Category.comp_id _).symm)
  obtain ⟨hΦ', hn'⟩ := linkNumber_of_one_cut (𝟭 SVecQ) (isRibbon_twist (sVecCocycle ℚ)) hL' hF
    hLv'
    (fun X => (htw X).trans (Category.comp_id _).symm)
  refine ⟨hF, γ, hγ, _, hα, L, L', hp, ⟨_, hL, _, hΦ, ?_⟩,
    ⟨_, hL', _, hΦ', ?_⟩⟩
  · have e := hn (coendBasis ℚ (sVecCocycle ℚ) u)
    simp at e
    rw [e]
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_coendBasis_comp, mat_id_apply, if_pos rfl]
    rfl
  · have e := hn' (coendBasis ℚ (sVecCocycle ℚ) u)
    simp at e
    rw [e]
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_coendBasis_comp, mat_neg_apply, mat_id_apply, if_pos rfl]
    show ((sVecCocycle ℚ).1.2 u u : ℚ) = -1
    simp [sVecCocycle_braid, u, zsign]

end SVec

section Line

open TensorCat TensorCat.Pointed LineCoend

attribute [local instance] TensorCat.Pointed.rigidCategory

/-- The products of the evaluations have the scalar `1`. -/
theorem scalar_powLegs : ∀ (m : ℕ) (X : Fin m → Line),
    scalar (powLegs (𝟭 Line) (fun L => ε_ (ᘁL : Line) L) m X) = 1
  | 0, _ => rfl
  | m + 1, X => by
    refine (scalar_comp _ _).trans ?_
    erw [scalar_id, scalar_tensorHom, scalar_evaluation_leftDual, scalar_powLegs m]
    simp

/-- The scalar of a power is the power of the scalar. -/
theorem scalar_powPoint (a : 𝟙_ Line ⟶ 𝟙_ Line) : ∀ m, scalar (powPoint a m) = scalar a ^ m
  | 0 => by rw [pow_zero]; rfl
  | m + 1 => by
    refine (scalar_comp _ _).trans ?_
    erw [scalar_leftUnitor_inv, scalar_tensorHom, scalar_powPoint a m]
    rw [one_mul, pow_succ']

/-- The products of the evaluations determine the morphisms out of `𝟙^{⊗m}`. -/
theorem powLegs_line_jointly_epi {m : ℕ} (a b : BraidRep.tensorPow (𝟙_ Line) m ⟶ 𝟙_ Line)
    (h : ∀ X : Fin m → Line, powLegs (𝟭 Line) (fun L => ε_ (ᘁL : Line) L) m X ≫ a =
      powLegs (𝟭 Line) (fun L => ε_ (ᘁL : Line) L) m X ≫ b) : a = b := by
  apply Pointed.hom_ext
  have := congrArg scalar (h fun _ => 𝟙_ Line)
  simpa [scalar_powLegs] using this

/-- In the category with one object every link with `m` components has the number `c ^ m` at
`c`, whatever its tangle. -/
theorem scalar_linkNumber_line {m : ℕ} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {hf : IsCutTangle f L}
    {Φ : BraidRep.tensorPow (𝟙_ Line) m ⟶ 𝟙_ Line}
    (hΦ : IsInducedMorphism isRibbon_line (𝟭 Line) isDualCoend_line hf Φ)
    (α : 𝟙_ Line ⟶ 𝟙_ Line) :
    scalar (linkNumber isRibbon_line (𝟭 Line) hΦ α) = scalar α ^ m := by
  have h1 := congrArg scalar (hΦ fun _ => 𝟙_ Line)
  have h2 := scalar_cTangleMorphism hf (fun _ => 𝟙_ Line)
  erw [scalar_comp, scalar_comp, scalar_powLegs, h2] at h1
  have h3 := congrArg scalar (map_linkNumber (𝟭 Line) isRibbon_line hΦ α)
  erw [scalar_comp, scalar_comp, scalar_comp, scalar_powPoint] at h3
  simp at h1
  simp [h1] at h3
  exact h3

/-- In the category with one object the identity is the antipode of the coend. -/
theorem isDualCoendAntipode_line :
    IsDualCoendAntipode (𝟭 Line) (𝟙_ Line) (fun L => ε_ (ᘁL : Line) L) (𝟙 _) := by
  refine ⟨isDualCoend_line, fun L => ?_⟩
  rw [Category.comp_id, Functor.id_map, dualCoendAntipodeTangle, Category.assoc,
    whiskerLeft_leftDualLoop_comp_evaluation, Iso.hom_inv_id_assoc]

/-- In the category with one object `c ^ m` is the only invariant at `c` of a link with `m`
components. -/
theorem scalar_eq_pow_of_isLinkInvariant {m : ℕ} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    {α z : 𝟙_ Line ⟶ 𝟙_ Line}
    (h : IsLinkInvariant isRibbon_line (𝟭 Line) isDualCoend_line
      isDualCoendAntipode_line (Category.comp_id α) L z) :
    scalar z = scalar α ^ m := by
  obtain ⟨f, hf, Φ, hΦ, rfl⟩ := h
  exact scalar_linkNumber_line hΦ α

end Line

section TwoCuts

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- Two unlinked unknots with framing `0`: the induced morphism is the counit on each of the two
factors. -/
theorem exists_isInducedMorphism_cap_cap (hθ : TensorCat.IsRibbon θ)
    (hF : TensorCat.IsDualCoend ι F i)
    {e : F ⟶ 𝟙_ D} (he : ∀ X : C, i X ≫ e = ι.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι) :
    ∃ (L : Knot.FramedLink (ℝ × ℝ × ℝ) 2)
      (f : TangleB.FT.of (cutWord 2) ⟶ TangleB.FT.of []) (hf : IsCutTangle f L)
      (Φ : BraidRep.tensorPow F 2 ⟶ 𝟙_ D) (_ : IsInducedMorphism hθ ι hF hf Φ),
      ∀ α : 𝟙_ D ⟶ F, powPoint α 2 ≫ Φ = (α ≫ e) ≫ (α ≫ e) := by
  obtain ⟨L, hL, hv⟩ := CTangleSanity.exists_cTangleMorphism_cap_cap hθ
  refine ⟨L, _, hL, (e ⊗ₘ ((ρ_ F).hom ≫ e)) ≫ (ρ_ (𝟙_ D)).hom, fun X => ?_, fun α => ?_⟩
  · have h2 := powLegs_one_comp (ι := ι) (i := i) (fun j => X j.succ) e
    rw [he] at h2
    rw [hv]
    show (Functor.OplaxMonoidal.δ ι _ _ ≫ (i (X 0) ⊗ₘ powLegs ι i 1 fun j => X j.succ)) ≫
      (e ⊗ₘ ((ρ_ F).hom ≫ e)) ≫ (ρ_ (𝟙_ D)).hom = _
    have key : ∀ {A B : C} (g : A ⟶ 𝟙_ C) (h : B ⟶ 𝟙_ C),
        Functor.OplaxMonoidal.δ ι A B ≫
          ((ι.map g ≫ Functor.OplaxMonoidal.η ι) ⊗ₘ (ι.map h ≫ Functor.OplaxMonoidal.η ι)) ≫
            (ρ_ (𝟙_ D)).hom = ι.map ((g ⊗ₘ h) ≫ (ρ_ (𝟙_ C)).hom) ≫ Functor.OplaxMonoidal.η ι := by
      intro A B g h
      rw [← tensorHom_comp_tensorHom_assoc,
        ← (Category.assoc (Functor.OplaxMonoidal.δ ι A B) _ _),
        Functor.OplaxMonoidal.δ_natural, ι.map_comp, Category.assoc, Category.assoc]
      congr 1
      rw [Functor.Monoidal.map_rightUnitor, Category.assoc, Category.assoc,
        MonoidalCategory.tensorHom_def', Category.assoc, ← rightUnitor_naturality]
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h2, he, ← ι.map_comp_assoc]
    exact key _ _
  · simp [powPoint, BraidRep.tensorPow, MonoidalCategory.tensorHom_def, unitors_inv_equal]
    rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, leftUnitor_naturality_assoc,
      ← unitors_inv_equal, Iso.inv_hom_id_assoc]

end TwoCuts

section Cocompletion

open TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- In the setting of the source, where tensoring with an object of `Ĉ` has a right adjoint on
either side, the morphisms `i_{X₁} ⊗ ⋯ ⊗ i_{X_m}` determine the morphisms out of `F^{⊗m}`. -/
theorem powLegs_hom_ext (hF : IsDualCoend ι F i) [∀ Z : D, (tensorLeft Z).IsLeftAdjoint]
    [∀ Z : D, (tensorRight Z).IsLeftAdjoint] :
    ∀ (m : ℕ) {Z : D} (a b : BraidRep.tensorPow F m ⟶ Z),
      (∀ X : Fin m → C, powLegs ι i m X ≫ a = powLegs ι i m X ≫ b) → a = b
  | 0, _, a, b, h => (cancel_epi (Functor.OplaxMonoidal.η ι)).1 (h Fin.elim0)
  | m + 1, Z, a, b, h => by
    -- a morphism out of `F` is determined by the `i_X`
    have hi : ∀ {W : D} (f g : F ⟶ W), (∀ L : C, i L ≫ f = i L ≫ g) → f = g := by
      intro W f g hfg
      obtain ⟨e, -, he⟩ := hF.2 (fun L => i L ≫ f) fun A B u => by
        rw [← Category.assoc, hF.1 u, Category.assoc]
      exact (he f fun _ => rfl).trans (he g fun L => (hfg L).symm).symm
    have hR : ∀ (Y : D) {W : D} (f g : F ⊗ Y ⟶ W),
        (∀ L : C, i L ▷ Y ≫ f = i L ▷ Y ≫ g) → f = g := by
      intro Y W f g hfg
      let adj := Adjunction.ofIsLeftAdjoint (tensorRight Y)
      apply (adj.homEquiv F W).injective
      refine hi _ _ fun L => ?_
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
      exact congrArg _ (hfg L)
    change (tensorLeft F).obj (BraidRep.tensorPow F m) ⟶ Z at a b
    let adj := Adjunction.ofIsLeftAdjoint (tensorLeft F)
    apply (adj.homEquiv (BraidRep.tensorPow F m) Z).injective
    refine powLegs_hom_ext hF m _ _ fun X => ?_
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    refine congrArg _ (hR (ι.obj (cutObj m X)) _ _ fun L => ?_)
    have hX := h (Fin.cons L X)
    have e : powLegs ι i (m + 1) (Fin.cons L X) =
        Functor.OplaxMonoidal.δ ι (L ⊗ (ᘁL : C)) (cutObj m X) ≫ (i L ⊗ₘ powLegs ι i m X) := rfl
    rw [e] at hX
    have h' := (cancel_epi (Functor.OplaxMonoidal.δ ι (L ⊗ (ᘁL : C)) (cutObj m X))).1
      ((Category.assoc _ _ _).symm.trans (hX.trans (Category.assoc _ _ _)))
    rw [MonoidalCategory.tensorHom_def] at h'
    exact (Category.assoc _ _ _).symm.trans (h'.trans (Category.assoc _ _ _))

/-- In the setting of the source a tangle induces at most one morphism `F^{⊗m} ⟶ 𝟙`. -/
theorem eq_of_isInducedMorphism_of_isLeftAdjoint [Preadditive C] [MonoidalPreadditive C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    [∀ Z : D, (tensorLeft Z).IsLeftAdjoint] [∀ Z : D, (tensorRight Z).IsLeftAdjoint] {m : ℕ}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    {hF : IsDualCoend ι F i} {hf : IsCutTangle f L} {Φ Φ' : BraidRep.tensorPow F m ⟶ 𝟙_ D}
    (h : IsInducedMorphism hθ ι hF hf Φ) (h' : IsInducedMorphism hθ ι hF hf Φ') : Φ = Φ' :=
  eq_of_isInducedMorphism ι hθ (powLegs_hom_ext ι hF m) h h'

/-- A rigid category is such a setting: tensoring with an object has a right adjoint on either
side. -/
theorem isLeftAdjoint_tensor_of_rigid (Z : C) :
    (tensorLeft Z).IsLeftAdjoint ∧ (tensorRight Z).IsLeftAdjoint :=
  ⟨(tensorLeftAdjunction (ᘁZ : C) Z).isLeftAdjoint,
    (tensorRightAdjunction Z (Zᘁ : C)).isLeftAdjoint⟩

end Cocompletion

end Lyubashenko.LinkNumberSanity
