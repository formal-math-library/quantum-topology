import Canon.Lemmas.Supplements.WebsterWilliamson.AmplitudeInduction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.MixedComplexes
import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.SummandTriangles

/-!
# Direct summands of bounded complexes up to torsion

Let `D` be a triangulated category of bounded complexes that has truncations up to torsion, and let
`G` be a triangulated functor on `D` that kills the torsion and comes from an extension of scalars to
a fraction field. By induction on the number of degrees, the direct summands of values of `G` are
values of `G`.

## Main results

* `WebsterWilliamson.exists_truncation`: the truncation up to torsion.
* `WebsterWilliamson.essImage_of_retract`: the direct summands.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated Triangulated
open Supplements.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section Maps

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {D : ObjectProperty (Plus A)}

theorem isLE_obj_shift [D.IsTriangulated] {X : D.FullSubcategory} {a : ℤ} (h : X.obj.IsLE a)
    (n b : ℤ) (hb : n + b = a := by lia) : (X⟦n⟧).obj.IsLE b := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  have := t.isLE_shift X.obj a n b
  exact t.isLE_of_iso (show X.obj⟦n⟧ ≅ (X⟦n⟧).obj from (D.ι.commShiftIso n).symm.app X) b

theorem isGE_obj_shift [D.IsTriangulated] {X : D.FullSubcategory} {a : ℤ} (h : X.obj.IsGE a)
    (n b : ℤ) (hb : n + b = a := by lia) : (X⟦n⟧).obj.IsGE b := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  have := t.isGE_shift X.obj a n b
  exact t.isGE_of_iso (show X.obj⟦n⟧ ≅ (X⟦n⟧).obj from (D.ι.commShiftIso n).symm.app X) b

variable {k B : Type*} [Field k] [Category* B] [Preadditive B] [Linear k B]
  (G : D.FullSubcategory ⥤ B)
  (hG : ∀ {X Y : D.FullSubcategory} (f : G.obj X ⟶ G.obj Y),
    ∃ (a : kˣ) (g : X ⟶ Y), a • f = G.map g)

include hG

/-- There are no maps between values of complexes in separate degrees. -/
theorem eq_zero_of_lt [G.Additive] {X Y : D.FullSubcategory} {a b : ℤ} (hX : X.obj.IsLE a)
    (hY : Y.obj.IsGE b) (hab : a < b) (f : G.obj X ⟶ G.obj Y) : f = 0 := by
  obtain ⟨c, g, hg⟩ := hG f
  have : g = 0 := ObjectProperty.hom_ext _ (Plus.TStructure.t.zero _ _ _ hab)
  rw [this, G.map_zero] at hg
  exact (smul_eq_zero_iff_eq c).1 hg

/-- There are no maps from the shift of the value of a complex to one in larger degrees. -/
theorem eq_zero_of_le [D.IsTriangulated] [G.Additive] [HasShift B ℤ] [G.CommShift ℤ]
    {X Y : D.FullSubcategory} {a b : ℤ} (hX : X.obj.IsLE a) (hY : Y.obj.IsGE b) (hab : a ≤ b)
    (f : (G.obj X)⟦(1 : ℤ)⟧ ⟶ G.obj Y) : f = 0 := by
  rw [← cancel_epi ((G.commShiftIso (1 : ℤ)).hom.app X), comp_zero]
  exact eq_zero_of_lt G hG (isLE_obj_shift hX 1 (a - 1)) hY (Int.sub_one_lt_of_le hab) _

end Maps

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {P Q V : ObjectProperty A}
  [IsClosedUnderExact P] [P.ContainsZero] [P.IsClosedUnderQuotients] [IsClosedUnderExact Q]
  [Q.ContainsZero] {ℓ : ℕ}
  (hV : ∀ X, V X → Q X ∧ (cohomologyProperty P).leftOrthogonal ((Plus.singleFunctor A 0).obj X))
  (h : ∀ H, topCohomology P Q H → ∃ (N : ℕ) (T X : A) (a : T ⟶ H) (e : H ⟶ X) (w : a ≫ e = 0),
    (ShortComplex.mk a e w).ShortExact ∧ V X ∧ ℓ ^ N • 𝟙 T = 0 ∧ (topCohomology P Q T →
      ∃ (W X' I X'' : A) (b : W ⟶ X') (c : X' ⟶ I) (c' : I ⟶ X'') (d : X'' ⟶ T) (w : b ≫ c = 0)
        (w' : c' ≫ d = 0), (ShortComplex.mk b c w).ShortExact ∧
          (ShortComplex.mk c' d w').ShortExact ∧ P W ∧ V X' ∧ V X''))

include hV h

/-- **Truncation up to torsion.**  A complex in degrees up to `0` without maps to the complexes with
cohomology in `P` is an extension of an object in `V` by a complex `K₁`. There is a map with torsion
cone to `K₁` from a complex `K₂` in degrees up to `-1`. -/
theorem exists_truncation {K : Plus A} (hK : (cohomologyProperty P).leftOrthogonal K)
    (hQ : cohomologyProperty Q K) (h₀ : K.IsLE 0) :
    ∃ (X : A) (K₁ K₂ G : Plus A) (i : K₁ ⟶ K) (p : K ⟶ (Plus.singleFunctor A 0).obj X)
      (δ : _ ⟶ K₁⟦(1 : ℤ)⟧) (j : K₂ ⟶ K₁) (q : K₁ ⟶ G) (δ' : G ⟶ K₂⟦(1 : ℤ)⟧) (N : ℕ), V X ∧
      Triangle.mk i p δ ∈ distTriang _ ∧ Triangle.mk j q δ' ∈ distTriang _ ∧
      (cohomologyProperty P).leftOrthogonal K₂ ∧ cohomologyProperty Q K₂ ∧
      K₂.IsLE (-1) ∧ ℓ ^ N • 𝟙 G = 0 ∧ ∀ n : ℕ, K.IsGE (-n) → K₂.IsGE (-n) := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  let s := Plus.singleFunctor A 0
  obtain ⟨K', H, i, p, δ, hT, hK'⟩ := exists_top K
  have hH : Q H := prop_top hT hK' hQ
  obtain ⟨N, T, X, a, e, w, hS, hX, hN, hres⟩ := h H ⟨K, K', i, p, δ, hT, hK', hK, hH⟩
  obtain ⟨hX₁, hX₂⟩ := hV X hX
  obtain ⟨δ', hS'⟩ := exists_singleFunctor_distinguished hS
  obtain ⟨K₁, i₁, δ₁, j, p₁, δ₂, h₁, h₂⟩ := exists_fibre_comp hT hS'
  have hK₁ := (cohomologyProperty P).leftOrthogonal.ext_of_isTriangulatedClosed₁ _ h₁ hK hX₂
  have hQ₁ := (cohomologyProperty Q).ext_of_isTriangulatedClosed₁ _ h₁ hQ
    (cohomologyProperty_singleFunctor hX₁)
  have hT' : Q T := prop_of_mono hS.exact hS.mono_f hH hX₁
  obtain ⟨W, X', I, X'', b, c, c', d, _, _, hR, hR', hW, hX', hX''⟩ :=
    hres ⟨K₁, K', j, p₁, δ₂, h₂, hK', hK₁, hT'⟩
  obtain ⟨_, hR⟩ := exists_singleFunctor_distinguished hR
  obtain ⟨_, hR'⟩ := exists_singleFunctor_distinguished hR'
  obtain ⟨G₀, q, _, j', q', _, h₃, h₄⟩ := exists_cone_comp hR hR'
  have hW' : cohomologyProperty P ((s.obj W)⟦(1 : ℤ)⟧) :=
    (cohomologyProperty P).le_shift 1 _ (cohomologyProperty_singleFunctor hW)
  obtain ⟨K₂, i₂, φ, δ₅, u, v, _, h₅, h₆⟩ := exists_fibre_lift h₂ hK₁ h₄ hW'
  have hP₀ : (cohomologyProperty P).leftOrthogonal G₀ :=
    ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ h₃ (hV _ hX').2 (hV _ hX'').2
  have hK₂ : (cohomologyProperty P).leftOrthogonal K₂ :=
    ObjectProperty.ext_of_isTriangulatedClosed₁ _ _ h₅ hK₁ hP₀
  have hQ₀ : cohomologyProperty Q G₀ :=
    ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ h₃ (cohomologyProperty_singleFunctor
      (hV _ hX').1) (cohomologyProperty_singleFunctor (hV _ hX'').1)
  have hQ₂ : cohomologyProperty Q K₂ :=
    ObjectProperty.ext_of_isTriangulatedClosed₁ _ _ h₅ hQ₁ hQ₀
  refine ⟨X, K₁, K₂, G₀, i₁, p ≫ s.map e, δ₁, i₂, φ, δ₅, N, hX, h₁, h₅, hK₂, hQ₂,
    isLE_of_trW hK₂ (.mk _ h₆ hW') hK', ?_, fun n hn ↦ ?_⟩
  · have h₇ : (ℓ ^ N • 𝟙 G₀) ≫ q' = 0 := by
      have : ℓ ^ N • 𝟙 (s.obj T) = 0 := by
        rw [← s.map_id, ← s.map_nsmul, hN, s.map_zero]
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id q', ← Preadditive.comp_nsmul,
        this, comp_zero]
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ h₄ (ℓ ^ N • 𝟙 G₀) h₇
    exact hf.trans ((congrArg (· ≫ _) (hP₀ f hW')).trans zero_comp)
  · have h₈ : K'.IsGE (-n) := by
      have : t.IsGE ((s.obj H)⟦(-1 : ℤ)⟧) 1 := t.isGE_shift _ 0 (-1) 1
      exact t.isGE₂ _ (inv_rot_of_distTriang _ hT) _ (t.isGE_of_ge ((s.obj H)⟦(-1 : ℤ)⟧) (-n) 1) hn
    have : t.IsGE ((s.obj W)⟦(1 : ℤ)⟧) (-1) := t.isGE_shift _ 0 1 (-1)
    have : t.IsGE ((s.obj W)⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧) 0 := t.isGE_shift _ (-1) (-1) 0
    exact t.isGE₂ _ (inv_rot_of_distTriang _ h₆) _
      (t.isGE_of_ge ((s.obj W)⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧) (-n) 0) h₈

variable {D : ObjectProperty (Plus A)} [D.IsTriangulated] [D.IsClosedUnderIsomorphisms]
  (hD : ∀ K, D K ↔ (cohomologyProperty P).leftOrthogonal K ∧ cohomologyProperty Q K ∧
    ∃ b : ℤ, K.IsLE b)
  {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (G : D.FullSubcategory ⥤ B) [G.CommShift ℤ] [G.IsTriangulated]
  (hG₀ : ∀ (X : D.FullSubcategory) (N : ℕ), ℓ ^ N • 𝟙 X = 0 → IsZero (G.obj X))

include hV h hD hG₀

/-- The truncation up to torsion, after a functor that kills the torsion. -/
theorem exists_truncation_obj {K : D.FullSubcategory} (hK : K.obj.IsLE 0) :
    ∃ (M N : D.FullSubcategory) (f : G.obj M ⟶ G.obj K) (g : G.obj K ⟶ G.obj N)
      (δ : G.obj N ⟶ (G.obj M)⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang B ∧ M.obj.IsLE (-1) ∧
      N.obj.IsLE 0 ∧ N.obj.IsGE 0 ∧ ∀ n : ℕ, K.obj.IsGE (-n) → M.obj.IsGE (-n) := by
  obtain ⟨h₁, h₂, -⟩ := (hD _).1 K.property
  obtain ⟨X, K₁, K₂, C, i, p, δ, j, q, δ', N, hX, hT, hT', h₃, h₄, h₅, h₆, h₇⟩ :=
    exists_truncation hV h h₁ h₂ hK
  have hX' : D ((Plus.singleFunctor A 0).obj X) :=
    (hD _).2 ⟨(hV X hX).2, cohomologyProperty_singleFunctor (hV X hX).1, 0, inferInstance⟩
  have hK₂ : D K₂ := (hD _).2 ⟨h₃, h₄, _, h₅⟩
  have hK₁ : D K₁ := D.ext_of_isTriangulatedClosed₁ _ hT K.property hX'
  have hC : D C := D.ext_of_isTriangulatedClosed₃ _ hT' hK₂ hK₁
  obtain ⟨f, g, δ, hf⟩ := exists_distTriang_obj D G hT hK₁ K.property hX'
  obtain ⟨f', g', δ', hf'⟩ := exists_distTriang_obj D G hT' hK₂ hK₁ hC
  have : IsIso f' := (Triangle.isZero₃_iff_isIso₁ _ hf').1
    (hG₀ ⟨C, hC⟩ N (ObjectProperty.hom_ext _ h₆))
  exact ⟨⟨K₂, hK₂⟩, ⟨_, hX'⟩, _, g, _, distinguished_of_iso₁ hf (@asIso _ _ _ _ f' this), h₅,
    inferInstance, inferInstance, h₇⟩

variable {k : Type*} [Field k] [Linear k B]
  (hG : ∀ {X Y : D.FullSubcategory} (f : G.obj X ⟶ G.obj Y),
    ∃ (a : kˣ) (g : X ⟶ Y), a • f = G.map g)

include hG

/-- The direct summands of values of complexes in degree zero are values. -/
theorem essImage_of_isGE_of_isLE {N : D.FullSubcategory} (h₀ : N.obj.IsLE 0) (h₁ : N.obj.IsGE 0)
    {X : B} (r : Retract X (G.obj N)) : G.essImage X := by
  obtain ⟨a, g, hg⟩ := hG (𝟙 (G.obj N) - r.r ≫ r.i)
  obtain ⟨K, π, d, hK⟩ := distinguished_cocone_triangle g
  have hK₀ : K.obj.IsLE 0 := by
    let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
    have : t.IsLE (N⟦(1 : ℤ)⟧).obj (-1) := isLE_obj_shift h₀ 1 (-1)
    exact t.isLE₂ _ (D.ι.map_distinguished _ (rot_of_distTriang _ hK)) 0 h₀
      (t.isLE_of_le (N⟦(1 : ℤ)⟧).obj (-1) 0)
  obtain ⟨M, N', f, p, δ, hT, hM, -, h₂, -⟩ := exists_truncation_obj hV h hD G hG₀ hK₀
  have h₃ : G.map g ≫ r.r = 0 := by rw [← hg]; simp
  have h₄ : (a⁻¹ • 𝟙 (G.obj N)) ≫ G.map g = 𝟙 _ - r.r ≫ r.i := by
    rw [← hg, Linear.units_smul_comp, Category.id_comp, inv_smul_smul]
  obtain ⟨i⟩ := nonempty_iso_of_retract (G.map_distinguished _ hK) hT r h₃ h₄
    (eq_zero_of_lt G hG hM h₁ neg_one_lt_zero)
    (eq_zero_of_le G hG h₀ h₂ le_rfl) (eq_zero_of_le G hG hM h₂ neg_one_lt_zero.le)
  exact ⟨N', ⟨i.symm⟩⟩

/-- The direct summands of values of complexes in degrees up to `0` are values. -/
theorem essImage_of_isLE_of_isGE [IsIdempotentComplete B] (n : ℕ) {K : D.FullSubcategory}
    (h₀ : K.obj.IsLE 0) (hn : K.obj.IsGE (1 - n)) {X : B} (r : Retract X (G.obj K)) :
    G.essImage X := by
  induction n generalizing K X with
  | zero =>
    have hK : K.obj.IsGE 1 := by simpa using hn
    have h : IsZero (G.obj K) := (IsZero.iff_id_eq_zero _).2 (eq_zero_of_lt G hG h₀ hK zero_lt_one _)
    exact ⟨K, ⟨h.iso (.of_mono r.i h)⟩⟩
  | succ n ih =>
    obtain ⟨M, N, f, g, δ, hT, hM, hN, hN', hM'⟩ := exists_truncation_obj hV h hD G hG₀ h₀
    obtain ⟨Y, Z, f, g, δ, hT', ⟨r₁⟩, ⟨r₂⟩⟩ := exists_distinguished_retract hT
      (eq_zero_of_lt G hG hM hN' neg_one_lt_zero)
      (eq_zero_of_le G hG hM hN' neg_one_lt_zero.le) r
    have := isTriangulatedClosed₂_essImage G hG
    refine G.essImage.ext_of_isTriangulatedClosed₂ _ hT' ?_
      (essImage_of_isGE_of_isLE hV h hD G hG₀ hG hN hN' r₂)
    obtain ⟨L, ⟨e⟩⟩ := ih (isLE_obj_shift hM (-1) 0)
      (isGE_obj_shift (hM' n (by simpa using hn)) (-1) (1 - n))
      ((r₁.map (shiftFunctor B (-1 : ℤ))).trans (.ofIso ((G.commShiftIso (-1 : ℤ)).symm.app M)))
    exact ⟨L⟦(1 : ℤ)⟧, ⟨(G.commShiftIso (1 : ℤ)).app L ≪≫ (shiftFunctor B (1 : ℤ)).mapIso e ≪≫
      shiftNegShift _ _⟩⟩

/-- The direct summands of values are values. -/
theorem essImage_of_retract [IsIdempotentComplete B] {K : D.FullSubcategory} {X : B}
    (r : Retract X (G.obj K)) : G.essImage X := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  obtain ⟨-, -, b, hb⟩ := (hD _).1 K.property
  obtain ⟨a, ha⟩ := K.obj.property
  have ha : K.obj.IsGE a := (Plus.isGE_ι_obj_iff K.obj a).1 ha
  have hK : t.IsGE (K⟦b⟧).obj (a - b) := isGE_obj_shift ha b (a - b)
  obtain ⟨L, ⟨e⟩⟩ := essImage_of_isLE_of_isGE hV h hD G hG₀ hG (1 - (a - b)).toNat
    (isLE_obj_shift hb b 0) (t.isGE_of_ge (K⟦b⟧).obj _ (a - b))
    ((r.map (shiftFunctor B b)).trans (.ofIso ((G.commShiftIso b).symm.app K)))
  exact ⟨L⟦-b⟧, ⟨(G.commShiftIso (-b)).app L ≪≫ (shiftFunctor B (-b)).mapIso e ≪≫
    shiftShiftNeg _ _⟩⟩

end WebsterWilliamson
