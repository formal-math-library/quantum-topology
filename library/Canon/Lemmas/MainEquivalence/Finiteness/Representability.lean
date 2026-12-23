import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.NoetherianGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology

/-!
# Representability of maps to injective objects

Let `H` be a homological functor on a compactly generated triangulated category that preserves
coproducts, and `I` an injective object of its target.  Then `X ↦ (H X ⟶ I)` is represented by an
object of the triangulated category (Brown representability).  Whether an object represents it can
be tested on compact generators.

## Main results

* `CategoryTheory.Triangulated.bijectiveFrom_of_generators`: the test on generators.
* `CategoryTheory.Triangulated.exists_forall_bijectiveFrom`: representability.
-/

universe w v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick Opposite SatakeTheory.CoarseFunctor ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {A : Type u'} [Category.{v'} A]
  [Abelian A] {H : C ⥤ A} [H.IsHomological] {I : A} [Injective I]

/-- A map from the middle of a triangle to an injective object that vanishes on the first object
comes from the third one. -/
private lemma exists_eq_map_comp {T : Triangle C} (hT : T ∈ distTriang C) (k : H.obj T.obj₂ ⟶ I)
    (hk : H.map T.mor₁ ≫ k = 0) : ∃ l : H.obj T.obj₃ ⟶ I, k = H.map T.mor₂ ≫ l :=
  ⟨_, ((H.map_distinguished_exact T hT).comp_descToInjective k hk).symm⟩

/-- The five lemma: bijectivity passes to the middle of a triangle. -/
private lemma bijectiveFrom_middle {Z : C} (ε : H.obj Z ⟶ I) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₁ : bijectiveFrom H ε T.obj₁)
    (h₁' : bijectiveFrom H ε (T.obj₁⟦(1 : ℤ)⟧))
    (h₃ : bijectiveFrom H ε T.obj₃) (h₃' : bijectiveFrom H ε (T.obj₃⟦(-1 : ℤ)⟧)) :
    bijectiveFrom H ε T.obj₂ := by
  refine ⟨fun f f' hff => sub_eq_zero.1 ?_, fun k => ?_⟩
  · have hf : H.map (f - f') ≫ ε = 0 := by
      rw [H.map_sub, Preadditive.sub_comp, sub_eq_zero]; exact hff
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (f - f') (h₁.1 (by
      change H.map (T.mor₁ ≫ (f - f')) ≫ ε = H.map 0 ≫ ε
      rw [H.map_comp, assoc, hf, comp_zero, H.map_zero, zero_comp]))
    obtain ⟨η, hη⟩ := exists_eq_map_comp (rot_of_distTriang _ hT) (H.map g ≫ ε) (by
      change H.map T.mor₂ ≫ H.map g ≫ ε = 0
      rw [← H.map_comp_assoc, ← hg, hf])
    obtain ⟨k, rfl⟩ := h₁'.2 η
    have hg' : g = T.mor₃ ≫ k := h₃.1 (by
      refine hη.trans ?_
      change H.map T.mor₃ ≫ H.map k ≫ ε = H.map (T.mor₃ ≫ k) ≫ ε
      rw [H.map_comp, assoc])
    rw [hg, hg', comp_distTriang_mor_zero₂₃_assoc _ hT, zero_comp]
  · obtain ⟨a, ha⟩ := h₁.2 (H.map T.mor₁ ≫ k)
    have hinv := inv_rot_of_distTriang _ hT
    obtain ⟨b, rfl⟩ : ∃ b : T.obj₂ ⟶ Z, a = T.mor₁ ≫ b :=
      Triangle.yoneda_exact₂ _ hinv a (h₃'.1 (by
        let m : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
        have hm : m ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hinv
        change H.map (m ≫ a) ≫ ε = H.map (0 : T.obj₃⟦(-1 : ℤ)⟧ ⟶ Z) ≫ ε
        rw [H.map_comp, assoc, show H.map a ≫ ε = H.map T.mor₁ ≫ k from ha, ← H.map_comp_assoc,
          hm, H.map_zero, zero_comp, H.map_zero, zero_comp]))
    obtain ⟨ζ, hζ⟩ := exists_eq_map_comp hT (k - H.map b ≫ ε) (by
      rw [Preadditive.comp_sub, ← H.map_comp_assoc, sub_eq_zero]
      exact ha.symm)
    obtain ⟨c, rfl⟩ := h₃.2 ζ
    refine ⟨b + T.mor₂ ≫ c, ?_⟩
    change H.map (b + T.mor₂ ≫ c) ≫ ε = k
    rw [H.map_add, Preadditive.add_comp, H.map_comp, assoc, ← hζ, add_sub_cancel]

variable [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {ι : Type w} {G : ι → C}
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)

include hG hdetect

/-- **Representing objects are recognised on compact generators.** -/
theorem bijectiveFrom_of_generators {Z : C} {ε : H.obj Z ⟶ I}
    (h : ∀ i (n : ℤ), bijectiveFrom H ε ((G i)⟦n⟧)) (X : C) : bijectiveFrom H ε X := by
  let P : ObjectProperty C := fun X => ∀ n : ℤ, bijectiveFrom H ε (X⟦n⟧)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hX n =>
    (bijectiveFrom H ε).prop_of_iso ((shiftFunctor C n).mapIso e) (hX n)⟩
  have : P.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun m => ⟨fun X hX n =>
        (bijectiveFrom H ε).prop_of_iso ((shiftFunctorAdd C m n).app X) (hX (m + n))⟩ }
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    bijectiveFrom_middle ε (Triangle.shift_distinguished T hT n) (h₁ n)
      ((bijectiveFrom H ε).prop_of_iso ((shiftFunctorAdd C n 1).app T.obj₁) (h₁ _)) (h₃ n)
      ((bijectiveFrom H ε).prop_of_iso ((shiftFunctorAdd C n (-1)).app T.obj₃) (h₃ _))
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun n => by
        have hz := (shiftFunctor C n).map_isZero (isZero_zero C)
        exact ⟨fun f g _ => hz.eq_of_src f g,
          fun k => ⟨0, (H.map_isZero hz).eq_of_src _ _⟩⟩⟩ }
  have : ∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun X ⟨p⟩ n => (bijectiveFrom_isClosedUnderColimitsOfShape ε (Discrete J)).colimitsOfShape_le
      _ ⟨⟨p.toColimitPresentation.map (shiftFunctor C n), fun j => p.prop_diag_obj j n⟩⟩⟩
  refine (bijectiveFrom H ε).prop_of_iso ((shiftFunctorZero C ℤ).app X) ?_
  have : (⊤ : ObjectProperty C).IsTriangulatedClosed₂ := .mk' fun _ _ _ _ => trivial
  have : (⊤ : ObjectProperty C).IsTriangulated := {}
  exact localizing_le G P (fun i n => h i n) X
    (le_localizing G hG ⊤ (fun _ => trivial) (fun Z _ hZ => hdetect Z hZ) X trivial) 0

/-- **Brown representability**: maps from the values of a homological functor to an injective object
are represented. -/
theorem exists_forall_bijectiveFrom (I : A) [Injective I]
    [∀ (i : ι) (n : ℤ), Small.{w} (H.obj ((G i)⟦n⟧) ⟶ I)] :
    ∃ (Z : C) (ε : H.obj Z ⟶ I), ∀ X, bijectiveFrom H ε X := by
  classical
  -- killing the relations of one stage
  have hstep : ∀ p : Σ' X : C, H.obj X ⟶ I, ∃ (q : Σ' X : C, H.obj X ⟶ I) (s : p.1 ⟶ q.1),
      H.map s ≫ q.2 = p.2 ∧
        ∀ (i : ι) (n : ℤ) (g : (G i)⟦n⟧ ⟶ p.1), H.map g ≫ p.2 = 0 → g ≫ s = 0 := by
    rintro ⟨X, e⟩
    let K := Σ i : ι, Σ n : ULift.{w} ℤ,
      {g : Shrink.{w} ((G i)⟦n.down⟧ ⟶ X) // H.map ((equivShrink _).symm g) ≫ e = 0}
    let q : (∐ fun a : K => (G a.1)⟦a.2.1.down⟧) ⟶ X :=
      Sigma.desc fun a => (equivShrink _).symm a.2.2.1
    obtain ⟨X', s, δ, hT⟩ := distinguished_cocone_triangle q
    have hq : H.map q ≫ e = 0 := (isColimitOfPreserves H
      (coproductIsCoproduct fun a : K => (G a.1)⟦a.2.1.down⟧)).hom_ext fun ⟨a⟩ => by
        change H.map (Sigma.ι (fun a : K => (G a.1)⟦a.2.1.down⟧) a) ≫ H.map q ≫ e = _ ≫ 0
        rw [← H.map_comp_assoc, comp_zero, Sigma.ι_desc]
        exact a.2.2.2
    obtain ⟨e', he'⟩ := exists_eq_map_comp hT e hq
    refine ⟨⟨X', e'⟩, s, he'.symm, fun i n g hg => ?_⟩
    have h₀ : g = Sigma.ι (fun a : K => (G a.1)⟦a.2.1.down⟧)
        ⟨i, ⟨n⟩, equivShrink _ g, by simpa using hg⟩ ≫ q := by simp [q]
    rw [h₀, assoc]
    exact (congrArg (_ ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero
  choose next s hs hskill using hstep
  -- the first stage hits every map
  let K₀ := Σ i : ι, Σ n : ULift.{w} ℤ, Shrink.{w} (H.obj ((G i)⟦n.down⟧) ⟶ I)
  let hc₀ := isColimitOfPreserves H (coproductIsCoproduct fun a : K₀ => (G a.1)⟦a.2.1.down⟧)
  let e₀ := hc₀.desc ⟨I, Discrete.natTrans fun ⟨a⟩ =>
    (equivShrink (H.obj ((G a.1)⟦a.2.1.down⟧) ⟶ I)).symm a.2.2⟩
  let seq : ℕ → Σ' X : C, H.obj X ⟶ I := fun n => Nat.rec ⟨_, e₀⟩ (fun _ p => next p) n
  let W : ℕ → C := fun n => (seq n).1
  let t : ∀ n, W n ⟶ W (n + 1) := fun n => s (seq n)
  let T := fun n : ULift.{w} ℕ => W n.down
  let d : ∐ T ⟶ ∐ T := telescopeMap W t
  obtain ⟨Z, φ, δ, hZ⟩ := distinguished_cocone_triangle d
  let hcT := isColimitOfPreserves H (coproductIsCoproduct T)
  let eAll : H.obj (∐ T) ⟶ I := hcT.desc ⟨I, Discrete.natTrans fun ⟨n⟩ => (seq n.down).2⟩
  have heAll : ∀ n, H.map (Sigma.ι T n) ≫ eAll = (seq n.down).2 := fun n => hcT.fac _ ⟨n⟩
  have hd : H.map d ≫ eAll = 0 := hcT.hom_ext fun ⟨⟨k⟩⟩ => by
    change H.map (Sigma.ι T ⟨k⟩) ≫ H.map d ≫ eAll = _ ≫ 0
    have : Sigma.ι T ⟨k⟩ ≫ d = Sigma.ι T ⟨k⟩ - t k ≫ Sigma.ι T ⟨k + 1⟩ := Sigma.ι_desc _ _
    rw [← H.map_comp_assoc, comp_zero, this, H.map_sub, Preadditive.sub_comp, H.map_comp, assoc,
      heAll, heAll, sub_eq_zero]
    exact (hs (seq k)).symm
  obtain ⟨ε, hε⟩ : ∃ ε : H.obj Z ⟶ I, eAll = H.map φ ≫ ε := exists_eq_map_comp hZ eAll hd
  refine ⟨Z, ε, bijectiveFrom_of_generators hG hdetect fun i n =>
    ⟨fun f f' hff => sub_eq_zero.1 ?_, fun k => ?_⟩⟩
  · have hf : H.map (f - f') ≫ ε = 0 := by
      rw [H.map_sub, Preadditive.sub_comp, sub_eq_zero]; exact hff
    have hX := (factorsFiniteSums.{w} C).le_shift n _ (hG i)
    let K := preadditiveCoyoneda.obj (op ((G i)⟦n⟧))
    have (Y : ULift.{w} ℕ → C) := Vanishing.preservesColimit_preadditiveCoyonedaObj (hX Y)
    have : PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) K :=
      have := preservesColimitsOfShape_of_discrete (J := ULift.{w} ℕ)
        (preadditiveCoyonedaObj ((G i)⟦n⟧))
      inferInstanceAs (PreservesColimitsOfShape _
        (preadditiveCoyonedaObj ((G i)⟦n⟧) ⋙ forget₂ _ AddCommGrpCat.{v}))
    obtain ⟨N, y, hy⟩ : ∃ N, ∃ y : (G i)⟦n⟧ ⟶ W N, y ≫ Sigma.ι T ⟨N⟩ ≫ φ = f - f' :=
      exists_map_telescope_eq hZ K (f - f')
    have h₀ : y ≫ t N = 0 := hskill (seq N) i n y (by
      rw [← heAll ⟨N⟩, hε, ← hf, ← hy, H.map_comp, H.map_comp, assoc, assoc])
    have h₁ := stepTo_ι_comp (a := φ) (comp_distTriang_mor_zero₁₂ _ hZ) N.le_succ
    rw [← stepTo_comp W t le_rfl, stepTo_self, id_comp] at h₁
    rw [← hy, ← h₁, reassoc_of% h₀, zero_comp]
  · refine ⟨Sigma.ι (fun a : K₀ => (G a.1)⟦a.2.1.down⟧) ⟨i, ⟨n⟩, equivShrink _ k⟩ ≫
      Sigma.ι T ⟨0⟩ ≫ φ, ?_⟩
    change H.map _ ≫ ε = k
    rw [H.map_comp, H.map_comp, assoc, assoc, ← hε, heAll]
    exact (hc₀.fac _ ⟨⟨i, ⟨n⟩, equivShrink _ k⟩⟩).trans ((equivShrink _).symm_apply_apply k)

end CategoryTheory.Triangulated
